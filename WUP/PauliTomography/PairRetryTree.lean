import WUP.PauliTomography.PairNoCapCore

/-!
# Two-Copy Empirical-Square Retry Tree (WUP.PauliTomography.PairRetryTree)

Section 4.3 of **Proposition E.4** (prop:pair-nocap, app_full_pair.tex:48–54):
recursive 4-quarter retry tree (PairRetryState, pairRetryQuarter, pairRetrySubProto,
pairRoundProto, and lem_pair_retry_tree) built directly on WUP.PauliTomography.PairNoCapCore
(two_register_replayState_dephasing_holevo, prop_pair_one_transition).
-/

noncomputable section

namespace WUP.PauliTomography

open BigOperators Matrix MeasureTheory Set WUP.Foundations WUP.InfoGain WUP.WeakMeasurement
  WUP.FeedbackInfo
open scoped ComplexOrder Kronecker HermitianMat RealInnerProductSpace Matrix.Norms.L2Operator

/-! ## Section 4.3: Recursive 4-Quarter Retry Tree for Two-Copy Empirical-Square Training -/

section PairRetryTree

private lemma pair_pauliV_le_mul_one {a : ℝ} (E : ℕ) (hE : 1 ≤ E) :
    pauliV a E ≤ E * pauliV a 1 := by
  unfold pauliV
  refine max_le (by
    have h1 : 1 ≤ max 1 (Nat.ceil (4096 * ((1 : ℕ) : ℝ) / ((pauliC1 * a) * a) ^ 2)) := le_max_left 1 _
    nlinarith) ?_
  have h1 : 4096 * (E : ℝ) / ((pauliC1 * a) * a) ^ 2 =
      (E : ℝ) * (4096 * ((1 : ℕ) : ℝ) / ((pauliC1 * a) * a) ^ 2) := by
    push_cast; ring
  rw [h1]
  refine Nat.ceil_le.mpr ?_
  have h2 : 4096 * ((1 : ℕ) : ℝ) / ((pauliC1 * a) * a) ^ 2 ≤
      (max 1 (Nat.ceil (4096 * ((1 : ℕ) : ℝ) / ((pauliC1 * a) * a) ^ 2)) : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
  push_cast at h2 ⊢
  exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg E)

/-- Classical state carried between quarters of the PairNoCap recursive 4-quarter retry tree. -/
structure PairRetryState (n m₀ : ℕ) where
  active : Finset (Fin m₀)
  groups : List (Σ m_g : ℕ, PairVerifCircuit n m_g)
  assign : ∀ i : Fin m₀, i ∈ active → Σ gIdx : Fin groups.length, Fin (groups.get gIdx).1
  zPrev : Fin m₀ → ℝ

/-- Restrict a `PairRetryState` to a subset of active positions (keeping identical saved groups!). -/
def PairRetryState.restrict {n m₀ : ℕ} (st : PairRetryState n m₀)
    (S : Finset (Fin m₀)) (hS : S ⊆ st.active) : PairRetryState n m₀ where
  active := S
  groups := st.groups
  assign := fun i hi => st.assign i (hS hi)
  zPrev := st.zPrev

/-- Merge two disjoint-active `PairRetryState`s (forwarding first-try passes + retry passes). -/
def PairRetryState.merge {n m₀ : ℕ} (st₁ st₂ : PairRetryState n m₀) : PairRetryState n m₀ where
  active := st₁.active ∪ st₂.active
  groups := st₁.groups ++ st₂.groups
  assign := fun i hi =>
    if h1 : i ∈ st₁.active then
      let a₁ := st₁.assign i h1
      ⟨⟨a₁.1.val, by rw [List.length_append]; omega⟩, by
        have hget : (st₁.groups ++ st₂.groups).get ⟨a₁.1.val, by rw [List.length_append]; omega⟩ =
            st₁.groups.get a₁.1 := List.getElem_append_left a₁.1.isLt
        exact hget ▸ a₁.2⟩
    else
      have h2 : i ∈ st₂.active := (Finset.mem_union.mp hi).resolve_left h1
      let a₂ := st₂.assign i h2
      ⟨⟨st₁.groups.length + a₂.1.val, by rw [List.length_append]; omega⟩, by
        have hget : (st₁.groups ++ st₂.groups).get ⟨st₁.groups.length + a₂.1.val, by rw [List.length_append]; omega⟩ =
            st₂.groups.get a₂.1 := by
          simp [List.getElem_append_right]
        exact hget ▸ a₂.2⟩
  zPrev := fun i => if i ∈ st₁.active then st₁.zPrev i else st₂.zPrev i

/-- Outcome of a scale-`2^r` PairNoCap retry-tree call: forwarded passes, missed subset, and vote bits. -/
structure PairRetryOut (n m₀ : ℕ) where
  passedState : PairRetryState n m₀
  missed : Finset (Fin m₀)
  voteSign : Fin m₀ → Option Bool

/-- Convert a well-formed `PairRetryState` into a `PairSavedBundle` on `Fin st.active.card`. -/
def PairRetryState.toBundle {n m₀ : ℕ} (P_pos : Fin m₀ → PauliString n)
    (t : ℝ) (ht : 0 < t) (st : PairRetryState n m₀)
    (hne : st.active.Nonempty)
    (hu : ∀ g : Fin st.groups.length, (st.groups.get g).2.u = t)
    (hP_ok : ∀ i (hi : i ∈ st.active),
      (st.groups.get (st.assign i hi).1).2.P_pos (st.assign i hi).2 = P_pos i)
    (hinj : ∀ i₁ (h₁ : i₁ ∈ st.active) i₂ (h₂ : i₂ ∈ st.active)
      (hg : (st.assign i₁ h₁).1 = (st.assign i₂ h₂).1),
      hg ▸ (st.assign i₁ h₁).2 = (st.assign i₂ h₂).2 → i₁ = i₂) :
    PairSavedBundle n st.active.card st.groups.length :=
  let eA := st.active.pauliActiveOrder
  { P_pos := fun idx => P_pos (eA.symm idx).1
    t := t
    ht_pos := ht
    mGrp := fun g => (st.groups.get g).1
    circ := fun g => (st.groups.get g).2
    ht_eq := hu
    hG_pos := by obtain ⟨i, hi⟩ := hne; have := (st.assign i hi).1.isLt; omega
    grp := fun idx => (st.assign (eA.symm idx).1 (eA.symm idx).2).1
    posInGrp := fun idx => (st.assign (eA.symm idx).1 (eA.symm idx).2).2
    hP_eq := fun idx => hP_ok (eA.symm idx).1 (eA.symm idx).2
    hpos_inj := fun idx₁ idx₂ hg hpos => by
      have hi := hinj _ (eA.symm idx₁).2 _ (eA.symm idx₂).2 hg hpos
      have hsub : eA.symm idx₁ = eA.symm idx₂ := Subtype.ext hi
      exact eA.symm.injective hsub }

/-- Named single-quarter retry combinator for `pairRetrySubProto` (keeps recursive AST compact!). -/
def pairRetryQuarter {n m₀ : ℕ}
    (sub : ℕ → Bool → ℕ → PairRetryState n m₀ → AdaptiveBatchProtocol (QubitVec n) (PairRetryOut n m₀) 2)
    (qIdx : ℕ) (qFin : Bool) (qE : ℕ) (curSt : PairRetryState n m₀) :
    AdaptiveBatchProtocol (QubitVec n) (PairRetryOut n m₀) 2 :=
  if curSt.active.Nonempty then
    protoBind (sub qIdx qFin qE curSt) fun out₁ =>
      let missSt : PairRetryState n m₀ :=
        if hsub : out₁.missed ⊆ curSt.active then curSt.restrict out₁.missed hsub
        else ⟨∅, [], fun _ h => False.elim (Finset.notMem_empty _ h), curSt.zPrev⟩
      protoMap (fun out₂ : PairRetryOut n m₀ =>
        { passedState := out₁.passedState.merge out₂.passedState
          missed := out₂.missed
          voteSign := fun i => match out₁.voteSign i with
            | some v => some v
            | none => out₂.voteSign i })
        (sub qIdx qFin qE missSt)
  else
    .halt { passedState := ⟨∅, [], fun _ h => False.elim (Finset.notMem_empty _ h), curSt.zPrev⟩,
            missed := ∅, voteSign := fun _ => none }

/-- **Recursive 4-quarter PairNoCap retry-tree `AdaptiveBatchProtocol` (`app_full_pair.tex:48–54`):**
    At scale `k = 2^r` (crossing `4^r` transitions starting at `idx`):
    - `r = 0`: executes `pairTransitionProto` directly (producing verified `voteSign` when `isFinal = true`!),
    - `r + 1`: crosses 4 equal quarters of size `4^r`, retrying each quarter once on its misses. -/
def pairRetrySubProto {n m₀ : ℕ} (P_pos : Fin m₀ → PauliString n)
    (R : ℕ) (a : ℝ) (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8) (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (hm₀ : 1 ≤ m₀) (p_pos : Fin m₀ → ℝ) :
    (r : ℕ) → (idx : ℕ) → (isFinal : Bool) → (E_end : ℕ) →
      PairRetryState n m₀ → AdaptiveBatchProtocol (QubitVec n) (PairRetryOut n m₀) 2
  | 0, idx, isFinal, E_end, st =>
      if hne : st.active.Nonempty then
        let H := (2 ^ R) ^ 2
        have hH1 : 1 ≤ H := Nat.one_le_pow 2 _ (Nat.one_le_pow R 2 (by norm_num))
        let t_cur := pauliScheduleStrength H m₀ a idx
        let t_next := pauliScheduleStrength H m₀ a (idx + 1)
        have ht_cur_pos : 0 < t_cur := by
          dsimp only [t_cur, pauliScheduleStrength]; split_ifs
          · exact mul_pos (by positivity) (pauliStartStrength_spec hH1 hm₀ ha_pos).1
          · exact mul_pos pauliC1_pos ha_pos
        have ht_next_pos : 0 < t_next := by
          dsimp only [t_next, pauliScheduleStrength]; split_ifs
          · exact mul_pos (by positivity) (pauliStartStrength_spec hH1 hm₀ ha_pos).1
          · exact mul_pos pauliC1_pos ha_pos
        if hwf : (∀ g : Fin st.groups.length, (st.groups.get g).2.u = t_cur) ∧
            (∀ i (hi : i ∈ st.active), (st.groups.get (st.assign i hi).1).2.P_pos (st.assign i hi).2 = P_pos i) ∧
            (∀ i₁ (h₁ : i₁ ∈ st.active) i₂ (h₂ : i₂ ∈ st.active)
              (hg : (st.assign i₁ h₁).1 = (st.assign i₂ h₂).1),
              hg ▸ (st.assign i₁ h₁).2 = (st.assign i₂ h₂).2 → i₁ = i₂) then
          let bun := st.toBundle P_pos t_cur ht_cur_pos hne hwf.1 hwf.2.1 hwf.2.2
          let eA := st.active.pauliActiveOrder
          let p_sub : Fin st.active.card → ℝ := fun q => p_pos (eA.symm q).1
          let z_sub : Fin st.active.card → ℝ := fun q => st.zPrev (eA.symm q).1
          protoMap (fun out : PairTransitionOut n st.active.card =>
            let passedSet : Finset (Fin m₀) :=
              st.active.filter fun i => if hi : i ∈ st.active then out.passed (eA ⟨i, hi⟩) = true else false
            let missedSet : Finset (Fin m₀) := st.active \ passedSet
            let newState : PairRetryState n m₀ :=
              { active := passedSet
                groups := [⟨st.active.card, out.outVerif⟩]
                assign := fun i hi =>
                  have hiA : i ∈ st.active := (Finset.mem_filter.mp hi).1
                  ⟨⟨0, by simp⟩, eA ⟨i, hiA⟩⟩
                zPrev := fun i => if hi : i ∈ st.active then out.zNew (eA ⟨i, hi⟩) else st.zPrev i }
            { passedState := newState
              missed := missedSet
              voteSign := fun i => if hi : i ∈ st.active then out.voteSign (eA ⟨i, hi⟩) else none })
            (pairTransitionProto a t_next ht_next_pos E_end isFinal ha_pos ha_le ha_pow bun p_sub z_sub)
        else
          .halt { passedState := ⟨∅, [], fun _ h => False.elim (Finset.notMem_empty _ h), st.zPrev⟩,
                  missed := st.active, voteSign := fun _ => none }
      else
        .halt { passedState := ⟨∅, [], fun _ h => False.elim (Finset.notMem_empty _ h), st.zPrev⟩,
                missed := ∅, voteSign := fun _ => none }
  | r + 1, idx, isFinal, E_end, st =>
      let qLen := 4 ^ r
      let kScale := 2 ^ (r + 1)
      let sub := pairRetrySubProto P_pos R a ha_pos ha_le ha_pow hm₀ p_pos r
      protoBind (pairRetryQuarter sub idx false kScale st) fun o0 =>
      protoBind (pairRetryQuarter sub (idx + qLen) false kScale o0.passedState) fun o1 =>
      protoBind (pairRetryQuarter sub (idx + 2 * qLen) false kScale o1.passedState) fun o2 =>
      protoMap (fun o3 =>
        { passedState := o3.passedState
          missed := o0.missed ∪ o1.missed ∪ o2.missed ∪ o3.missed
          voteSign := o3.voteSign })
        (pairRetryQuarter sub (idx + 3 * qLen) isFinal E_end o2.passedState)

lemma pairRetryQuarter_pos {n m₀ : ℕ}
    (sub : ℕ → Bool → ℕ → PairRetryState n m₀ → AdaptiveBatchProtocol (QubitVec n) (PairRetryOut n m₀) 2)
    (qIdx : ℕ) (qFin : Bool) (qE : ℕ) (curSt : PairRetryState n m₀) (hne : curSt.active.Nonempty) :
    pairRetryQuarter sub qIdx qFin qE curSt =
      protoBind (sub qIdx qFin qE curSt) (fun out₁ =>
        protoMap (fun out₂ : PairRetryOut n m₀ =>
          { passedState := out₁.passedState.merge out₂.passedState
            missed := out₂.missed
            voteSign := fun i => match out₁.voteSign i with
              | some v => some v
              | none => out₂.voteSign i })
          (sub qIdx qFin qE
            (if hsub : out₁.missed ⊆ curSt.active then curSt.restrict out₁.missed hsub
             else ⟨∅, [], fun _ h => False.elim (Finset.notMem_empty _ h), curSt.zPrev⟩))) := by
  unfold pairRetryQuarter; exact ite_eq_left hne

lemma pairRetryQuarter_neg {n m₀ : ℕ}
    (sub : ℕ → Bool → ℕ → PairRetryState n m₀ → AdaptiveBatchProtocol (QubitVec n) (PairRetryOut n m₀) 2)
    (qIdx : ℕ) (qFin : Bool) (qE : ℕ) (curSt : PairRetryState n m₀) (hne : ¬ curSt.active.Nonempty) :
    pairRetryQuarter sub qIdx qFin qE curSt =
      .halt { passedState := ⟨∅, [], fun _ h => False.elim (Finset.notMem_empty _ h), curSt.zPrev⟩,
              missed := ∅, voteSign := fun _ => none } := by
  unfold pairRetryQuarter; exact ite_eq_right hne

lemma pairRetrySubProto_zero_pos {n m₀ : ℕ} (P_pos : Fin m₀ → PauliString n)
    (R : ℕ) (a : ℝ) (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8) (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (hm₀ : 1 ≤ m₀) (p_pos : Fin m₀ → ℝ)
    (idx : ℕ) (isFinal : Bool) (E_end : ℕ) (st : PairRetryState n m₀)
    (hne : st.active.Nonempty)
    (hwf : (∀ g : Fin st.groups.length, (st.groups.get g).2.u = pauliScheduleStrength ((2 ^ R) ^ 2) m₀ a idx) ∧
      (∀ i (hi : i ∈ st.active), (st.groups.get (st.assign i hi).1).2.P_pos (st.assign i hi).2 = P_pos i) ∧
      (∀ i₁ (h₁ : i₁ ∈ st.active) i₂ (h₂ : i₂ ∈ st.active)
        (hg : (st.assign i₁ h₁).1 = (st.assign i₂ h₂).1),
        hg ▸ (st.assign i₁ h₁).2 = (st.assign i₂ h₂).2 → i₁ = i₂))
    (ht_cur_pos : 0 < pauliScheduleStrength ((2 ^ R) ^ 2) m₀ a idx)
    (ht_next_pos : 0 < pauliScheduleStrength ((2 ^ R) ^ 2) m₀ a (idx + 1)) :
    pairRetrySubProto P_pos R a ha_pos ha_le ha_pow hm₀ p_pos 0 idx isFinal E_end st =
      protoMap (fun out : PairTransitionOut n st.active.card =>
        let passedSet : Finset (Fin m₀) :=
          st.active.filter fun i => if hi : i ∈ st.active then out.passed (st.active.pauliActiveOrder ⟨i, hi⟩) = true else false
        let missedSet : Finset (Fin m₀) := st.active \ passedSet
        let newState : PairRetryState n m₀ :=
          { active := passedSet
            groups := [⟨st.active.card, out.outVerif⟩]
            assign := fun i hi => ⟨⟨0, by simp⟩, st.active.pauliActiveOrder ⟨i, (Finset.mem_filter.mp hi).1⟩⟩
            zPrev := fun i => if hi : i ∈ st.active then out.zNew (st.active.pauliActiveOrder ⟨i, hi⟩) else st.zPrev i }
        { passedState := newState
          missed := missedSet
          voteSign := fun i => if hi : i ∈ st.active then out.voteSign (st.active.pauliActiveOrder ⟨i, hi⟩) else none })
        (pairTransitionProto a (pauliScheduleStrength ((2 ^ R) ^ 2) m₀ a (idx + 1)) ht_next_pos E_end isFinal
          ha_pos ha_le ha_pow
          (st.toBundle P_pos (pauliScheduleStrength ((2 ^ R) ^ 2) m₀ a idx) ht_cur_pos hne hwf.1 hwf.2.1 hwf.2.2)
          (fun q => p_pos (st.active.pauliActiveOrder.symm q).1) (fun q => st.zPrev (st.active.pauliActiveOrder.symm q).1)) := by
  dsimp only [pairRetrySubProto]; rw [dite_eq_left hne, dite_eq_left hwf]

lemma pairRetrySubProto_zero_neg_wf {n m₀ : ℕ} (P_pos : Fin m₀ → PauliString n)
    (R : ℕ) (a : ℝ) (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8) (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (hm₀ : 1 ≤ m₀) (p_pos : Fin m₀ → ℝ)
    (idx : ℕ) (isFinal : Bool) (E_end : ℕ) (st : PairRetryState n m₀)
    (hne : st.active.Nonempty)
    (hwf : ¬ ((∀ g : Fin st.groups.length, (st.groups.get g).2.u = pauliScheduleStrength ((2 ^ R) ^ 2) m₀ a idx) ∧
      (∀ i (hi : i ∈ st.active), (st.groups.get (st.assign i hi).1).2.P_pos (st.assign i hi).2 = P_pos i) ∧
      (∀ i₁ (h₁ : i₁ ∈ st.active) i₂ (h₂ : i₂ ∈ st.active)
        (hg : (st.assign i₁ h₁).1 = (st.assign i₂ h₂).1),
        hg ▸ (st.assign i₁ h₁).2 = (st.assign i₂ h₂).2 → i₁ = i₂))) :
    pairRetrySubProto P_pos R a ha_pos ha_le ha_pow hm₀ p_pos 0 idx isFinal E_end st =
      .halt { passedState := ⟨∅, [], fun _ h => False.elim (Finset.notMem_empty _ h), st.zPrev⟩,
              missed := st.active, voteSign := fun _ => none } := by
  dsimp only [pairRetrySubProto]; rw [dite_eq_left hne, dite_eq_right hwf]

lemma pairRetrySubProto_zero_neg_ne {n m₀ : ℕ} (P_pos : Fin m₀ → PauliString n)
    (R : ℕ) (a : ℝ) (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8) (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (hm₀ : 1 ≤ m₀) (p_pos : Fin m₀ → ℝ)
    (idx : ℕ) (isFinal : Bool) (E_end : ℕ) (st : PairRetryState n m₀)
    (hne : ¬ st.active.Nonempty) :
    pairRetrySubProto P_pos R a ha_pos ha_le ha_pow hm₀ p_pos 0 idx isFinal E_end st =
      .halt { passedState := ⟨∅, [], fun _ h => False.elim (Finset.notMem_empty _ h), st.zPrev⟩,
              missed := ∅, voteSign := fun _ => none } := by
  dsimp only [pairRetrySubProto]; exact dite_eq_right hne

lemma pairRetrySubProto_succ {n m₀ : ℕ} (P_pos : Fin m₀ → PauliString n)
    (R : ℕ) (a : ℝ) (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8) (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (hm₀ : 1 ≤ m₀) (p_pos : Fin m₀ → ℝ)
    (r idx : ℕ) (isFinal : Bool) (E_end : ℕ) (st : PairRetryState n m₀) :
    pairRetrySubProto P_pos R a ha_pos ha_le ha_pow hm₀ p_pos (r + 1) idx isFinal E_end st =
      protoBind (pairRetryQuarter (pairRetrySubProto P_pos R a ha_pos ha_le ha_pow hm₀ p_pos r) idx false (2 ^ (r + 1)) st) (fun o0 =>
      protoBind (pairRetryQuarter (pairRetrySubProto P_pos R a ha_pos ha_le ha_pow hm₀ p_pos r) (idx + 4 ^ r) false (2 ^ (r + 1)) o0.passedState) (fun o1 =>
      protoBind (pairRetryQuarter (pairRetrySubProto P_pos R a ha_pos ha_le ha_pow hm₀ p_pos r) (idx + 2 * 4 ^ r) false (2 ^ (r + 1)) o1.passedState) (fun o2 =>
      protoMap (fun o3 =>
        { passedState := o3.passedState
          missed := o0.missed ∪ o1.missed ∪ o2.missed ∪ o3.missed
          voteSign := o3.voteSign })
        (pairRetryQuarter (pairRetrySubProto P_pos R a ha_pos ha_le ha_pow hm₀ p_pos r) (idx + 3 * 4 ^ r) isFinal E_end o2.passedState)))) :=
  rfl

lemma pairRetryQuarter_groups_le {n m₀ : ℕ}
    (sub : ℕ → Bool → ℕ → PairRetryState n m₀ → AdaptiveBatchProtocol (QubitVec n) (PairRetryOut n m₀) 2)
    (G_sub : ℕ)
    (hsub : ∀ qIdx qFin qE st τ, (AdaptiveBatchProtocol.transcriptOut (P := sub qIdx qFin qE st) τ).passedState.groups.length ≤ G_sub)
    (qIdx : ℕ) (qFin : Bool) (qE : ℕ) (curSt : PairRetryState n m₀)
    (τ : AdaptiveBatchProtocol.Transcript (pairRetryQuarter sub qIdx qFin qE curSt)) :
    (AdaptiveBatchProtocol.transcriptOut τ).passedState.groups.length ≤ 2 * G_sub := by
  by_cases hne : curSt.active.Nonempty
  · refine forall_transcriptOut_of_proto_eq (pairRetryQuarter_pos sub qIdx qFin qE curSt hne)
      (fun o => o.passedState.groups.length ≤ 2 * G_sub) (fun τ' => ?_) τ
    obtain ⟨τ₁, τ₂, heq⟩ := protoBind_transcriptOut_exists _ _ τ'
    obtain ⟨τ₂', heq2⟩ := protoMap_transcriptOut_exists _ _ τ₂
    rw [heq, heq2]
    simp only [PairRetryState.merge, List.length_append]
    exact (Nat.add_le_add (hsub qIdx qFin qE curSt τ₁) (hsub qIdx qFin qE _ τ₂')).trans_eq (by ring)
  · refine forall_transcriptOut_of_proto_eq (pairRetryQuarter_neg sub qIdx qFin qE curSt hne)
      (fun o => o.passedState.groups.length ≤ 2 * G_sub) (fun _ => ?_) τ
    simp [AdaptiveBatchProtocol.transcriptOut]

lemma pairRetryFourQuarters_groups_le {n m₀ : ℕ}
    (Q : ℕ → Bool → ℕ → PairRetryState n m₀ → AdaptiveBatchProtocol (QubitVec n) (PairRetryOut n m₀) 2)
    (G_cap : ℕ) (hQ : ∀ qIdx qFin qE st τ, (AdaptiveBatchProtocol.transcriptOut (P := Q qIdx qFin qE st) τ).passedState.groups.length ≤ G_cap)
    (r idx : ℕ) (isFinal : Bool) (E_end : ℕ) (st : PairRetryState n m₀)
    (τ : AdaptiveBatchProtocol.Transcript (
      protoBind (Q idx false (2 ^ (r + 1)) st) fun o0 =>
      protoBind (Q (idx + 4 ^ r) false (2 ^ (r + 1)) o0.passedState) fun o1 =>
      protoBind (Q (idx + 2 * 4 ^ r) false (2 ^ (r + 1)) o1.passedState) fun o2 =>
      protoMap (fun o3 =>
        PairRetryOut.mk o3.passedState (o0.missed ∪ o1.missed ∪ o2.missed ∪ o3.missed) o3.voteSign)
        (Q (idx + 3 * 4 ^ r) isFinal E_end o2.passedState))) :
    (AdaptiveBatchProtocol.transcriptOut τ).passedState.groups.length ≤ G_cap := by
  obtain ⟨_, r0, h0⟩ := protoBind_transcriptOut_exists _ _ τ
  obtain ⟨_, r1, h1⟩ := protoBind_transcriptOut_exists _ _ r0
  obtain ⟨_, r2, h2⟩ := protoBind_transcriptOut_exists _ _ r1
  obtain ⟨τ₃, h3⟩ := protoMap_transcriptOut_exists _ _ r2
  rw [h0, h1, h2, h3]
  exact hQ (idx + 3 * 4 ^ r) isFinal E_end _ τ₃

lemma pairRetryFourQuarters_active_subset {n m₀ : ℕ}
    (Q : ℕ → Bool → ℕ → PairRetryState n m₀ → AdaptiveBatchProtocol (QubitVec n) (PairRetryOut n m₀) 2)
    (hQ : ∀ qIdx qFin qE st τ, (AdaptiveBatchProtocol.transcriptOut (P := Q qIdx qFin qE st) τ).passedState.active ⊆ st.active)
    (r idx : ℕ) (isFinal : Bool) (E_end : ℕ) (st : PairRetryState n m₀)
    (τ : AdaptiveBatchProtocol.Transcript (
      protoBind (Q idx false (2 ^ (r + 1)) st) fun o0 =>
      protoBind (Q (idx + 4 ^ r) false (2 ^ (r + 1)) o0.passedState) fun o1 =>
      protoBind (Q (idx + 2 * 4 ^ r) false (2 ^ (r + 1)) o1.passedState) fun o2 =>
      protoMap (fun o3 =>
        PairRetryOut.mk o3.passedState (o0.missed ∪ o1.missed ∪ o2.missed ∪ o3.missed) o3.voteSign)
        (Q (idx + 3 * 4 ^ r) isFinal E_end o2.passedState))) :
    (AdaptiveBatchProtocol.transcriptOut τ).passedState.active ⊆ st.active := by
  obtain ⟨τ₀, r0, h0⟩ := protoBind_transcriptOut_exists _ _ τ
  obtain ⟨τ₁, r1, h1⟩ := protoBind_transcriptOut_exists _ _ r0
  obtain ⟨τ₂, r2, h2⟩ := protoBind_transcriptOut_exists _ _ r1
  obtain ⟨τ₃, h3⟩ := protoMap_transcriptOut_exists _ _ r2
  rw [h0, h1, h2, h3]
  exact (hQ _ _ _ _ τ₃).trans ((hQ _ _ _ _ τ₂).trans ((hQ _ _ _ _ τ₁).trans (hQ _ _ _ _ τ₀)))

lemma pairRetryFourQuarters_copies_le {n m₀ : ℕ}
    (Q : ℕ → Bool → ℕ → PairRetryState n m₀ → AdaptiveBatchProtocol (QubitVec n) (PairRetryOut n m₀) 2)
    (C₀ C₁ C₃ G_mid G_in : ℕ)
    (r idx : ℕ) (isFinal : Bool) (E_end : ℕ) (st : PairRetryState n m₀)
    (hG : st.groups.length ≤ G_in)
    (hQ_grp : ∀ qIdx qFin qE curSt τ, (AdaptiveBatchProtocol.transcriptOut (P := Q qIdx qFin qE curSt) τ).passedState.groups.length ≤ G_mid)
    (hQ₀ : ∀ curSt, curSt.groups.length ≤ G_in → ∀ τ, AdaptiveBatchProtocol.transcriptCopies (P := Q idx false (2 ^ (r + 1)) curSt) τ ≤ C₀)
    (hQ₁ : ∀ qIdx curSt, curSt.groups.length ≤ G_mid → ∀ τ, AdaptiveBatchProtocol.transcriptCopies (P := Q qIdx false (2 ^ (r + 1)) curSt) τ ≤ C₁)
    (hQ₃ : ∀ curSt, curSt.groups.length ≤ G_mid → ∀ τ, AdaptiveBatchProtocol.transcriptCopies (P := Q (idx + 3 * 4 ^ r) isFinal E_end curSt) τ ≤ C₃)
    (τ : AdaptiveBatchProtocol.Transcript (
      protoBind (Q idx false (2 ^ (r + 1)) st) fun o0 =>
      protoBind (Q (idx + 4 ^ r) false (2 ^ (r + 1)) o0.passedState) fun o1 =>
      protoBind (Q (idx + 2 * 4 ^ r) false (2 ^ (r + 1)) o1.passedState) fun o2 =>
      protoMap (fun o3 =>
        PairRetryOut.mk o3.passedState (o0.missed ∪ o1.missed ∪ o2.missed ∪ o3.missed) o3.voteSign)
        (Q (idx + 3 * 4 ^ r) isFinal E_end o2.passedState))) :
    AdaptiveBatchProtocol.transcriptCopies τ ≤ C₀ + 2 * C₁ + C₃ := by
  have hchain : ∀ {α β : Type} {B C₁' C₂' : ℕ}
      (P : AdaptiveBatchProtocol (QubitVec n) α B) (f : α → AdaptiveBatchProtocol (QubitVec n) β B),
      (∀ τ₁, AdaptiveBatchProtocol.transcriptCopies (P := P) τ₁ ≤ C₁') →
      (∀ τ₁, ∀ τ₂ : AdaptiveBatchProtocol.Transcript (f (AdaptiveBatchProtocol.transcriptOut τ₁)),
        AdaptiveBatchProtocol.transcriptCopies τ₂ ≤ C₂') →
      ∀ τ', AdaptiveBatchProtocol.transcriptCopies (P := protoBind P f) τ' ≤ C₁' + C₂' := fun P f h₁ h₂ τ' => by
    rw [protoBind_transcriptCopies]
    exact Nat.add_le_add (h₁ _) (h₂ _ _)
  refine (hchain (C₁' := C₀) (C₂' := C₁ + (C₁ + C₃)) _ _ (hQ₀ st hG) (fun τ₀ r0 => ?_) τ).trans_eq (by omega)
  have hg0 := hQ_grp idx false (2 ^ (r + 1)) st τ₀
  refine hchain (C₁' := C₁) (C₂' := C₁ + C₃) _ _ (hQ₁ (idx + 4 ^ r) _ hg0) (fun τ₁ r1 => ?_) r0
  have hg1 := hQ_grp (idx + 4 ^ r) false (2 ^ (r + 1)) _ τ₁
  refine hchain (C₁' := C₁) (C₂' := C₃) _ _ (hQ₁ (idx + 2 * 4 ^ r) _ hg1) (fun τ₂ r2 => ?_) r1
  have hg2 := hQ_grp (idx + 2 * 4 ^ r) false (2 ^ (r + 1)) _ τ₂
  rw [protoMap_transcriptCopies]
  exact hQ₃ _ hg2 _

lemma pairRetrySubProto_groups_le {n m₀ : ℕ} (P_pos : Fin m₀ → PauliString n)
    (R : ℕ) (a : ℝ) (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8) (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (hm₀ : 1 ≤ m₀) (p_pos : Fin m₀ → ℝ) :
    ∀ (r idx : ℕ) (isFinal : Bool) (E_end : ℕ) (st : PairRetryState n m₀)
      (τ : AdaptiveBatchProtocol.Transcript (pairRetrySubProto P_pos R a ha_pos ha_le ha_pow hm₀ p_pos r idx isFinal E_end st)),
      (AdaptiveBatchProtocol.transcriptOut τ).passedState.groups.length ≤ 2 ^ r := by
  intro r; induction r with
  | zero =>
      intro idx isFinal E_end st τ
      have hH1 : 1 ≤ (2 ^ R) ^ 2 := Nat.one_le_pow 2 _ (Nat.one_le_pow R 2 (by norm_num))
      have ht_cur_pos : 0 < pauliScheduleStrength ((2 ^ R) ^ 2) m₀ a idx := by
        unfold pauliScheduleStrength; split_ifs
        · exact mul_pos (by positivity) (pauliStartStrength_spec hH1 hm₀ ha_pos).1
        · exact mul_pos pauliC1_pos ha_pos
      have ht_next_pos : 0 < pauliScheduleStrength ((2 ^ R) ^ 2) m₀ a (idx + 1) := by
        unfold pauliScheduleStrength; split_ifs
        · exact mul_pos (by positivity) (pauliStartStrength_spec hH1 hm₀ ha_pos).1
        · exact mul_pos pauliC1_pos ha_pos
      by_cases hne : st.active.Nonempty
      · by_cases hwf : (∀ g : Fin st.groups.length, (st.groups.get g).2.u = pauliScheduleStrength ((2 ^ R) ^ 2) m₀ a idx) ∧
            (∀ i (hi : i ∈ st.active), (st.groups.get (st.assign i hi).1).2.P_pos (st.assign i hi).2 = P_pos i) ∧
            (∀ i₁ (h₁ : i₁ ∈ st.active) i₂ (h₂ : i₂ ∈ st.active)
              (hg : (st.assign i₁ h₁).1 = (st.assign i₂ h₂).1),
              hg ▸ (st.assign i₁ h₁).2 = (st.assign i₂ h₂).2 → i₁ = i₂)
        · refine forall_transcriptOut_of_proto_eq
            (pairRetrySubProto_zero_pos P_pos R a ha_pos ha_le ha_pow hm₀ p_pos idx isFinal E_end st hne hwf ht_cur_pos ht_next_pos)
            (fun o => o.passedState.groups.length ≤ 2 ^ 0) (fun τ' => ?_) τ
          rw [protoMap_transcriptOut]; simp
        · refine forall_transcriptOut_of_proto_eq
            (pairRetrySubProto_zero_neg_wf P_pos R a ha_pos ha_le ha_pow hm₀ p_pos idx isFinal E_end st hne hwf)
            (fun o => o.passedState.groups.length ≤ 2 ^ 0) (fun _ => ?_) τ
          simp [AdaptiveBatchProtocol.transcriptOut]
      · refine forall_transcriptOut_of_proto_eq
          (pairRetrySubProto_zero_neg_ne P_pos R a ha_pos ha_le ha_pow hm₀ p_pos idx isFinal E_end st hne)
          (fun o => o.passedState.groups.length ≤ 2 ^ 0) (fun _ => ?_) τ
        simp [AdaptiveBatchProtocol.transcriptOut]
  | succ r ih =>
      intro idx isFinal E_end st τ
      have hQ : ∀ qIdx qFin qE curSt τq,
          (AdaptiveBatchProtocol.transcriptOut (P := pairRetryQuarter (pairRetrySubProto P_pos R a ha_pos ha_le ha_pow hm₀ p_pos r) qIdx qFin qE curSt) τq).passedState.groups.length ≤ 2 ^ (r + 1) :=
        fun qIdx qFin qE curSt τq =>
          (pairRetryQuarter_groups_le _ (2 ^ r) ih qIdx qFin qE curSt τq).trans_eq (by rw [pow_succ'])
      exact pairRetryFourQuarters_groups_le _ (2 ^ (r + 1)) hQ r idx isFinal E_end st τ

lemma pairRetrySubProto_active_subset {n m₀ : ℕ} (P_pos : Fin m₀ → PauliString n)
    (R : ℕ) (a : ℝ) (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8) (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (hm₀ : 1 ≤ m₀) (p_pos : Fin m₀ → ℝ) :
    ∀ (r idx : ℕ) (isFinal : Bool) (E_end : ℕ) (st : PairRetryState n m₀)
      (τ : AdaptiveBatchProtocol.Transcript (pairRetrySubProto P_pos R a ha_pos ha_le ha_pow hm₀ p_pos r idx isFinal E_end st)),
      (AdaptiveBatchProtocol.transcriptOut τ).passedState.active ⊆ st.active := by
  intro r; induction r with
  | zero =>
      intro idx isFinal E_end st τ
      have hH1 : 1 ≤ (2 ^ R) ^ 2 := Nat.one_le_pow 2 _ (Nat.one_le_pow R 2 (by norm_num))
      have ht_cur_pos : 0 < pauliScheduleStrength ((2 ^ R) ^ 2) m₀ a idx := by
        unfold pauliScheduleStrength; split_ifs
        · exact mul_pos (by positivity) (pauliStartStrength_spec hH1 hm₀ ha_pos).1
        · exact mul_pos pauliC1_pos ha_pos
      have ht_next_pos : 0 < pauliScheduleStrength ((2 ^ R) ^ 2) m₀ a (idx + 1) := by
        unfold pauliScheduleStrength; split_ifs
        · exact mul_pos (by positivity) (pauliStartStrength_spec hH1 hm₀ ha_pos).1
        · exact mul_pos pauliC1_pos ha_pos
      by_cases hne : st.active.Nonempty
      · by_cases hwf : (∀ g : Fin st.groups.length, (st.groups.get g).2.u = pauliScheduleStrength ((2 ^ R) ^ 2) m₀ a idx) ∧
            (∀ i (hi : i ∈ st.active), (st.groups.get (st.assign i hi).1).2.P_pos (st.assign i hi).2 = P_pos i) ∧
            (∀ i₁ (h₁ : i₁ ∈ st.active) i₂ (h₂ : i₂ ∈ st.active)
              (hg : (st.assign i₁ h₁).1 = (st.assign i₂ h₂).1),
              hg ▸ (st.assign i₁ h₁).2 = (st.assign i₂ h₂).2 → i₁ = i₂)
        · refine forall_transcriptOut_of_proto_eq
            (pairRetrySubProto_zero_pos P_pos R a ha_pos ha_le ha_pow hm₀ p_pos idx isFinal E_end st hne hwf ht_cur_pos ht_next_pos)
            (fun o => o.passedState.active ⊆ st.active) (fun τ' => ?_) τ
          rw [protoMap_transcriptOut]; exact Finset.filter_subset _ _
        · refine forall_transcriptOut_of_proto_eq
            (pairRetrySubProto_zero_neg_wf P_pos R a ha_pos ha_le ha_pow hm₀ p_pos idx isFinal E_end st hne hwf)
            (fun o => o.passedState.active ⊆ st.active) (fun _ => Finset.empty_subset _) τ
      · refine forall_transcriptOut_of_proto_eq
          (pairRetrySubProto_zero_neg_ne P_pos R a ha_pos ha_le ha_pow hm₀ p_pos idx isFinal E_end st hne)
          (fun o => o.passedState.active ⊆ st.active) (fun _ => Finset.empty_subset _) τ
  | succ r ih =>
      intro idx isFinal E_end st τ
      have hQ : ∀ qIdx qFin qE curSt τq,
          (AdaptiveBatchProtocol.transcriptOut (P := pairRetryQuarter (pairRetrySubProto P_pos R a ha_pos ha_le ha_pow hm₀ p_pos r) qIdx qFin qE curSt) τq).passedState.active ⊆ curSt.active := by
        intro qIdx qFin qE curSt τq
        by_cases hne : curSt.active.Nonempty
        · refine forall_transcriptOut_of_proto_eq (pairRetryQuarter_pos _ qIdx qFin qE curSt hne)
            (fun o => o.passedState.active ⊆ curSt.active) (fun τ' => ?_) τq
          obtain ⟨τ₁, τ₂, heq⟩ := protoBind_transcriptOut_exists _ _ τ'
          obtain ⟨τ₂', heq2⟩ := protoMap_transcriptOut_exists _ _ τ₂
          rw [heq, heq2]
          refine Finset.union_subset (ih qIdx qFin qE curSt τ₁) ?_
          have h2 := ih qIdx qFin qE _ τ₂'
          refine h2.trans ?_
          split_ifs with hsub
          · exact hsub
          · exact Finset.empty_subset _
        · refine forall_transcriptOut_of_proto_eq (pairRetryQuarter_neg _ qIdx qFin qE curSt hne)
            (fun o => o.passedState.active ⊆ curSt.active) (fun _ => Finset.empty_subset _) τq
      exact pairRetryFourQuarters_active_subset _ hQ r idx isFinal E_end st τ

private lemma pairRetryFourQuarters_voted_iff {n m₀ : ℕ}
    (Q : ℕ → Bool → ℕ → PairRetryState n m₀ → AdaptiveBatchProtocol (QubitVec n) (PairRetryOut n m₀) 2)
    (hQ : ∀ qIdx qFin qE curSt (τq : AdaptiveBatchProtocol.Transcript (Q qIdx qFin qE curSt)),
      let o := AdaptiveBatchProtocol.transcriptOut τq
      o.passedState.active ∪ o.missed = curSt.active ∧
      (qFin = true → ∀ i : Fin m₀, (o.voteSign i).isSome ↔ i ∈ o.passedState.active))
    (r idx : ℕ) (isFinal : Bool) (E_end : ℕ) (st : PairRetryState n m₀)
    (τ : AdaptiveBatchProtocol.Transcript
      (protoBind (Q idx false (2 ^ (r + 1)) st) fun o0 =>
       protoBind (Q (idx + 4 ^ r) false (2 ^ (r + 1)) o0.passedState) fun o1 =>
       protoBind (Q (idx + 2 * 4 ^ r) false (2 ^ (r + 1)) o1.passedState) fun o2 =>
       protoMap (fun o3 : PairRetryOut n m₀ =>
         PairRetryOut.mk o3.passedState (o0.missed ∪ o1.missed ∪ o2.missed ∪ o3.missed) o3.voteSign)
         (Q (idx + 3 * 4 ^ r) isFinal E_end o2.passedState))) :
    let o := AdaptiveBatchProtocol.transcriptOut τ
    o.passedState.active ∪ o.missed = st.active ∧
    (isFinal = true → ∀ i : Fin m₀, (o.voteSign i).isSome ↔ i ∈ o.passedState.active) := by
  obtain ⟨τ₀, r0, h0⟩ := protoBind_transcriptOut_exists _ _ τ
  obtain ⟨τ₁, r1, h1⟩ := protoBind_transcriptOut_exists _ _ r0
  obtain ⟨τ₂, r2, h2⟩ := protoBind_transcriptOut_exists _ _ r1
  obtain ⟨τ₃, h3⟩ := protoMap_transcriptOut_exists _ _ r2
  rw [h0, h1, h2, h3]
  obtain ⟨hu0, _⟩ := hQ idx false (2 ^ (r + 1)) st τ₀
  obtain ⟨hu1, _⟩ := hQ (idx + 4 ^ r) false (2 ^ (r + 1)) _ τ₁
  obtain ⟨hu2, _⟩ := hQ (idx + 2 * 4 ^ r) false (2 ^ (r + 1)) _ τ₂
  obtain ⟨hu3, hv3⟩ := hQ (idx + 3 * 4 ^ r) isFinal E_end _ τ₃
  refine ⟨?_, hv3⟩
  set P₀ := (AdaptiveBatchProtocol.transcriptOut τ₀).passedState.active
  set M₀ := (AdaptiveBatchProtocol.transcriptOut τ₀).missed
  set P₁ := (AdaptiveBatchProtocol.transcriptOut τ₁).passedState.active
  set M₁ := (AdaptiveBatchProtocol.transcriptOut τ₁).missed
  set P₂ := (AdaptiveBatchProtocol.transcriptOut τ₂).passedState.active
  set M₂ := (AdaptiveBatchProtocol.transcriptOut τ₂).missed
  set P₃ := (AdaptiveBatchProtocol.transcriptOut τ₃).passedState.active
  set M₃ := (AdaptiveBatchProtocol.transcriptOut τ₃).missed
  calc P₃ ∪ (M₀ ∪ M₁ ∪ M₂ ∪ M₃)
      = M₀ ∪ M₁ ∪ M₂ ∪ (P₃ ∪ M₃) := by
        rw [Finset.union_comm P₃, Finset.union_assoc (M₀ ∪ M₁ ∪ M₂), Finset.union_comm M₃ P₃]
    _ = M₀ ∪ M₁ ∪ (P₂ ∪ M₂) := by
        rw [hu3, Finset.union_assoc (M₀ ∪ M₁), Finset.union_comm M₂ P₂]
    _ = M₀ ∪ (P₁ ∪ M₁) := by
        rw [hu2, Finset.union_assoc M₀, Finset.union_comm M₁ P₁]
    _ = P₀ ∪ M₀ := by rw [hu1, Finset.union_comm M₀ P₀]
    _ = st.active := hu0

/-- Every transcript of `pairRetrySubProto` partitions `st.active` into `passedState.active ∪ missed`,
    and when `isFinal = true`, `(voteSign i).isSome ↔ i ∈ passedState.active`! -/
lemma pairRetrySubProto_voted_iff {n m₀ : ℕ} (P_pos : Fin m₀ → PauliString n)
    (R : ℕ) (a : ℝ) (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8) (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (hm₀ : 1 ≤ m₀) (p_pos : Fin m₀ → ℝ) :
    ∀ (r idx : ℕ) (isFinal : Bool) (E_end : ℕ) (st : PairRetryState n m₀)
      (τ : AdaptiveBatchProtocol.Transcript (pairRetrySubProto P_pos R a ha_pos ha_le ha_pow hm₀ p_pos r idx isFinal E_end st)),
      let o := AdaptiveBatchProtocol.transcriptOut τ
      o.passedState.active ∪ o.missed = st.active ∧
      (isFinal = true → ∀ i : Fin m₀, (o.voteSign i).isSome ↔ i ∈ o.passedState.active) := by
  intro r; induction r with
  | zero =>
      intro idx isFinal E_end st τ
      have hH1 : 1 ≤ (2 ^ R) ^ 2 := Nat.one_le_pow 2 _ (Nat.one_le_pow R 2 (by norm_num))
      have ht_cur_pos : 0 < pauliScheduleStrength ((2 ^ R) ^ 2) m₀ a idx := by
        unfold pauliScheduleStrength; split_ifs
        · exact mul_pos (by positivity) (pauliStartStrength_spec hH1 hm₀ ha_pos).1
        · exact mul_pos pauliC1_pos ha_pos
      have ht_next_pos : 0 < pauliScheduleStrength ((2 ^ R) ^ 2) m₀ a (idx + 1) := by
        unfold pauliScheduleStrength; split_ifs
        · exact mul_pos (by positivity) (pauliStartStrength_spec hH1 hm₀ ha_pos).1
        · exact mul_pos pauliC1_pos ha_pos
      by_cases hne : st.active.Nonempty
      · by_cases hwf : (∀ g : Fin st.groups.length, (st.groups.get g).2.u = pauliScheduleStrength ((2 ^ R) ^ 2) m₀ a idx) ∧
            (∀ i (hi : i ∈ st.active), (st.groups.get (st.assign i hi).1).2.P_pos (st.assign i hi).2 = P_pos i) ∧
            (∀ i₁ (h₁ : i₁ ∈ st.active) i₂ (h₂ : i₂ ∈ st.active)
              (hg : (st.assign i₁ h₁).1 = (st.assign i₂ h₂).1),
              hg ▸ (st.assign i₁ h₁).2 = (st.assign i₂ h₂).2 → i₁ = i₂)
        · refine forall_transcriptOut_of_proto_eq
            (pairRetrySubProto_zero_pos P_pos R a ha_pos ha_le ha_pow hm₀ p_pos idx isFinal E_end st hne hwf ht_cur_pos ht_next_pos)
            (fun o => o.passedState.active ∪ o.missed = st.active ∧
              (isFinal = true → ∀ i : Fin m₀, (o.voteSign i).isSome ↔ i ∈ o.passedState.active)) (fun τ' => ?_) τ
          obtain ⟨τ₁, heq⟩ := protoMap_transcriptOut_exists _ _ τ'
          rw [heq]
          have hof := pairTransitionProto_out_fields a (pauliScheduleStrength ((2 ^ R) ^ 2) m₀ a (idx + 1))
            ht_next_pos E_end isFinal ha_pos ha_le ha_pow _ _ _ τ₁
          refine ⟨Finset.union_sdiff_of_subset (Finset.filter_subset _ _), fun hfin i => ?_⟩
          dsimp only
          by_cases hi : i ∈ st.active
          · rw [dite_eq_left hi, hof.2.2.1 hfin (st.active.pauliActiveOrder ⟨i, hi⟩)]
            simp [hi]
          · rw [dite_eq_right hi]; simp [hi]
        · refine forall_transcriptOut_of_proto_eq
            (pairRetrySubProto_zero_neg_wf P_pos R a ha_pos ha_le ha_pow hm₀ p_pos idx isFinal E_end st hne hwf)
            (fun o => o.passedState.active ∪ o.missed = st.active ∧
              (isFinal = true → ∀ i : Fin m₀, (o.voteSign i).isSome ↔ i ∈ o.passedState.active)) (fun _ => ?_) τ
          simp [AdaptiveBatchProtocol.transcriptOut]
      · refine forall_transcriptOut_of_proto_eq
          (pairRetrySubProto_zero_neg_ne P_pos R a ha_pos ha_le ha_pow hm₀ p_pos idx isFinal E_end st hne)
          (fun o => o.passedState.active ∪ o.missed = st.active ∧
            (isFinal = true → ∀ i : Fin m₀, (o.voteSign i).isSome ↔ i ∈ o.passedState.active)) (fun _ => ?_) τ
        have hemp : st.active = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        simp [AdaptiveBatchProtocol.transcriptOut, hemp]
  | succ r ih =>
      intro idx isFinal E_end st τ
      have hQ : ∀ qIdx qFin qE curSt τq,
          let o := AdaptiveBatchProtocol.transcriptOut (P := pairRetryQuarter (pairRetrySubProto P_pos R a ha_pos ha_le ha_pow hm₀ p_pos r) qIdx qFin qE curSt) τq
          o.passedState.active ∪ o.missed = curSt.active ∧
          (qFin = true → ∀ i : Fin m₀, (o.voteSign i).isSome ↔ i ∈ o.passedState.active) := by
        intro qIdx qFin qE curSt τq
        by_cases hne : curSt.active.Nonempty
        · refine forall_transcriptOut_of_proto_eq (pairRetryQuarter_pos _ qIdx qFin qE curSt hne)
            (fun o => o.passedState.active ∪ o.missed = curSt.active ∧
              (qFin = true → ∀ i : Fin m₀, (o.voteSign i).isSome ↔ i ∈ o.passedState.active)) (fun τ' => ?_) τq
          obtain ⟨τ₁, τ₂, heq⟩ := protoBind_transcriptOut_exists _ _ τ'
          obtain ⟨τ₂', heq2⟩ := protoMap_transcriptOut_exists _ _ τ₂
          rw [heq, heq2]
          obtain ⟨hu1, hv1⟩ := ih qIdx qFin qE curSt τ₁
          have hsubm : (AdaptiveBatchProtocol.transcriptOut τ₁).missed ⊆ curSt.active := by
            rw [← hu1]; exact Finset.subset_union_right
          have h2 : ∀ (st₂ : PairRetryState n m₀)
              (hst₂ : st₂ = curSt.restrict (AdaptiveBatchProtocol.transcriptOut τ₁).missed hsubm)
              (τ₂'' : AdaptiveBatchProtocol.Transcript (pairRetrySubProto P_pos R a ha_pos ha_le ha_pow hm₀ p_pos r qIdx qFin qE st₂)),
              let o2 := AdaptiveBatchProtocol.transcriptOut τ₂''
              o2.passedState.active ∪ o2.missed = (AdaptiveBatchProtocol.transcriptOut τ₁).missed ∧
              (qFin = true → ∀ i : Fin m₀, (o2.voteSign i).isSome ↔ i ∈ o2.passedState.active) := by
            intro st₂ hst₂ τ₂''; subst hst₂; exact ih qIdx qFin qE _ τ₂''
          obtain ⟨hu2, hv2⟩ := h2 _ (dite_eq_left hsubm) τ₂'
          refine ⟨by dsimp only [PairRetryState.merge]; rw [Finset.union_assoc, hu2, hu1], fun hf i => ?_⟩
          dsimp only [PairRetryState.merge]
          rw [Finset.mem_union]
          cases h1 : (AdaptiveBatchProtocol.transcriptOut τ₁).voteSign i with
          | some v =>
              have hmem1 : i ∈ (AdaptiveBatchProtocol.transcriptOut τ₁).passedState.active := (hv1 hf i).mp (by simp [h1])
              simp [hmem1]
          | none =>
              have hnot1 : i ∉ (AdaptiveBatchProtocol.transcriptOut τ₁).passedState.active := fun hc => by
                have := (hv1 hf i).mpr hc; simp [h1] at this
              simp [hnot1, hv2 hf i]
        · refine forall_transcriptOut_of_proto_eq (pairRetryQuarter_neg _ qIdx qFin qE curSt hne)
            (fun o => o.passedState.active ∪ o.missed = curSt.active ∧
              (qFin = true → ∀ i : Fin m₀, (o.voteSign i).isSome ↔ i ∈ o.passedState.active)) (fun _ => ?_) τq
          have hemp : curSt.active = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
          simp [AdaptiveBatchProtocol.transcriptOut, hemp]
      exact pairRetryFourQuarters_voted_iff _ hQ r idx isFinal E_end st τ

/-- Exact fixed-point deterministic copy cap for `pairRetrySubProto` (`app_full_pair.tex:51–54`):
    `≤ 2^r * G_in * N + (9 * (2^r)^3 - 6 * (2^r)^2) * N + (if isFinal then 5 else 2) * 2^r * E_end * V1`! -/
lemma pairRetrySubProto_copies_le {n m₀ : ℕ} (P_pos : Fin m₀ → PauliString n)
    (R : ℕ) (a : ℝ) (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8) (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (hm₀ : 1 ≤ m₀) (p_pos : Fin m₀ → ℝ) :
    ∀ (r idx : ℕ) (isFinal : Bool) (E_end : ℕ), 1 ≤ E_end → ∀ (G_in : ℕ)
      (st : PairRetryState n m₀), st.groups.length ≤ G_in →
      ∀ (τ : AdaptiveBatchProtocol.Transcript (pairRetrySubProto P_pos R a ha_pos ha_le ha_pow hm₀ p_pos r idx isFinal E_end st)),
        AdaptiveBatchProtocol.transcriptCopies τ + 6 * (2 ^ r) ^ 2 * pairN a ≤
          2 ^ r * G_in * pairN a + 9 * (2 ^ r) ^ 3 * pairN a +
            (if isFinal then 5 else 2) * 2 ^ r * E_end * pauliV a 1 := by
  have h2V : 2 * pauliV a 1 ≤ pairN a := (pairParams_bounds ha_pos ha_le ha_pow).2.2.2.2.1
  intro r; induction r with
  | zero =>
      intro idx isFinal E_end hE G_in st hG τ
      have hH1 : 1 ≤ (2 ^ R) ^ 2 := Nat.one_le_pow 2 _ (Nat.one_le_pow R 2 (by norm_num))
      have ht_cur_pos : 0 < pauliScheduleStrength ((2 ^ R) ^ 2) m₀ a idx := by
        unfold pauliScheduleStrength; split_ifs
        · exact mul_pos (by positivity) (pauliStartStrength_spec hH1 hm₀ ha_pos).1
        · exact mul_pos pauliC1_pos ha_pos
      have ht_next_pos : 0 < pauliScheduleStrength ((2 ^ R) ^ 2) m₀ a (idx + 1) := by
        unfold pauliScheduleStrength; split_ifs
        · exact mul_pos (by positivity) (pauliStartStrength_spec hH1 hm₀ ha_pos).1
        · exact mul_pos pauliC1_pos ha_pos
      have hV_le : pauliV a E_end ≤ E_end * pauliV a 1 := pair_pauliV_le_mul_one E_end hE
      by_cases hne : st.active.Nonempty
      · by_cases hwf : (∀ g : Fin st.groups.length, (st.groups.get g).2.u = pauliScheduleStrength ((2 ^ R) ^ 2) m₀ a idx) ∧
            (∀ i (hi : i ∈ st.active), (st.groups.get (st.assign i hi).1).2.P_pos (st.assign i hi).2 = P_pos i) ∧
            (∀ i₁ (h₁ : i₁ ∈ st.active) i₂ (h₂ : i₂ ∈ st.active)
              (hg : (st.assign i₁ h₁).1 = (st.assign i₂ h₂).1),
              hg ▸ (st.assign i₁ h₁).2 = (st.assign i₂ h₂).2 → i₁ = i₂)
        · have hcap : AdaptiveBatchProtocol.transcriptCopies τ ≤
              (G_in + 3) * pairN a + (if isFinal then 5 else 2) * E_end * pauliV a 1 := by
            refine transcriptCopies_le_nat_of_proto_eq
              (pairRetrySubProto_zero_pos P_pos R a ha_pos ha_le ha_pow hm₀ p_pos idx isFinal E_end st hne hwf ht_cur_pos ht_next_pos)
              _ (fun τ' => ?_) τ
            rw [protoMap_transcriptCopies]
            have htr := pairTransitionProto_copies_le a (pauliScheduleStrength ((2 ^ R) ^ 2) m₀ a (idx + 1))
              ht_next_pos E_end isFinal ha_pos ha_le ha_pow
              (st.toBundle P_pos (pauliScheduleStrength ((2 ^ R) ^ 2) m₀ a idx) ht_cur_pos hne hwf.1 hwf.2.1 hwf.2.2)
              (fun q => p_pos (st.active.pauliActiveOrder.symm q).1) (fun q => st.zPrev (st.active.pauliActiveOrder.symm q).1)
              (protoBindTranscriptEquiv _ _ τ').1
            have h1 : (st.groups.length + 3) * pairN a ≤ (G_in + 3) * pairN a :=
              Nat.mul_le_mul_right _ (by omega)
            have h2 : (if isFinal then 5 else 2) * pauliV a E_end ≤ (if isFinal then 5 else 2) * E_end * pauliV a 1 := by
              rw [mul_assoc]; exact Nat.mul_le_mul_left _ hV_le
            exact htr.trans (Nat.add_le_add h1 h2)
          simp only [pow_zero, one_pow, mul_one, one_mul]
          have hadd : (G_in + 3) * pairN a + 6 * pairN a = G_in * pairN a + 9 * pairN a := by ring
          omega
        · have h0 : AdaptiveBatchProtocol.transcriptCopies τ ≤ 0 :=
            transcriptCopies_le_nat_of_proto_eq
              (pairRetrySubProto_zero_neg_wf P_pos R a ha_pos ha_le ha_pow hm₀ p_pos idx isFinal E_end st hne hwf)
              0 (fun _ => le_rfl) τ
          simp only [pow_zero, one_pow, mul_one, one_mul]
          have h69 : 6 * pairN a ≤ 9 * pairN a := Nat.mul_le_mul_right _ (by omega)
          omega
      · have h0 : AdaptiveBatchProtocol.transcriptCopies τ ≤ 0 :=
          transcriptCopies_le_nat_of_proto_eq
            (pairRetrySubProto_zero_neg_ne P_pos R a ha_pos ha_le ha_pow hm₀ p_pos idx isFinal E_end st hne)
            0 (fun _ => le_rfl) τ
        simp only [pow_zero, one_pow, mul_one, one_mul]
        have h69 : 6 * pairN a ≤ 9 * pairN a := Nat.mul_le_mul_right _ (by omega)
        omega
  | succ r ih =>
      intro idx isFinal E_end hE G_in st hG τ
      set k := 2 ^ r
      have hk1 : 1 ≤ k := Nat.one_le_pow r 2 (by norm_num)
      have hQ_cap : ∀ (qIdx : ℕ) (qFin : Bool) (qE : ℕ) (hqE : 1 ≤ qE) (G_q : ℕ) (curSt : PairRetryState n m₀),
          curSt.groups.length ≤ G_q →
          ∀ τq : AdaptiveBatchProtocol.Transcript (pairRetryQuarter (pairRetrySubProto P_pos R a ha_pos ha_le ha_pow hm₀ p_pos r) qIdx qFin qE curSt),
            AdaptiveBatchProtocol.transcriptCopies τq + 12 * k ^ 2 * pairN a ≤
              2 * k * G_q * pairN a + 18 * k ^ 3 * pairN a +
                (if qFin then 5 else 2) * (2 * k) * qE * pauliV a 1 := by
        intro qIdx qFin qE hqE G_q curSt hGq τq
        by_cases hne : curSt.active.Nonempty
        · refine (Nat.add_le_add_right (transcriptCopies_le_nat_of_proto_eq
            (pairRetryQuarter_pos _ qIdx qFin qE curSt hne)
            (2 * (k * G_q * pairN a + 9 * k ^ 3 * pairN a - 6 * k ^ 2 * pairN a +
              (if qFin then 5 else 2) * k * qE * pauliV a 1)) (fun τ' => ?_) τq) _).trans ?_
          · rw [protoBind_transcriptCopies]
            have h1 := ih qIdx qFin qE hqE G_q curSt hGq (protoBindTranscriptEquiv _ _ τ').1
            have h2 : AdaptiveBatchProtocol.transcriptCopies (protoBindTranscriptEquiv _ _ τ').2 + 6 * k ^ 2 * pairN a ≤
                k * G_q * pairN a + 9 * k ^ 3 * pairN a + (if qFin then 5 else 2) * k * qE * pauliV a 1 := by
              rw [protoMap_transcriptCopies]
              refine ih qIdx qFin qE hqE G_q _ ?_ _
              split_ifs
              · exact hGq
              · simp
            have hsub6 : 6 * k ^ 2 * pairN a ≤ 9 * k ^ 3 * pairN a := by
              have : 6 * k ^ 2 ≤ 9 * k ^ 3 := by nlinarith [hk1]
              exact Nat.mul_le_mul_right _ this
            omega
          · have hsub6 : 6 * k ^ 2 * pairN a ≤ 9 * k ^ 3 * pairN a := by
              have : 6 * k ^ 2 ≤ 9 * k ^ 3 := by nlinarith [hk1]
              exact Nat.mul_le_mul_right _ this
            have hA : 2 * k * G_q * pairN a = 2 * (k * G_q * pairN a) := by ring
            have hB : 18 * k ^ 3 * pairN a = 2 * (9 * k ^ 3 * pairN a) := by ring
            have hC : 12 * k ^ 2 * pairN a = 2 * (6 * k ^ 2 * pairN a) := by ring
            have hD : (if qFin then 5 else 2) * (2 * k) * qE * pauliV a 1 =
                2 * ((if qFin then 5 else 2) * k * qE * pauliV a 1) := by ring
            rw [hA, hB, hC, hD]
            omega
        · have h0 : AdaptiveBatchProtocol.transcriptCopies τq ≤ 0 :=
            transcriptCopies_le_nat_of_proto_eq (pairRetryQuarter_neg _ qIdx qFin qE curSt hne) 0 (fun _ => le_rfl) τq
          have : 12 * k ^ 2 * pairN a ≤ 18 * k ^ 3 * pairN a :=
            Nat.mul_le_mul_right _ (by nlinarith [hk1])
          omega
      have hQ_grp : ∀ qIdx qFin qE curSt τq,
          (AdaptiveBatchProtocol.transcriptOut (P := pairRetryQuarter (pairRetrySubProto P_pos R a ha_pos ha_le ha_pow hm₀ p_pos r) qIdx qFin qE curSt) τq).passedState.groups.length ≤ 2 * k :=
        fun qIdx qFin qE curSt τq =>
          pairRetryQuarter_groups_le _ k (pairRetrySubProto_groups_le P_pos R a ha_pos ha_le ha_pow hm₀ p_pos r) qIdx qFin qE curSt τq
      have h2k_pos : 1 ≤ 2 ^ (r + 1) := Nat.one_le_pow _ 2 (by norm_num)
      have h2k_eq : 2 ^ (r + 1) = 2 * k := pow_succ' 2 r
      -- Apply `pairRetryFourQuarters_copies_le` with clean exact bounds `C₀`, `C₁`, `C₃`!
      set A_in : ℕ := k * G_in * pairN a
      set B_k : ℕ := k ^ 3 * pairN a
      set C_k : ℕ := k ^ 2 * pairN a
      set V_fin : ℕ := (if isFinal then 5 else 2) * (2 * k) * E_end * pauliV a 1
      have h4k_v : 2 * (2 * k) * (2 ^ (r + 1)) * pauliV a 1 ≤ 4 * C_k := by
        dsimp only [C_k]; rw [h2k_eq]; nlinarith [h2V]
      have hsub8 : 8 * C_k ≤ 18 * B_k := by
        have h1 : 8 * k ^ 2 ≤ 18 * k ^ 3 := by nlinarith [hk1]
        dsimp only [C_k, B_k]
        calc 8 * (k ^ 2 * pairN a) = (8 * k ^ 2) * pairN a := by ring
          _ ≤ (18 * k ^ 3) * pairN a := Nat.mul_le_mul_right _ h1
          _ = 18 * (k ^ 3 * pairN a) := by ring
      have hsub4 : 4 * C_k ≤ 18 * B_k := by
        have h1 : 4 * k ^ 2 ≤ 18 * k ^ 3 := by nlinarith [hk1]
        dsimp only [C_k, B_k]
        calc 4 * (k ^ 2 * pairN a) = (4 * k ^ 2) * pairN a := by ring
          _ ≤ (18 * k ^ 3) * pairN a := Nat.mul_le_mul_right _ h1
          _ = 18 * (k ^ 3 * pairN a) := by ring
      let C₀ : ℕ := 2 * A_in + 18 * B_k - 8 * C_k
      let C₁ : ℕ := 18 * B_k - 4 * C_k
      let C₃ : ℕ := 18 * B_k - 8 * C_k + V_fin
      have hC₀ : ∀ curSt, curSt.groups.length ≤ G_in →
          ∀ τq, AdaptiveBatchProtocol.transcriptCopies (P := pairRetryQuarter (pairRetrySubProto P_pos R a ha_pos ha_le ha_pow hm₀ p_pos r) idx false (2 ^ (r + 1)) curSt) τq ≤ C₀ := by
        intro curSt hcur τq
        have hq := hQ_cap idx false (2 ^ (r + 1)) h2k_pos G_in curSt hcur τq
        simp only [Bool.false_eq_true, ↓reduceIte] at hq
        have h12 : 12 * k ^ 2 * pairN a = 12 * C_k := by dsimp only [C_k]; ring
        have h18 : 18 * k ^ 3 * pairN a = 18 * B_k := by dsimp only [B_k]; ring
        have h2a : 2 * k * G_in * pairN a = 2 * A_in := by dsimp only [A_in]; ring
        rw [h12, h18, h2a] at hq
        dsimp only [C₀]; omega
      have hC₁ : ∀ qIdx curSt, curSt.groups.length ≤ 2 * k →
          ∀ τq, AdaptiveBatchProtocol.transcriptCopies (P := pairRetryQuarter (pairRetrySubProto P_pos R a ha_pos ha_le ha_pow hm₀ p_pos r) qIdx false (2 ^ (r + 1)) curSt) τq ≤ C₁ := by
        intro qIdx curSt hcur τq
        have hq := hQ_cap qIdx false (2 ^ (r + 1)) h2k_pos (2 * k) curSt hcur τq
        simp only [Bool.false_eq_true, ↓reduceIte] at hq
        have h12 : 12 * k ^ 2 * pairN a = 12 * C_k := by dsimp only [C_k]; ring
        have h18 : 18 * k ^ 3 * pairN a = 18 * B_k := by dsimp only [B_k]; ring
        have h4 : 2 * k * (2 * k) * pairN a = 4 * C_k := by dsimp only [C_k]; ring
        rw [h12, h18, h4] at hq
        dsimp only [C₁]; omega
      have hC₃ : ∀ curSt, curSt.groups.length ≤ 2 * k →
          ∀ τq, AdaptiveBatchProtocol.transcriptCopies (P := pairRetryQuarter (pairRetrySubProto P_pos R a ha_pos ha_le ha_pow hm₀ p_pos r) (idx + 3 * 4 ^ r) isFinal E_end curSt) τq ≤ C₃ := by
        intro curSt hcur τq
        have hq := hQ_cap (idx + 3 * 4 ^ r) isFinal E_end hE (2 * k) curSt hcur τq
        have h12 : 12 * k ^ 2 * pairN a = 12 * C_k := by dsimp only [C_k]; ring
        have h18 : 18 * k ^ 3 * pairN a = 18 * B_k := by dsimp only [B_k]; ring
        have h4 : 2 * k * (2 * k) * pairN a = 4 * C_k := by dsimp only [C_k]; ring
        rw [h12, h18, h4] at hq
        dsimp only [C₃]; omega
      have htot : AdaptiveBatchProtocol.transcriptCopies τ ≤ C₀ + 2 * C₁ + C₃ :=
        pairRetryFourQuarters_copies_le _ C₀ C₁ C₃ (2 * k) G_in r idx isFinal E_end st hG hQ_grp hC₀ hC₁ hC₃ τ
      have h2k_sq : 6 * (2 ^ (r + 1)) ^ 2 * pairN a = 24 * C_k := by dsimp only [C_k]; rw [h2k_eq]; ring
      have h2k_cu : 9 * (2 ^ (r + 1)) ^ 3 * pairN a = 72 * B_k := by dsimp only [B_k]; rw [h2k_eq]; ring
      have h2a_in : 2 * k * G_in * pairN a = 2 * A_in := by dsimp only [A_in]; ring
      rw [h2k_sq, h2k_cu, h2k_eq, h2a_in]
      dsimp only [C₀, C₁, C₃] at htot
      omega

/-- Abstract quarter-with-retry inductive bounds for `pairRetryQuarter` (opaque `sub`, O(1) unification). -/
lemma pairRetryQuarter_bounds {n m₀ : ℕ}
    (sub : ℕ → Bool → ℕ → PairRetryState n m₀ → AdaptiveBatchProtocol (QubitVec n) (PairRetryOut n m₀) 2)
    (ρ : MState (QubitVec n))
    (wf : ℕ → PairRetryState n m₀ → Prop)
    (charge : PairRetryState n m₀ → ℝ)
    (wrongPred : PairRetryOut n m₀ → Fin m₀ → Prop) [∀ o, DecidablePred (wrongPred o)]
    (H r ν : ℕ) (τ_thr wLeaf : ℝ)
    (hτ_nn : 0 ≤ τ_thr) (hwLeaf_nn : 0 ≤ wLeaf)
    (hcharge_empty : ∀ st, st.active = ∅ → charge st = 0)
    (hwf_empty : ∀ idx zPrev, wf idx ⟨∅, [], fun _ h => False.elim (Finset.notMem_empty _ h), zPrev⟩)
    (hwrong_none : ∀ (o : PairRetryOut n m₀) (i : Fin m₀), o.voteSign i = none → ¬ wrongPred o i)
    (hwrong_or : ∀ (o₁ o₂ : PairRetryOut n m₀) (i : Fin m₀),
      wrongPred (PairRetryOut.mk (o₁.passedState.merge o₂.passedState) o₂.missed
        (fun j => match o₁.voteSign j with | some v => some v | none => o₂.voteSign j)) i →
      wrongPred o₁ i ∨ (¬ wrongPred o₁ i ∧ wrongPred o₂ i))
    (hwf_restrict : ∀ qIdx (st : PairRetryState n m₀) (S : Finset (Fin m₀)) (hsub : S ⊆ st.active),
      wf qIdx st → wf qIdx (st.restrict S hsub) ∧ charge (st.restrict S hsub) ≤ charge st)
    (hwf_merge : ∀ idx' (st₁ st₂ : PairRetryState n m₀),
      wf idx' st₁ → wf idx' st₂ → wf idx' (st₁.merge st₂) ∧ charge (st₁.merge st₂) ≤ charge st₁ + charge st₂)
    (hsub_act : ∀ qIdx qFin qE st τ,
      (AdaptiveBatchProtocol.transcriptOut (P := sub qIdx qFin qE st) τ).passedState.active ⊆ st.active)
    (ih : ∀ (qIdx : ℕ) (qFin : Bool) (qE : ℕ) (curSt : PairRetryState n m₀),
      qIdx + 4 ^ r ≤ H → (qFin = true ↔ qIdx + 4 ^ r = H) → 1 ≤ qE → wf qIdx curSt →
      let sP := sub qIdx qFin qE curSt
      probExpect (AdaptiveBatchProtocol.transcriptLaw sP (AdaptiveBatchProtocol.iidSupply ρ))
        (fun τ => ((AdaptiveBatchProtocol.transcriptOut τ).missed.card : ℝ)) ≤
        retryMissCoeff (2 ^ r) * (curSt.active.card : ℝ) +
          ((2 ^ r : ℕ) : ℝ) * (charge curSt + if qFin then τ_thr else 0) ∧
      probExpect (AdaptiveBatchProtocol.transcriptLaw sP (AdaptiveBatchProtocol.iidSupply ρ))
        (fun τ => charge (AdaptiveBatchProtocol.transcriptOut τ).passedState) ≤
        ((2 ^ r : ℕ) : ℝ) * (curSt.active.card : ℝ) * (2 : ℝ) ^ (-(100 * (qE : ℝ))) ∧
      (∀ τ : AdaptiveBatchProtocol.Transcript sP,
        wf (qIdx + 4 ^ r) (AdaptiveBatchProtocol.transcriptOut τ).passedState ∧
        (AdaptiveBatchProtocol.transcriptOut τ).missed ⊆ curSt.active) ∧
      (qFin = true → qE = ν → ∀ i : Fin m₀,
        probEvent (AdaptiveBatchProtocol.transcriptLaw sP (AdaptiveBatchProtocol.iidSupply ρ))
          (fun τ => wrongPred (AdaptiveBatchProtocol.transcriptOut τ) i) ≤
          ((2 ^ r : ℕ) : ℝ) * wLeaf))
    (qIdx : ℕ) (qFin : Bool) (qE : ℕ) (curSt : PairRetryState n m₀)
    (hq_le : qIdx + 4 ^ r ≤ H) (hq_fin : qFin = true ↔ qIdx + 4 ^ r = H)
    (hqE : 1 ≤ qE) (hqwf : wf qIdx curSt) :
    let qP := pairRetryQuarter sub qIdx qFin qE curSt
    let kScale : ℕ := 2 ^ (r + 1)
    probExpect (AdaptiveBatchProtocol.transcriptLaw qP (AdaptiveBatchProtocol.iidSupply ρ))
      (fun τ => ((AdaptiveBatchProtocol.transcriptOut τ).missed.card : ℝ)) ≤
      (retryMissCoeff (2 ^ r)) ^ 2 * (curSt.active.card : ℝ) +
        (1 + retryMissCoeff (2 ^ r)) * ((2 ^ r : ℕ) : ℝ) * (charge curSt + if qFin then τ_thr else 0) ∧
    probExpect (AdaptiveBatchProtocol.transcriptLaw qP (AdaptiveBatchProtocol.iidSupply ρ))
      (fun τ => charge (AdaptiveBatchProtocol.transcriptOut τ).passedState) ≤
      (kScale : ℝ) * (curSt.active.card : ℝ) * (2 : ℝ) ^ (-(100 * (qE : ℝ))) ∧
    (∀ τ : AdaptiveBatchProtocol.Transcript qP,
      wf (qIdx + 4 ^ r) (AdaptiveBatchProtocol.transcriptOut τ).passedState ∧
      (AdaptiveBatchProtocol.transcriptOut τ).passedState.active.card ≤ curSt.active.card ∧
      (AdaptiveBatchProtocol.transcriptOut τ).missed ⊆ curSt.active) ∧
    (qFin = true → qE = ν → ∀ i : Fin m₀,
      probEvent (AdaptiveBatchProtocol.transcriptLaw qP (AdaptiveBatchProtocol.iidSupply ρ))
        (fun τ => wrongPred (AdaptiveBatchProtocol.transcriptOut τ) i) ≤
        (kScale : ℝ) * wLeaf) := by
  intro qP kScale
  by_cases hne_q : curSt.active.Nonempty
  · have hih1 := ih qIdx qFin qE curSt hq_le hq_fin hqE hqwf
    have hqP_eq := pairRetryQuarter_pos sub qIdx qFin qE curSt hne_q
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [probExpect_eq_of_proto_eq hqP_eq (AdaptiveBatchProtocol.iidSupply ρ) (fun o => (o.missed.card : ℝ)),
        protoBind_probExpect_out (g := fun o : PairRetryOut n m₀ => (o.missed.card : ℝ))]
      have hinner : ∀ τ₁ : AdaptiveBatchProtocol.Transcript (sub qIdx qFin qE curSt),
          let o₁ := AdaptiveBatchProtocol.transcriptOut τ₁
          let missSt : PairRetryState n m₀ :=
            if hsub : o₁.missed ⊆ curSt.active then curSt.restrict o₁.missed hsub
            else ⟨∅, [], fun _ h => False.elim (Finset.notMem_empty _ h), curSt.zPrev⟩
          probExpect (AdaptiveBatchProtocol.transcriptLaw
              (protoMap (fun o₂ : PairRetryOut n m₀ =>
                PairRetryOut.mk (o₁.passedState.merge o₂.passedState) o₂.missed
                  (fun j => match o₁.voteSign j with | some v => some v | none => o₂.voteSign j))
                (sub qIdx qFin qE missSt))
              (AdaptiveBatchProtocol.iidSupply ρ))
            (fun τ₂ => ((AdaptiveBatchProtocol.transcriptOut τ₂).missed.card : ℝ)) ≤
          retryMissCoeff (2 ^ r) * (o₁.missed.card : ℝ) +
            ((2 ^ r : ℕ) : ℝ) * (charge curSt + if qFin then τ_thr else 0) := fun τ₁ => by
        have hsub := (hih1.2.2.1 τ₁).2
        dsimp only
        rw [protoMap_probExpect_out (h := fun o : PairRetryOut n m₀ => (o.missed.card : ℝ)),
          probExpect_eq_of_proto_eq (congrArg (sub qIdx qFin qE) (dite_eq_left hsub)) (AdaptiveBatchProtocol.iidSupply ρ) (fun o => (o.missed.card : ℝ))]
        have hwm := hwf_restrict qIdx curSt _ hsub hqwf
        have hih2 := (ih qIdx qFin qE (curSt.restrict _ hsub) hq_le hq_fin hqE hwm.1).1
        have hcard_eq : ((curSt.restrict (AdaptiveBatchProtocol.transcriptOut τ₁).missed hsub).active.card : ℝ) =
            ((AdaptiveBatchProtocol.transcriptOut τ₁).missed.card : ℝ) := rfl
        rw [hcard_eq] at hih2
        have h2r_nn : (0 : ℝ) ≤ ((2 ^ r : ℕ) : ℝ) := by positivity
        exact hih2.trans (by nlinarith [hwm.2, h2r_nn])
      refine (probExpect_mono _ hinner).trans ?_
      rw [probExpect_add, probExpect_const, probExpect_smul]
      have hqf_nn : 0 ≤ retryMissCoeff (2 ^ r) := by unfold retryMissCoeff; positivity
      have hmul := mul_le_mul_of_nonneg_left hih1.1 hqf_nn
      linarith [show retryMissCoeff (2 ^ r) * (retryMissCoeff (2 ^ r) * (curSt.active.card : ℝ) +
        ((2 ^ r : ℕ) : ℝ) * (charge curSt + if qFin then τ_thr else 0)) +
        ((2 ^ r : ℕ) : ℝ) * (charge curSt + if qFin then τ_thr else 0) =
        (retryMissCoeff (2 ^ r)) ^ 2 * (curSt.active.card : ℝ) +
        (1 + retryMissCoeff (2 ^ r)) * ((2 ^ r : ℕ) : ℝ) * (charge curSt + if qFin then τ_thr else 0) by ring]
    · rw [probExpect_eq_of_proto_eq hqP_eq (AdaptiveBatchProtocol.iidSupply ρ) (fun o => charge o.passedState),
        protoBind_probExpect_out (g := fun o : PairRetryOut n m₀ => charge o.passedState)]
      have hinner : ∀ τ₁ : AdaptiveBatchProtocol.Transcript (sub qIdx qFin qE curSt),
          let o₁ := AdaptiveBatchProtocol.transcriptOut τ₁
          let missSt : PairRetryState n m₀ :=
            if hsub : o₁.missed ⊆ curSt.active then curSt.restrict o₁.missed hsub
            else ⟨∅, [], fun _ h => False.elim (Finset.notMem_empty _ h), curSt.zPrev⟩
          probExpect (AdaptiveBatchProtocol.transcriptLaw
              (protoMap (fun o₂ : PairRetryOut n m₀ =>
                PairRetryOut.mk (o₁.passedState.merge o₂.passedState) o₂.missed
                  (fun j => match o₁.voteSign j with | some v => some v | none => o₂.voteSign j))
                (sub qIdx qFin qE missSt))
              (AdaptiveBatchProtocol.iidSupply ρ))
            (fun τ₂ => charge (AdaptiveBatchProtocol.transcriptOut τ₂).passedState) ≤
          charge o₁.passedState +
            ((2 ^ r : ℕ) : ℝ) * (curSt.active.card : ℝ) * (2 : ℝ) ^ (-(100 * (qE : ℝ))) := fun τ₁ => by
        have hsub := (hih1.2.2.1 τ₁).2
        dsimp only
        rw [protoMap_probExpect_out (h := fun o : PairRetryOut n m₀ => charge o.passedState),
          probExpect_eq_of_proto_eq (congrArg (sub qIdx qFin qE) (dite_eq_left hsub)) (AdaptiveBatchProtocol.iidSupply ρ)
            (fun o => charge ((AdaptiveBatchProtocol.transcriptOut τ₁).passedState.merge o.passedState))]
        have hwm := hwf_restrict qIdx curSt _ hsub hqwf
        have hih2 := ih qIdx qFin qE (curSt.restrict _ hsub) hq_le hq_fin hqE hwm.1
        have hpt : ∀ τ₂ : AdaptiveBatchProtocol.Transcript (sub qIdx qFin qE (curSt.restrict (AdaptiveBatchProtocol.transcriptOut τ₁).missed hsub)),
            charge ((AdaptiveBatchProtocol.transcriptOut τ₁).passedState.merge
              (AdaptiveBatchProtocol.transcriptOut τ₂).passedState) ≤
            charge (AdaptiveBatchProtocol.transcriptOut τ₁).passedState +
            charge (AdaptiveBatchProtocol.transcriptOut τ₂).passedState := fun τ₂ =>
          (hwf_merge (qIdx + 4 ^ r) _ _ (hih1.2.2.1 τ₁).1 (hih2.2.2.1 τ₂).1).2
        refine (probExpect_mono _ hpt).trans ?_
        rw [probExpect_add, probExpect_const]
        have hcard_le : ((curSt.restrict (AdaptiveBatchProtocol.transcriptOut τ₁).missed hsub).active.card : ℝ) ≤ (curSt.active.card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
        nlinarith [hih2.2.1, hcard_le, show (0 : ℝ) ≤ ((2 ^ r : ℕ) : ℝ) * (2 : ℝ) ^ (-(100 * (qE : ℝ))) by positivity]
      refine (probExpect_mono _ hinner).trans ?_
      rw [probExpect_add, probExpect_const]
      have hk_eq : (kScale : ℝ) = ((2 ^ r : ℕ) : ℝ) + ((2 ^ r : ℕ) : ℝ) := by
        dsimp only [kScale]; push_cast; rw [pow_succ']; ring
      rw [hk_eq]; nlinarith [hih1.2.1]
    · refine forall_transcriptOut_of_proto_eq hqP_eq
        (fun o => wf (qIdx + 4 ^ r) o.passedState ∧ o.passedState.active.card ≤ curSt.active.card ∧ o.missed ⊆ curSt.active)
        fun τ => ?_
      obtain ⟨τ₁, τ₂, heq⟩ := protoBind_transcriptOut_exists _ _ τ
      obtain ⟨τ₂', heq2⟩ := protoMap_transcriptOut_exists _ _ τ₂
      rw [heq, heq2]
      have hsub := (hih1.2.2.1 τ₁).2
      have hwm := hwf_restrict qIdx curSt _ hsub hqwf
      have hih2 := ih qIdx qFin qE (curSt.restrict _ hsub) hq_le hq_fin hqE hwm.1
      have h2_prop : ∀ (st₂ : PairRetryState n m₀)
          (hst₂ : st₂ = curSt.restrict (AdaptiveBatchProtocol.transcriptOut τ₁).missed hsub)
          (τ₂'' : AdaptiveBatchProtocol.Transcript (sub qIdx qFin qE st₂)),
          wf (qIdx + 4 ^ r) (AdaptiveBatchProtocol.transcriptOut τ₂'').passedState ∧
          (AdaptiveBatchProtocol.transcriptOut τ₂'').missed ⊆ (AdaptiveBatchProtocol.transcriptOut τ₁).missed ∧
          (AdaptiveBatchProtocol.transcriptOut τ₂'').passedState.active ⊆ (AdaptiveBatchProtocol.transcriptOut τ₁).missed := by
        intro st₂ hst₂ τ₂''; subst hst₂
        exact ⟨(hih2.2.2.1 τ₂'').1, (hih2.2.2.1 τ₂'').2, hsub_act qIdx qFin qE _ τ₂''⟩
      obtain ⟨hw2, hm2, hp2⟩ := h2_prop _ (dite_eq_left hsub) τ₂'
      have hmrg := hwf_merge (qIdx + 4 ^ r) _ _ (hih1.2.2.1 τ₁).1 hw2
      have h1s := hsub_act qIdx qFin qE curSt τ₁
      exact ⟨hmrg.1, Finset.card_le_card (Finset.union_subset h1s (hp2.trans hsub)), hm2.trans hsub⟩
    · intro hqFin hqEν i
      rw [probEvent_eq_of_proto_eq hqP_eq (AdaptiveBatchProtocol.iidSupply ρ) (fun o => wrongPred o i),
        protoBind_probEvent_out (E := fun o : PairRetryOut n m₀ => wrongPred o i)]
      have hinner : ∀ τ₁ : AdaptiveBatchProtocol.Transcript (sub qIdx qFin qE curSt),
          let o₁ := AdaptiveBatchProtocol.transcriptOut τ₁
          let missSt : PairRetryState n m₀ :=
            if hsub : o₁.missed ⊆ curSt.active then curSt.restrict o₁.missed hsub
            else ⟨∅, [], fun _ h => False.elim (Finset.notMem_empty _ h), curSt.zPrev⟩
          probEvent (AdaptiveBatchProtocol.transcriptLaw
              (protoMap (fun o₂ : PairRetryOut n m₀ =>
                PairRetryOut.mk (o₁.passedState.merge o₂.passedState) o₂.missed
                  (fun j => match o₁.voteSign j with | some v => some v | none => o₂.voteSign j))
                (sub qIdx qFin qE missSt))
              (AdaptiveBatchProtocol.iidSupply ρ))
            (fun τ₂ => wrongPred (AdaptiveBatchProtocol.transcriptOut τ₂) i) ≤
          (if wrongPred o₁ i then (1 : ℝ) else 0) +
          ((2 ^ r : ℕ) : ℝ) * wLeaf := fun τ₁ => by
        have hsub := (hih1.2.2.1 τ₁).2
        dsimp only
        rw [protoMap_probEvent_out (E := fun o : PairRetryOut n m₀ => wrongPred o i),
          probEvent_eq_of_proto_eq (congrArg (sub qIdx qFin qE) (dite_eq_left hsub)) (AdaptiveBatchProtocol.iidSupply ρ)
            (fun o => wrongPred (PairRetryOut.mk ((AdaptiveBatchProtocol.transcriptOut τ₁).passedState.merge o.passedState) o.missed
              (fun j => match (AdaptiveBatchProtocol.transcriptOut τ₁).voteSign j with | some v => some v | none => o.voteSign j)) i)]
        by_cases h1 : wrongPred (AdaptiveBatchProtocol.transcriptOut τ₁) i
        · rw [ite_eq_left h1]
          exact le_add_of_le_of_nonneg (probEvent_le_one _ _)
            (mul_nonneg (Nat.cast_nonneg (α := ℝ) (2 ^ r)) hwLeaf_nn)
        · rw [ite_eq_right h1, zero_add]
          have hwm := hwf_restrict qIdx curSt _ hsub hqwf
          have hih2 := (ih qIdx qFin qE (curSt.restrict _ hsub) hq_le hq_fin hqE hwm.1).2.2.2 hqFin hqEν i
          refine (probEvent_mono _ fun τ₂ hwr => ?_).trans hih2
          rcases hwrong_or (AdaptiveBatchProtocol.transcriptOut τ₁) (AdaptiveBatchProtocol.transcriptOut τ₂) i hwr with hw1 | ⟨_, hw2⟩
          · exact False.elim (h1 hw1)
          · exact hw2
      refine (probExpect_mono _ hinner).trans ?_
      rw [probExpect_add, probExpect_const, ← probEvent_eq_expect]
      have hk_eq : (kScale : ℝ) = ((2 ^ r : ℕ) : ℝ) + ((2 ^ r : ℕ) : ℝ) := by
        dsimp only [kScale]; push_cast; rw [pow_succ']; ring
      rw [hk_eq]; nlinarith [hih1.2.2.2 hqFin hqEν i]
  · have hemp : curSt.active = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne_q
    have hqP_eq := pairRetryQuarter_neg sub qIdx qFin qE curSt hne_q
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [probExpect_eq_of_proto_eq hqP_eq (AdaptiveBatchProtocol.iidSupply ρ) (fun o => (o.missed.card : ℝ)),
        halt_probExpect (f := fun o : PairRetryOut n m₀ => (o.missed.card : ℝ))]
      simp only [hemp, Finset.card_empty, Nat.cast_zero, mul_zero, zero_add, hcharge_empty curSt hemp]
      have hif_nn : 0 ≤ (if qFin then τ_thr else 0) := by split_ifs <;> linarith
      have hqf_nn : 0 ≤ retryMissCoeff (2 ^ r) := by unfold retryMissCoeff; positivity
      exact mul_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) hif_nn
    · rw [probExpect_eq_of_proto_eq hqP_eq (AdaptiveBatchProtocol.iidSupply ρ) (fun o => charge o.passedState),
        halt_probExpect (f := fun o : PairRetryOut n m₀ => charge o.passedState)]
      simp only [hemp, Finset.card_empty, Nat.cast_zero, mul_zero, zero_mul]
      rw [hcharge_empty _ rfl]
    · refine forall_transcriptOut_of_proto_eq hqP_eq
        (fun o => wf (qIdx + 4 ^ r) o.passedState ∧ o.passedState.active.card ≤ curSt.active.card ∧ o.missed ⊆ curSt.active)
        (fun _ => ⟨hwf_empty (qIdx + 4 ^ r) curSt.zPrev, by simp [AdaptiveBatchProtocol.transcriptOut], Finset.empty_subset _⟩)
    · intro _ _ i
      rw [probEvent_eq_of_proto_eq hqP_eq (AdaptiveBatchProtocol.iidSupply ρ) (fun o => wrongPred o i),
        probEvent_eq_expect, halt_probExpect (f := fun o : PairRetryOut n m₀ => if wrongPred o i then (1 : ℝ) else 0)]
      have hnot := hwrong_none (PairRetryOut.mk ⟨∅, [], fun _ h => False.elim (Finset.notMem_empty _ h), curSt.zPrev⟩ ∅ (fun _ => none)) i rfl
      simp only [hnot, ↓reduceIte]
      exact mul_nonneg (Nat.cast_nonneg (α := ℝ) kScale) hwLeaf_nn

set_option maxHeartbeats 800000 in
/-- Abstract 4-quarter chaining inductive step for `pairRetrySubProto` (opaque `Q`, O(1) unification). -/
lemma pairRetryFourQuarters_bounds {n m₀ : ℕ}
    (Q : ℕ → Bool → ℕ → PairRetryState n m₀ → AdaptiveBatchProtocol (QubitVec n) (PairRetryOut n m₀) 2)
    (ρ : MState (QubitVec n))
    (wf : ℕ → PairRetryState n m₀ → Prop)
    (charge : PairRetryState n m₀ → ℝ)
    (wrongPred : PairRetryOut n m₀ → Fin m₀ → Prop) [∀ o, DecidablePred (wrongPred o)]
    (H r ν : ℕ) (τ_thr wLeaf : ℝ)
    (hτ_nn : 0 ≤ τ_thr) (_hwLeaf_nn : 0 ≤ wLeaf)
    (hcharge_nn : ∀ st, 0 ≤ charge st)
    (hwrong_vote : ∀ o₁ o₂ i, o₁.voteSign = o₂.voteSign → (wrongPred o₁ i ↔ wrongPred o₂ i))
    (hQ_act : ∀ qIdx qFin qE st τ,
      (AdaptiveBatchProtocol.transcriptOut (P := Q qIdx qFin qE st) τ).passedState.active ⊆ st.active)
    (hquarter : ∀ (qIdx : ℕ) (qFin : Bool) (qE : ℕ) (curSt : PairRetryState n m₀),
      qIdx + 4 ^ r ≤ H → (qFin = true ↔ qIdx + 4 ^ r = H) → 1 ≤ qE → wf qIdx curSt →
      probExpect (AdaptiveBatchProtocol.transcriptLaw (Q qIdx qFin qE curSt) (AdaptiveBatchProtocol.iidSupply ρ))
        (fun τ => ((AdaptiveBatchProtocol.transcriptOut τ).missed.card : ℝ)) ≤
        (retryMissCoeff (2 ^ r)) ^ 2 * (curSt.active.card : ℝ) +
          (1 + retryMissCoeff (2 ^ r)) * ((2 ^ r : ℕ) : ℝ) * (charge curSt + if qFin then τ_thr else 0) ∧
      probExpect (AdaptiveBatchProtocol.transcriptLaw (Q qIdx qFin qE curSt) (AdaptiveBatchProtocol.iidSupply ρ))
        (fun τ => charge (AdaptiveBatchProtocol.transcriptOut τ).passedState) ≤
        ((2 ^ (r + 1) : ℕ) : ℝ) * (curSt.active.card : ℝ) * (2 : ℝ) ^ (-(100 * (qE : ℝ))) ∧
      (∀ τ : AdaptiveBatchProtocol.Transcript (Q qIdx qFin qE curSt),
        wf (qIdx + 4 ^ r) (AdaptiveBatchProtocol.transcriptOut τ).passedState ∧
        (AdaptiveBatchProtocol.transcriptOut τ).passedState.active.card ≤ curSt.active.card ∧
        (AdaptiveBatchProtocol.transcriptOut τ).missed ⊆ curSt.active) ∧
      (qFin = true → qE = ν → ∀ i : Fin m₀,
        probEvent (AdaptiveBatchProtocol.transcriptLaw (Q qIdx qFin qE curSt) (AdaptiveBatchProtocol.iidSupply ρ))
          (fun τ => wrongPred (AdaptiveBatchProtocol.transcriptOut τ) i) ≤
          ((2 ^ (r + 1) : ℕ) : ℝ) * wLeaf))
    (idx : ℕ) (isFinal : Bool) (E_end : ℕ) (st : PairRetryState n m₀)
    (hidx_le : idx + 4 ^ (r + 1) ≤ H) (hfin_iff : isFinal = true ↔ idx + 4 ^ (r + 1) = H)
    (hE : 1 ≤ E_end) (hwf : wf idx st) :
    let P4 :=
      protoBind (Q idx false (2 ^ (r + 1)) st) fun o0 =>
      protoBind (Q (idx + 4 ^ r) false (2 ^ (r + 1)) o0.passedState) fun o1 =>
      protoBind (Q (idx + 2 * 4 ^ r) false (2 ^ (r + 1)) o1.passedState) fun o2 =>
      protoMap (fun o3 =>
        PairRetryOut.mk o3.passedState (o0.missed ∪ o1.missed ∪ o2.missed ∪ o3.missed) o3.voteSign)
        (Q (idx + 3 * 4 ^ r) isFinal E_end o2.passedState)
    probExpect (AdaptiveBatchProtocol.transcriptLaw P4 (AdaptiveBatchProtocol.iidSupply ρ))
      (fun τ => ((AdaptiveBatchProtocol.transcriptOut τ).missed.card : ℝ)) ≤
      retryMissCoeff (2 ^ (r + 1)) * (st.active.card : ℝ) +
        ((2 ^ (r + 1) : ℕ) : ℝ) * (charge st + if isFinal then τ_thr else 0) ∧
    probExpect (AdaptiveBatchProtocol.transcriptLaw P4 (AdaptiveBatchProtocol.iidSupply ρ))
      (fun τ => charge (AdaptiveBatchProtocol.transcriptOut τ).passedState) ≤
      ((2 ^ (r + 1) : ℕ) : ℝ) * (st.active.card : ℝ) * (2 : ℝ) ^ (-(100 * (E_end : ℝ))) ∧
    (∀ τ : AdaptiveBatchProtocol.Transcript P4,
      wf (idx + 4 ^ (r + 1)) (AdaptiveBatchProtocol.transcriptOut τ).passedState ∧
      (AdaptiveBatchProtocol.transcriptOut τ).missed ⊆ st.active) ∧
    (isFinal = true → E_end = ν → ∀ i : Fin m₀,
      probEvent (AdaptiveBatchProtocol.transcriptLaw P4 (AdaptiveBatchProtocol.iidSupply ρ))
        (fun τ => wrongPred (AdaptiveBatchProtocol.transcriptOut τ) i) ≤
        ((2 ^ (r + 1) : ℕ) : ℝ) * wLeaf) := by
  intro P4
  set qLen := 4 ^ r
  set kScale : ℕ := 2 ^ (r + 1)
  have hkS_pos : 1 ≤ kScale := Nat.one_le_pow _ 2 (by norm_num)
  have hhalf_pos : 1 ≤ 2 ^ r := Nat.one_le_pow _ 2 (by norm_num)
  have h4r : 4 ^ (r + 1) = 4 * qLen := by dsimp only [qLen]; rw [pow_succ']
  have hq_pos : 1 ≤ qLen := Nat.one_le_pow r 4 (by norm_num)
  have hidx_4 : idx + 4 * qLen ≤ H := h4r ▸ hidx_le
  have hq0_le : idx + qLen ≤ H := by omega
  have hq1_le : idx + qLen + qLen ≤ H := by omega
  have hq2_le : idx + 2 * qLen + qLen ≤ H := by omega
  have hq3_le : idx + 3 * qLen + qLen ≤ H := by omega
  have hq0_nf : (false = true ↔ idx + qLen = H) := by simp; omega
  have hq1_nf : (false = true ↔ idx + qLen + qLen = H) := by simp; omega
  have hq2_nf : (false = true ↔ idx + 2 * qLen + qLen = H) := by simp; omega
  have hq3_f : (isFinal = true ↔ idx + 3 * qLen + qLen = H) := by rw [hfin_iff]; omega
  have hq0 := hquarter idx false kScale st hq0_le hq0_nf hkS_pos hwf
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [protoBind_probExpect_out (g := fun o : PairRetryOut n m₀ => (o.missed.card : ℝ))]
    have hstep1 : ∀ τ₀ : AdaptiveBatchProtocol.Transcript (Q idx false kScale st),
        probExpect (AdaptiveBatchProtocol.transcriptLaw
            (protoBind (Q (idx + qLen) false kScale (AdaptiveBatchProtocol.transcriptOut τ₀).passedState) fun o1 =>
             protoBind (Q (idx + 2 * qLen) false kScale o1.passedState) fun o2 =>
             protoMap (fun o3 =>
               PairRetryOut.mk o3.passedState ((AdaptiveBatchProtocol.transcriptOut τ₀).missed ∪ o1.missed ∪ o2.missed ∪ o3.missed) o3.voteSign)
               (Q (idx + 3 * qLen) isFinal E_end o2.passedState))
            (AdaptiveBatchProtocol.iidSupply ρ))
          (fun τrest => ((AdaptiveBatchProtocol.transcriptOut τrest).missed.card : ℝ)) ≤
        ((AdaptiveBatchProtocol.transcriptOut τ₀).missed.card : ℝ) +
        3 * (retryMissCoeff (2 ^ r)) ^ 2 * (st.active.card : ℝ) +
        (1 + retryMissCoeff (2 ^ r)) * ((2 ^ r : ℕ) : ℝ) *
          (charge (AdaptiveBatchProtocol.transcriptOut τ₀).passedState +
            2 * (kScale : ℝ) * (st.active.card : ℝ) * (2 : ℝ) ^ (-(100 * (kScale : ℝ))) +
            if isFinal then τ_thr else 0) := by
      intro τ₀
      have hw0 := hq0.2.2.1 τ₀
      have hq1 := hquarter (idx + qLen) false kScale (AdaptiveBatchProtocol.transcriptOut τ₀).passedState
        hq1_le hq1_nf hkS_pos hw0.1
      rw [protoBind_probExpect_out (g := fun o : PairRetryOut n m₀ => (o.missed.card : ℝ))]
      have hstep2 : ∀ τ₁ : AdaptiveBatchProtocol.Transcript (Q (idx + qLen) false kScale (AdaptiveBatchProtocol.transcriptOut τ₀).passedState),
          probExpect (AdaptiveBatchProtocol.transcriptLaw
              (protoBind (Q (idx + 2 * qLen) false kScale (AdaptiveBatchProtocol.transcriptOut τ₁).passedState) fun o2 =>
               protoMap (fun o3 =>
                 PairRetryOut.mk o3.passedState ((AdaptiveBatchProtocol.transcriptOut τ₀).missed ∪ (AdaptiveBatchProtocol.transcriptOut τ₁).missed ∪ o2.missed ∪ o3.missed) o3.voteSign)
                 (Q (idx + 3 * qLen) isFinal E_end o2.passedState))
              (AdaptiveBatchProtocol.iidSupply ρ))
            (fun τrest => ((AdaptiveBatchProtocol.transcriptOut τrest).missed.card : ℝ)) ≤
          ((AdaptiveBatchProtocol.transcriptOut τ₀).missed.card : ℝ) +
          ((AdaptiveBatchProtocol.transcriptOut τ₁).missed.card : ℝ) +
          2 * (retryMissCoeff (2 ^ r)) ^ 2 * (st.active.card : ℝ) +
          (1 + retryMissCoeff (2 ^ r)) * ((2 ^ r : ℕ) : ℝ) *
            (charge (AdaptiveBatchProtocol.transcriptOut τ₁).passedState +
              (kScale : ℝ) * (st.active.card : ℝ) * (2 : ℝ) ^ (-(100 * (kScale : ℝ))) +
              if isFinal then τ_thr else 0) := by
        intro τ₁
        have hw1 := hq1.2.2.1 τ₁
        have hq2 := hquarter (idx + 2 * qLen) false kScale (AdaptiveBatchProtocol.transcriptOut τ₁).passedState
          hq2_le hq2_nf hkS_pos (by rw [show idx + 2 * qLen = idx + qLen + qLen by omega]; exact hw1.1)
        rw [protoBind_probExpect_out (g := fun o : PairRetryOut n m₀ => (o.missed.card : ℝ))]
        have hstep3 : ∀ τ₂ : AdaptiveBatchProtocol.Transcript (Q (idx + 2 * qLen) false kScale (AdaptiveBatchProtocol.transcriptOut τ₁).passedState),
            probExpect (AdaptiveBatchProtocol.transcriptLaw
                (protoMap (fun o3 =>
                  PairRetryOut.mk o3.passedState ((AdaptiveBatchProtocol.transcriptOut τ₀).missed ∪ (AdaptiveBatchProtocol.transcriptOut τ₁).missed ∪ (AdaptiveBatchProtocol.transcriptOut τ₂).missed ∪ o3.missed) o3.voteSign)
                  (Q (idx + 3 * qLen) isFinal E_end (AdaptiveBatchProtocol.transcriptOut τ₂).passedState))
                (AdaptiveBatchProtocol.iidSupply ρ))
              (fun τ₃ => ((AdaptiveBatchProtocol.transcriptOut τ₃).missed.card : ℝ)) ≤
            ((AdaptiveBatchProtocol.transcriptOut τ₀).missed.card : ℝ) +
            ((AdaptiveBatchProtocol.transcriptOut τ₁).missed.card : ℝ) +
            ((AdaptiveBatchProtocol.transcriptOut τ₂).missed.card : ℝ) +
            (retryMissCoeff (2 ^ r)) ^ 2 * (st.active.card : ℝ) +
            (1 + retryMissCoeff (2 ^ r)) * ((2 ^ r : ℕ) : ℝ) *
              (charge (AdaptiveBatchProtocol.transcriptOut τ₂).passedState + if isFinal then τ_thr else 0) := by
          intro τ₂
          have hw2 := hq2.2.2.1 τ₂
          have hq3 := hquarter (idx + 3 * qLen) isFinal E_end (AdaptiveBatchProtocol.transcriptOut τ₂).passedState
            hq3_le hq3_f hE (by rw [show idx + 3 * qLen = idx + 2 * qLen + qLen by omega]; exact hw2.1)
          rw [protoMap_probExpect_out (h := fun o : PairRetryOut n m₀ => (o.missed.card : ℝ))]
          have hpt : ∀ τ₃ : AdaptiveBatchProtocol.Transcript (Q (idx + 3 * qLen) isFinal E_end (AdaptiveBatchProtocol.transcriptOut τ₂).passedState),
              ((((AdaptiveBatchProtocol.transcriptOut τ₀).missed ∪
              (AdaptiveBatchProtocol.transcriptOut τ₁).missed ∪
              (AdaptiveBatchProtocol.transcriptOut τ₂).missed ∪
              (AdaptiveBatchProtocol.transcriptOut τ₃).missed).card : ℕ) : ℝ) ≤
              ((AdaptiveBatchProtocol.transcriptOut τ₀).missed.card : ℝ) +
              ((AdaptiveBatchProtocol.transcriptOut τ₁).missed.card : ℝ) +
              ((AdaptiveBatchProtocol.transcriptOut τ₂).missed.card : ℝ) +
              ((AdaptiveBatchProtocol.transcriptOut τ₃).missed.card : ℝ) := fun τ₃ => by
            have h1 := Finset.card_union_le ((AdaptiveBatchProtocol.transcriptOut τ₀).missed ∪
              (AdaptiveBatchProtocol.transcriptOut τ₁).missed ∪ (AdaptiveBatchProtocol.transcriptOut τ₂).missed)
              (AdaptiveBatchProtocol.transcriptOut τ₃).missed
            have h2 := Finset.card_union_le ((AdaptiveBatchProtocol.transcriptOut τ₀).missed ∪
              (AdaptiveBatchProtocol.transcriptOut τ₁).missed) (AdaptiveBatchProtocol.transcriptOut τ₂).missed
            have h3 := Finset.card_union_le (AdaptiveBatchProtocol.transcriptOut τ₀).missed
              (AdaptiveBatchProtocol.transcriptOut τ₁).missed
            have htot : (((AdaptiveBatchProtocol.transcriptOut τ₀).missed ∪
                (AdaptiveBatchProtocol.transcriptOut τ₁).missed ∪
                (AdaptiveBatchProtocol.transcriptOut τ₂).missed ∪
                (AdaptiveBatchProtocol.transcriptOut τ₃).missed).card) ≤
                (AdaptiveBatchProtocol.transcriptOut τ₀).missed.card +
                (AdaptiveBatchProtocol.transcriptOut τ₁).missed.card +
                (AdaptiveBatchProtocol.transcriptOut τ₂).missed.card +
                (AdaptiveBatchProtocol.transcriptOut τ₃).missed.card := by omega
            exact_mod_cast htot
          refine (probExpect_mono _ hpt).trans ?_
          rw [probExpect_add, probExpect_add, probExpect_add, probExpect_const, probExpect_const, probExpect_const]
          have hc_le : ((AdaptiveBatchProtocol.transcriptOut τ₂).passedState.active.card : ℝ) ≤ (st.active.card : ℝ) := by
            exact_mod_cast hw2.2.1.trans (hw1.2.1.trans hw0.2.1)
          nlinarith [hq3.1, hc_le, sq_nonneg (retryMissCoeff (2 ^ r))]
        refine (probExpect_mono _ hstep3).trans ?_
        simp only [mul_add, probExpect_add, probExpect_const, probExpect_smul]
        have hc1_le : ((AdaptiveBatchProtocol.transcriptOut τ₁).passedState.active.card : ℝ) ≤ (st.active.card : ℝ) := by
          exact_mod_cast hw1.2.1.trans hw0.2.1
        have hfac_nn : 0 ≤ (1 + retryMissCoeff (2 ^ r)) * ((2 ^ r : ℕ) : ℝ) := by
          unfold retryMissCoeff; positivity
        have hq2_m : probExpect (AdaptiveBatchProtocol.transcriptLaw (Q (idx + 2 * qLen) false kScale (AdaptiveBatchProtocol.transcriptOut τ₁).passedState) (AdaptiveBatchProtocol.iidSupply ρ))
            (fun τ => ((AdaptiveBatchProtocol.transcriptOut τ).missed.card : ℝ)) ≤
            (retryMissCoeff (2 ^ r)) ^ 2 * ((AdaptiveBatchProtocol.transcriptOut τ₁).passedState.active.card : ℝ) +
              (1 + retryMissCoeff (2 ^ r)) * ((2 ^ r : ℕ) : ℝ) * charge (AdaptiveBatchProtocol.transcriptOut τ₁).passedState := by
          simpa only [Bool.false_eq_true, ↓reduceIte, add_zero] using hq2.1
        have hq2_c : probExpect (AdaptiveBatchProtocol.transcriptLaw (Q (idx + 2 * qLen) false kScale (AdaptiveBatchProtocol.transcriptOut τ₁).passedState) (AdaptiveBatchProtocol.iidSupply ρ))
            (fun τ => charge (AdaptiveBatchProtocol.transcriptOut τ).passedState) ≤
            (kScale : ℝ) * (st.active.card : ℝ) * (2 : ℝ) ^ (-(100 * (kScale : ℝ))) :=
          hq2.2.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc1_le (Nat.cast_nonneg _)) (by positivity))
        nlinarith [hq2_m, hq2_c, hc1_le, hfac_nn, sq_nonneg (retryMissCoeff (2 ^ r))]
      refine (probExpect_mono _ hstep2).trans ?_
      simp only [mul_add, probExpect_add, probExpect_const, probExpect_smul]
      have hc0_le : ((AdaptiveBatchProtocol.transcriptOut τ₀).passedState.active.card : ℝ) ≤ (st.active.card : ℝ) := by
        exact_mod_cast hw0.2.1
      have hfac_nn : 0 ≤ (1 + retryMissCoeff (2 ^ r)) * ((2 ^ r : ℕ) : ℝ) := by
        unfold retryMissCoeff; positivity
      have hq1_m : probExpect (AdaptiveBatchProtocol.transcriptLaw (Q (idx + qLen) false kScale (AdaptiveBatchProtocol.transcriptOut τ₀).passedState) (AdaptiveBatchProtocol.iidSupply ρ))
          (fun τ => ((AdaptiveBatchProtocol.transcriptOut τ).missed.card : ℝ)) ≤
          (retryMissCoeff (2 ^ r)) ^ 2 * ((AdaptiveBatchProtocol.transcriptOut τ₀).passedState.active.card : ℝ) +
            (1 + retryMissCoeff (2 ^ r)) * ((2 ^ r : ℕ) : ℝ) * charge (AdaptiveBatchProtocol.transcriptOut τ₀).passedState := by
        simpa only [Bool.false_eq_true, ↓reduceIte, add_zero] using hq1.1
      have hq1_c : probExpect (AdaptiveBatchProtocol.transcriptLaw (Q (idx + qLen) false kScale (AdaptiveBatchProtocol.transcriptOut τ₀).passedState) (AdaptiveBatchProtocol.iidSupply ρ))
          (fun τ => charge (AdaptiveBatchProtocol.transcriptOut τ).passedState) ≤
          (kScale : ℝ) * (st.active.card : ℝ) * (2 : ℝ) ^ (-(100 * (kScale : ℝ))) :=
        hq1.2.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc0_le (Nat.cast_nonneg _)) (by positivity))
      nlinarith [hq1_m, hq1_c, hc0_le, hfac_nn, sq_nonneg (retryMissCoeff (2 ^ r))]
    refine (probExpect_mono _ hstep1).trans ?_
    simp only [mul_add, probExpect_add, probExpect_const, probExpect_smul]
    have hstep_coeff := retry_quarter_coeff_step hhalf_pos
    have h2r_eq : (2 : ℕ) * 2 ^ r = 2 ^ (r + 1) := (pow_succ' 2 r).symm
    have h2r_r : ((2 ^ (r + 1) : ℕ) : ℝ) = 2 * ((2 ^ r : ℕ) : ℝ) := by rw [pow_succ']; push_cast; ring
    have hq_half : (1 + retryMissCoeff (2 ^ r)) * ((2 ^ r : ℕ) : ℝ) ≤ (kScale : ℝ) := by
      change (1 + retryMissCoeff (2 ^ r)) * ((2 ^ r : ℕ) : ℝ) ≤ ((2 ^ (r + 1) : ℕ) : ℝ)
      rw [h2r_r]; nlinarith [retryMissCoeff_le_one (2 ^ r), show (0 : ℝ) ≤ ((2 ^ r : ℕ) : ℝ) by positivity]
    have hD_nn : 0 ≤ charge st := hcharge_nn st
    have hif_nn : 0 ≤ (if isFinal then τ_thr else 0) := by split_ifs <;> linarith
    have hm_nn : (0 : ℝ) ≤ (st.active.card : ℝ) := Nat.cast_nonneg _
    have hbdry : (1 + retryMissCoeff (2 ^ r)) * ((2 ^ r : ℕ) : ℝ) *
        (3 * (kScale : ℝ) * (st.active.card : ℝ) * (2 : ℝ) ^ (-(100 * (kScale : ℝ)))) ≤
        3 * ((2 * (2 ^ r : ℕ) : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (-(100 * ((2 * (2 ^ r : ℕ) : ℕ) : ℤ))) * (st.active.card : ℝ) := by
      have hk_eq : (kScale : ℝ) = ((2 * (2 ^ r : ℕ) : ℕ) : ℝ) := by dsimp only [kScale]; rw [pow_succ']
      have hz_eq : (2 : ℝ) ^ (-(100 * (kScale : ℝ))) = (2 : ℝ) ^ (-(100 * ((2 * (2 ^ r : ℕ) : ℕ) : ℤ))) := by
        rw [← Real.rpow_intCast]; congr 1; dsimp only [kScale]; rw [pow_succ']; push_cast; ring
      rw [hz_eq, ← hk_eq]
      calc (1 + retryMissCoeff (2 ^ r)) * ((2 ^ r : ℕ) : ℝ) *
            (3 * (kScale : ℝ) * (st.active.card : ℝ) * (2 : ℝ) ^ (-(100 * ((2 * (2 ^ r : ℕ) : ℕ) : ℤ))))
          ≤ (kScale : ℝ) *
            (3 * (kScale : ℝ) * (st.active.card : ℝ) * (2 : ℝ) ^ (-(100 * ((2 * (2 ^ r : ℕ) : ℕ) : ℤ)))) :=
            mul_le_mul_of_nonneg_right hq_half (by positivity)
        _ = 3 * (kScale : ℝ) ^ 2 * (2 : ℝ) ^ (-(100 * ((2 * (2 ^ r : ℕ) : ℕ) : ℤ))) * (st.active.card : ℝ) := by ring
    have hcoeff_m : (4 * (retryMissCoeff (2 ^ r)) ^ 2 + 3 * ((2 * (2 ^ r : ℕ) : ℕ) : ℝ) ^ 2 *
        (2 : ℝ) ^ (-(100 * ((2 * (2 ^ r : ℕ) : ℕ) : ℤ)))) * (st.active.card : ℝ) ≤
        retryMissCoeff kScale * (st.active.card : ℝ) := by
      dsimp only [kScale]; rw [← h2r_eq]; exact mul_le_mul_of_nonneg_right hstep_coeff hm_nn
    have hq0_m : probExpect (AdaptiveBatchProtocol.transcriptLaw (Q idx false kScale st) (AdaptiveBatchProtocol.iidSupply ρ))
        (fun τ => ((AdaptiveBatchProtocol.transcriptOut τ).missed.card : ℝ)) ≤
        (retryMissCoeff (2 ^ r)) ^ 2 * (st.active.card : ℝ) +
          (1 + retryMissCoeff (2 ^ r)) * ((2 ^ r : ℕ) : ℝ) * charge st := by
      simpa only [Bool.false_eq_true, ↓reduceIte, add_zero] using hq0.1
    have hfac_nn0 : 0 ≤ (1 + retryMissCoeff (2 ^ r)) * ((2 ^ r : ℕ) : ℝ) := by
      unfold retryMissCoeff; positivity
    have hch0 := mul_le_mul_of_nonneg_left hq0.2.1 hfac_nn0
    nlinarith [hq0_m, hch0, hq_half, hbdry, hcoeff_m, hD_nn, hif_nn]
  · rw [protoBind_probExpect_out (g := fun o : PairRetryOut n m₀ => charge o.passedState)]
    refine (probExpect_mono _ fun τ₀ => ?_).trans_eq (probExpect_const _ _)
    have hw0 := hq0.2.2.1 τ₀
    have hq1 := hquarter (idx + qLen) false kScale (AdaptiveBatchProtocol.transcriptOut τ₀).passedState hq1_le hq1_nf hkS_pos hw0.1
    rw [protoBind_probExpect_out (g := fun o : PairRetryOut n m₀ => charge o.passedState)]
    refine (probExpect_mono _ fun τ₁ => ?_).trans_eq (probExpect_const _ _)
    have hw1 := hq1.2.2.1 τ₁
    have hq2 := hquarter (idx + 2 * qLen) false kScale (AdaptiveBatchProtocol.transcriptOut τ₁).passedState
      hq2_le hq2_nf hkS_pos (by rw [show idx + 2 * qLen = idx + qLen + qLen by omega]; exact hw1.1)
    rw [protoBind_probExpect_out (g := fun o : PairRetryOut n m₀ => charge o.passedState)]
    refine (probExpect_mono _ fun τ₂ => ?_).trans_eq (probExpect_const _ _)
    have hw2 := hq2.2.2.1 τ₂
    have hq3 := hquarter (idx + 3 * qLen) isFinal E_end (AdaptiveBatchProtocol.transcriptOut τ₂).passedState
      hq3_le hq3_f hE (by rw [show idx + 3 * qLen = idx + 2 * qLen + qLen by omega]; exact hw2.1)
    rw [protoMap_probExpect_out (h := fun o : PairRetryOut n m₀ => charge o.passedState)]
    have hc_le : ((AdaptiveBatchProtocol.transcriptOut τ₂).passedState.active.card : ℝ) ≤ (st.active.card : ℝ) := by
      exact_mod_cast hw2.2.1.trans (hw1.2.1.trans hw0.2.1)
    exact hq3.2.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc_le (Nat.cast_nonneg _)) (by positivity))
  · intro τ
    obtain ⟨τ₀, r0, h0⟩ := protoBind_transcriptOut_exists _ _ τ
    obtain ⟨τ₁, r1, h1⟩ := protoBind_transcriptOut_exists _ _ r0
    obtain ⟨τ₂, r2, h2⟩ := protoBind_transcriptOut_exists _ _ r1
    obtain ⟨τ₃, h3⟩ := protoMap_transcriptOut_exists _ _ r2
    rw [h0, h1, h2, h3]
    have hw0 := hq0.2.2.1 τ₀
    have hq1 := hquarter (idx + qLen) false kScale (AdaptiveBatchProtocol.transcriptOut τ₀).passedState hq1_le hq1_nf hkS_pos hw0.1
    have hw1 := hq1.2.2.1 τ₁
    have hq2 := hquarter (idx + 2 * qLen) false kScale (AdaptiveBatchProtocol.transcriptOut τ₁).passedState
      hq2_le hq2_nf hkS_pos (by rw [show idx + 2 * qLen = idx + qLen + qLen by omega]; exact hw1.1)
    have hw2 := hq2.2.2.1 τ₂
    have hq3 := hquarter (idx + 3 * qLen) isFinal E_end (AdaptiveBatchProtocol.transcriptOut τ₂).passedState
      hq3_le hq3_f hE (by rw [show idx + 3 * qLen = idx + 2 * qLen + qLen by omega]; exact hw2.1)
    have hw3 := hq3.2.2.1 τ₃
    have hs0 := hQ_act idx false kScale st τ₀
    have hs1 := (hQ_act (idx + qLen) false kScale _ τ₁).trans hs0
    have hs2 := (hQ_act (idx + 2 * qLen) false kScale _ τ₂).trans hs1
    refine ⟨by rw [show idx + 4 ^ (r + 1) = idx + 3 * qLen + qLen by omega]; exact hw3.1,
      Finset.union_subset (Finset.union_subset (Finset.union_subset hw0.2.2 (hw1.2.2.trans hs0))
        (hw2.2.2.trans hs1)) (hw3.2.2.trans hs2)⟩
  · intro hfin_t hEν i
    rw [protoBind_probEvent_out (E := fun o : PairRetryOut n m₀ => wrongPred o i)]
    refine (probExpect_mono _ fun τ₀ => ?_).trans_eq (probExpect_const _ _)
    have hw0 := hq0.2.2.1 τ₀
    have hq1 := hquarter (idx + qLen) false kScale (AdaptiveBatchProtocol.transcriptOut τ₀).passedState hq1_le hq1_nf hkS_pos hw0.1
    rw [protoBind_probEvent_out (E := fun o : PairRetryOut n m₀ => wrongPred o i)]
    refine (probExpect_mono _ fun τ₁ => ?_).trans_eq (probExpect_const _ _)
    have hw1 := hq1.2.2.1 τ₁
    have hq2 := hquarter (idx + 2 * qLen) false kScale (AdaptiveBatchProtocol.transcriptOut τ₁).passedState
      hq2_le hq2_nf hkS_pos (by rw [show idx + 2 * qLen = idx + qLen + qLen by omega]; exact hw1.1)
    rw [protoBind_probEvent_out (E := fun o : PairRetryOut n m₀ => wrongPred o i)]
    refine (probExpect_mono _ fun τ₂ => ?_).trans_eq (probExpect_const _ _)
    have hw2 := hq2.2.2.1 τ₂
    have hq3 := hquarter (idx + 3 * qLen) isFinal E_end (AdaptiveBatchProtocol.transcriptOut τ₂).passedState
      hq3_le hq3_f hE (by rw [show idx + 3 * qLen = idx + 2 * qLen + qLen by omega]; exact hw2.1)
    rw [protoMap_probEvent_out (E := fun o : PairRetryOut n m₀ => wrongPred o i)]
    have hmono : probEvent (AdaptiveBatchProtocol.transcriptLaw (Q (idx + 3 * qLen) isFinal E_end (AdaptiveBatchProtocol.transcriptOut τ₂).passedState)
          (AdaptiveBatchProtocol.iidSupply ρ))
        (fun τ₃ => wrongPred (PairRetryOut.mk (AdaptiveBatchProtocol.transcriptOut τ₃).passedState
          ((AdaptiveBatchProtocol.transcriptOut τ₀).missed ∪ (AdaptiveBatchProtocol.transcriptOut τ₁).missed ∪
            (AdaptiveBatchProtocol.transcriptOut τ₂).missed ∪ (AdaptiveBatchProtocol.transcriptOut τ₃).missed)
          (AdaptiveBatchProtocol.transcriptOut τ₃).voteSign) i) ≤
        probEvent (AdaptiveBatchProtocol.transcriptLaw (Q (idx + 3 * qLen) isFinal E_end (AdaptiveBatchProtocol.transcriptOut τ₂).passedState)
          (AdaptiveBatchProtocol.iidSupply ρ))
        (fun τ₃ => wrongPred (AdaptiveBatchProtocol.transcriptOut τ₃) i) :=
      probEvent_mono _ fun τ₃ h =>
        (hwrong_vote (PairRetryOut.mk (AdaptiveBatchProtocol.transcriptOut τ₃).passedState
          ((AdaptiveBatchProtocol.transcriptOut τ₀).missed ∪ (AdaptiveBatchProtocol.transcriptOut τ₁).missed ∪
            (AdaptiveBatchProtocol.transcriptOut τ₂).missed ∪ (AdaptiveBatchProtocol.transcriptOut τ₃).missed)
          (AdaptiveBatchProtocol.transcriptOut τ₃).voteSign)
          (AdaptiveBatchProtocol.transcriptOut τ₃) i rfl).mp h
    exact hmono.trans (hq3.2.2.2 hfin_t hEν i)

/-- Full single round protocol for PairNoCap (`app_full_pair.tex:48–54`):
    cold-start zero-field comparison at `t₀` with confidence `ν = 2^R`, followed by
    `pairRetrySubProto R 0 true ν`. -/
def pairRoundProto {n m₀ : ℕ} (P_pos : Fin m₀ → PauliString n)
    (R : ℕ) (a : ℝ) (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8)
    (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (hm₀ : 1 ≤ m₀) (p_pos : Fin m₀ → ℝ) :
    AdaptiveBatchProtocol (QubitVec n) (PairRetryOut n m₀) 2 :=
  let ν := 2 ^ R
  let H := ν ^ 2
  have hH1 : 1 ≤ H := Nat.one_le_pow 2 _ (Nat.one_le_pow R 2 (by norm_num))
  let C₀ := pairColdStartCircuit P_pos H a hH1 hm₀ ha_pos
  let V_ν := pauliV a ν
  protoBind (protoRepeat V_ν C₀.bellCompareProto) fun bellOuts =>
    let z₀ : Fin m₀ → ℝ := fun i =>
      (V_ν : ℝ)⁻¹ * ∑ s' : Fin V_ν, bellPauliSign (P_pos i) (bellOuts s') / 4
    let initActive : Finset (Fin m₀) := Finset.univ.filter fun i => p_pos i / 2 ≤ |z₀ i|
    let initMiss : Finset (Fin m₀) := Finset.univ \ initActive
    let initState : PairRetryState n m₀ :=
      { active := initActive
        groups := [⟨m₀, C₀⟩]
        assign := fun i _ => ⟨⟨0, by simp⟩, i⟩
        zPrev := z₀ }
    protoMap (fun out : PairRetryOut n m₀ =>
      { passedState := out.passedState
        missed := initMiss ∪ out.missed
        voteSign := out.voteSign })
      (pairRetrySubProto P_pos R a ha_pos ha_le ha_pow hm₀ p_pos R 0 true ν initState)

private lemma pairTransitionProto_passed_z {n m G : ℕ} (a u : ℝ) (hu : 0 < u) (E : ℕ)
    (isFinal : Bool) (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8)
    (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (bun : PairSavedBundle n m G) (p_pos z_prev : Fin m → ℝ)
    (τp : AdaptiveBatchProtocol.Transcript (pairTransitionProto a u hu E isFinal ha_pos ha_le ha_pow bun p_pos z_prev))
    (q : Fin m) (hpq : (AdaptiveBatchProtocol.transcriptOut τp).passed q = true) :
    p_pos q / 2 ≤ |(AdaptiveBatchProtocol.transcriptOut τp).zNew q| := by
  dsimp only [pairTransitionProto] at τp hpq ⊢
  obtain ⟨_, r1, h1⟩ := protoBind_transcriptOut_exists _ _ τp
  obtain ⟨_, r2, h2⟩ := protoBind_transcriptOut_exists _ _ r1
  cases isFinal
  · rw [h1, h2] at hpq ⊢; cases r2; exact of_decide_eq_true hpq
  · obtain ⟨_, r3, h3⟩ := protoBind_transcriptOut_exists _ _ r2
    obtain ⟨_, h4⟩ := protoMap_transcriptOut_exists _ _ r3
    rw [h1, h2, h3, h4] at hpq ⊢; exact (of_decide_eq_true hpq).1

set_option maxHeartbeats 1600000 in
/-- **Two-copy PairNoCap retry-tree round theorem (`app_full_pair.tex:48–54`):**
    For `ν = 2^R ≥ 4`, `H = ν^2`, `d ≤ 2^H`, `pairRoundProto`:
    1. Deterministic copy cap `≤ 9 * pairN a * ν^3`,
    2. Pointwise partition: `(o.voteSign i).isSome = false → i ∈ o.missed`,
    3. Expected total misses `≤ Q^{-2} * m₀`,
    4. Per-position wrong-vote probability `≤ 6 ν exp(-128 ν) ≤ 2 ^ (-(100 * ν))`. -/
theorem lem_pair_retry_tree {n M m₀ d R : ℕ}
    (hm₀ : 1 ≤ m₀) (hR : 2 ≤ R)
    (P_all : Fin M → PauliString n) (hrank : (pauliCommMatrix P_all).rank = 2 * d)
    (P_pos : Fin m₀ → PauliString n) (hP_pos : ∀ i : Fin m₀, ∃ j : Fin M, P_pos i = P_all j)
    (a : ℝ) (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8) (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (h2H : (d : ℝ) ≤ (2 : ℝ) ^ ((2 ^ R) ^ 2))
    (p_pos : Fin m₀ → ℝ) :
    let ν := 2 ^ R
    let prot := pairRoundProto P_pos R a ha_pos ha_le ha_pow hm₀ p_pos
    (∀ τ : AdaptiveBatchProtocol.Transcript prot,
      AdaptiveBatchProtocol.transcriptCopies τ ≤ 9 * pairN a * ν ^ 3 ∧
      ∀ i : Fin m₀, ((AdaptiveBatchProtocol.transcriptOut τ).voteSign i).isSome = false →
        i ∈ (AdaptiveBatchProtocol.transcriptOut τ).missed) ∧
    ∀ (ρ : MState (QubitVec n)),
      let b : Fin m₀ → ℝ := fun i => ρ.exp_val (singleTestOp (P_pos i))
      (∀ i : Fin m₀, |p_pos i - (b i) ^ 2| ≤ pauliEta0 * a ^ 2 ∧ 2 * a ^ 2 ≤ p_pos i) →
      probExpect (AdaptiveBatchProtocol.transcriptLaw prot (AdaptiveBatchProtocol.iidSupply ρ))
        (fun τ => ((AdaptiveBatchProtocol.transcriptOut τ).missed.card : ℝ)) ≤
          (2 : ℝ) ^ (-(2 * (ν : ℤ))) * (m₀ : ℝ) ∧
      ∀ i : Fin m₀,
        probEvent (AdaptiveBatchProtocol.transcriptLaw prot (AdaptiveBatchProtocol.iidSupply ρ))
          (fun τ => (AdaptiveBatchProtocol.transcriptOut τ).voteSign i = some (decide (b i < 0))) ≤
            (2 : ℝ) ^ (-(100 * (ν : ℤ))) := by
  classical
  intro ν prot
  let H := ν ^ 2
  have hν4 : 4 ≤ ν := by
    dsimp only [ν]; calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ R := Nat.pow_le_pow_right (by norm_num) hR
  have hH1 : 1 ≤ H := by dsimp only [H]; nlinarith [hν4]
  have hpb := pairParams_bounds ha_pos ha_le ha_pow
  have h2V : 2 * pauliV a 1 ≤ pairN a := hpb.2.2.2.2.1
  let C₀ := pairColdStartCircuit P_pos H a hH1 hm₀ ha_pos
  have hprot_round : prot =
      protoBind (protoRepeat (pauliV a ν) C₀.bellCompareProto) (fun bellOuts =>
        let z₀ : Fin m₀ → ℝ := fun i =>
          (pauliV a ν : ℝ)⁻¹ * ∑ s' : Fin (pauliV a ν), bellPauliSign (P_pos i) (bellOuts s') / 4
        let initActive : Finset (Fin m₀) := Finset.univ.filter fun i => p_pos i / 2 ≤ |z₀ i|
        let initMiss : Finset (Fin m₀) := Finset.univ \ initActive
        let initState : PairRetryState n m₀ :=
          { active := initActive, groups := [⟨m₀, C₀⟩], assign := fun i _ => ⟨⟨0, by simp⟩, i⟩, zPrev := z₀ }
        protoMap (fun out : PairRetryOut n m₀ =>
          { passedState := out.passedState, missed := initMiss ∪ out.missed, voteSign := out.voteSign })
          (pairRetrySubProto P_pos R a ha_pos ha_le ha_pow hm₀ p_pos R 0 true ν initState)) := rfl
  constructor
  · -- (1) Copy cap `≤ 9 * pairN a * ν^3` + pointwise voted-or-missed partition!
    intro τ
    constructor
    · refine transcriptCopies_le_nat_of_proto_eq hprot_round (9 * pairN a * ν ^ 3) (fun τ' => ?_) τ
      rw [protoBind_transcriptCopies]
      have h1 : AdaptiveBatchProtocol.transcriptCopies (protoBindTranscriptEquiv _ _ τ').1 ≤ 2 * (ν * pauliV a 1) := by
        have hrep := protoRepeat_copies_le (pauliV a ν) C₀.bellCompareProto (fun τ1 => (C₀.bellCompareProto_copies τ1).le)
          (protoBindTranscriptEquiv _ _ τ').1
        have hV := pair_pauliV_le_mul_one (a := a) ν (by omega)
        nlinarith
      have h2 : AdaptiveBatchProtocol.transcriptCopies (protoBindTranscriptEquiv _ _ τ').2 + 6 * ν ^ 2 * pairN a ≤
          ν * 1 * pairN a + 9 * ν ^ 3 * pairN a + 5 * ν * ν * pauliV a 1 := by
        rw [protoMap_transcriptCopies]
        simpa [ν] using pairRetrySubProto_copies_le P_pos R a ha_pos ha_le ha_pow hm₀ p_pos R 0 true ν (by omega) 1 _ (by simp) _
      have h2V_1 : 2 * (ν * pauliV a 1) ≤ ν * pairN a := by nlinarith [h2V]
      have h2V_2 : 5 * ν * ν * pauliV a 1 ≤ 3 * ν ^ 2 * pairN a := by nlinarith [h2V]
      have hν2 : 2 * ν * pairN a ≤ 3 * ν ^ 2 * pairN a := by
        have : 2 * ν ≤ 3 * ν ^ 2 := by nlinarith [hν4]
        exact Nat.mul_le_mul_right _ this
      nlinarith
    · refine forall_transcriptOut_of_proto_eq hprot_round
        (fun o => ∀ i : Fin m₀, (o.voteSign i).isSome = false → i ∈ o.missed) (fun τ' i hnone => ?_) τ
      obtain ⟨τ₀, τ₁, h1⟩ := protoBind_transcriptOut_exists _ _ τ'
      obtain ⟨τ₂, h2⟩ := protoMap_transcriptOut_exists _ _ τ₁
      rw [h1, h2] at hnone ⊢
      obtain ⟨hpart, hv⟩ := pairRetrySubProto_voted_iff P_pos R a ha_pos ha_le ha_pow hm₀ p_pos R 0 true ν _ τ₂
      have hnot_act : i ∉ (AdaptiveBatchProtocol.transcriptOut τ₂).passedState.active := fun hm => by
        have := (hv rfl i).mpr hm; simp [hnone] at this
      dsimp only
      by_cases hi : i ∈ Finset.univ.filter (fun j : Fin m₀ => p_pos j / 2 ≤ |(pauliV a ν : ℝ)⁻¹ * ∑ s' : Fin (pauliV a ν), bellPauliSign (P_pos j) (AdaptiveBatchProtocol.transcriptOut τ₀ s') / 4|)
      · have hmem : i ∈ (AdaptiveBatchProtocol.transcriptOut τ₂).passedState.active ∪ (AdaptiveBatchProtocol.transcriptOut τ₂).missed := by
          rw [hpart]; exact hi
        exact Finset.mem_union_right _ ((Finset.mem_union.mp hmem).resolve_left hnot_act)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩)
  · -- (2) Statistical guarantees (expected misses `≤ Q^{-2} m₀` & wrong vote `≤ 2^(-100 ν)`)
    intro ρ b hpilot
    have ht0 := pauliStartStrength_spec hH1 hm₀ ha_pos
    let chargeOf : PairRetryState n m₀ → ℝ := fun st =>
      ∑ i ∈ st.active, if hi : i ∈ st.active then
        excessCharge pauliEta0 a (st.zPrev i)
          (b i * ((st.groups.get (st.assign i hi).1).2.replayState ρ).exp_val (singleTestOp (P_pos i)))
      else 0
    let wfState : ℕ → PairRetryState n m₀ → Prop := fun idx st =>
      (∀ g : Fin st.groups.length, (st.groups.get g).2.u = pauliScheduleStrength H m₀ a idx) ∧
      (∀ i (hi : i ∈ st.active), (st.groups.get (st.assign i hi).1).2.P_pos (st.assign i hi).2 = P_pos i) ∧
      (∀ i₁ (h₁ : i₁ ∈ st.active) i₂ (h₂ : i₂ ∈ st.active)
        (hg : (st.assign i₁ h₁).1 = (st.assign i₂ h₂).1),
        hg ▸ (st.assign i₁ h₁).2 = (st.assign i₂ h₂).2 → i₁ = i₂) ∧
      (∀ i (hi : i ∈ st.active), p_pos i / 2 ≤ |st.zPrev i|)
    let τ_thr : ℝ := (m₀ : ℝ) * (2 : ℝ) ^ (-(H : ℤ))
    -- Main induction on scale `r ≤ R`!
    have hind : ∀ (r idx : ℕ) (isFinal : Bool) (E_end : ℕ) (st : PairRetryState n m₀),
        idx + 4 ^ r ≤ H → (isFinal = true ↔ idx + 4 ^ r = H) → 1 ≤ E_end → wfState idx st →
        let subP := pairRetrySubProto P_pos R a ha_pos ha_le ha_pow hm₀ p_pos r idx isFinal E_end st
        probExpect (AdaptiveBatchProtocol.transcriptLaw subP (AdaptiveBatchProtocol.iidSupply ρ))
          (fun τ => ((AdaptiveBatchProtocol.transcriptOut τ).missed.card : ℝ)) ≤
          retryMissCoeff (2 ^ r) * (st.active.card : ℝ) +
            ((2 ^ r : ℕ) : ℝ) * (chargeOf st + if isFinal then τ_thr else 0) ∧
        probExpect (AdaptiveBatchProtocol.transcriptLaw subP (AdaptiveBatchProtocol.iidSupply ρ))
          (fun τ => chargeOf (AdaptiveBatchProtocol.transcriptOut τ).passedState) ≤
          ((2 ^ r : ℕ) : ℝ) * (st.active.card : ℝ) * (2 : ℝ) ^ (-(100 * (E_end : ℝ))) ∧
        (∀ τ : AdaptiveBatchProtocol.Transcript subP,
          wfState (idx + 4 ^ r) (AdaptiveBatchProtocol.transcriptOut τ).passedState ∧
          (AdaptiveBatchProtocol.transcriptOut τ).missed ⊆ st.active) ∧
        (isFinal = true → E_end = ν → ∀ i : Fin m₀,
          probEvent (AdaptiveBatchProtocol.transcriptLaw subP (AdaptiveBatchProtocol.iidSupply ρ))
            (fun τ => (AdaptiveBatchProtocol.transcriptOut τ).voteSign i = some (decide (b i < 0))) ≤
            ((2 ^ r : ℕ) : ℝ) * (6 * Real.exp (-128 * (ν : ℝ)))) := by
      intro r; induction r with
      | zero =>
        intro idx isFinal E_end st hidx_le hfin_iff hE hwf
        have hidx_lt : idx < H := by omega
        have ht_cur_eq : pauliScheduleStrength H m₀ a idx = (2 : ℝ) ^ idx * pauliStartStrength H m₀ a :=
          ite_eq_left hidx_lt
        have ht_cur_pos : 0 < pauliScheduleStrength H m₀ a idx := by rw [ht_cur_eq]; exact mul_pos (by positivity) ht0.1
        have ht_le : pauliScheduleStrength H m₀ a idx ≤ pauliScheduleStrength H m₀ a (idx + 1) := by
          rw [ht_cur_eq]; unfold pauliScheduleStrength; split_ifs with h1
          · rw [pow_succ']; nlinarith [ht0.1, show (0 : ℝ) < (2 : ℝ) ^ idx by positivity]
          · have h2le : (2 : ℝ) ^ idx ≤ (2 : ℝ) ^ H := pow_le_pow_right₀ (by norm_num) (by omega)
            nlinarith [ht0.1, ht0.2.2.2.2.2]
        have ht_nxt_le : pauliScheduleStrength H m₀ a (idx + 1) ≤ pauliC1 * a := by
          unfold pauliScheduleStrength; split_ifs with h1
          · have h2le : (2 : ℝ) ^ (idx + 1) ≤ (2 : ℝ) ^ H := pow_le_pow_right₀ (by norm_num) (by omega)
            nlinarith [ht0.1, ht0.2.2.2.2.2]
          · exact le_rfl
        have ht_nxt_pos : 0 < pauliScheduleStrength H m₀ a (idx + 1) := lt_of_lt_of_le ht_cur_pos ht_le
        by_cases hne : st.active.Nonempty
        · have hwf_cond : (∀ g : Fin st.groups.length, (st.groups.get g).2.u = pauliScheduleStrength H m₀ a idx) ∧
              (∀ i (hi : i ∈ st.active), (st.groups.get (st.assign i hi).1).2.P_pos (st.assign i hi).2 = P_pos i) ∧
              (∀ i₁ (h₁ : i₁ ∈ st.active) i₂ (h₂ : i₂ ∈ st.active)
                (hg : (st.assign i₁ h₁).1 = (st.assign i₂ h₂).1),
                hg ▸ (st.assign i₁ h₁).2 = (st.assign i₂ h₂).2 → i₁ = i₂) :=
            ⟨hwf.1, hwf.2.1, hwf.2.2.1⟩
          let bun := st.toBundle P_pos (pauliScheduleStrength H m₀ a idx) ht_cur_pos hne hwf.1 hwf.2.1 hwf.2.2.1
          let eA := st.active.pauliActiveOrder
          have hD_eq : chargeOf st = ∑ q : Fin st.active.card,
              excessCharge pauliEta0 a (st.zPrev (eA.symm q).1)
                (b (eA.symm q).1 * ((bun.circ (bun.grp q)).replayState ρ).exp_val (singleTestOp (bun.P_pos q))) := by
            unfold chargeOf
            rw [← Finset.sum_coe_sort st.active, ← Equiv.sum_comp eA.symm]
            refine Finset.sum_congr rfl fun q _ => ?_
            have hmem := (eA.symm q).2
            rw [dite_eq_left hmem]; rfl
          -- Either mode condition holds OR (`isFinal = true ∧ st.active.card < τ_thr`)!
          have hmode_or_small :
              (pauliScheduleStrength H m₀ a (idx + 1) = 2 * pauliScheduleStrength H m₀ a idx ∨
                (2 * pauliScheduleStrength H m₀ a idx < pauliScheduleStrength H m₀ a (idx + 1) ∧
                  pauliC1 ^ 2 * (d : ℝ) / 16 ≤ (st.active.card : ℝ) * (pauliScheduleStrength H m₀ a idx) ^ 2)) ∨
              (isFinal = true ∧ (st.active.card : ℝ) < τ_thr) := by
            by_cases hlt : idx + 1 < H
            · left; left
              unfold pauliScheduleStrength
              rw [ite_eq_left hlt, ite_eq_left hidx_lt, pow_succ']; ring
            · have hlast : idx + 1 = H := by omega
              have hfin_t : isFinal = true := hfin_iff.mpr (by omega)
              have hu_eq : pauliScheduleStrength H m₀ a (idx + 1) = pauliC1 * a := by
                unfold pauliScheduleStrength; rw [ite_eq_right hlt]
              have h2t_le_u : 2 * pauliScheduleStrength H m₀ a idx ≤ pauliScheduleStrength H m₀ a (idx + 1) := by
                rw [ht_cur_eq, hu_eq, ← mul_assoc, ← pow_succ', hlast]; exact ht0.2.2.2.2.2
              rcases eq_or_lt_of_le h2t_le_u with heq | hstrict
              · exact Or.inl (Or.inl heq.symm)
              · by_cases hbig : τ_thr ≤ (st.active.card : ℝ)
                · left; right; refine ⟨hstrict, ?_⟩
                  -- Both `2 * t` and `pauliC1 * a` are powers of 2, so `2 * t < pauliC1 * a` ⇒ `4 * t ≤ pauliC1 * a` ⇒ `min = 1 / √m₀`!
                  obtain ⟨e_a, ha_e⟩ := ha_pow
                  obtain ⟨e_0, ht0_e⟩ := ht0.2.2.2.1
                  have h4t_le : 4 * pauliScheduleStrength H m₀ a idx ≤ pauliC1 * a := by
                    have h2t_z : 2 * pauliScheduleStrength H m₀ a idx = (2 : ℝ) ^ ((H : ℤ) - (e_0 : ℤ)) := by
                      rw [ht_cur_eq, ← mul_assoc, ← pow_succ', hlast, ht0_e, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
                      rfl
                    have hu_z : pauliC1 * a = (2 : ℝ) ^ (-(16 : ℤ) - (e_a : ℤ)) := by
                      rw [ha_e, show pauliC1 = (2 : ℝ) ^ (-(16 : ℤ)) by unfold pauliC1; norm_num,
                        ← zpow_add₀ (by norm_num)]
                      rfl
                    rw [hu_eq, h2t_z, hu_z] at hstrict
                    have hlt_exp : (H : ℤ) - (e_0 : ℤ) < -(16 : ℤ) - (e_a : ℤ) := by
                      by_contra hge; push Not at hge
                      have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hge
                      linarith
                    have hle_exp : (H : ℤ) - (e_0 : ℤ) + 1 ≤ -(16 : ℤ) - (e_a : ℤ) := by omega
                    have h4_eq : 4 * pauliScheduleStrength H m₀ a idx = (2 : ℝ) ^ ((H : ℤ) - (e_0 : ℤ) + 1) := by
                      rw [show 4 * pauliScheduleStrength H m₀ a idx = 2 * (2 * pauliScheduleStrength H m₀ a idx) by ring,
                        h2t_z, zpow_add_one₀ (by norm_num)]; ring
                    rw [h4_eq, hu_z]
                    exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hle_exp
                  have hmin_eq : pauliC1 * (1 / Real.sqrt (m₀ : ℝ)) < 2 * pauliStartStrength H m₀ a := by
                    have h2t0_le_a : 2 * pauliStartStrength H m₀ a ≤ pauliC1 * (a * (2 : ℝ) ^ (-(H : ℤ))) := by
                      have h1 : 4 * pauliScheduleStrength H m₀ a idx = 2 * (2 : ℝ) ^ H * pauliStartStrength H m₀ a := by
                        rw [ht_cur_eq, show (2 : ℝ) ^ H = 2 * (2 : ℝ) ^ idx by rw [← pow_succ', hlast]]; ring
                      rw [h1] at h4t_le
                      rw [_root_.zpow_neg, zpow_natCast, ← div_eq_mul_inv, ← mul_div_assoc, le_div_iff₀ (by positivity)]
                      linarith
                    have hmin := ht0.2.2.1
                    have hmin_r : min (a * (2 : ℝ) ^ (-(H : ℤ))) (1 / Real.sqrt (m₀ : ℝ)) = 1 / Real.sqrt (m₀ : ℝ) := by
                      by_contra hne_m
                      have hle : a * (2 : ℝ) ^ (-(H : ℤ)) ≤ 1 / Real.sqrt (m₀ : ℝ) := le_of_not_ge fun hge => hne_m (min_eq_right hge)
                      rw [min_eq_left hle] at hmin
                      linarith
                    rwa [hmin_r] at hmin
                  have hsq_t0 : pauliC1 ^ 2 / (4 * (m₀ : ℝ)) ≤ (pauliStartStrength H m₀ a) ^ 2 := by
                    have hm_pos : (0 : ℝ) < (m₀ : ℝ) := Nat.cast_pos.mpr hm₀
                    have hsq := pow_le_pow_left₀ (by have := pauliC1_pos; positivity) hmin_eq.le 2
                    rw [mul_pow, div_pow, one_pow, Real.sq_sqrt hm_pos.le, mul_pow] at hsq
                    have hsq' := mul_le_mul_of_nonneg_right hsq hm_pos.le
                    field_simp [hm_pos.ne'] at hsq'
                    rw [div_le_iff₀ (by positivity)]; nlinarith
                  have htsq : pauliC1 ^ 2 * (2 : ℝ) ^ (2 * H) / (16 * (m₀ : ℝ)) ≤ (pauliScheduleStrength H m₀ a idx) ^ 2 := by
                    have hidx2 : (2 : ℝ) ^ (2 * H) = 4 * ((2 : ℝ) ^ idx) ^ 2 := by
                      rw [show 2 * H = 2 + idx * 2 by omega, pow_add, pow_mul]; ring
                    rw [ht_cur_eq, mul_pow, hidx2]
                    have hmul := mul_le_mul_of_nonneg_left hsq_t0 (show 0 ≤ ((2 : ℝ) ^ idx) ^ 2 by positivity)
                    linarith [show ((2 : ℝ) ^ idx) ^ 2 * (pauliC1 ^ 2 / (4 * (m₀ : ℝ))) =
                      pauliC1 ^ 2 * (4 * ((2 : ℝ) ^ idx) ^ 2) / (16 * (m₀ : ℝ)) by ring]
                  have hprod : pauliC1 ^ 2 * (2 : ℝ) ^ H / 16 ≤ τ_thr * (pauliScheduleStrength H m₀ a idx) ^ 2 := by
                    have hm_ne : (m₀ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm₀).ne'
                    have h1 : τ_thr * (pauliC1 ^ 2 * (2 : ℝ) ^ (2 * H) / (16 * (m₀ : ℝ))) = pauliC1 ^ 2 * (2 : ℝ) ^ H / 16 := by
                      dsimp only [τ_thr]
                      rw [_root_.zpow_neg, zpow_natCast, show (2 : ℝ) ^ (2 * H) = (2 : ℝ) ^ H * (2 : ℝ) ^ H by rw [two_mul, pow_add]]
                      field_simp [hm_ne, (show (0 : ℝ) < (2 : ℝ) ^ H by positivity).ne']
                    rw [← h1]
                    exact mul_le_mul_of_nonneg_left htsq (by dsimp only [τ_thr]; positivity)
                  have h2H_d : pauliC1 ^ 2 * (d : ℝ) / 16 ≤ pauliC1 ^ 2 * (2 : ℝ) ^ H / 16 := by
                    have h1 := mul_le_mul_of_nonneg_left h2H (show 0 ≤ pauliC1 ^ 2 / 16 by positivity)
                    linarith
                  exact h2H_d.trans (hprod.trans (mul_le_mul_of_nonneg_right hbig (sq_nonneg _)))
                · exact Or.inr ⟨hfin_t, not_le.mp hbig⟩
          have hsub0_eq := pairRetrySubProto_zero_pos P_pos R a ha_pos ha_le ha_pow hm₀ p_pos
            idx isFinal E_end st hne hwf_cond ht_cur_pos ht_nxt_pos
          have hmiss_eq : ∀ out : PairTransitionOut n st.active.card,
              (st.active \ st.active.filter fun i => if hi : i ∈ st.active then out.passed (eA ⟨i, hi⟩) = true else false).card =
              (Finset.univ.filter fun q : Fin st.active.card => out.passed q = false).card := fun out => by
            let eSub : {i : Fin m₀ // i ∈ st.active \ st.active.filter fun i => if hi : i ∈ st.active then out.passed (eA ⟨i, hi⟩) = true else false} ≃
                {q : Fin st.active.card // out.passed q = false} :=
              { toFun := fun ⟨i, hi⟩ =>
                  have hiA : i ∈ st.active := (Finset.mem_sdiff.mp hi).1
                  ⟨eA ⟨i, hiA⟩, by
                    have hnot := (Finset.mem_sdiff.mp hi).2
                    simp only [Finset.mem_filter, dite_eq_left hiA] at hnot
                    exact Bool.eq_false_iff.mpr fun ht => hnot ⟨hiA, ht⟩⟩
                invFun := fun ⟨q, hq⟩ =>
                  ⟨(eA.symm q).1, Finset.mem_sdiff.mpr ⟨(eA.symm q).2, by simp [Finset.mem_filter, (eA.symm q).2, hq]⟩⟩
                left_inv := fun ⟨i, hi⟩ => Subtype.ext (by simp [eA])
                right_inv := fun ⟨q, hq⟩ => Subtype.ext (by simp [eA]) }
            rw [← Fintype.card_coe, Fintype.card_congr eSub, Fintype.card_subtype]
          have hcw := pairTransitionProto_charge_and_wrong_vote hE ht_nxt_pos ha_pos ha_le ha_pow bun
            (fun q => p_pos (eA.symm q).1) (fun q => st.zPrev (eA.symm q).1) isFinal ρ
          let μ_tr := AdaptiveBatchProtocol.transcriptLaw
            (pairTransitionProto a (pauliScheduleStrength H m₀ a (idx + 1)) ht_nxt_pos E_end isFinal ha_pos ha_le ha_pow bun
              (fun q => p_pos (eA.symm q).1) (fun q => st.zPrev (eA.symm q).1))
            (AdaptiveBatchProtocol.iidSupply ρ)
          refine ⟨?_, ?_, ?_, ?_⟩
          · -- (a) Expected misses
            simp only [pow_zero, retryMissCoeff_one, Nat.cast_one, one_mul]
            rw [probExpect_eq_of_proto_eq hsub0_eq (AdaptiveBatchProtocol.iidSupply ρ) (fun o => (o.missed.card : ℝ)),
              protoMap_probExpect_out (h := fun o : PairRetryOut n m₀ => (o.missed.card : ℝ))]
            have hval : ∀ out : PairTransitionOut n st.active.card,
                ((st.active \ st.active.filter fun i => if hi : i ∈ st.active then out.passed (eA ⟨i, hi⟩) = true else false).card : ℝ) =
                ∑ q : Fin st.active.card, if out.passed q = false then (1 : ℝ) else 0 := fun out => by
              rw [hmiss_eq out, Finset.card_filter, Nat.cast_sum]
              refine Finset.sum_congr rfl fun q _ => by split_ifs <;> simp
            have heq_f : probExpect μ_tr
                (fun τ₁ => ((st.active \ st.active.filter fun i => if hi : i ∈ st.active then (AdaptiveBatchProtocol.transcriptOut τ₁).passed (eA ⟨i, hi⟩) = true else false).card : ℝ)) =
                probExpect μ_tr (fun τ₁ => ∑ q : Fin st.active.card, if (AdaptiveBatchProtocol.transcriptOut τ₁).passed q = false then (1 : ℝ) else 0) :=
              Finset.sum_congr rfl fun τ₁ _ => congrArg _ (hval (AdaptiveBatchProtocol.transcriptOut τ₁))
            change probExpect μ_tr _ ≤ _
            rw [heq_f]
            have hD_nn : 0 ≤ chargeOf st := Finset.sum_nonneg fun i hi => by simp [hi, excessCharge_nonneg]
            rcases hmode_or_small with hmode | ⟨hfin_t, hsmall⟩
            · have hpot := (prop_pair_one_transition hE P_all hrank ha_pos ha_le ha_pow ht_cur_pos ht_le ht_nxt_le bun rfl
                (fun q => hP_pos (eA.symm q).1) (fun q => p_pos (eA.symm q).1) (fun q => st.zPrev (eA.symm q).1)
                (fun q => hwf.2.2.2 (eA.symm q).1 (eA.symm q).2) hmode isFinal).2 ρ (fun q => hpilot (eA.symm q).1)
                (fun hft => by
                  have hlast : idx + 1 = H := by have := hfin_iff.mp hft; omega
                  unfold pauliScheduleStrength; rw [ite_eq_right (by omega)])
              have h1 : probExpect μ_tr (fun τ₁ => ∑ q : Fin st.active.card, if (AdaptiveBatchProtocol.transcriptOut τ₁).passed q = false then (1 : ℝ) else 0) ≤
                  ((st.active.card : ℝ) + chargeOf st) / 32 := by
                have h0 := hpot.1
                have hD_eq' : (∑ i : Fin st.active.card,
                    excessCharge pauliEta0 a (st.zPrev (eA.symm i).1)
                      (ρ.exp_val (singleTestOp (bun.P_pos i)) * ((bun.circ (bun.grp i)).replayState ρ).exp_val (singleTestOp (bun.P_pos i)))) =
                    chargeOf st := hD_eq.symm
                rw [hD_eq'] at h0
                exact h0
              have hτ_nn : 0 ≤ (if isFinal then τ_thr else 0) := by split_ifs <;> [dsimp only [τ_thr]; exact le_rfl]; positivity
              linarith
            · have hpt : ∀ τ₁ : AdaptiveBatchProtocol.Transcript (pairTransitionProto a (pauliScheduleStrength H m₀ a (idx + 1)) ht_nxt_pos E_end isFinal ha_pos ha_le ha_pow bun
                  (fun q => p_pos (eA.symm q).1) (fun q => st.zPrev (eA.symm q).1)),
                  (∑ q : Fin st.active.card, if (AdaptiveBatchProtocol.transcriptOut τ₁).passed q = false then (1 : ℝ) else 0) ≤ (st.active.card : ℝ) := fun τ₁ =>
                (Finset.sum_le_sum (g := fun _ : Fin st.active.card => (1 : ℝ)) fun _ _ => by split_ifs <;> norm_num).trans_eq (by simp)
              calc probExpect μ_tr (fun τ₁ => ∑ q : Fin st.active.card, if (AdaptiveBatchProtocol.transcriptOut τ₁).passed q = false then (1 : ℝ) else 0)
                  ≤ probExpect μ_tr (fun _ => (st.active.card : ℝ)) := probExpect_mono μ_tr hpt
                _ = (st.active.card : ℝ) := probExpect_const μ_tr _
                _ ≤ 1 / 32 * (st.active.card : ℝ) + (chargeOf st + if isFinal then τ_thr else 0) := by
                    rw [hfin_t, ite_eq_left rfl]; linarith
          · -- (b) Outgoing expected charge
            simp only [pow_zero, Nat.cast_one, one_mul]
            rw [probExpect_eq_of_proto_eq hsub0_eq (AdaptiveBatchProtocol.iidSupply ρ) (fun o => chargeOf o.passedState),
              protoMap_probExpect_out (h := fun o : PairRetryOut n m₀ => chargeOf o.passedState)]
            have hch_le : ∀ out : PairTransitionOut n st.active.card,
                chargeOf
                  { active := st.active.filter fun i => if hi : i ∈ st.active then out.passed (eA ⟨i, hi⟩) = true else false
                    groups := [⟨st.active.card, out.outVerif⟩]
                    assign := fun i hi => ⟨⟨0, by simp⟩, eA ⟨i, (Finset.mem_filter.mp hi).1⟩⟩
                    zPrev := fun i => if hi : i ∈ st.active then out.zNew (eA ⟨i, hi⟩) else st.zPrev i } ≤
                ∑ q : Fin st.active.card, excessCharge pauliEta0 a (out.zNew q)
                  (b (eA.symm q).1 * (out.outVerif.replayState ρ).exp_val (singleTestOp (bun.P_pos q))) := fun out => by
              let newSt : PairRetryState n m₀ :=
                { active := st.active.filter fun i => if hi : i ∈ st.active then out.passed (eA ⟨i, hi⟩) = true else false
                  groups := [⟨st.active.card, out.outVerif⟩]
                  assign := fun i hi => ⟨⟨0, by simp⟩, eA ⟨i, (Finset.mem_filter.mp hi).1⟩⟩
                  zPrev := fun i => if hi : i ∈ st.active then out.zNew (eA ⟨i, hi⟩) else st.zPrev i }
              change chargeOf newSt ≤ _
              unfold chargeOf
              have hstep1 : (∑ i ∈ newSt.active, if hi : i ∈ newSt.active then
                  excessCharge pauliEta0 a (newSt.zPrev i)
                    (b i * ((newSt.groups.get (newSt.assign i hi).1).2.replayState ρ).exp_val (singleTestOp (P_pos i))) else 0) =
                  ∑ i ∈ newSt.active, if hi : i ∈ st.active then
                    excessCharge pauliEta0 a (out.zNew (eA ⟨i, hi⟩))
                      (b i * (out.outVerif.replayState ρ).exp_val (singleTestOp (P_pos i))) else 0 := by
                refine Finset.sum_congr rfl fun i hi => ?_
                have hiA : i ∈ st.active := (Finset.mem_filter.mp hi).1
                simp only [newSt, hi, hiA, ↓reduceDIte, List.get_eq_getElem, List.getElem_cons_zero]
              have hstep2 : (∑ i ∈ newSt.active, if hi : i ∈ st.active then
                  excessCharge pauliEta0 a (out.zNew (eA ⟨i, hi⟩))
                    (b i * (out.outVerif.replayState ρ).exp_val (singleTestOp (P_pos i))) else 0) ≤
                  ∑ i ∈ st.active, if hi : i ∈ st.active then
                    excessCharge pauliEta0 a (out.zNew (eA ⟨i, hi⟩))
                      (b i * (out.outVerif.replayState ρ).exp_val (singleTestOp (P_pos i))) else 0 :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ st.active)
                  (fun i _ _ => by by_cases h : i ∈ st.active <;> simp [h, excessCharge_nonneg])
              have hstep3 : (∑ i ∈ st.active, if hi : i ∈ st.active then
                  excessCharge pauliEta0 a (out.zNew (eA ⟨i, hi⟩))
                    (b i * (out.outVerif.replayState ρ).exp_val (singleTestOp (P_pos i))) else 0) =
                  ∑ q : Fin st.active.card, excessCharge pauliEta0 a (out.zNew q)
                    (b (eA.symm q).1 * (out.outVerif.replayState ρ).exp_val (singleTestOp (bun.P_pos q))) := by
                rw [← Finset.sum_coe_sort st.active, ← Equiv.sum_comp eA.symm]
                refine Finset.sum_congr rfl fun q _ => by
                  have hPq : bun.P_pos q = P_pos (eA.symm q).1 := rfl
                  simp [hPq]
              exact (hstep1.le.trans hstep2).trans_eq hstep3
            refine (probExpect_mono μ_tr fun τ₁ => hch_le (AdaptiveBatchProtocol.transcriptOut τ₁)).trans ?_
            have hswap : ∀ {α β : Type} [Fintype α] [Fintype β] (μ : ProbDistribution α) (f : α → β → ℝ),
                probExpect μ (fun x => ∑ q : β, f x q) = ∑ q : β, probExpect μ (fun x => f x q) :=
              fun μ f => by unfold probExpect; simp_rw [Finset.mul_sum]; exact Finset.sum_comm
            rw [hswap]
            calc ∑ q : Fin st.active.card, probExpect μ_tr (fun τ₁ =>
                    excessCharge pauliEta0 a ((AdaptiveBatchProtocol.transcriptOut τ₁).zNew q)
                      (b (eA.symm q).1 * ((AdaptiveBatchProtocol.transcriptOut τ₁).outVerif.replayState ρ).exp_val (singleTestOp (bun.P_pos q))))
                ≤ ∑ _q : Fin st.active.card, (2 : ℝ) ^ (-(100 * (E_end : ℝ))) :=
                  Finset.sum_le_sum fun q _ => (le_add_of_nonneg_left (probEvent_nonneg _ _)).trans (hcw.1 q)
              _ = (st.active.card : ℝ) * (2 : ℝ) ^ (-(100 * (E_end : ℝ))) := by simp
          · -- (c) Well-formedness at `idx + 1` and `missed ⊆ st.active`
            refine forall_transcriptOut_of_proto_eq hsub0_eq
              (fun o => wfState (idx + 4 ^ 0) o.passedState ∧ o.missed ⊆ st.active) fun τ => ?_
            obtain ⟨τ₁, heq⟩ := protoMap_transcriptOut_exists _ _ τ
            rw [heq]
            have hof := pairTransitionProto_out_fields a (pauliScheduleStrength H m₀ a (idx + 1))
              ht_nxt_pos E_end isFinal ha_pos ha_le ha_pow bun
              (fun q => p_pos (eA.symm q).1) (fun q => st.zPrev (eA.symm q).1) τ₁
            refine ⟨⟨fun g => by fin_cases g; exact hof.1,
              fun i hi => by
                have hiA := (Finset.mem_filter.mp hi).1
                simp only [List.get_eq_getElem, List.getElem_cons_zero, hof.2.1]
                simp [bun, PairRetryState.toBundle],
              fun i₁ h₁ i₂ h₂ _ hpos => by simpa using hpos,
              fun i hi => by
                have hiA := (Finset.mem_filter.mp hi).1
                have hpass := (Finset.mem_filter.mp hi).2
                simp only [dite_eq_left hiA] at hpass ⊢
                simpa [eA] using pairTransitionProto_passed_z a (pauliScheduleStrength H m₀ a (idx + 1))
                  ht_nxt_pos E_end isFinal ha_pos ha_le ha_pow bun
                  (fun q => p_pos (eA.symm q).1) (fun q => st.zPrev (eA.symm q).1) τ₁ (eA ⟨i, hiA⟩) hpass⟩, Finset.sdiff_subset⟩
          · -- (d) Per-position wrong vote bound when `isFinal = true` and `E_end = ν`
            intro hfin_t hEν i
            subst hfin_t; subst hEν
            have hlast : idx + 1 = H := by have := hfin_iff.mp rfl; omega
            have hphi_eq : pauliScheduleStrength H m₀ a (idx + 1) = pauliC1 * a := by
              unfold pauliScheduleStrength; rw [ite_eq_right (by omega)]
            simp only [pow_zero, Nat.cast_one, one_mul]
            rw [probEvent_eq_of_proto_eq hsub0_eq (AdaptiveBatchProtocol.iidSupply ρ) (fun o => o.voteSign i = some (decide (b i < 0))),
              protoMap_probEvent_out (E := fun o : PairRetryOut n m₀ => o.voteSign i = some (decide (b i < 0)))]
            by_cases hiA : i ∈ st.active
            · simp only [dite_eq_left hiA]
              have hwr := hcw.2 (fun q => hpilot (eA.symm q).1) rfl hphi_eq (eA ⟨i, hiA⟩)
              dsimp only at hwr
              have hPe : bun.P_pos (eA ⟨i, hiA⟩) = P_pos i := by simp [bun, PairRetryState.toBundle, eA]
              have hdec_eq : decide (b i < 0) = decide (ρ.exp_val (singleTestOp (bun.P_pos (eA ⟨i, hiA⟩))) < 0) := by
                simp only [b, hPe]
              exact (probEvent_mono _ fun τ h => by rwa [← hdec_eq]).trans hwr
            · simp only [dite_eq_right hiA]
              have h0 : probEvent (AdaptiveBatchProtocol.transcriptLaw
                    (pairTransitionProto a (pauliScheduleStrength H m₀ a (idx + 1)) ht_nxt_pos ν true ha_pos ha_le ha_pow bun
                      (fun q => p_pos (eA.symm q).1) (fun q => st.zPrev (eA.symm q).1))
                    (AdaptiveBatchProtocol.iidSupply ρ))
                  (fun _ => none = some (decide (b i < 0))) = 0 := by
                refine Finset.sum_eq_zero fun _ hτ => ?_
                exact False.elim (by simpa using (Finset.mem_filter.mp hτ).2)
              rw [h0]; positivity
        · -- Empty active set
          have hemp : st.active = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
          have hsub0_eq := pairRetrySubProto_zero_neg_ne P_pos R a ha_pos ha_le ha_pow hm₀ p_pos idx isFinal E_end st hne
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [probExpect_eq_of_proto_eq hsub0_eq (AdaptiveBatchProtocol.iidSupply ρ) (fun o => (o.missed.card : ℝ)),
              halt_probExpect (f := fun o : PairRetryOut n m₀ => (o.missed.card : ℝ))]
            simp only [hemp, Finset.card_empty, Nat.cast_zero, mul_zero, zero_add, pow_zero, Nat.cast_one,
              one_mul, chargeOf, Finset.sum_empty]
            split_ifs <;> [dsimp only [τ_thr]; exact le_rfl]; positivity
          · rw [probExpect_eq_of_proto_eq hsub0_eq (AdaptiveBatchProtocol.iidSupply ρ) (fun o => chargeOf o.passedState),
              halt_probExpect (f := fun o : PairRetryOut n m₀ => chargeOf o.passedState)]
            simp only [hemp, Finset.card_empty, Nat.cast_zero, mul_zero, pow_zero, Nat.cast_one,
              chargeOf, Finset.sum_empty, zero_mul]; exact le_rfl
          · refine forall_transcriptOut_of_proto_eq hsub0_eq (fun o => wfState (idx + 4 ^ 0) o.passedState ∧ o.missed ⊆ st.active) (fun _ => ?_)
            exact ⟨⟨fun g => Fin.elim0 g, fun _ h => False.elim (Finset.notMem_empty _ h),
              fun _ h => False.elim (Finset.notMem_empty _ h), fun _ h => False.elim (Finset.notMem_empty _ h)⟩, Finset.empty_subset _⟩
          · intro _ _ i
            rw [probEvent_eq_of_proto_eq hsub0_eq (AdaptiveBatchProtocol.iidSupply ρ) (fun o => o.voteSign i = some (decide (b i < 0))),
              probEvent_eq_expect, halt_probExpect (f := fun o : PairRetryOut n m₀ => if o.voteSign i = some (decide (b i < 0)) then (1 : ℝ) else 0)]
            change (if (none : Option Bool) = some (decide (b i < 0)) then (1 : ℝ) else 0) ≤ _
            rw [ite_eq_right (by simp)]; positivity
      | succ r ih =>
        intro idx isFinal E_end st hidx_le hfin_iff hE hwf
        have hwf_restrict : ∀ qIdx (cs : PairRetryState n m₀) (S : Finset (Fin m₀)) (hsub : S ⊆ cs.active),
            wfState qIdx cs → wfState qIdx (cs.restrict S hsub) ∧ chargeOf (cs.restrict S hsub) ≤ chargeOf cs := by
          intro qIdx cs S hsub hqwf
          refine ⟨⟨hqwf.1, fun i hi => hqwf.2.1 i (hsub hi),
            fun i₁ h₁ i₂ h₂ hg hp => hqwf.2.2.1 i₁ (hsub h₁) i₂ (hsub h₂) hg hp,
            fun i hi => hqwf.2.2.2 i (hsub hi)⟩, ?_⟩
          unfold chargeOf
          refine le_trans (le_of_eq ?_)
            (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by by_cases h : i ∈ cs.active <;> simp [h, excessCharge_nonneg]))
          refine Finset.sum_congr rfl fun i hi => ?_
          simp only [PairRetryState.restrict, hi, hsub hi, ↓reduceDIte]
        have hwf_merge : ∀ idx' (st₁ st₂ : PairRetryState n m₀),
            wfState idx' st₁ → wfState idx' st₂ →
            wfState idx' (st₁.merge st₂) ∧ chargeOf (st₁.merge st₂) ≤ chargeOf st₁ + chargeOf st₂ := by
          intro idx' st₁ st₂ hw₁ hw₂
          have hget_l : ∀ (g : Fin st₁.groups.length),
              (st₁.groups ++ st₂.groups).get ⟨g.val, by rw [List.length_append]; omega⟩ = st₁.groups.get g :=
            fun g => List.getElem_append_left g.isLt
          have hget_r : ∀ (g : Fin st₂.groups.length),
              (st₁.groups ++ st₂.groups).get ⟨st₁.groups.length + g.val, by rw [List.length_append]; omega⟩ = st₂.groups.get g :=
            fun g => by simp [List.getElem_append_right]
          have hgrp_l : ∀ (P_pred : (Σ m_g : ℕ, PairVerifCircuit n m_g) → Prop),
              (∀ g, P_pred (st₁.groups.get g)) → (∀ g, P_pred (st₂.groups.get g)) →
              ∀ g : Fin (st₁.groups ++ st₂.groups).length, P_pred ((st₁.groups ++ st₂.groups).get g) := by
            intro P_pred h1 h2 g
            by_cases hlt : g.val < st₁.groups.length
            · have heq : (st₁.groups ++ st₂.groups).get g = st₁.groups.get ⟨g.val, hlt⟩ := List.getElem_append_left hlt
              rw [heq]; exact h1 ⟨g.val, hlt⟩
            · have hge : st₁.groups.length ≤ g.val := Nat.le_of_not_lt hlt
              have hlt2 : g.val - st₁.groups.length < st₂.groups.length := by
                have hg := g.isLt
                have hlen := List.length_append (as := st₁.groups) (bs := st₂.groups)
                omega
              have heq : (st₁.groups ++ st₂.groups).get g = st₂.groups.get ⟨g.val - st₁.groups.length, hlt2⟩ := by
                simp only [List.get_eq_getElem]; exact List.getElem_append_right hge
              rw [heq]; exact h2 ⟨g.val - st₁.groups.length, hlt2⟩
          have hcast_eq : ∀ {α : Type} {f : α → ℕ} {g : ∀ x, Fin (f x) → PauliString n} {x y : α} (h : x = y) (v : Fin (f y)),
              g x (h ▸ v) = g y v := fun h v => by cases h; rfl
          refine ⟨⟨hgrp_l (fun s => s.2.u = pauliScheduleStrength H m₀ a idx') hw₁.1 hw₂.1,
            fun i hi => by
              dsimp only [PairRetryState.merge]
              by_cases h1 : i ∈ st₁.active
              · rw [dite_eq_left h1]
                exact (hcast_eq (f := Sigma.fst) (g := fun s p => s.2.P_pos p) (hget_l (st₁.assign i h1).1) (st₁.assign i h1).2).trans (hw₁.2.1 i h1)
              · rw [dite_eq_right h1]
                have h2 := (Finset.mem_union.mp hi).resolve_left h1
                exact (hcast_eq (f := Sigma.fst) (g := fun s p => s.2.P_pos p) (hget_r (st₂.assign i h2).1) (st₂.assign i h2).2).trans (hw₂.2.1 i h2),
            fun i₁ h₁ i₂ h₂ hg hpos => by
              have hcast_val : ∀ {α : Type} {f : α → ℕ} {x y : α} (h : x = y) (v : Fin (f y)), (h ▸ v).val = v.val :=
                fun h v => by cases h; rfl
              have hcast_val_fwd : ∀ {α : Type} {f : α → ℕ} {x y : α} (h : x = y) (v : Fin (f x)), (h ▸ v).val = v.val :=
                fun h v => by cases h; rfl
              by_cases ha₁ : i₁ ∈ st₁.active <;> by_cases ha₂ : i₂ ∈ st₁.active
              · have hg1 : (st₁.assign i₁ ha₁).1 = (st₁.assign i₂ ha₂).1 := by
                  have hv := congrArg Fin.val hg
                  dsimp only [PairRetryState.merge] at hv; rw [dite_eq_left ha₁, dite_eq_left ha₂] at hv
                  exact Fin.ext hv
                have hpv : ((st₁.assign i₁ ha₁).2).val = ((st₁.assign i₂ ha₂).2).val := by
                  have h1v := congrArg Fin.val hpos
                  rw [hcast_val_fwd (f := fun g => ((st₁.merge st₂).groups.get g).1) hg] at h1v
                  have hl1 : ((st₁.merge st₂).assign i₁ h₁).2.val = (st₁.assign i₁ ha₁).2.val := by
                    dsimp only [PairRetryState.merge]; rw [dite_eq_left ha₁]; exact hcast_val (f := Sigma.fst) (hget_l _) _
                  have hl2 : ((st₁.merge st₂).assign i₂ h₂).2.val = (st₁.assign i₂ ha₂).2.val := by
                    dsimp only [PairRetryState.merge]; rw [dite_eq_left ha₂]; exact hcast_val (f := Sigma.fst) (hget_l _) _
                  omega
                exact hw₁.2.2.1 i₁ ha₁ i₂ ha₂ hg1 (Fin.ext (by rw [hcast_val_fwd (f := fun g => (st₁.groups.get g).1) hg1]; exact hpv))
              · exfalso
                have hv := congrArg Fin.val hg
                dsimp only [PairRetryState.merge] at hv; rw [dite_eq_left ha₁, dite_eq_right ha₂] at hv
                have hlt := (st₁.assign i₁ ha₁).1.isLt; dsimp at hv; omega
              · exfalso
                have hv := congrArg Fin.val hg
                dsimp only [PairRetryState.merge] at hv; rw [dite_eq_right ha₁, dite_eq_left ha₂] at hv
                have hlt := (st₁.assign i₂ ha₂).1.isLt; dsimp at hv; omega
              · have hb₁ := (Finset.mem_union.mp h₁).resolve_left ha₁
                have hb₂ := (Finset.mem_union.mp h₂).resolve_left ha₂
                have hg2 : (st₂.assign i₁ hb₁).1 = (st₂.assign i₂ hb₂).1 := by
                  have hv := congrArg Fin.val hg
                  dsimp only [PairRetryState.merge] at hv; rw [dite_eq_right ha₁, dite_eq_right ha₂] at hv
                  exact Fin.ext (by dsimp at hv; omega)
                have hpv : ((st₂.assign i₁ hb₁).2).val = ((st₂.assign i₂ hb₂).2).val := by
                  have h1v := congrArg Fin.val hpos
                  rw [hcast_val_fwd (f := fun g => ((st₁.merge st₂).groups.get g).1) hg] at h1v
                  have hr1 : ((st₁.merge st₂).assign i₁ h₁).2.val = (st₂.assign i₁ hb₁).2.val := by
                    dsimp only [PairRetryState.merge]; rw [dite_eq_right ha₁]; exact hcast_val (f := Sigma.fst) (hget_r _) _
                  have hr2 : ((st₁.merge st₂).assign i₂ h₂).2.val = (st₂.assign i₂ hb₂).2.val := by
                    dsimp only [PairRetryState.merge]; rw [dite_eq_right ha₂]; exact hcast_val (f := Sigma.fst) (hget_r _) _
                  omega
                exact hw₂.2.2.1 i₁ hb₁ i₂ hb₂ hg2 (Fin.ext (by rw [hcast_val_fwd (f := fun g => (st₂.groups.get g).1) hg2]; exact hpv)),
            fun i hi => by
              dsimp only [PairRetryState.merge]; split_ifs with h1
              · exact hw₁.2.2.2 i h1
              · exact hw₂.2.2.2 i ((Finset.mem_union.mp hi).resolve_left h1)⟩, ?_⟩
          unfold chargeOf
          calc ∑ i ∈ st₁.active ∪ st₂.active, _
              = (∑ i ∈ st₁.active, if hi : i ∈ st₁.active ∪ st₂.active then
                    excessCharge pauliEta0 a ((st₁.merge st₂).zPrev i)
                      (b i * (((st₁.merge st₂).groups.get ((st₁.merge st₂).assign i hi).1).2.replayState ρ).exp_val (singleTestOp (P_pos i))) else 0) +
                (∑ i ∈ st₂.active \ st₁.active, if hi : i ∈ st₁.active ∪ st₂.active then
                    excessCharge pauliEta0 a ((st₁.merge st₂).zPrev i)
                      (b i * (((st₁.merge st₂).groups.get ((st₁.merge st₂).assign i hi).1).2.replayState ρ).exp_val (singleTestOp (P_pos i))) else 0) := by
                rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_self_eq_union]; rfl
            _ ≤ (∑ i ∈ st₁.active, if hi : i ∈ st₁.active then
                    excessCharge pauliEta0 a (st₁.zPrev i) (b i * ((st₁.groups.get (st₁.assign i hi).1).2.replayState ρ).exp_val (singleTestOp (P_pos i))) else 0) +
                (∑ i ∈ st₂.active, if hi : i ∈ st₂.active then
                    excessCharge pauliEta0 a (st₂.zPrev i) (b i * ((st₂.groups.get (st₂.assign i hi).1).2.replayState ρ).exp_val (singleTestOp (P_pos i))) else 0) := by
                refine add_le_add (le_of_eq (Finset.sum_congr rfl fun i hi => ?_)) ?_
                · have hiu : i ∈ st₁.active ∪ st₂.active := Finset.mem_union_left _ hi
                  rw [dite_eq_left hiu, dite_eq_left hi]
                  dsimp only [PairRetryState.merge]; rw [ite_eq_left hi, dite_eq_left hi]
                  exact congrArg (fun s : Σ m_g : ℕ, PairVerifCircuit n m_g =>
                    excessCharge pauliEta0 a (st₁.zPrev i) (b i * (s.2.replayState ρ).exp_val (singleTestOp (P_pos i))))
                    (hget_l (st₁.assign i hi).1)
                · refine le_trans (le_of_eq (Finset.sum_congr rfl fun i hi => ?_))
                    (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun i _ _ => by by_cases h : i ∈ st₂.active <;> simp [h, excessCharge_nonneg]))
                  have hi2 := (Finset.mem_sdiff.mp hi).1
                  have hnot1 := (Finset.mem_sdiff.mp hi).2
                  have hiu : i ∈ st₁.active ∪ st₂.active := Finset.mem_union_right _ hi2
                  rw [dite_eq_left hiu, dite_eq_left hi2]
                  dsimp only [PairRetryState.merge]; rw [ite_eq_right hnot1, dite_eq_right hnot1]
                  exact congrArg (fun s : Σ m_g : ℕ, PairVerifCircuit n m_g =>
                    excessCharge pauliEta0 a (st₂.zPrev i) (b i * (s.2.replayState ρ).exp_val (singleTestOp (P_pos i))))
                    (hget_r (st₂.assign i hi2).1)
        have hquarter := pairRetryQuarter_bounds (pairRetrySubProto P_pos R a ha_pos ha_le ha_pow hm₀ p_pos r)
          ρ wfState chargeOf (fun o i => o.voteSign i = some (decide (b i < 0))) H r ν τ_thr (6 * Real.exp (-128 * (ν : ℝ)))
          (by dsimp only [τ_thr]; positivity) (by positivity)
          (fun cs hemp => by unfold chargeOf; simp [hemp])
          (fun idx' zP => ⟨fun g => Fin.elim0 g, fun _ h => False.elim (Finset.notMem_empty _ h),
            fun _ h => False.elim (Finset.notMem_empty _ h), fun _ h => False.elim (Finset.notMem_empty _ h)⟩)
          (fun o i hnone hwr => by rw [hnone] at hwr; cases hwr)
          (fun o₁ o₂ i hwr => by
            dsimp only at hwr
            cases hv : o₁.voteSign i with
            | some v => rw [hv] at hwr; exact Or.inl hwr
            | none => rw [hv] at hwr; exact Or.inr ⟨by simp, hwr⟩)
          hwf_restrict hwf_merge (pairRetrySubProto_active_subset P_pos R a ha_pos ha_le ha_pow hm₀ p_pos r) ih
        exact pairRetryFourQuarters_bounds
          (pairRetryQuarter (pairRetrySubProto P_pos R a ha_pos ha_le ha_pow hm₀ p_pos r))
          ρ wfState chargeOf (fun o i => o.voteSign i = some (decide (b i < 0))) H r ν τ_thr (6 * Real.exp (-128 * (ν : ℝ)))
          (by dsimp only [τ_thr]; positivity) (by positivity)
          (fun cs => Finset.sum_nonneg fun i hi => by simp [hi, excessCharge_nonneg])
          (fun o₁ o₂ i heq => by rw [heq])
          (fun qIdx qFin qE curSt τq => by
            by_cases hne : curSt.active.Nonempty
            · refine forall_transcriptOut_of_proto_eq (pairRetryQuarter_pos _ qIdx qFin qE curSt hne)
                (fun o => o.passedState.active ⊆ curSt.active) (fun τ' => ?_) τq
              obtain ⟨τ₁, τ₂, heq⟩ := protoBind_transcriptOut_exists _ _ τ'
              obtain ⟨τ₂', heq2⟩ := protoMap_transcriptOut_exists _ _ τ₂
              rw [heq, heq2]
              refine Finset.union_subset (pairRetrySubProto_active_subset P_pos R a ha_pos ha_le ha_pow hm₀ p_pos r qIdx qFin qE curSt τ₁) ?_
              refine (pairRetrySubProto_active_subset P_pos R a ha_pos ha_le ha_pow hm₀ p_pos r qIdx qFin qE _ τ₂').trans ?_
              split_ifs with hs; · exact hs
              · exact Finset.empty_subset _
            · refine forall_transcriptOut_of_proto_eq (pairRetryQuarter_neg _ qIdx qFin qE curSt hne)
                (fun o => o.passedState.active ⊆ curSt.active) (fun _ => Finset.empty_subset _) τq)
          hquarter idx isFinal E_end st hidx_le hfin_iff hE hwf
    -- Initial cold-start comparison charge tail (`bell_comparison_charge_tail` + `pairColdStartCircuit_replay_bias`)!
    have hC₀_tail : ∀ i : Fin m₀,
        let μ₀ := AdaptiveBatchProtocol.outputLaw (protoRepeat (pauliV a ν) C₀.bellCompareProto) (AdaptiveBatchProtocol.iidSupply ρ)
        let z₀ := fun xs : Fin (pauliV a ν) → (Fin n → Qubit × Qubit) =>
          (pauliV a ν : ℝ)⁻¹ * ∑ s' : Fin (pauliV a ν), bellPauliSign (P_pos i) (xs s') / 4
        let D₀ := fun xs => excessCharge pauliEta0 a (z₀ xs) (b i * (C₀.replayState ρ).exp_val (singleTestOp (P_pos i)))
        probEvent μ₀ (fun xs => 0 < D₀ xs) + probExpect μ₀ D₀ ≤ (2 : ℝ) ^ (-(100 * (ν : ℝ))) := fun i => by
      have hsw : AdaptiveBatchProtocol.outputLaw (protoRepeat (pauliV a ν) C₀.bellCompareProto) (AdaptiveBatchProtocol.iidSupply ρ) =
          probProdPi fun _ : Fin (pauliV a ν) => (bellPOVM n).measure (ρ ⊗ᴹ C₀.replayState ρ) := by
        rw [protoRepeat_outputLaw]
        refine congrArg probProdPi (funext fun _ => ?_)
        rw [C₀.bellCompareProto_outputLaw, bellPOVM_measure_swap]
      rw [hsw]
      exact (bell_comparison_charge_tail ρ (C₀.replayState ρ) (P_pos i) pauliEta0_pos pauliC1_pos pauliC1_le
        ha_pos (by omega) (le_max_left 1 _) (hpb.2.2.2.2.2.2 ν (by omega)).1).2.2
    have hinit_zero_pass : ∀ (bellOuts : Fin (pauliV a ν) → (Fin n → Qubit × Qubit)) (i : Fin m₀),
        let z_i := (pauliV a ν : ℝ)⁻¹ * ∑ s' : Fin (pauliV a ν), bellPauliSign (P_pos i) (bellOuts s') / 4
        excessCharge pauliEta0 a z_i (b i * (C₀.replayState ρ).exp_val (singleTestOp (P_pos i))) = 0 →
        p_pos i / 2 ≤ |z_i| := by
      intro bellOuts i z_i hD0
      have hz_err : |z_i - b i * (C₀.replayState ρ).exp_val (singleTestOp (P_pos i))| ≤ pauliEta0 * a ^ 2 := by
        have h := abs_sub_le_of_excessCharge (z := z_i) (target := b i * (C₀.replayState ρ).exp_val (singleTestOp (P_pos i))) pauliEta0_pos ha_pos
        rwa [hD0, add_zero, Real.sqrt_one, mul_one] at h
      have hcb := pairColdStartCircuit_replay_bias P_pos H a hH1 hm₀ ha_pos ρ i
      have hpil := hpilot i
      have hb2_ge : (b i) ^ 2 ≥ p_pos i - pauliEta0 * a ^ 2 := by linarith [(abs_sub_le_iff.mp hpil.1).1]
      have hdiff_m : |b i * (C₀.replayState ρ).exp_val (singleTestOp (P_pos i)) - (b i) ^ 2| ≤ 2 * pauliC1 ^ 2 * (b i) ^ 2 := by
        rw [show b i * (C₀.replayState ρ).exp_val (singleTestOp (P_pos i)) - (b i) ^ 2 =
          b i * ((C₀.replayState ρ).exp_val (singleTestOp (P_pos i)) - b i) by ring, abs_mul]
        have h1 := mul_le_mul_of_nonneg_left hcb (abs_nonneg (b i))
        have h2 : |b i| * (2 * pauliC1 ^ 2 * |b i|) = 2 * pauliC1 ^ 2 * (b i) ^ 2 := by rw [← mul_assoc, mul_comm |b i| _, mul_assoc, ← sq, sq_abs]
        linarith
      have htri : |z_i - (b i) ^ 2| ≤ pauliEta0 * a ^ 2 + 2 * pauliC1 ^ 2 * (b i) ^ 2 := by
        have h1 : z_i - (b i) ^ 2 = (z_i - b i * (C₀.replayState ρ).exp_val (singleTestOp (P_pos i))) +
            (b i * (C₀.replayState ρ).exp_val (singleTestOp (P_pos i)) - (b i) ^ 2) := by ring
        rw [h1]; linarith [abs_add_le (z_i - b i * (C₀.replayState ρ).exp_val (singleTestOp (P_pos i)))
          (b i * (C₀.replayState ρ).exp_val (singleTestOp (P_pos i)) - (b i) ^ 2)]
      have hz_ge : (b i) ^ 2 - (pauliEta0 * a ^ 2 + 2 * pauliC1 ^ 2 * (b i) ^ 2) ≤ |z_i| := by
        have h1 := (abs_sub_le_iff.mp htri).2
        linarith [le_abs_self z_i]
      have hconst : pauliEta0 ≤ 1 / 128 ∧ pauliC1 ^ 2 ≤ 1 / 128 := by unfold pauliEta0 pauliC1; norm_num
      nlinarith [sq_nonneg a, sq_nonneg (b i), hpil.2]
    have hwf_init : ∀ bellOuts : Fin (pauliV a ν) → (Fin n → Qubit × Qubit),
        let z₀ : Fin m₀ → ℝ := fun i => (pauliV a ν : ℝ)⁻¹ * ∑ s' : Fin (pauliV a ν), bellPauliSign (P_pos i) (bellOuts s') / 4
        wfState 0
          { active := Finset.univ.filter fun i => p_pos i / 2 ≤ |z₀ i|
            groups := [⟨m₀, C₀⟩], assign := fun i _ => ⟨⟨0, by simp⟩, i⟩, zPrev := z₀ } := by
      intro bellOuts z₀
      refine ⟨fun g => by fin_cases g; unfold pauliScheduleStrength; rw [ite_eq_left (show 0 < H by omega)]; simp [C₀, pairColdStartCircuit],
        fun i _ => by simp [C₀, pairColdStartCircuit],
        fun i₁ _ i₂ _ _ hpos => by simpa using hpos,
        fun i hi => (Finset.mem_filter.mp hi).2⟩
    have hR_eq : 0 + 4 ^ R = H := by dsimp only [H, ν]; rw [zero_add, ← pow_mul, mul_comm, pow_mul]; norm_num
    constructor
    · -- Expected misses `≤ Q^{-2} * m₀`!
      rw [probExpect_eq_of_proto_eq hprot_round (AdaptiveBatchProtocol.iidSupply ρ) (fun o => (o.missed.card : ℝ)),
        protoBind_probExpect_out (g := fun o : PairRetryOut n m₀ => (o.missed.card : ℝ))]
      have hinner : ∀ τ₀ : AdaptiveBatchProtocol.Transcript (protoRepeat (pauliV a ν) C₀.bellCompareProto),
          let bellOuts := AdaptiveBatchProtocol.transcriptOut τ₀
          let z₀ : Fin m₀ → ℝ := fun i => (pauliV a ν : ℝ)⁻¹ * ∑ s' : Fin (pauliV a ν), bellPauliSign (P_pos i) (bellOuts s') / 4
          let initActive : Finset (Fin m₀) := Finset.univ.filter fun i => p_pos i / 2 ≤ |z₀ i|
          let initMiss : Finset (Fin m₀) := Finset.univ \ initActive
          let initState : PairRetryState n m₀ :=
            { active := initActive, groups := [⟨m₀, C₀⟩], assign := fun i _ => ⟨⟨0, by simp⟩, i⟩, zPrev := z₀ }
          probExpect (AdaptiveBatchProtocol.transcriptLaw
              (protoMap (fun out : PairRetryOut n m₀ =>
                PairRetryOut.mk out.passedState (initMiss ∪ out.missed) out.voteSign)
                (pairRetrySubProto P_pos R a ha_pos ha_le ha_pow hm₀ p_pos R 0 true ν initState))
              (AdaptiveBatchProtocol.iidSupply ρ))
            (fun τ => ((AdaptiveBatchProtocol.transcriptOut τ).missed.card : ℝ)) ≤
          (∑ i : Fin m₀, if 0 < excessCharge pauliEta0 a (z₀ i) (b i * (C₀.replayState ρ).exp_val (singleTestOp (P_pos i))) then (1 : ℝ) else 0) +
          retryMissCoeff ν * (m₀ : ℝ) +
          (ν : ℝ) * (∑ i : Fin m₀, excessCharge pauliEta0 a (z₀ i) (b i * (C₀.replayState ρ).exp_val (singleTestOp (P_pos i)))) +
          (ν : ℝ) * τ_thr := fun τ₀ => by
        dsimp only
        rw [protoMap_probExpect_out (h := fun o : PairRetryOut n m₀ => (o.missed.card : ℝ))]
        have hpt : ∀ τ₁ : AdaptiveBatchProtocol.Transcript (pairRetrySubProto P_pos R a ha_pos ha_le ha_pow hm₀ p_pos R 0 true ν
              (PairRetryState.mk
                (Finset.univ.filter fun i => p_pos i / 2 ≤ |(pauliV a ν : ℝ)⁻¹ * ∑ s', bellPauliSign (P_pos i) (AdaptiveBatchProtocol.transcriptOut τ₀ s') / 4|)
                [⟨m₀, C₀⟩] (fun i _ => ⟨⟨0, by simp⟩, i⟩)
                (fun i => (pauliV a ν : ℝ)⁻¹ * ∑ s', bellPauliSign (P_pos i) (AdaptiveBatchProtocol.transcriptOut τ₀ s') / 4))),
            ((((Finset.univ \ Finset.univ.filter fun i => p_pos i / 2 ≤ |(pauliV a ν : ℝ)⁻¹ * ∑ s', bellPauliSign (P_pos i) (AdaptiveBatchProtocol.transcriptOut τ₀ s') / 4|) ∪
              (AdaptiveBatchProtocol.transcriptOut τ₁).missed).card : ℕ) : ℝ) ≤
            (∑ i : Fin m₀, if 0 < excessCharge pauliEta0 a ((pauliV a ν : ℝ)⁻¹ * ∑ s', bellPauliSign (P_pos i) (AdaptiveBatchProtocol.transcriptOut τ₀ s') / 4)
              (b i * (C₀.replayState ρ).exp_val (singleTestOp (P_pos i))) then (1 : ℝ) else 0) +
            ((AdaptiveBatchProtocol.transcriptOut τ₁).missed.card : ℝ) := fun τ₁ => by
          have hu := Finset.card_union_le
            (Finset.univ \ Finset.univ.filter fun i => p_pos i / 2 ≤ |(pauliV a ν : ℝ)⁻¹ * ∑ s', bellPauliSign (P_pos i) (AdaptiveBatchProtocol.transcriptOut τ₀ s') / 4|)
            (AdaptiveBatchProtocol.transcriptOut τ₁).missed
          have hsub : Finset.univ \ Finset.univ.filter (fun i => p_pos i / 2 ≤ |(pauliV a ν : ℝ)⁻¹ * ∑ s', bellPauliSign (P_pos i) (AdaptiveBatchProtocol.transcriptOut τ₀ s') / 4|) ⊆
              Finset.univ.filter (fun i => 0 < excessCharge pauliEta0 a ((pauliV a ν : ℝ)⁻¹ * ∑ s', bellPauliSign (P_pos i) (AdaptiveBatchProtocol.transcriptOut τ₀ s') / 4)
                (b i * (C₀.replayState ρ).exp_val (singleTestOp (P_pos i)))) := by
            intro i hi
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            by_contra hle; push Not at hle
            have hD0 := le_antisymm hle (excessCharge_nonneg _ _ _ _)
            exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinit_zero_pass _ i hD0⟩)
          let z₀_τ : Fin m₀ → ℝ := fun i => (pauliV a ν : ℝ)⁻¹ * ∑ s', bellPauliSign (P_pos i) (AdaptiveBatchProtocol.transcriptOut τ₀ s') / 4
          let D₀_τ : Fin m₀ → ℝ := fun i => excessCharge pauliEta0 a (z₀_τ i) (b i * (C₀.replayState ρ).exp_val (singleTestOp (P_pos i)))
          have hcard : (Finset.univ \ Finset.univ.filter fun i : Fin m₀ => p_pos i / 2 ≤ |z₀_τ i|).card ≤
              (Finset.univ.filter fun i : Fin m₀ => 0 < D₀_τ i).card := Finset.card_le_card hsub
          have hsum_c : ((Finset.univ.filter fun i : Fin m₀ => 0 < D₀_τ i).card : ℝ) =
              ∑ i : Fin m₀, if 0 < D₀_τ i then (1 : ℝ) else 0 := by
            rw [Finset.card_filter, Nat.cast_sum]
            refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
          have hnat : ((Finset.univ \ Finset.univ.filter (fun i : Fin m₀ => p_pos i / 2 ≤ |z₀_τ i|) ∪ (AdaptiveBatchProtocol.transcriptOut τ₁).missed).card : ℝ) ≤
              ((Finset.univ.filter fun i : Fin m₀ => 0 < D₀_τ i).card : ℝ) + ((AdaptiveBatchProtocol.transcriptOut τ₁).missed.card : ℝ) := by
            exact_mod_cast hu.trans (Nat.add_le_add_right hcard _)
          linarith
        refine (probExpect_mono _ hpt).trans ?_
        rw [probExpect_add, probExpect_const]
        have hind_R := (hind R 0 true ν _ hR_eq.le (by simp [hR_eq]) (by omega) (hwf_init (AdaptiveBatchProtocol.transcriptOut τ₀))).1
        dsimp only at hind_R
        simp only [↓reduceIte] at hind_R
        have hind_R' : probExpect (AdaptiveBatchProtocol.transcriptLaw (pairRetrySubProto P_pos R a ha_pos ha_le ha_pow hm₀ p_pos R 0 true ν
              (PairRetryState.mk
                (Finset.univ.filter fun i => p_pos i / 2 ≤ |(pauliV a ν : ℝ)⁻¹ * ∑ s', bellPauliSign (P_pos i) (AdaptiveBatchProtocol.transcriptOut τ₀ s') / 4|)
                [⟨m₀, C₀⟩] (fun i _ => ⟨⟨0, by simp⟩, i⟩)
                (fun i => (pauliV a ν : ℝ)⁻¹ * ∑ s', bellPauliSign (P_pos i) (AdaptiveBatchProtocol.transcriptOut τ₀ s') / 4)))
              (AdaptiveBatchProtocol.iidSupply ρ))
            (fun τ => ((AdaptiveBatchProtocol.transcriptOut τ).missed.card : ℝ)) ≤
            retryMissCoeff ν * ((Finset.univ.filter fun i : Fin m₀ => p_pos i / 2 ≤ |(pauliV a ν : ℝ)⁻¹ * ∑ s', bellPauliSign (P_pos i) (AdaptiveBatchProtocol.transcriptOut τ₀ s') / 4|).card : ℝ) +
            (ν : ℝ) * (chargeOf (PairRetryState.mk
              (Finset.univ.filter fun i => p_pos i / 2 ≤ |(pauliV a ν : ℝ)⁻¹ * ∑ s', bellPauliSign (P_pos i) (AdaptiveBatchProtocol.transcriptOut τ₀ s') / 4|)
              [⟨m₀, C₀⟩] (fun i _ => ⟨⟨0, by simp⟩, i⟩)
              (fun i => (pauliV a ν : ℝ)⁻¹ * ∑ s', bellPauliSign (P_pos i) (AdaptiveBatchProtocol.transcriptOut τ₀ s') / 4)) + τ_thr) := hind_R
        have hcard_le : ((Finset.univ.filter fun i : Fin m₀ => p_pos i / 2 ≤ |(pauliV a ν : ℝ)⁻¹ * ∑ s', bellPauliSign (P_pos i) (AdaptiveBatchProtocol.transcriptOut τ₀ s') / 4|).card : ℝ) ≤ (m₀ : ℝ) := by
          exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin m₀)
        have hch_le : chargeOf (PairRetryState.mk
            (Finset.univ.filter fun i => p_pos i / 2 ≤ |(pauliV a ν : ℝ)⁻¹ * ∑ s', bellPauliSign (P_pos i) (AdaptiveBatchProtocol.transcriptOut τ₀ s') / 4|)
            [⟨m₀, C₀⟩]
            (fun i _ => ⟨⟨0, by simp⟩, i⟩)
            (fun i => (pauliV a ν : ℝ)⁻¹ * ∑ s', bellPauliSign (P_pos i) (AdaptiveBatchProtocol.transcriptOut τ₀ s') / 4)) ≤
            ∑ i : Fin m₀, excessCharge pauliEta0 a ((pauliV a ν : ℝ)⁻¹ * ∑ s', bellPauliSign (P_pos i) (AdaptiveBatchProtocol.transcriptOut τ₀ s') / 4)
              (b i * (C₀.replayState ρ).exp_val (singleTestOp (P_pos i))) := by
          unfold chargeOf
          refine le_trans (le_of_eq (Finset.sum_congr rfl fun i hi => by
              rw [dite_eq_left hi]; simp only [List.get_eq_getElem, List.getElem_cons_zero]))
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => excessCharge_nonneg _ _ _ _))
        have hrc_nn : 0 ≤ retryMissCoeff ν := by unfold retryMissCoeff; positivity
        nlinarith [hind_R', hcard_le, hch_le, hrc_nn, show (0 : ℝ) ≤ (ν : ℝ) by positivity]
      refine (probExpect_mono _ hinner).trans ?_
      rw [probExpect_add, probExpect_add, probExpect_add, probExpect_const, probExpect_const, probExpect_smul]
      have hmap_sum : ∀ (f : (Fin (pauliV a ν) → (Fin n → Qubit × Qubit)) → Fin m₀ → ℝ),
          probExpect (AdaptiveBatchProtocol.transcriptLaw (protoRepeat (pauliV a ν) C₀.bellCompareProto) (AdaptiveBatchProtocol.iidSupply ρ))
            (fun τ₀ => ∑ i : Fin m₀, f (AdaptiveBatchProtocol.transcriptOut τ₀) i) =
          ∑ i : Fin m₀, probExpect (AdaptiveBatchProtocol.outputLaw (protoRepeat (pauliV a ν) C₀.bellCompareProto) (AdaptiveBatchProtocol.iidSupply ρ))
            (fun xs => f xs i) := fun f => by
        have h1 : probExpect (AdaptiveBatchProtocol.transcriptLaw (protoRepeat (pauliV a ν) C₀.bellCompareProto) (AdaptiveBatchProtocol.iidSupply ρ))
              (fun τ₀ => ∑ i : Fin m₀, f (AdaptiveBatchProtocol.transcriptOut τ₀) i) =
            ∑ i : Fin m₀, probExpect (AdaptiveBatchProtocol.transcriptLaw (protoRepeat (pauliV a ν) C₀.bellCompareProto) (AdaptiveBatchProtocol.iidSupply ρ))
              (fun τ₀ => f (AdaptiveBatchProtocol.transcriptOut τ₀) i) := by
          unfold probExpect; simp_rw [Finset.mul_sum]; exact Finset.sum_comm
        rw [h1]
        exact Finset.sum_congr rfl fun i _ => probExpect_transcript_eq_output _ _ (fun xs => f xs i)
      rw [hmap_sum (f := fun xs i => if 0 < excessCharge pauliEta0 a ((pauliV a ν : ℝ)⁻¹ * ∑ s' : Fin (pauliV a ν),
              bellPauliSign (P_pos i) (xs s') / 4) (b i * (C₀.replayState ρ).exp_val (singleTestOp (P_pos i))) then (1 : ℝ) else 0),
          hmap_sum (f := fun xs i => excessCharge pauliEta0 a ((pauliV a ν : ℝ)⁻¹ * ∑ s' : Fin (pauliV a ν),
              bellPauliSign (P_pos i) (xs s') / 4) (b i * (C₀.replayState ρ).exp_val (singleTestOp (P_pos i))))]
      let μ₀ := AdaptiveBatchProtocol.outputLaw (protoRepeat (pauliV a ν) C₀.bellCompareProto) (AdaptiveBatchProtocol.iidSupply ρ)
      let D₀_fn : (Fin (pauliV a ν) → (Fin n → Qubit × Qubit)) → Fin m₀ → ℝ := fun xs i =>
        excessCharge pauliEta0 a ((pauliV a ν : ℝ)⁻¹ * ∑ s' : Fin (pauliV a ν), bellPauliSign (P_pos i) (xs s') / 4)
          (b i * (C₀.replayState ρ).exp_val (singleTestOp (P_pos i)))
      have hsum_tail : ∑ i : Fin m₀, probExpect μ₀ (fun xs => if 0 < D₀_fn xs i then (1 : ℝ) else 0) +
          (ν : ℝ) * ∑ i : Fin m₀, probExpect μ₀ (fun xs => D₀_fn xs i) ≤
          (1 + (ν : ℝ)) * (m₀ : ℝ) * (2 : ℝ) ^ (-(100 * (ν : ℤ))) := by
        have hpow1 : (2 : ℝ) ^ (-(100 * (ν : ℝ))) = (2 : ℝ) ^ (-(100 * (ν : ℤ))) := by
          rw [← Real.rpow_intCast]; congr 1; push_cast; ring
        have h1 : ∑ i : Fin m₀, probEvent μ₀ (fun xs => 0 < D₀_fn xs i) ≤
            (m₀ : ℝ) * (2 : ℝ) ^ (-(100 * (ν : ℤ))) := by
          calc ∑ i : Fin m₀, probEvent μ₀ (fun xs => 0 < D₀_fn xs i) ≤ ∑ _i : Fin m₀, (2 : ℝ) ^ (-(100 * (ν : ℤ))) :=
                Finset.sum_le_sum fun i _ => by
                  have := hC₀_tail i; rw [hpow1] at this
                  linarith [probExpect_nonneg μ₀ (fun xs => excessCharge_nonneg pauliEta0 a ((pauliV a ν : ℝ)⁻¹ * ∑ s' : Fin (pauliV a ν), bellPauliSign (P_pos i) (xs s') / 4) (b i * (C₀.replayState ρ).exp_val (singleTestOp (P_pos i))))]
            _ = (m₀ : ℝ) * (2 : ℝ) ^ (-(100 * (ν : ℤ))) := by simp
        have h2 : ∑ i : Fin m₀, probExpect μ₀ (fun xs => D₀_fn xs i) ≤
            (m₀ : ℝ) * (2 : ℝ) ^ (-(100 * (ν : ℤ))) := by
          calc ∑ i : Fin m₀, probExpect μ₀ (fun xs => D₀_fn xs i) ≤ ∑ _i : Fin m₀, (2 : ℝ) ^ (-(100 * (ν : ℤ))) :=
                Finset.sum_le_sum fun i _ => by
                  have := hC₀_tail i; rw [hpow1] at this
                  linarith [probEvent_nonneg μ₀ (fun xs => 0 < D₀_fn xs i)]
            _ = (m₀ : ℝ) * (2 : ℝ) ^ (-(100 * (ν : ℤ))) := by simp
        simp_rw [← probEvent_eq_expect]
        nlinarith [h1, h2, show (0 : ℝ) ≤ (ν : ℝ) by positivity]
      have hfrac := retry_round_miss_frac_le hν4
      have hm₀_nn : (0 : ℝ) ≤ (m₀ : ℝ) := Nat.cast_nonneg m₀
      dsimp only [τ_thr, H]
      nlinarith [hsum_tail, hfrac, hm₀_nn]
    · -- Per-position wrong vote probability `≤ 6 ν exp(-128 ν) ≤ 2^(-100 ν)` via `pair_nocap_wrong_vote_bound`!
      intro i
      rw [probEvent_eq_of_proto_eq hprot_round (AdaptiveBatchProtocol.iidSupply ρ) (fun o => o.voteSign i = some (decide (b i < 0))),
        protoBind_probEvent_out (E := fun o : PairRetryOut n m₀ => o.voteSign i = some (decide (b i < 0)))]
      refine (probExpect_mono _ fun τ₀ => ?_).trans_eq (probExpect_const _ _)
      dsimp only
      rw [protoMap_probEvent_out (E := fun o : PairRetryOut n m₀ => o.voteSign i = some (decide (b i < 0)))]
      have hwr := (hind R 0 true ν _ hR_eq.le (by simp [hR_eq]) (by omega) (hwf_init (AdaptiveBatchProtocol.transcriptOut τ₀))).2.2.2 rfl rfl i
      have hbd := pair_nocap_wrong_vote_bound hν4
      have hrew : (ν : ℝ) * (6 * Real.exp (-128 * (ν : ℝ))) = 6 * (ν : ℝ) * Real.exp (-128 * (ν : ℝ)) := by ring
      rw [hrew] at hwr
      exact hwr.trans hbd

end PairRetryTree

end WUP.PauliTomography
