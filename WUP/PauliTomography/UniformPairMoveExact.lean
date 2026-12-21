import WUP.PauliTomography.UniformPairMove

/-! Correctness of the assignment packets, directory copies and compact row
numbers used in the paired retry controller. All equalities are pointwise on
the actual controller states, including the rejected restriction branch. -/
namespace WUP.PauliTomography.UniformPair.Move
open WUP.Foundations UniformRetry
noncomputable section
set_option maxHeartbeats 1200000
variable {n m : ℕ}

def restrictLane (st : DetPairRetryState n m) (S : Finset (Fin m)) (i : Fin m) (b : Bool) :=
  route (extent st) (if runIncluded S st.active = 0 ∧ i ∈ S then 1 else 0)
    (cell st i b) 0 0

theorem restrictLane_eq (st : DetPairRetryState n m) (S : Finset (Fin m)) (i : Fin m) (b : Bool) :
    restrictLane st S i b = cell (restrictChecked st S) i b := by
  have hk : 8 ≤ extent st := by unfold extent; omega
  unfold restrictLane
  rw [route_spec (c := if runIncluded S st.active = 0 ∧ i ∈ S then 1 else 0) (x := cell st i b) (y := 0) (a := 0)
    hk (by split <;> omega) (cell_bound ..) (by omega) (by omega),
    restrictChecked_eq]
  simp only [runIncluded_eq]
  by_cases h : S ⊆ st.active
  · rw [dite_eq_left h]
    by_cases hi : i ∈ S
    · simp [h,hi,cell,DetPairRetryState.restrict,h hi]
    · simp [h,hi,cell,DetPairRetryState.restrict]
  · simp [h,cell]

def restrictDir (st : DetPairRetryState n m) (S : Finset (Fin m)) :=
  if runIncluded S st.active = 0 then st.groups else []

theorem restrictDir_eq (st : DetPairRetryState n m) (S : Finset (Fin m)) :
    restrictDir st S = (restrictChecked st S).groups ∧
    st.zPrev = (restrictChecked st S).zPrev := by
  rw [restrictChecked_eq,restrictDir]
  simp only [runIncluded_eq]
  split <;> exact ⟨rfl,rfl⟩

def mergeLane (s t : DetPairRetryState n m) (i : Fin m) (b : Bool) :=
  route (extent s + extent t) (if i ∈ s.active then 1 else 0)
    (cell s i b) (cell t i b) (if b then s.groups.length else 0)

private lemma cast_val {F : ℕ → Type*} {x y : Σ k, F k} (h : x = y) (z : Fin y.1) :
    (h ▸ z : Fin x.1).val = z.val := by
  subst x
  rfl

private lemma slot_pos {α : Type} {f : α → ℕ} {p : Prop} [Decidable p]
    (h : p) (x : p → Σ a, Fin (f a)) (y : ¬p → Σ a, Fin (f a)) :
    (dite p x y).2.val = (x h).2.val :=
  congrArg (fun z : Σ a, Fin (f a) => z.2.val) (dite_eq_left h)

private lemma slot_neg {α : Type} {f : α → ℕ} {p : Prop} [Decidable p]
    (h : ¬p) (x : p → Σ a, Fin (f a)) (y : ¬p → Σ a, Fin (f a)) :
    (dite p x y).2.val = (y h).2.val :=
  congrArg (fun z : Σ a, Fin (f a) => z.2.val) (dite_eq_right h)

theorem mergeLane_eq (s t : DetPairRetryState n m) (i : Fin m) (hi : i ∈ (s.merge t).active)
    (b : Bool) : mergeLane s t i b = cell (s.merge t) i b := by
  have hk : 8 ≤ extent s + extent t := by unfold extent; omega
  have hx := cell_bound s i b
  have hy := cell_bound t i b
  have ha : s.groups.length ≤ extent s := by unfold extent; omega
  unfold mergeLane
  rw [route_spec (c := if i ∈ s.active then 1 else 0) (x := cell s i b) (y := cell t i b) (a := if b then s.groups.length else 0)
    hk (by split <;> omega) (by omega) (by omega) (by split <;> omega)]
  by_cases h : i ∈ s.active
  · cases b <;> simp [cell,DetPairRetryState.merge,h]
    rw [slot_pos h]
    have he : (s.groups ++ t.groups).get
        ⟨(s.assign i h).1.val, by rw [List.length_append]; omega⟩ =
        s.groups.get (s.assign i h).1 := List.getElem_append_left (s.assign i h).1.isLt
    exact (cast_val he (s.assign i h).2).symm
  · have ht := (Finset.mem_union.mp hi).resolve_left h
    cases b <;> simp [cell,DetPairRetryState.merge,h,ht,Nat.add_comm]
    rw [slot_neg h]
    have he : (s.groups ++ t.groups).get
        ⟨s.groups.length + (t.assign i ht).1.val, by rw [List.length_append]; omega⟩ =
        t.groups.get (t.assign i ht).1 := by simp [List.getElem_append_right]
    exact (cast_val he (t.assign i ht).2).symm

def tallySource (s t : DetPairRetryState n m) (i : Fin m) :=
  route (extent s + extent t) (if i ∈ s.active then 1 else 0) 1 0 0

lemma tallySource_eq (s t : DetPairRetryState n m) (i : Fin m) :
    (if tallySource s t i ≠ 0 then s.zPrev i else t.zPrev i) = (s.merge t).zPrev i := by
  have hk : 8 ≤ extent s + extent t := by unfold extent; omega
  unfold tallySource
  rw [route_spec (c := if i ∈ s.active then 1 else 0) (x := 1) (y := 0) (a := 0)
    hk (by split <;> omega) (by omega) (by omega) (by omega)]
  by_cases hi : i ∈ s.active <;> simp [hi,DetPairRetryState.merge]

def mergeMask (s t : DetPairRetryState n m) (i : Fin m) :=
  route (extent s + extent t) (if i ∈ s.active then 1 else 0) 1 (if i ∈ t.active then 1 else 0) 0

theorem mergeMask_eq (s t : DetPairRetryState n m) (i : Fin m) :
    mergeMask s t i = if i ∈ (s.merge t).active then 1 else 0 := by
  have hk : 8 ≤ extent s + extent t := by unfold extent; omega
  unfold mergeMask
  rw [route_spec (c := if i ∈ s.active then 1 else 0) (x := 1) (y := if i ∈ t.active then 1 else 0) (a := 0)
    hk (by split <;> omega) (by omega) (by split <;> omega) (by omega)]
  by_cases h : i ∈ s.active <;> simp [h,DetPairRetryState.merge]

/-- Two forward scans write to disjoint segments of the new directory. -/
theorem dirLeft (s t : DetPairRetryState n m) (j : Fin s.groups.length) :
    (s.merge t).groups[route (extent s + extent t) 1 j.val 0 0]? = s.groups[j.val]? := by
  have hk : 8 ≤ extent s + extent t := by unfold extent; omega
  have hx : j.val ≤ extent s + extent t := by unfold extent; omega
  rw [route_spec (c := 1) (x := j.val) (y := 0) (a := 0)
    hk (by omega) hx (by omega) (by omega), ite_eq_left (by decide)]
  change (s.groups ++ t.groups)[j.val]? = _
  rw [List.getElem?_append_left j.isLt]

theorem dirRight (s t : DetPairRetryState n m) (j : Fin t.groups.length) :
    (s.merge t).groups[route (extent s + extent t) 0 0 j.val s.groups.length]? = t.groups[j.val]? := by
  have hk : 8 ≤ extent s + extent t := by unfold extent; omega
  have hx : j.val ≤ extent s + extent t := by unfold extent; omega
  have hg : s.groups.length ≤ extent s + extent t := by unfold extent; omega
  rw [route_spec (c := 0) (x := 0) (y := j.val) (a := s.groups.length)
    hk (by omega) (by omega) hx hg, ite_eq_right (by decide)]
  change (s.groups ++ t.groups)[j.val + s.groups.length]? = _
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel]

def baseLane (s : DetPairRetryState n m) (i : Fin m) (b : Bool) :=
  route (extent s) (if i ∈ s.active then 1 else 0) (cell s i b) 0 0

lemma baseLane_eq (s : DetPairRetryState n m) (i : Fin m) (hi : i ∈ s.active) (b : Bool) :
    baseLane s i b = cell s i b := by
  have hk : 8 ≤ extent s := by unfold extent; omega
  unfold baseLane
  rw [route_spec (c := if i ∈ s.active then 1 else 0) (x := cell s i b) (y := 0) (a := 0)
    hk (by split <;> omega) (cell_bound ..) (by omega) (by omega)]
  simp [hi]

/-- Scattering the two original assignment lanes into the physical-order
rank gives exactly the group and local row seen by the transition. -/
theorem bundle_eq (s : DetPairRetryState n m) (P : Fin m → PauliString n) (e : ℕ)
    (hne : s.active.Nonempty)
    (hu : ∀ g : Fin s.groups.length, (s.groups.get g).2.uExp = e)
    (hp : ∀ i (hi : i ∈ s.active),
      (s.groups.get (s.assign i hi).1).2.P_pos (s.assign i hi).2 = P i)
    (hinj : ∀ i₁ (h₁ : i₁ ∈ s.active) i₂ (h₂ : i₂ ∈ s.active)
      (hg : (s.assign i₁ h₁).1 = (s.assign i₂ h₂).1),
      hg ▸ (s.assign i₁ h₁).2 = (s.assign i₂ h₂).2 → i₁ = i₂)
    (q : Fin s.active.card) :
    let db := s.toBundle P e hne hu hp hinj
    let i := s.active.pauliActiveOrder.symm q
    rank s i.val = q.val ∧ baseLane s i.val true = (db.grp q).val ∧
      baseLane s i.val false = (db.posInGrp q).val ∧ db.P_pos q = P i.val := by
  intro db i
  rw [rank_spec _ _ i.property,baseLane_eq _ _ i.property,baseLane_eq _ _ i.property]
  refine ⟨by simp [i],?_,?_,rfl⟩ <;> simp only [cell,i.property,↓reduceDIte] <;> rfl

def newLane (s : DetPairRetryState n m) (o : DetPairTransitionOut n s.active.card)
    (i : Fin m) (grp : Bool) :=
  route (extent s) (runPass s.active o.passed i) (if grp then 0 else rank s i) 0 0

lemma newLane_eq (s : DetPairRetryState n m) (o : DetPairTransitionOut n s.active.card)
    (i : Fin m) (hi : i ∈ passed (S:=s.active) (flagUpdate s.active o).passed) :
    newLane s o i true = 0 ∧
    newLane s o i false =
      (s.active.pauliActiveOrder ⟨i,(Finset.mem_filter.mp hi).1⟩).val := by
  have ha : i ∈ s.active := (Finset.mem_filter.mp hi).1
  have hpass : runPass s.active o.passed i = 1 := by
    rw [flagUpdate_eq] at hi
    rw [(runPass_spec ..).1,ite_eq_left hi]
  have hk : 8 ≤ extent s := by unfold extent; omega
  have hm : s.active.card ≤ m := s.active.card_le_univ.trans_eq (Fintype.card_fin _)
  have hr : rank s i ≤ extent s := by
    rw [rank_spec _ _ ha]; unfold extent; omega
  have hh (b : Bool) := route_spec (x:=if b then 0 else rank s i) (c:=1) (y:=0) (a:=0)
    hk (by omega) (by split <;> omega) (by omega) (by omega)
  unfold newLane
  rw [hpass,hh true,hh false]
  simp [rank_spec _ _ ha]

end
end WUP.PauliTomography.UniformPair.Move
