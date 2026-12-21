import WUP.PauliTomography.StructuralMain1Bridge

/-! Reachable retry states, including the dependent assignment into concatenated lists. -/
namespace WUP.PauliTomography.UniformGroups
open WUP.Foundations WUP.WeakMeasurement AdaptiveBatchProtocol
variable {n M R a k idx G : ℕ} {P : Fin M → PauliString n}
  {Good : ∀ m, DetPauliSavedCircuit n m → Prop} {Z : RatPair → Prop}

def strength (R M a idx : ℕ) := pauliScheduleStrengthExp ((2^R)^2) M a idx

def Valid (P : Fin M → PauliString n) (R a k idx : ℕ) (s : DetRetryTreeState n M) : Prop :=
  (∀ g : Fin s.groups.length, (s.groups.get g).2.uExp = strength R M a idx) ∧
  (∀ g : Fin s.groups.length, (s.groups.get g).2.k = k) ∧
  (∀ i (hi : i ∈ s.active), (s.groups.get (s.assign i hi).1).2.P_pos (s.assign i hi).2 = P i) ∧
  (∀ i (hi : i ∈ s.active) j (hj : j ∈ s.active) (hg : (s.assign i hi).1 = (s.assign j hj).1),
    hg ▸ (s.assign i hi).2 = (s.assign j hj).2 → i = j)

structure Inv (P : Fin M → PauliString n) (R a k idx G : ℕ)
    (Good : ∀ m, DetPauliSavedCircuit n m → Prop) (Z : RatPair → Prop)
    (s : DetRetryTreeState n M) : Prop where
  valid : Valid P R a k idx s
  len : s.groups.length ≤ G
  size : ∀ g : Fin s.groups.length, (s.groups.get g).1 ≤ M
  good : ∀ g : Fin s.groups.length, Good _ (s.groups.get g).2
  z : ∀ i ∈ s.active, Z (s.zPrevRat i)

variable {s t : DetRetryTreeState n M}

theorem Inv.restrict (h : Inv P R a k idx G Good Z s) (S : Finset (Fin M)) (hs : S ⊆ s.active) :
    Inv P R a k idx G Good Z (s.restrict S hs) :=
  ⟨⟨h.valid.1,h.valid.2.1,fun i hi => h.valid.2.2.1 i (hs hi),
     fun i hi j hj => h.valid.2.2.2 i (hs hi) j (hs hj)⟩,h.len,h.size,h.good,
     fun i hi => h.z i (hs hi)⟩

theorem empty (z : Fin M → RatPair) :
    Inv P R a k idx G Good Z
    { active := ∅, groups := [], hgrp_pos := fun g => Fin.elim0 g,
      assign := fun _ h => (Finset.notMem_empty _ h).elim, zPrevRat := z } := by
  constructor
  · simp [Valid]
  · simp
  · exact fun g => Fin.elim0 g
  · exact fun g => Fin.elim0 g
  · simp

private lemma transported {x y : Σ m, DetPauliSavedCircuit n m} (h : x = y) (v : Fin y.1) :
    (h ▸ v : Fin x.1).val = v.val ∧ x.2.P_pos (h ▸ v) = y.2.P_pos v := by
  cases h; exact ⟨rfl,rfl⟩

def address (s : DetRetryTreeState n M) (i : Fin M) (h : i ∈ s.active) : ℕ × ℕ :=
  ((s.assign i h).1.val,(s.assign i h).2.val)

lemma address_inj (hs : Valid P R a k idx s) {i j : Fin M} {hi : i ∈ s.active} {hj : j ∈ s.active}
    (h : address s i hi = address s j hj) : i = j := by
  have hg : (s.assign i hi).1 = (s.assign j hj).1 := Fin.ext (congrArg Prod.fst h)
  apply hs.2.2.2 i hi j hj hg
  have castval : ∀ {x y : Fin s.groups.length} (e : x = y) (v : Fin (s.groups.get x).1),
      (e ▸ v : Fin (s.groups.get y).1).val = v.val := by
    intro x y e v; cases e; rfl
  exact Fin.ext ((castval hg _).trans (congrArg Prod.snd h))

theorem merge_left (s t : DetRetryTreeState n M) (i : Fin M)
    (h : i ∈ (s.merge t).active) (hi : i ∈ s.active) :
    let hj := hi
    address (s.merge t) i h = ((s.assign i hj).1.val,(s.assign i hj).2.val) ∧
    ((s.merge t).groups.get ((s.merge t).assign i h).1).2.P_pos ((s.merge t).assign i h).2 =
      (s.groups.get (s.assign i hj).1).2.P_pos (s.assign i hj).2 := by
  intro hj
  dsimp only [address,DetRetryTreeState.merge]
  rw [dite_eq_left hi]
  have e : (s.groups ++ t.groups).get ⟨(s.assign i hj).1.val,
      by rw [List.length_append]; omega⟩ = s.groups.get (s.assign i hj).1 :=
    List.getElem_append_left (s.assign i hj).1.isLt
  have htr := transported e (s.assign i hj).2
  exact ⟨Prod.ext rfl htr.1,htr.2⟩

theorem merge_right (s t : DetRetryTreeState n M) (i : Fin M)
    (h : i ∈ (s.merge t).active) (hi : i ∉ s.active) :
    let hj := (Finset.mem_union.mp h).resolve_left hi
    address (s.merge t) i h = (s.groups.length + (t.assign i hj).1.val,(t.assign i hj).2.val) ∧
    ((s.merge t).groups.get ((s.merge t).assign i h).1).2.P_pos ((s.merge t).assign i h).2 =
      (t.groups.get (t.assign i hj).1).2.P_pos (t.assign i hj).2 := by
  intro hj
  dsimp only [address,DetRetryTreeState.merge]
  rw [dite_eq_right hi]
  have e : (s.groups ++ t.groups).get ⟨s.groups.length + (t.assign i hj).1.val,
      by rw [List.length_append]; omega⟩ = t.groups.get (t.assign i hj).1 :=
    by simp [List.getElem_append_right]
  have htr := transported e (t.assign i hj).2
  exact ⟨Prod.ext rfl htr.1,htr.2⟩


lemma merge_inj (hs : Valid P R a k idx s) (ht : Valid P R a k idx t)
    (i j : Fin M) (hi : i ∈ (s.merge t).active) (hj : j ∈ (s.merge t).active)
    (h : address (s.merge t) i hi = address (s.merge t) j hj) : i = j := by
  by_cases h1 : i ∈ s.active <;> by_cases h2 : j ∈ s.active
  · rw [(merge_left s t i hi h1).1,(merge_left s t j hj h2).1] at h
    simp only [Prod.mk.injEq] at h
    exact address_inj hs (hi := h1) (hj := h2) (Prod.ext h.1 h.2)
  · rw [(merge_left s t i hi h1).1,(merge_right s t j hj h2).1] at h
    simp only [Prod.mk.injEq] at h
    omega
  · rw [(merge_right s t i hi h1).1,(merge_left s t j hj h2).1] at h
    simp only [Prod.mk.injEq] at h
    omega
  · rw [(merge_right s t i hi h1).1,(merge_right s t j hj h2).1] at h
    simp only [Prod.mk.injEq,Nat.add_right_inj] at h
    exact address_inj ht (hi := (Finset.mem_union.mp hi).resolve_left h1)
      (hj := (Finset.mem_union.mp hj).resolve_left h2) (Prod.ext h.1 h.2)

lemma Inv.merge (hs : Inv P R a k idx G Good Z s) (ht : Inv P R a k idx G Good Z t) :
    Inv P R a k idx (G+G) Good Z (s.merge t) := by
  have both (g : Fin (s.merge t).groups.length) :
      let c := (s.merge t).groups.get g
      c.2.uExp = strength R M a idx ∧ c.2.k = k ∧ c.1 ≤ M ∧ Good _ c.2 := by
    have hlen : (s.merge t).groups.length = s.groups.length + t.groups.length := List.length_append
    by_cases hg : g.val < s.groups.length
    · have e : (s.merge t).groups.get g = s.groups.get ⟨g.val,hg⟩ := List.getElem_append_left hg
      rw [e]
      exact ⟨hs.valid.1 _,hs.valid.2.1 _,hs.size _,hs.good _⟩
    · have e : (s.merge t).groups.get g = t.groups.get ⟨g.val-s.groups.length,by omega⟩ :=
        List.getElem_append_right (by omega)
      rw [e]
      exact ⟨ht.valid.1 _,ht.valid.2.1 _,ht.size _,ht.good _⟩

  refine ⟨⟨fun g => (both g).1,fun g => (both g).2.1,?_,?_⟩,
    List.length_append.trans_le (Nat.add_le_add hs.len ht.len),
    fun g => (both g).2.2.1,fun g => (both g).2.2.2,?_⟩
  · intro i hi
    by_cases h : i ∈ s.active
    · exact (merge_left s t i hi h).2.trans (hs.valid.2.2.1 _ _)
    · exact (merge_right s t i hi h).2.trans (ht.valid.2.2.1 _ _)
  · intro i hi j hj hg hp
    apply merge_inj hs.valid ht.valid i j hi hj
    have he : (s.merge t).assign i hi = (s.merge t).assign j hj :=
      Sigma.ext hg (eqRec_heq_iff.mp (heq_of_eq hp))
    unfold address
    rw [he]
  · intro i hi
    dsimp only [DetRetryTreeState.merge]
    split
    · exact hs.z _ ‹_›
    · exact ht.z _ ((Finset.mem_union.mp hi).resolve_left ‹_›)


variable (synth : UniformFiniteSynth1) (P : Fin M → PauliString n)
  (R a : ℕ) (hm : 1 ≤ M) (k : ℕ) (hk : 1 ≤ k) (p : Fin M → RatPair) (T q b : ℕ)

noncomputable def bundle (s : DetRetryTreeState n M) (idx : ℕ) (h : Valid P R a k idx s) :=
  s.toBundle P (strength R M a idx) k hk h.1 h.2.1 h.2.2.1 h.2.2.2

def Closed (Good : ∀ m, DetPauliSavedCircuit n m → Prop) (Z : RatPair → Prop) : Prop :=
  ∀ idx E (s : DetRetryTreeState n M) (h : Inv P R a k idx (2^R) Good Z s),
    s.active.Nonempty → E ≤ 2^R →
    ∀ τ : Transcript (detOneTransitionProto synth a (strength R M a (idx+1)) E
      (bundle P R a k hk s idx h.valid)
      (fun i => p (s.active.pauliActiveOrder.symm i).1)
      (fun i => s.zPrevRat (s.active.pauliActiveOrder.symm i).1) T q b),
      Good _ (transcriptOut τ).outCircuit ∧ ∀ i, Z ((transcriptOut τ).zNewRat i)


private lemma shape {m J : ℕ} (u E : ℕ) (db : DetSavedGroupBundle n m J)
    (x y : Fin m → RatPair)
    (τ : Transcript (detOneTransitionProto synth a u E db x y T q b)) :
    let C := (transcriptOut τ).outCircuit
    C.uExp = u ∧ C.k = db.k ∧ C.P_pos = db.P_pos := by
  revert τ
  unfold detOneTransitionProto
  intro τ
  obtain ⟨_,_,he⟩ := protoBind_transcriptOut_exists _ _ τ
  rw [he,protoMap_transcriptOut]
  exact ⟨rfl,rfl,rfl⟩

private lemma fresh (idx : ℕ) (s : DetRetryTreeState n M) (hne : s.active.Nonempty)
    (o : DetTransitionAttemptOut n s.active.card)
    (hc : o.outCircuit.uExp = strength R M a (idx+1) ∧ o.outCircuit.k = k ∧
      o.outCircuit.P_pos = fun j => P (s.active.pauliActiveOrder.symm j).1)
    (ho : Good _ o.outCircuit ∧ ∀ i, Z (o.zNewRat i)) :
    let e := s.active.pauliActiveOrder
    let passed := s.active.filter fun i => if h : i ∈ s.active then o.passed (e ⟨i,h⟩) = true else false
    Inv P R a k (idx+1) 1 Good Z
      {active := passed, groups := [⟨s.active.card,o.outCircuit⟩]
       hgrp_pos := fun g => by fin_cases g; exact hne.card_pos
       assign := fun i h => ⟨⟨0,by simp⟩, e ⟨i,(Finset.mem_filter.mp h).1⟩⟩
       zPrevRat := fun i => if h : i ∈ s.active then o.zNewRat (e ⟨i,h⟩) else s.zPrevRat i} := by
  intro e passed
  refine ⟨⟨?_,?_,?_,?_⟩,le_rfl,?_,?_,?_⟩
  · intro g; fin_cases g; exact hc.1
  · intro g; fin_cases g; exact hc.2.1
  · intro i hi
    change o.outCircuit.P_pos (e ⟨i,(Finset.mem_filter.mp hi).1⟩) = P i
    simp [hc.2.2,e]
  · intro i hi j hj _ he
    exact congrArg Subtype.val (e.injective (a₁ := ⟨i,(Finset.mem_filter.mp hi).1⟩)
      (a₂ := ⟨j,(Finset.mem_filter.mp hj).1⟩) he)
  · intro g; fin_cases g; exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin M)
  · intro g; fin_cases g; exact ho.1
  · intro i hi
    dsimp only
    rw [dite_eq_left (Finset.mem_filter.mp hi).1]
    exact ho.2 _


set_option maxHeartbeats 1000000 in
private theorem retry_zero (step : Closed synth P R a k hk p T q b Good Z)
    (idx : ℕ) (f : Bool) (E : ℕ) (s : DetRetryTreeState n M) (hE : E ≤ 2^R)
    (hs : Inv P R a k idx (2^R) Good Z s)
    (τ : Transcript (detRetryTreeSubProto synth P R a hm k hk p T q b 0 idx f E s)) :
    Inv P R a k (idx+1) 1 Good Z (transcriptOut τ).passedState := by
  revert τ
  rw [detRetryTreeSubProto]
  dsimp only
  by_cases hne : s.active.Nonempty
  · rw [dite_eq_left hne]
    have hv := hs.valid
    unfold Valid strength at hv
    rw [dite_eq_left hv]
    intro τ
    obtain ⟨t,u,he⟩ := protoBind_transcriptOut_exists _ _ τ
    rw [he]
    have ho := step idx E s hs hne hE t
    have hc := shape synth a T q b (strength R M a (idx+1)) E
      (bundle P R a k hk s idx hs.valid)
      (fun i => p (s.active.pauliActiveOrder.symm i).1)
      (fun i => s.zPrevRat (s.active.pauliActiveOrder.symm i).1) t
    have hx := fresh P R a k idx s hne (transcriptOut t) hc ho
    cases f
    · exact hx
    · rw [protoMap_transcriptOut]
      exact hx
  · rw [dite_eq_right hne]
    intro τ
    exact empty _


private theorem quarter_inv {r : ℕ}
    (D : ℕ → Bool → ℕ → DetRetryTreeState n M → AdaptiveBatchProtocol (QubitVec n) (DetRetryTreeOut n M) 2)
    (ih : ∀ i f E s, E ≤ 2^R → Inv P R a k i (2^R) Good Z s → ∀ τ : Transcript (D i f E s),
      Inv P R a k (i+4^r) (2^r) Good Z (transcriptOut τ).passedState)
    (idx : ℕ) (f : Bool) (E : ℕ) (s : DetRetryTreeState n M) (hE : E ≤ 2^R)
    (hs : Inv P R a k idx (2^R) Good Z s)
    (τ : Transcript (detRetryTreeQuarter D idx f E s)) :
    Inv P R a k (idx+4^r) (2^(r+1)) Good Z (transcriptOut τ).passedState := by
  revert τ
  unfold detRetryTreeQuarter
  by_cases hne : s.active.Nonempty
  · rw [ite_eq_left hne]
    intro τ
    obtain ⟨t,u,he⟩ := protoBind_transcriptOut_exists _ _ τ
    rw [he,protoMap_transcriptOut,pow_succ 2 r,mul_two]
    apply (ih idx f E s hE hs t).merge
    apply ih idx f E _ hE
    split
    · exact hs.restrict _ _
    · exact empty _
  · rw [ite_eq_right hne]
    intro τ
    exact empty _

lemma Inv.widen {P : Fin M → PauliString n} {R a k : ℕ} (x : DetRetryTreeState n M) {g : ℕ}
    (hx : Inv P R a k idx g Good Z x) (hle : g ≤ G) : Inv P R a k idx G Good Z x :=
  { hx with len := hx.len.trans hle }


private lemma shiftInv {P : Fin M → PauliString n} {R a k idx idx' G g : ℕ}
    (x : DetRetryTreeState n M) (hx : Inv P R a k idx g Good Z x)
    (he : idx = idx') (hl : g ≤ G) : Inv P R a k idx' G Good Z x := by
  subst idx'
  exact Inv.widen _ hx hl

private theorem four {r : ℕ}
    (Q : ℕ → Bool → ℕ → DetRetryTreeState n M → AdaptiveBatchProtocol (QubitVec n) (DetRetryTreeOut n M) 2)
    (B : AdaptiveBatchProtocol (QubitVec n) (DetRetryTreeOut n M) 2)
    (idx E : ℕ) (f : Bool) (s : DetRetryTreeState n M)
    (ht : 2^(r+1) ≤ 2^R) (hE : E ≤ 2^R) (hs : Inv P R a k idx (2^R) Good Z s)
    (hq : ∀ i f E s, E ≤ 2^R → Inv P R a k i (2^R) Good Z s → ∀ τ : Transcript (Q i f E s),
      Inv P R a k (i+4^r) (2^(r+1)) Good Z (transcriptOut τ).passedState)
    (hB : B = protoBind (Q idx false (2 ^ (r + 1)) s) fun o0 =>
      protoBind (Q (idx + 4 ^ r) false (2 ^ (r + 1)) o0.passedState) fun o1 =>
      protoBind (Q (idx + 2 * 4 ^ r) false (2 ^ (r + 1)) o1.passedState) fun o2 =>
      protoMap (fun o3 => DetRetryTreeOut.mk o3.passedState (o0.missed ∪ o1.missed ∪ o2.missed ∪ o3.missed) o3.voteSign)
        (Q (idx + 3 * 4 ^ r) f E o2.passedState))
    (τ : Transcript B) :
    Inv P R a k (idx+4^(r+1)) (2^(r+1)) Good Z (transcriptOut τ).passedState := by
  obtain ⟨τ₀,τ₁,τ₂,τ₃,_,he⟩ := detRetryTree_fourQuarters_spec Q B idx r E f s hB τ
  have h0 := hq idx false _ s ht hs τ₀
  have h1 := hq (idx+4^r) false _ _ ht (Inv.widen _ h0 ht) τ₁
  have h2 := hq (idx+2*4^r) false _ _ ht (shiftInv _ h1 (by omega) ht) τ₂
  have h3 := hq (idx+3*4^r) f E _ hE (shiftInv _ h2 (by omega) ht) τ₃
  rw [he]
  exact shiftInv _ h3 (by rw [pow_succ]; omega) le_rfl

set_option maxHeartbeats 2000000 in
theorem retry_inv (step : Closed synth P R a k hk p T q b Good Z)
    (r idx : ℕ) (f : Bool) (E : ℕ) (s : DetRetryTreeState n M)
    (hr : r ≤ R) (hE : E ≤ 2^R) (hs : Inv P R a k idx (2^R) Good Z s)
    (τ : Transcript (detRetryTreeSubProto synth P R a hm k hk p T q b r idx f E s)) :
    Inv P R a k (idx+4^r) (2^r) Good Z (transcriptOut τ).passedState := by
  induction r generalizing idx f E s with
  | zero => exact retry_zero synth P R a hm k hk p T q b step idx f E s hE hs τ
  | succ r ih =>
    let D := detRetryTreeSubProto synth P R a hm k hk p T q b r
    have hq := quarter_inv P R a k (r := r) D (fun i f E s => ih i f E s (by omega))
    have ht : 2^(r+1) ≤ 2^R := Nat.pow_le_pow_right (by decide) hr
    exact four P R a k (r := r) (detRetryTreeQuarter D) _ idx E f s ht hE hs hq
      (by rw [detRetryTreeSubProto]) τ

theorem initial (S : Finset (Fin M)) (z : Fin M → RatPair)
    (hc : Good _ (detColdStartCircuit P ((2^R)^2) a k hk)) (hz : ∀ i, Z (z i)) :
    Inv P R a k 0 (2^R) Good Z
      {active := S, groups := [⟨M,detColdStartCircuit P ((2^R)^2) a k hk⟩]
       hgrp_pos := fun g => by fin_cases g; exact hm
       assign := fun i _ => ⟨⟨0,by simp⟩,i⟩
       zPrevRat := z} := by
  refine ⟨⟨?_,?_,?_,?_⟩,Nat.two_pow_pos R,?_,?_,fun i _ => hz i⟩
  · intro g
    fin_cases g
    change pauliStartStrengthExp ((2^R)^2) M a = strength R M a 0
    simp [strength,pauliScheduleStrengthExp,show 0 < (2^R)^2 by positivity]
  · intro g; fin_cases g; rfl
  · intro i hi; rfl
  · intro i _ j _ hg he
    exact he
  · intro g; fin_cases g; exact le_rfl
  · intro g; fin_cases g; exact hc

theorem Inv.address_bound {g i} (h : Inv P R a k idx g Good Z s) (hi : i ∈ s.active) :
    (address s i hi).1 < g ∧ (address s i hi).2 < M :=
  ⟨(s.assign i hi).1.isLt.trans_le h.len,(s.assign i hi).2.isLt.trans_le (h.size _)⟩

end WUP.PauliTomography.UniformGroups





