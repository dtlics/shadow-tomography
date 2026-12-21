import WUP.PauliTomography.UniformGroups
import WUP.PauliTomography.UniformDispatch
import WUP.PauliTomography.UniformSavedField
import WUP.PauliTomography.UniformTransitionAssembly

namespace WUP.PauliTomography.UniformGroups
open WUP.Foundations WUP.WeakMeasurement UniformKernel AdaptiveBatchProtocol

variable {U M idx E : ℕ} {d : Schedule.Public} {P : Fin M → PauliString d.n}
  {s : DetRetryTreeState d.n M} {p : Fin M → RatPair}

structure Stored (U b : ℕ) {n : ℕ} (m : ℕ) (C : DetPauliSavedCircuit n m) : Prop where
  fits : SavedFits C b (childWidth U)
  slots : C.L ≤ U
  radius : C.rRot ≤ U

abbrev Ready (U : ℕ) (d : Schedule.Public) (P : Fin M → PauliString d.n)
    (idx : ℕ) (s : DetRetryTreeState d.n M) :=
  Inv P d.h d.a d.k idx (2^d.h) (Stored U d.bits) (PulseFits U) s

variable (h : Schedule.Dispatch U d) (hM : M ≤ d.m)

include h in
theorem bell_count (hE : E ≤ 2^d.h) :
    pauliV (Dy d.a) E + 2 ≤ U := by
  have hv : pauliV (Dy d.a) (2^d.h) + 2 ≤ U := h.hVwidth
  refine le_trans (Nat.add_le_add_right ?_ _) hv
  unfold pauliV
  gcongr <;> unfold Dy pauliC1 <;> positivity

include hM in
theorem limits (hs : Ready U d P idx s) (hE : E ≤ 2^d.h) :
    Limits U d.a (strength d.h M d.a (idx+1)) E
      (bundle P d.h d.a d.k h.hkpos s idx hs.valid) := by
  have hm : s.active.card ≤ M := (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  refine ⟨hm.trans (hM.trans h.hm),hs.len.trans h.hnu,h.hr,h.hB,
    h.hStrength hM idx,h.hStrength hM (idx+1),?_,h.hSlots hM hm (idx+1),
    (Nat.le_add_right _ _).trans (bell_count h hE),h.hn⟩
  intro i
  exact (hs.good (s.assign (s.active.pauliActiveOrder.symm i).1
    (s.active.pauliActiveOrder.symm i).2).1).slots


include hM in
theorem closed (synth : UniformFiniteSynth1) (P : Fin M → PauliString d.n)
    (hp : ∀ i, PulseFits U (p i)) :
    Closed synth P d.h d.a d.k h.hkpos p d.R d.sk d.bits
      (Stored U d.bits) (PulseFits U) := by
  intro i E s hs _ hE τ
  have L := limits h hM hs hE
  let db := bundle P d.h d.a d.k h.hkpos s i hs.valid
  let x := fun j => p (s.active.pauliActiveOrder.symm j).1
  let z := fun j => s.zPrevRat (s.active.pauliActiveOrder.symm j).1
  let u := strength d.h M d.a (i+1)
  obtain ⟨hc,hz⟩ := transition_saved_fits synth d.a u E db x z d.R d.sk d.bits
    L.rank L.batch L.previous L.next (fun g => (hs.good g).slots) L.slots
    (fun j => hp _) (fun j => hs.z _ (s.active.pauliActiveOrder.symm j).2)
    (bell_count h hE) h.hbits τ
  refine ⟨⟨hc,?_,?_⟩,hz⟩
  all_goals
    obtain ⟨_,_,he,_⟩ := transition_saved_record synth d.a u E db x z d.R d.sk d.bits τ
    rw [he]
  · exact L.slots
  · exact L.rank

include h in
theorem circuit (hs : Ready U d P idx s) (g : Fin s.groups.length) :
    let C := (s.groups.get g).2
    C.k = 2^Nat.clog 2 C.k ∧ C.L ≤ U ∧ C.rRot ≤ U ∧ SavedFits C d.bits (childWidth U) := by
  refine ⟨?_,(hs.good g).slots,(hs.good g).radius,(hs.good g).fits⟩
  rw [hs.valid.2.1 g]
  exact h.hkpow


include hM in
theorem cold (P : Fin M → PauliString d.n) :
    Stored U d.bits M (detColdStartCircuit P ((2^d.h)^2) d.a d.k h.hkpos) := by
  have ht := h.hStrength hM 0
  have hL := h.hSlots hM (le_refl M) 0
  simp only [pauliScheduleStrengthExp,show 0 < (2^d.h)^2 by positivity,↓reduceIte,
    Nat.sub_zero] at ht hL
  have hw := childWidth_ge U
  have hb := h.hbits
  refine ⟨⟨?_,pauliTwoLamRat_child_fits ht hL,by omega⟩,hL,
    show 1 ≤ U by have := h.big; omega⟩
  intro j i
  change PulseFits (childWidth U) (RatPair.ofNat 0)
  simp [PulseFits,RatPair.ofNat,show 1 < 2^childWidth U from
    one_lt_pow₀ (by decide) (by omega)]

include hM in
theorem retry_ready (synth : UniformFiniteSynth1) (hm : 1 ≤ M)
    (hp : ∀ i, PulseFits U (p i)) {r : ℕ} (f : Bool) (hr : r ≤ d.h)
    (hE : E ≤ 2^d.h) (hs : Ready U d P idx s)
    (τ : Transcript (detRetryTreeSubProto synth P d.h d.a hm d.k h.hkpos p d.R d.sk d.bits
      r idx f E s)) :
    Ready U d P (idx+4^r) (transcriptOut τ).passedState ∧
      (transcriptOut τ).passedState.groups.length ≤ 2^r := by
  have hx := retry_inv synth P d.h d.a hm d.k h.hkpos p d.R d.sk d.bits
    (closed h hM synth P hp) r idx f E s hr hE hs τ
  exact ⟨Inv.widen _ hx (Nat.pow_le_pow_right (by decide) hr),hx.len⟩

include hM in
theorem initial_ready (P : Fin M → PauliString d.n) (hm : 1 ≤ M)
    (S : Finset (Fin M)) (z : Fin M → RatPair) (hz : ∀ i, PulseFits U (z i)) :
    Ready U d P 0
      {active := S, groups := [⟨M,detColdStartCircuit P ((2^d.h)^2) d.a d.k h.hkpos⟩]
       hgrp_pos := fun g => by fin_cases g; exact hm
       assign := fun i _ => ⟨⟨0,by simp⟩,i⟩
       zPrevRat := z} :=
  initial P d.h d.a hm d.k h.hkpos S z (cold h hM P) hz

end WUP.PauliTomography.UniformGroups


