import WUP.PauliTomography.UniformControllerCost
import WUP.PauliTomography.UniformKernelReadout
import WUP.PauliTomography.UniformKernelExecution

/-! Accounting at the actual calls made from a reachable retry state. -/
noncomputable section
namespace WUP.PauliTomography.UniformPublic
open WUP.Foundations WUP.WeakMeasurement WUP.InfoGain UniformKernel
variable {U M idx E : ℕ} {d : Schedule.Public} {P : Fin M → PauliString d.n}
  {s : DetRetryTreeState d.n M}

theorem record_work (h : Schedule.Dispatch U d) (hM : M ≤ d.m)
    (hs : UniformGroups.Ready U d P idx s) (g : Fin s.groups.length) :
    let C := (s.groups.get g).2
    ∃ hk : C.k = 2^Nat.clog 2 C.k, ∀ (x : ReadoutTape C d.bits)
      (o : Fin C.L → QubitVec (4*C.k)) (y : ReplayTape C d.bits),
      readoutWork C d.R d.sk (childWidth U) hk x o +
        replayWork C d.R d.sk (childWidth U) y + extractionBudget U ≤ childBudget U := by
  intro C
  obtain ⟨hk,hL,hr,hf⟩ := UniformGroups.circuit h hs g
  refine ⟨hk,fun x o y => ?_⟩
  have h₁ := (compiled_readout_cert C d.R d.sk hk x o h.hRpos h.hskpos hf).1
  have h₂ := (compiled_replay_cert C d.R d.sk y h.hRpos h.hskpos hf).1
  exact (Nat.add_le_add_right (Nat.add_le_add h₁ h₂) _).trans
    (cost_le_child C h.hn ((hs.size g).trans (hM.trans h.hm)) hr
      ((hs.valid.2.1 g).le.trans h.hk) hL h.hR h.hsk h.hbits)

open UniformGroups

theorem transition_work (h : Schedule.Dispatch U d) (hM : M ≤ d.m)
    (hs : UniformGroups.Ready U d P idx s) (hE : E ≤ 2^d.h)
    (p : Fin M → RatPair) (hp : ∀ i, PulseFits U (p i)) :
    let db := bundle P d.h d.a d.k h.hkpos s idx hs.valid
    let u := strength d.h M d.a (idx+1)
    let x := fun i => p (s.active.pauliActiveOrder.symm i).1
    let z := fun i => s.zPrevRat (s.active.pauliActiveOrder.symm i).1
    ∀ _τ : (transition uniformFiniteSynth1_of_finiteSK d.a u E db x z d.R d.sk d.bits).Transcript,
      groupWork U s + pathCharge U d.a u E (childBudget U) db +
        UniformRetry.finalBudget U (childBudget U) ≤ stageBudget U := by
  intro db u x z τ
  have hl := limits h hM hs hE
  obtain ⟨_,_,_,_,_,hc⟩ := hl.executed uniformFiniteSynth1_of_finiteSK x z
    (fun _ => hp _) (fun i => hs.z _ (s.active.pauliActiveOrder.symm i).2)
    d.R d.sk d.bits (childBudget U) τ
  exact Nat.add_le_add (Nat.add_le_add
    ((groupWork_le h hM hs).trans (Nat.le_add_right _ _)) hc) le_rfl

theorem cold_work (h : Schedule.Dispatch U d) (hM : M ≤ d.m)
    (p : Fin M → RatPair) (hp : ∀ i, PulseFits U (p i))
    (ys : Fin (pauliV (Dy d.a) (2^d.h)) → Fin d.n → Qubit × Qubit) :
    let C := detColdStartCircuit P ((2^d.h)^2) d.a d.k h.hkpos
    UniformRetry.coldOps C d.R d.sk d.bits (childWidth U) (pauliV (Dy d.a) (2^d.h)) U ≤
      stageBudget U := by
  intro C
  have hs := cold h hM P
  have hc := cost_le_child C h.hn (hM.trans h.hm) hs.radius h.hk hs.slots h.hR h.hsk h.hbits
  have hcmp : compareCost C d.R d.sk d.bits (childWidth U) ≤ childBudget U :=
    (Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans hc)
  have hle := (UniformRetry.coldOps_le C d.R d.sk d.bits (childWidth U) p ys
    h.hn (hM.trans h.hm) (le_max_left 1 _) h.hVnu hp hcmp).1
  exact hle.trans ((Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))




theorem final_work (h : Schedule.Dispatch U d) (hM : M ≤ d.m)
    (C : DetPauliSavedCircuit d.n M) (hc : Stored U d.bits M C) (hk : C.k = d.k)
    (p : Fin M → RatPair) (hE : E ≤ 2^d.h)
    (ys : Fin (pauliV (Dy d.a) E) → Fin d.n → Qubit × Qubit)
    (reads : Fin (pauliV (Dy d.a) (2^d.h)) → Fin C.L → SlotOutcome M C.k)
    (labels : Fin M → PauliString d.n) :
    UniformRetry.finalOps C d.R d.sk d.bits (childWidth U)
      (pauliV (Dy d.a) (2^d.h)) (pauliV (Dy d.a) E) ≤ UniformRetry.finalBudget U (childBudget U) := by
  have ht := cost_le_child C h.hn (hM.trans h.hm) hc.radius (hk.le.trans h.hk)
    hc.slots h.hR h.hsk h.hbits
  have hc' : readoutCost C d.R d.sk d.bits (childWidth U) ≤ childBudget U :=
    (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans ht)
  exact (UniformRetry.finalOps_le C d.R d.sk d.bits (childWidth U) labels p ys reads
    (hM.trans h.hm) hc.slots h.hVnu (le_max_left 1 _)
      ((Nat.le_add_right _ _).trans (bell_count h hE)) hc').1

end WUP.PauliTomography.UniformPublic
