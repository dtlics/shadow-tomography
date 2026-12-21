import WUP.PauliTomography.UniformTreePaid
import WUP.PauliTomography.UniformPilotSafe

/-! Every allocation actually made by the word controller starts an affordable
round. Quantification over all vote streams includes branches of zero mass. -/
noncomputable section
namespace WUP.PauliTomography.UniformPublic
open WUP.Foundations WUP.WeakMeasurement UniformKernel AdaptiveBatchProtocol
open UniformGroups UniformRetry
set_option maxHeartbeats 2000000
variable {U M L : ℕ} {d : Schedule.Public}

def RoundPaid (h : Schedule.Dispatch U d) (P : Fin M → PauliString d.n)
    (hm : 1 ≤ M) (p : Fin M → RatPair) : Prop :=
  let C := detColdStartCircuit P ((2^d.h)^2) d.a d.k h.hkpos
  let V := pauliV (Dy d.a) (2^d.h)
  Stored U d.bits M C ∧
  UniformRetry.coldOps C d.R d.sk d.bits (childWidth U) V U ≤ stageBudget U ∧
  (∀ tapes : Fin V → ReplayTape C d.bits,
    (∑ i, replayWork C d.R d.sk (childWidth U) (tapes i)) + M*updateOps d.n V U ≤ stageBudget U) ∧
  ∀ ys : Fin V → Fin d.n → Qubit × Qubit,
    let o := fun i => UniformKernel.update (P i) (p i) ys
    let S := Finset.univ.filter fun i => (o i).2 = true
    let s : DetRetryTreeState d.n M :=
      { active := S, groups := [⟨M,C⟩]
        hgrp_pos := fun g => by fin_cases g; exact hm
        assign := fun i _ => ⟨⟨0,by simp⟩,i⟩
        zPrevRat := fun i => (o i).1 }
    TreePaid h P hm p d.h 0 true (2^d.h) s

theorem round_paid (h : Schedule.Dispatch U d) (hM : M ≤ d.m)
    (P : Fin M → PauliString d.n) (hm : 1 ≤ M) (p : Fin M → RatPair)
    (hp : ∀ i, PulseFits U (p i)) : RoundPaid h P hm p := by
  unfold RoundPaid
  intro C V
  have hc := cold h hM P
  have hb := cold_work (P := P) h hM p hp (fun _ _ => (0,0))
  refine ⟨hc,hb,?_,?_⟩
  · intro tapes
    have ht := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      (compiled_replay_cert C d.R d.sk (tapes i) h.hRpos h.hskpos hc.fits).1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at ht
    exact (Nat.add_le_add_right ht _).trans hb
  intro ys o S s
  have hx := initial_ready h hM P hm S (fun i => (o i).1) ((pilot_safe h).update P p ys)
  exact tree_paid h hM hm p hp true le_rfl le_rfl hx

def VotePaid (h : Schedule.Dispatch U d) (labels : Fin L → PauliString d.n)
    (outs : Fin (pauliV (dy d.a) d.J) → Fin d.n → Qubit × Qubit)
    (T : ℕ) (v : Fin (max 2 L) → ℕ) : Prop :=
  let active := UniformPilot.mask labels outs d.a
  let cnt := UniformRetry.runAlloc (2^d.h) T active v
  let m₀ := ∑ i, cnt i
  let ePos : (Σ i : Fin (max 2 L), Fin (cnt i)) ≃ Fin m₀ :=
    Fintype.pauliRowsOfCardEq (by simp [m₀,Fintype.card_sigma,Fintype.card_fin])
  let P : Fin m₀ → PauliString d.n := fun q =>
    let i := (ePos.symm q).1
    if hi : i.val < L then labels ⟨i.val,hi⟩ else pauliId d.n
  let p : Fin m₀ → RatPair := fun q =>
    let i := (ePos.symm q).1
    if hi : i.val < L then UniformPilot.params labels outs (le_max_left 1 _) ⟨i.val,hi⟩
    else RatPair.ofNat 1
  m₀ ≤ d.m ∧ ∀ hm : 1 ≤ m₀, RoundPaid h P hm p

def DrivePaid (h : Schedule.Dispatch U d) (labels : Fin L → PauliString d.n)
    (outs : Fin (pauliV (dy d.a) d.J) → Fin d.n → Qubit × Qubit) (T : ℕ) :
    ℕ → (Fin (max 2 L) → ℕ) → Prop
  | 0, _ => True
  | t+1, v =>
    VotePaid h labels outs T v ∧ ∀ vote : Fin L → Option Bool,
      DrivePaid h labels outs T t
        (UniformRetry.runUpdate (2^d.h) T (UniformPilot.mask labels outs d.a) v vote)

theorem drive_paid (h : Schedule.Dispatch U d) (hl : max 2 L ≤ d.M)
    (labels : Fin L → PauliString d.n)
    (outs : Fin (pauliV (dy d.a) d.J) → Fin d.n → Qubit × Qubit) (T t : ℕ)
    (v : Fin (max 2 L) → ℕ) (hv : ∀ i, v i + t ≤ T) :
    DrivePaid h labels outs T t v := by
  induction t generalizing v with
  | zero => exact True.intro
  | succ t ih =>
    rw [DrivePaid]
    constructor
    · unfold VotePaid
      intro active cnt m₀ ePos P p
      obtain ⟨hM,hp⟩ := (pilot_safe h).alloc hl labels outs T v (by intro i; have := hv i; omega)
      exact ⟨hM, fun hm => round_paid h hM P hm p hp⟩
    · intro vote
      rw [runUpdate_eq _ _ _ _ hv]
      exact ih _ (update_bound _ _ vote hv)

structure ControllerPaid (U : ℕ) (d : Schedule.Public) (M : ℕ) (st : ℕ → ℕ) : Prop where
  limits : Schedule.Dispatch U d
  loaded : LoadedPilotSafe U d M st
  stages :
    let L := st (M*d.n)
    let labels := readLabels d.n M L st
    let T := st (schedAt d.n M + 14)
    ∀ outs : Fin (pauliV (dy d.a) d.J) → Fin d.n → Qubit × Qubit,
      DrivePaid limits labels outs T T (fun _ => 0)

theorem controller_paid {n E F : ℕ} {P : Fin M → PauliString n} {st : ℕ → ℕ}
    (hr : UniformPublic.Ready P E F (Nat.ceil pauliLambda) st)
    (h : Schedule.Dispatch U (Schedule.ofInput P E F)) :
    ControllerPaid U (Schedule.ofInput P E F) M st := by
  have hload := loaded_pilot_safe hr (pilot_safe h)
  refine ⟨h,hload,?_⟩
  intro L labels T outs
  exact drive_paid h hload.count.le labels outs T T (fun _ => 0) (by simp)

end WUP.PauliTomography.UniformPublic
