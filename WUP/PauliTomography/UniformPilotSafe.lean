import WUP.PauliTomography.UniformDispatch
import WUP.PauliTomography.UniformRetryPath
import WUP.PauliTomography.UniformSavedField
import WUP.PauliTomography.UniformPilotTyped

/-! The pilot and cold-start Bell records used by the retry controller fit
the public word width on every measurement branch. The replication step
uses exactly the row order in UniformRetry.dispatch, including padding. -/
namespace WUP.PauliTomography.UniformPublic
open WUP.Foundations WUP.WeakMeasurement
set_option maxHeartbeats 800000

structure PilotSafe (U : ℕ) (d : Schedule.Public) : Prop where
  pilot : ∀ {L : ℕ} (labels : Fin L → PauliString d.n)
    (outs : Fin (pauliV (dy d.a) d.J) → Fin d.n → Qubit × Qubit) (i : Fin L),
    PulseFits U (UniformPilot.params labels outs (le_max_left 1 _) i)
  alloc : ∀ {L : ℕ}, max 2 L ≤ d.M → ∀ (labels : Fin L → PauliString d.n)
    (outs : Fin (pauliV (dy d.a) d.J) → Fin d.n → Qubit × Qubit)
    (T : ℕ) (v : Fin (max 2 L) → ℕ), (∀ i, v i ≤ T) →
    let active := UniformPilot.mask labels outs d.a
    let cnt := UniformRetry.runAlloc (2^d.h) T active v
    let m₀ := ∑ i, cnt i
    let ePos : (Σ i : Fin (max 2 L), Fin (cnt i)) ≃ Fin m₀ :=
      Fintype.pauliRowsOfCardEq (by simp [m₀,Fintype.card_sigma,Fintype.card_fin])
    let p_pos_rat : Fin m₀ → RatPair := fun q =>
      let i := (ePos.symm q).1
      if hi : i.val < L then UniformPilot.params labels outs (le_max_left 1 _) ⟨i.val,hi⟩
      else RatPair.ofNat 1
    m₀ ≤ d.m ∧ ∀ i, PulseFits U (p_pos_rat i)
  update : ∀ {M : ℕ} (P : Fin M → PauliString d.n) (p : Fin M → RatPair)
    (outs : Fin (pauliV (dy d.a) (2^d.h)) → Fin d.n → Qubit × Qubit) (i : Fin M),
    PulseFits U (UniformKernel.update (P i) (p i) outs).1

theorem pilot_safe {U : ℕ} {d : Schedule.Public} (h : Schedule.Dispatch U d) :
    PilotSafe U d := by
  have hp {L : ℕ} (labels : Fin L → PauliString d.n)
      (outs : Fin (pauliV (dy d.a) d.J) → Fin d.n → Qubit × Qubit) (i : Fin L) :
      PulseFits U (UniformPilot.params labels outs (le_max_left 1 _) i) := by
    have hv : 0 < pauliV (dy d.a) d.J := le_max_left 1 _
    change PulseFits U (UniformPilot.params labels outs hv i)
    rw [UniformPilot.params_spec labels outs hv]
    exact UniformKernel.bellTallyRat_fits hv (labels i) outs h.hVJwidth
  refine ⟨hp,?_,?_⟩
  · intro L hL labels outs T v hv active cnt m₀ ePos p
    constructor
    · unfold m₀ cnt
      rw [UniformRetry.runAlloc_eq _ _ _ _ hv]
      exact (UniformRetry.alloc_bound _ _ _).trans (Nat.mul_le_mul_left 2 hL)
    · intro q
      dsimp only [p]
      split
      · exact hp labels outs _
      · have hw : 1 < 2^U := one_lt_pow₀ (by decide) (by have := h.big; omega)
        simp [PulseFits,RatPair.ofNat,hw]
  · intro M P p outs i
    have hV : 0 < pauliV (dy d.a) (2^d.h) := le_max_left 1 _
    rw [UniformKernel.update_eq _ _ _ hV]
    exact UniformKernel.bellTallyRat_fits hV (P i) outs h.hVwidth



structure LoadedPilotSafe (U : ℕ) (d : Schedule.Public) (M : ℕ) (st : ℕ → ℕ) : Prop where
  count : max 2 (st (M*d.n)) = d.M
  schedule :
    let z := fun i => st (schedAt d.n M + i)
    z 0 = d.a ∧ z 3 = d.h ∧ z 5 = d.k ∧ z 14 = 16*d.J/2^d.h ∧
    z 16 = d.R ∧ z 17 = d.sk ∧ z 18 = d.bits ∧ z 21 = Schedule.direct d.a d.J ∧
    z 22 = pauliV (dy d.a) d.J ∧ z 19 = (if d.M ≤ (2^d.a)^2 then 1 else 0)
  alloc :
    let L := st (M*d.n)
    let rows := readLabels d.n M L st
    let z := fun i => st (schedAt d.n M + i)
    ∀ (hV : 0 < z 22) (outs : Fin (z 22) → Fin d.n → Qubit × Qubit)
      (v : Fin (max 2 L) → ℕ), (∀ i, v i ≤ z 14) →
    let active := UniformPilot.mask rows outs (z 0)
    let cnt := UniformRetry.runAlloc (2^(z 3)) (z 14) active v
    let m₀ := ∑ i, cnt i
    let ePos : (Σ i : Fin (max 2 L), Fin (cnt i)) ≃ Fin m₀ :=
      Fintype.pauliRowsOfCardEq (by simp [m₀,Fintype.card_sigma,Fintype.card_fin])
    let p_pos_rat : Fin m₀ → RatPair := fun q =>
      let i := (ePos.symm q).1
      if hi : i.val < L then UniformPilot.params rows outs hV ⟨i.val,hi⟩
      else RatPair.ofNat 1
    m₀ ≤ d.m ∧ ∀ i, PulseFits U (p_pos_rat i)

theorem loaded_pilot_safe {n M E F U : ℕ} {P : Fin M → PauliString n} {st : ℕ → ℕ}
    (hr : Ready P E F (Nat.ceil pauliLambda) st)
    (h : PilotSafe U (Schedule.ofInput P E F)) :
    LoadedPilotSafe U (Schedule.ofInput P E F) M st := by
  let d := Schedule.ofInput P E F
  let z := fun i => st (schedAt d.n M + i)
  have hc : max 2 (st (M*d.n)) = d.M := congrArg (max 2) hr.count
  have ha : z 0 = d.a := hr.values 0
  have hh : z 3 = d.h := hr.values 3
  have hV : z 22 = pauliV (dy d.a) d.J := by
    rw [dy,Schedule.shots_eq]
    exact hr.values 22
  refine ⟨hc,⟨ha,hh,hr.values 5,hr.values 14,hr.values 16,hr.values 17,hr.values 18,
    hr.values 21,hV,hr.values 19⟩,?_⟩
  intro L rows z'
  have hz : z' 22 = pauliV (dy d.a) d.J := hV
  have ha' : z' 0 = d.a := ha
  have hh' : z' 3 = d.h := hh
  rw [hz,ha',hh']
  intro hv outs v hvotes
  exact h.alloc hc.le rows outs (z 14) v hvotes

end WUP.PauliTomography.UniformPublic
