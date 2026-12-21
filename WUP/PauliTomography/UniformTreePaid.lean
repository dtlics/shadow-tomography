import WUP.PauliTomography.UniformLeafPaid
import WUP.PauliTomography.UniformLivePaid
import WUP.PauliTomography.UniformQuarterReady

/-! Partial correctness of the reservation used by childOps, with the
dependent transcripts of the two calls and all four successive quarters. -/
noncomputable section
namespace WUP.PauliTomography.UniformPublic
open WUP.Foundations WUP.WeakMeasurement UniformKernel AdaptiveBatchProtocol
open UniformGroups UniformRetry
set_option maxHeartbeats 2500000

variable {U M idx E r : ℕ} {d : Schedule.Public} {P : Fin M → PauliString d.n}
  {s : DetRetryTreeState d.n M}

def FramePaid (U : ℕ) {n M : ℕ} (s : DetRetryTreeState n M) : Prop :=
  (frame U s).length ≤ extent U ∧ (∀ v ∈ frame U s, v < 2^(bus U - 1)) ∧
  groupWork U s ≤ stageBudget U ∧
  ∀ i (hi : i ∈ s.active) t, t < block U →
    1 + 6*M + (block U * (address s i hi).1 + t) < (frame U s).length ∧
    (address s i hi).2 < M

theorem frame_paid (h : Schedule.Dispatch U d) (hM : M ≤ d.m)
    (hs : UniformGroups.Ready U d P idx s) : FramePaid U s :=
  ⟨frame_size h hM hs,frame_bounded h hM hs,(groupWork_le h hM hs).trans
    ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))),
    flat_address hs⟩

abbrev PaidSub (n M : ℕ) := ℕ → Bool → ℕ → DetRetryTreeState n M →
  AdaptiveBatchProtocol (QubitVec n) (DetRetryTreeOut n M) 2
abbrev Test (n M : ℕ) := ℕ → Bool → ℕ → DetRetryTreeState n M → Prop

def QuarterPaid {n : ℕ} (U : ℕ) (D : PaidSub n M) (good : Test n M) : Test n M :=
  fun i f E s => (FramePaid U s ∧ good i f E s) ∧
    (∀ τ : Transcript (D i f E s), let y := restrictChecked s (transcriptOut τ).missed
                                   FramePaid U y ∧ good i f E y) ∧
    ∀ τ : Transcript (UniformRetry.quarter D i f E s), FramePaid U (transcriptOut τ).passedState

def FourPaid {n : ℕ} (r : ℕ) (Q : PaidSub n M) (good : Test n M) : Test n M :=
  fun i f E s =>
    let k := 2^(r+1)
    good i false k s ∧
    ∀ t₀ : Transcript (Q i false k s), let s₁ := (transcriptOut t₀).passedState
    good (i+4^r) false k s₁ ∧
    ∀ t₁ : Transcript (Q (i+4^r) false k s₁), let s₂ := (transcriptOut t₁).passedState
    good (i+2*4^r) false k s₂ ∧
    ∀ t₂ : Transcript (Q (i+2*4^r) false k s₂), let s₃ := (transcriptOut t₂).passedState
    good (i+3*4^r) f E s₃

def TreePaid (h : Schedule.Dispatch U d) (P : Fin M → PauliString d.n)
    (hm : 1 ≤ M) (p : Fin M → RatPair) : ℕ → Test d.n M
  | 0 => fun i _ E s => FramePaid U s ∧ ∃ hs : UniformGroups.Ready U d P i s,
    LeafPaid h hs p E ∧ LivePaid h hs p E
  | r+1 =>
    let D := runTree h P hm p r
    fun i f E s =>
      4*(2*childOps (stageBudget U) r + 2*stageBudget U) ≤ childOps (stageBudget U) (r+1) ∧
      FourPaid r (UniformRetry.quarter D) (QuarterPaid U D (TreePaid h P hm p r)) i f E s

theorem tree_paid (h : Schedule.Dispatch U d) (hM : M ≤ d.m)
    (hm : 1 ≤ M) (p : Fin M → RatPair) (hp : ∀ i, PulseFits U (p i)) (f : Bool)
    (hr : r ≤ d.h) (hE : E ≤ 2^d.h) (hs : UniformGroups.Ready U d P idx s) :
    TreePaid h P hm p r idx f E s := by
  induction r generalizing idx f E s with
  | zero =>
    rw [TreePaid]
    exact ⟨frame_paid h hM hs,hs,leaf_paid h hM hs hE p hp,live_paid h hM hs hE p hp⟩
  | succ r ih =>
    let D := runTree h P hm p r
    have part (i : ℕ) (f : Bool) (E : ℕ) (s : DetRetryTreeState d.n M)
        (he : E ≤ 2^d.h) (hx : UniformGroups.Ready U d P i s) :
        QuarterPaid U D (TreePaid h P hm p r) i f E s := by
      refine ⟨⟨frame_paid h hM hx,ih f (by omega) he hx⟩,?_,
        fun τ => frame_paid h hM (quarter_ready h hM hm p hp f hr he hx τ)⟩
      intro τ y
      have hy := missed_ready hx (transcriptOut τ).missed
      exact ⟨frame_paid h hM hy,ih f (by omega) he hy⟩
    have ht := Nat.pow_le_pow_right (by decide : 0 < 2) hr
    rw [TreePaid]
    refine ⟨le_rfl,?_⟩
    dsimp only [FourPaid]
    refine ⟨part _ _ _ _ ht hs,?_⟩
    intro t₀
    have h₁ := quarter_ready h hM hm p hp false hr ht hs t₀
    refine ⟨part _ _ _ _ ht h₁,?_⟩
    intro t₁
    have h₂ := quarter_ready h hM hm p hp false hr ht h₁ t₁
    rw [show idx+4^r+4^r = idx+2*4^r by omega] at h₂
    refine ⟨part _ _ _ _ ht h₂,?_⟩
    intro t₂
    have h₃ := quarter_ready h hM hm p hp false hr ht h₂ t₂
    rw [show idx+2*4^r+4^r = idx+3*4^r by omega] at h₃
    exact part _ _ _ _ hE h₃

end WUP.PauliTomography.UniformPublic
