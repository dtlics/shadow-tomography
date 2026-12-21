import WUP.PauliTomography.UniformGroupsFit
import WUP.PauliTomography.UniformRetryProtocol

/-! Inductive invariant for both calls made by an executed quarter. -/
noncomputable section
namespace WUP.PauliTomography.UniformPublic
open WUP.Foundations WUP.WeakMeasurement UniformKernel AdaptiveBatchProtocol
open UniformGroups UniformRetry
set_option maxHeartbeats 2000000
variable {U M idx E r : ℕ} {d : Schedule.Public} {P : Fin M → PauliString d.n}
  {s : DetRetryTreeState d.n M}

theorem missed_ready (hs : UniformGroups.Ready U d P idx s) (missed : Finset (Fin M)) :
    UniformGroups.Ready U d P idx (restrictChecked s missed) := by
  rw [restrictChecked_eq]
  split
  · exact hs.restrict _ _
  · exact UniformGroups.empty _

abbrev runTree (h : Schedule.Dispatch U d) (P : Fin M → PauliString d.n)
    (hm : 1 ≤ M) (p : Fin M → RatPair) (r : ℕ) :=
  UniformRetry.retry uniformFiniteSynth1_of_finiteSK P d.h d.a hm d.k h.hkpos p d.R d.sk d.bits r

theorem subtree_ready (h : Schedule.Dispatch U d) (hM : M ≤ d.m)
    (hm : 1 ≤ M) (p : Fin M → RatPair) (hp : ∀ i, PulseFits U (p i)) (f : Bool)
    (hr : r ≤ d.h) (hE : E ≤ 2^d.h) (hs : UniformGroups.Ready U d P idx s)
    (τ : Transcript (runTree h P hm p r idx f E s)) :
    Inv P d.h d.a d.k (idx+4^r) (2^r) (Stored U d.bits) (PulseFits U)
      (transcriptOut τ).passedState := by
  revert τ
  unfold runTree
  rw [UniformRetry.retry_eq]
  exact retry_inv uniformFiniteSynth1_of_finiteSK P d.h d.a hm d.k h.hkpos p d.R d.sk d.bits
    (closed h hM uniformFiniteSynth1_of_finiteSK P hp) r idx f E s hr hE hs

theorem quarter_ready (h : Schedule.Dispatch U d) (hM : M ≤ d.m)
    (hm : 1 ≤ M) (p : Fin M → RatPair) (hp : ∀ i, PulseFits U (p i)) (f : Bool)
    (hr : r+1 ≤ d.h) (hE : E ≤ 2^d.h) (hs : UniformGroups.Ready U d P idx s)
    (τ : Transcript (UniformRetry.quarter (runTree h P hm p r) idx f E s)) :
    UniformGroups.Ready U d P (idx+4^r) (transcriptOut τ).passedState := by
  revert τ
  unfold UniformRetry.quarter
  by_cases hne : 0 < runActive s.active
  · rw [ite_eq_left hne]
    intro τ
    obtain ⟨t,u,he⟩ := protoBind_transcriptOut_exists _ _ τ
    obtain ⟨v,hv⟩ := protoMap_transcriptOut_exists _ _ u
    rw [he,hv]
    have ha := subtree_ready h hM hm p hp f (by omega : r ≤ d.h) hE hs t
    have hb := subtree_ready h hM hm p hp f (by omega : r ≤ d.h) hE
      (missed_ready hs (transcriptOut t).missed) v
    exact Inv.widen _ (ha.merge hb) (by
      rw [← mul_two,← pow_succ]
      exact Nat.pow_le_pow_right (by decide) hr)
  · rw [ite_eq_right hne]
    intro τ
    exact UniformGroups.empty _

end WUP.PauliTomography.UniformPublic
