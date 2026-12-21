import WUP.PauliTomography.UniformPairVote
import WUP.PauliTomography.UniformPairInvariant
import WUP.PauliTomography.UniformPairPolynomial
import WUP.PauliTomography.UniformPairRetry
import WUP.PauliTomography.UniformPilotTyped

/-! # Every branch of the voting loop feeds bounded rows to the paired retry tree -/
noncomputable section
namespace WUP.PauliTomography.UniformPair
open WUP.Foundations WUP.InfoGain WUP.WeakMeasurement WUP.FeedbackInfo UniformRetry
set_option maxHeartbeats 2000000

inductive VoteAudit {n : ℕ} (L U bits : ℕ) (F : E4RoundFamily n)
    (ok : ∀ {m}, (Fin m → PauliString n) → 1 ≤ m → (Fin m → RatPair) → Prop) :
    {t : ℕ} → AdaptiveBatchProtocol (QubitVec n) (Fin t → Fin L → Option Bool) 2 → Prop
  | halt {t : ℕ} (v : Fin t → Fin L → Option Bool) : VoteAudit L U bits F @ok (.halt v)
  | step {t m : ℕ} (P : Fin m → PauliString n) (hm : 1 ≤ m) (q : Fin m → RatPair)
      (ms : Fin (max 2 L) → ℕ) (hs : ∀ i, 0 < ms i)
      (head : F.Out m → (∀ i, Fin (ms i)) → Fin L → Option Bool)
      (tail : (Fin L → Option Bool) →
        AdaptiveBatchProtocol (QubitVec n) (Fin t → Fin L → Option Bool) 2)
      (hstep : ok P hm q) (hms : ∀ i, ms i ≤ U)
      (hnext : ∀ v, VoteAudit L U bits F @ok (tail v)) :
      VoteAudit L U bits F @ok (protoBind (F.run P hm q) fun o =>
        protoBind (picks (B:=2) (max 2 L) ms hs bits) fun j =>
          protoMap (fun rest => Fin.cons (head o j) rest) (tail (head o j)))

theorem drive_audit {n L U : ℕ} (labels : Fin L → PauliString n) (F : E4RoundFamily n)
    (R : ℕ) (p : Fin L → RatPair) (active : Fin L → Bool) (bits T : ℕ)
    (ok : ∀ {m}, (Fin m → PauliString n) → 1 ≤ m → (Fin m → RatPair) → Prop)
    (hok : ∀ {m} (P : Fin m → PauliString n) (hm : 1 ≤ m) (q : Fin m → RatPair),
      m ≤ 2*max 2 L → (∀ i, Small U (q i)) → ok P hm q)
    (hU : 2*max 2 L ≤ U) (hp : ∀ i, Small U (p i))
    (t : ℕ) (v : Fin (max 2 L) → ℕ) (hv : ∀ i, v i + t ≤ T) :
    VoteAudit L U bits F @ok (drive labels F R p active bits T t v) := by
  induction t generalizing v with
  | zero => exact .halt _
  | succ t ih =>
    rw [drive, runAlloc_eq _ _ _ _ (by intro i; have := hv i; omega)]
    have hb := alloc_bound (2^R) active v
    unfold dispatch
    dsimp only
    split
    · refine VoteAudit.step _ _ _ _ _ _
        (fun votes => drive labels F R p active bits T t (runUpdate (2^R) T active v votes))
        (hok _ _ _ hb ?_) ?_ ?_
      · intro i
        split
        · exact hp _
        · unfold Small RatPair.ofNat
          norm_num
          omega
      · intro i
        have hi := (Finset.single_le_sum (f:=alloc (2^R) active v) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)).trans (hb.trans hU)
        exact max_le (by omega) hi
      · intro votes
        rw [runUpdate_eq _ _ _ _ hv]
        exact ih _ (update_bound active v votes hv)
    · exact .halt _

end WUP.PauliTomography.UniformPair
