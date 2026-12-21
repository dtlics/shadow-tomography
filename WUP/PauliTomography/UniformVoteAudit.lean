import WUP.PauliTomography.UniformRoundPaid
import WUP.PauliTomography.UniformDirectLoaded
import WUP.PauliTomography.UniformRunWords

/-! A derivation on the actual bind tree. The bound at a vote bind is the
cold reservation plus the recursive retry reservation plus the continuation.
Control registers are billed independently by pathOps. -/
noncomputable section
namespace WUP.PauliTomography.UniformPublic
open WUP.Foundations WUP.InfoGain WUP.WeakMeasurement UniformRetry
set_option maxHeartbeats 3000000

variable {U n M L E F : ℕ} {d : Schedule.Public}

def roundReserve (U R : ℕ) := stageBudget U + childOps (stageBudget U) R

inductive VoteAudit (h : Schedule.Dispatch U d) (L : ℕ) :
    ∀ t : ℕ, AdaptiveBatchProtocol (QubitVec d.n) (Fin t → Fin L → Option Bool) 2 → ℕ → Prop
  | halt {t} (v : Fin t → Fin L → Option Bool) (w : ℕ) : VoteAudit h L t (.halt v) w
  | step {t m w : ℕ} (P : Fin m → PauliString d.n) (hm : 1 ≤ m) (p : Fin m → RatPair)
      (head : DetRetryTreeOut d.n m → Fin L → Option Bool)
      (tail : (Fin L → Option Bool) →
        AdaptiveBatchProtocol (QubitVec d.n) (Fin t → Fin L → Option Bool) 2)
      (ok : RoundPaid h P hm p)
      (next : ∀ v, VoteAudit h L t (tail v) w) :
      VoteAudit h L (t+1) (protoBind (roundRAM uniformFiniteSynth1_of_finiteSK P d.h d.a hm
        d.k h.hkpos p d.R d.sk d.bits) fun o =>
          protoMap (fun rest => Fin.cons (head o) rest) (tail (head o))) (w + roundReserve U d.h)

theorem drive_audit (h : Schedule.Dispatch U d) (labels : Fin L → PauliString d.n)
    (outs : Fin (pauliV (dy d.a) d.J) → Fin d.n → Qubit × Qubit) (T t : ℕ)
    (v : Fin (max 2 L) → ℕ) (hs : DrivePaid h labels outs T t v) :
    VoteAudit h L t (drive uniformFiniteSynth1_of_finiteSK labels d.h d.a d.k h.hkpos
      (UniformPilot.params labels outs (le_max_left 1 _)) (UniformPilot.mask labels outs d.a)
      d.R d.sk d.bits T t v) (t * roundReserve U d.h) := by
  induction t generalizing v with
  | zero =>
    rw [drive]
    exact VoteAudit.halt _ _
  | succ t ih =>
    rw [DrivePaid] at hs
    rw [drive,Nat.succ_mul]
    unfold UniformRetry.dispatch
    dsimp only
    split
    · rename_i hm
      refine VoteAudit.step _ hm _ (fun o l =>
        if hl : l.val < max 2 L then
          runFirst (runAlloc (2^d.h) T (UniformPilot.mask labels outs d.a) v) o.voteSign
            ⟨l.val,hl⟩
        else none) (fun vote =>
          drive uniformFiniteSynth1_of_finiteSK labels d.h d.a d.k h.hkpos
            (UniformPilot.params labels outs (le_max_left 1 _)) (UniformPilot.mask labels outs d.a)
            d.R d.sk d.bits T t
            (runUpdate (2^d.h) T (UniformPilot.mask labels outs d.a) v vote))
        (hs.1.2 hm) (fun vote => ih _ (hs.2 vote))
    · exact VoteAudit.halt _ _

inductive RunAudit (h : Schedule.Dispatch U d) (M : ℕ) (st : ℕ → ℕ) :
    AdaptiveBatchProtocol (QubitVec d.n) (Fin M → ℕ) 2 → Prop
  | small (L K : ℕ)
      (loaded : UniformDirect.loaded d.n M L K st =
        UniformDirect.direct (readLabels d.n M L st) K)
      (cert : ResetTreeCert (UniformDirect.loaded d.n M L K st)
        (L*(K*1)) (L*(K*(3*d.n))) (2*d.n) (L*(K*(1+d.n)))) :
      RunAudit h M st (protoMap (restore d.n M L K st) (UniformDirect.direct (readLabels d.n M L st) K))
  | large (L T : ℕ)
      (body : (Fin (pauliV (dy d.a) d.J) → Fin d.n → Qubit × Qubit) →
        AdaptiveBatchProtocol (QubitVec d.n) (Fin T → Fin L → Option Bool) 2)
      (ok : ∀ outs, VoteAudit h L T (body outs) (T * roundReserve U d.h)) :
      RunAudit h M st (protoMap (restore d.n M L (2^d.a) st)
        (protoBind (protoRepeat (pauliV (dy d.a) d.J) (bellPilotStep d.n)) fun outs =>
          protoMap (UniformPilot.answers (readLabels d.n M L st) outs d.a) (body outs)))

theorem run_audit {P : Fin M → PauliString n} {st : ℕ → ℕ}
    (hr : Ready P E F (Nat.ceil pauliLambda) st)
    (h : ControllerPaid U (Schedule.ofInput P E F) M st) :
    RunAudit h.limits M st (runFromMemoryWords uniformFiniteSynth1_of_finiteSK n M st) := by
  let d := Schedule.ofInput P E F
  let L := st (M*n)
  let rows := readLabels n M L st
  let z := fun i => st (schedAt n M + i)
  obtain ⟨ha,hh,hk,_,hrt,hsk,hbits,_,hV,hflag⟩ := h.loaded.schedule
  change RunAudit h.limits M st (runWordsOnRows uniformFiniteSynth1_of_finiteSK M st rows
    (z 0) (z 3) (z 5) (z 14) (z 16) (z 17) (z 18) (z 21) (z 22) (z 19))
  change z 19 = (if d.M ≤ (2^d.a)^2 then 1 else 0) at hflag
  unfold runWordsOnRows
  rw [hflag]
  by_cases hrank : d.M ≤ (2^d.a)^2
  · rw [ite_eq_left hrank,ite_eq_left rfl]
    have hl : UniformDirect.loaded n M L (z 21) st = UniformDirect.direct rows (z 21) := by
      unfold rows L
      rw [hr.count,readLabels_eq hr.toUnique,UniformDirect.loaded_eq hr.toUnique]
    exact RunAudit.small _ _ hl (hl.symm ▸ UniformDirect.direct_cert rows (z 21))
  · obtain ⟨hn,hr',_⟩ := h.limits.hlarge hrank
    have hw : 4 ≤ d.n ∧ 2 ≤ d.h := ⟨hn,hr'⟩
    have hp : 1 ≤ d.k ∧ 0 < pauliV (dy d.a) d.J := ⟨h.limits.hkpos,le_max_left 1 _⟩
    change z 0 = d.a at ha
    change z 3 = d.h at hh
    change z 5 = d.k at hk
    change z 16 = d.R at hrt
    change z 17 = d.sk at hsk
    change z 18 = d.bits at hbits
    change z 22 = pauliV (dy d.a) d.J at hV
    rw [ite_eq_right hrank,ha,hh,hk,hrt,hsk,hbits,hV,
      ite_eq_right (by decide : (0:ℕ) ≠ 1),ite_eq_left hw,dite_eq_left hp]
    unfold largeWords
    exact RunAudit.large L (z 14) (fun outs =>
      drive uniformFiniteSynth1_of_finiteSK rows d.h d.a d.k hp.1
        (UniformPilot.params rows outs hp.2) (UniformPilot.mask rows outs d.a)
        d.R d.sk d.bits (z 14) (z 14) (fun _ => 0))
      (fun outs => drive_audit h.limits rows outs (z 14) (z 14) _ (h.stages outs))

end WUP.PauliTomography.UniformPublic
