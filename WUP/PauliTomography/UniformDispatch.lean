import WUP.PauliTomography.UniformPublicRun

/-! Public call-site bounds, including the legal reset width on the large branch. -/
noncomputable section
namespace WUP.PauliTomography.Schedule
open WUP.Foundations WUP.InfoGain WUP.WeakMeasurement WUP.FeedbackInfo
open WUP.GeneralTomography UniformPublic
set_option maxHeartbeats 2000000

structure Dispatch (U : ℕ) (p : Public) : Prop where
  big : 400000 ≤ U
  hn : p.n ≤ U
  hm : p.m ≤ U
  ha : 2^p.a ≤ U
  hJ : p.J ≤ U
  hnu : 2^p.h ≤ U
  hH : (2^p.h)^2 ≤ U
  hT : 16*p.J / 2^p.h ≤ U
  hk : p.k ≤ U
  hkpos : 1 ≤ p.k
  hkpow : p.k = 2^Nat.clog 2 p.k
  hL : p.L ≤ U
  ht : p.t ≤ U
  hR : p.R ≤ U
  hsk : p.sk ≤ U
  hbits : p.bits ≤ U
  hRpos : 1 ≤ p.R
  hskpos : 1 ≤ p.sk
  hV : pauliV (dy p.a) p.J ≤ U
  hVnu : pauliV (dy p.a) (2^p.h) ≤ U
  hr : pauliR (dy p.a) ≤ U
  hs : pauliS (dy p.a) ≤ U
  hB : pauliB (dy p.a) ≤ U
  hN : pauliN (dy p.a) ≤ U
  hdir : direct p.a p.J ≤ U
  hreps : p.repeats ≤ U
  hlarge : ¬ p.M ≤ (2^p.a)^2 → 4 ≤ p.n ∧ 2 ≤ p.h ∧ 4*p.k ≤ p.n


  hVJwidth : pauliV (dy p.a) p.J + 2 ≤ U
  hVwidth : pauliV (dy p.a) (2^p.h) + 2 ≤ U
  hSlots : ∀ {M m : ℕ}, M ≤ p.m → m ≤ M → ∀ i,
    4^pauliSlotCountExp m p.k (pauliScheduleStrengthExp ((2^p.h)^2) M p.a i) ≤ U
  hStrength : ∀ {M : ℕ}, M ≤ p.m → ∀ i, pauliScheduleStrengthExp ((2^p.h)^2) M p.a i ≤ U

end WUP.PauliTomography.Schedule
