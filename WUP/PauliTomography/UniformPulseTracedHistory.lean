import WUP.PauliTomography.UniformPulseTracedTotal

/-! The existing audits use a fixed allowance per child or paired shot.
Refine these allowances using the concrete kernel inputs. The same exchange
rate then handles heterogeneous histories of arbitrary finite depth. -/
noncomputable section
namespace WUP.PauliTomography.PulseTrace
open WUP.Foundations WUP.WeakMeasurement WUP.InfoGain WUP.FeedbackInfo
set_option maxHeartbeats 3000000

theorem join {a b x y : ℕ} (h : Paid a x) (g : Paid b y) : Paid (a+b) (x+y) := by
  unfold Paid
  rw [add_add_add_comm]
  exact (Nat.add_le_add h g).trans (add _ _)

theorem history {ι : Type*} {budget : ℕ} (t : Finset ι) (cost bits : ι → ℕ)
    (h : ∀ i ∈ t, Paid (cost i) (bits i)) (hc : ∑ i ∈ t, cost i ≤ budget) :
    budget + ∑ i ∈ t, bits i ≤ charge budget := by
  apply reserve hc
  unfold Paid
  rw [← Finset.sum_add_distrib]
  exact (Finset.sum_le_sum h).trans (sum t cost)

theorem rows {n a : ℕ} (x : Fin n → ℕ) (h : ∀ i, Paid a (x i)) :
    Paid (n*a) (∑ i, x i) :=
  history Finset.univ (fun _ => a) x (fun i _ => h i) (by simp)

section
open UniformPublic UniformKernel UniformGroups
variable {U M idx : ℕ} {d : Schedule.Public} {P : Fin M → PauliString d.n}
  {s : DetRetryTreeState d.n M}

theorem record_paid (h : Schedule.Dispatch U d) (hM : M ≤ d.m)
    (hs : UniformGroups.Ready U d P idx s) (g : Fin s.groups.length) :
    let C := (s.groups.get g).2
    ∃ hk : C.k = 2^Nat.clog 2 C.k, ∀ (x : ReadoutTape C d.bits) (y : ReplayTape C d.bits),
      Paid (childBudget U) (readoutExtra C d.R d.sk hk x + replayExtra C d.R d.sk y) := by
  intro C
  obtain ⟨hk,hL,hr,hf⟩ := UniformGroups.circuit h hs g
  refine ⟨hk,fun x y => ?_⟩
  exact reserve (cost_le_child C h.hn ((hs.size g).trans (hM.trans h.hm)) hr
      ((hs.valid.2.1 g).le.trans h.hk) hL h.hR h.hsk h.hbits)
    (suffix _ (join (readout_paid C hk x (fun _ _ => 0) h.hRpos h.hskpos hf)
      (replay_paid C y h.hRpos h.hskpos hf)))

theorem cold_paid (h : Schedule.Dispatch U d) (hM : M ≤ d.m) (P : Fin M → PauliString d.n) :
    let C := detColdStartCircuit P ((2^d.h)^2) d.a d.k h.hkpos
    ∀ y : ReplayTape C d.bits, Paid (childBudget U) (replayExtra C d.R d.sk y) := by
  intro C y
  have hs := cold h hM P
  exact reserve (cost_le_child C h.hn (hM.trans h.hm) hs.radius h.hk hs.slots h.hR h.hsk h.hbits)
    (suffix _ (prepay _ (replay_paid C y h.hRpos h.hskpos hs.fits)))

theorem final_paid (h : Schedule.Dispatch U d) (hM : M ≤ d.m)
    (C : DetPauliSavedCircuit d.n M) (hc : Stored U d.bits M C) (hk : C.k = d.k)
    (hk' : C.k = 2^Nat.clog 2 C.k) (x : ReadoutTape C d.bits) :
    Paid (childBudget U) (readoutExtra C d.R d.sk hk' x) :=
  reserve (cost_le_child C h.hn (hM.trans h.hm) hc.radius (hk.le.trans h.hk)
    hc.slots h.hR h.hsk h.hbits)
    (suffix _ (suffix _ (readout_paid C hk' x (fun _ _ => 0) h.hRpos h.hskpos hc.fits)))
end

open UniformPair FeedbackRecord UniformPath
variable {n m G U : ℕ} {a : ℝ} {u : ℕ} {db : DetPairSavedBundle n m G}
    {p z : Fin m → RatPair} {R P b E : ℕ} {hr : 2 ≤ pauliR a}

theorem transition_paid (hp : 1 ≤ P) (h : CostedTransition U a u E hr db p z R P b) :
    (∀ g (l : Fin (db.circ g).L_mix),
      let c := db.circ g
      Paid (pulseBudget (fieldBits U)) (surcharge (verifTerms c.P_pos c.uExp (c.cF l)) R P)) ∧
    (∀ (j : Fin (2*rotStep (pauliR a) 1+1)) (t : Prefix a u db j.val),
      Paid (pulseBudget (fieldBits U)) (surcharge (trainTerms db.P_pos u
        (fun i => online a u db p z j t (.estimate i))) R P) ∧
      Paid (pulseBudget (fieldBits U)) (surcharge (verifTerms db.P_pos u
        (fun i => online a u db p z j t (.field i))) R P)) ∧
    (∀ t : Prefix a u db (2*rotStep (pauliR a) 1+1),
      let cc := build a u hr db p z t
      (∀ j, Paid (pulseBudget (fieldBits U))
        (surcharge (trainTerms cc.1.P_pos cc.1.uExp (cc.1.cHat j)) R P)) ∧
      (∀ j, Paid (pulseBudget (fieldBits U))
        (surcharge (verifTerms cc.2.P_pos cc.2.uExp (cc.2.cF j)) R P)) ∧
      (∀ j x y, Paid (pulseBudget (fieldBits U)) (surcharge (PulseTerm.branch
        cc.2.P_pos (cc.2.cF j) (RatPair.ofPow2Neg cc.2.uExp)
        ((PairDraw.qubitCode m).symm x) (midpointRat b y)) R P))) := by
  refine ⟨fun g l => reserve (h.initial g l) (prepay _ (pulse_le _ _ hp)),?_,?_⟩
  · intro j t
    obtain ⟨_,ht,hv⟩ := h.stages j t
    exact ⟨reserve ht (prepay _ (pulse_le _ _ hp)),reserve hv (prepay _ (pulse_le _ _ hp))⟩
  · intro t
    obtain ⟨_,ht,hv,hb⟩ := h.save t
    exact ⟨fun j => reserve (ht j) (prepay _ (pulse_le _ _ hp)),
      fun j => reserve (hv j) (prepay _ (pulse_le _ _ hp)),
      fun j x y => reserve (hb j x y) (prepay _ (pulse_le _ _ hp))⟩

end WUP.PauliTomography.PulseTrace
