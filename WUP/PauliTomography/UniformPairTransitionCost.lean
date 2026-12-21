import WUP.PauliTomography.UniformPairTransition
import WUP.PauliTomography.UniformPairPulseBounds
import WUP.PauliTomography.UniformPairInvariantCore

/-! Per-history work for a paired transition. Each prefix contributes its
field requests, measurements and offset cells. Replay includes the Bell
draw and both replicated readouts. The final five tests and the new tally
are charged for every position even if final verification is skipped. -/

namespace WUP.PauliTomography.UniformPair
open WUP.Foundations WUP.InfoGain WUP.FeedbackInfo FeedbackRecord UniformPath

variable {n m G U : ℕ} {a : ℝ} {u : ℕ} {db : DetPairSavedBundle n m G}
    {p z : Fin m → RatPair} {d : ℕ}

open WUP.WeakMeasurement AdaptiveBatchProtocol
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
noncomputable section

def shotBudget (m G U : ℕ) :=
  (G+1)*pulseBudget (fieldBits U) + m*(offsetBudget U + fieldWork U)

def transitionPrice (m G r B V U : ℕ) :=
  let s := 256*r
  let path := (s*B + 2*s*B)*shotBudget m G U
  let save := s*(2*m+1)*fieldWork U
  let verify := (3*V)*pulseBudget (fieldBits U)
  let classify := 6*m*guardBudget U
  path + save + verify + classify

def transitionBudget (U : ℕ) := transitionPrice U U U U U U

theorem transitionBudget_poly : Poly transitionBudget := by
  have x := Poly.id
  have c := Poly.const
  have s := (c 256).mul x
  have w := pulseBudget_poly.comp fieldBits_poly
  have f := fieldWork_poly
  have sh : Poly (fun U => shotBudget U U U) :=
    ((x.add (c 1)).mul w).add (x.mul (offsetBudget_poly.add f))
  have path := ((s.mul x).add (((c 2).mul s).mul x)).mul sh
  have save := (s.mul (((c 2).mul x).add (c 1))).mul f
  exact ((path.add save).add (((c 3).mul x).mul w)).add (((c 6).mul x).mul guardBudget_poly)

lemma widen {x : ℕ} (hx : x ≤ U) : x ≤ fieldBits U :=
  hx.trans ((Nat.le_add_right _ 8).trans (fieldBits_ge U))

/-- Universal over all selector results, shots, prefixes and Bell rows. -/
structure CostedTransition (U : ℕ) (a : ℝ) (u E : ℕ) (hr : 2 ≤ pauliR a)
    (db : DetPairSavedBundle n m G) (p z : Fin m → RatPair) (R P b : ℕ) : Prop where
  total : transitionPrice m G (pauliR a) (pairB a) (pauliV a E) U ≤ transitionBudget U
  offsets : ∀ k : ℕ, offsetWork (if k = 0 then db.tExp else u) ≤ offsetBudget U
  initial : ∀ g (l : Fin (db.circ g).L_mix),
    verifReadoutWork (db.circ g) R P b (fieldBits U) l ≤ pulseBudget (fieldBits U)
  stages : ∀ (j : Fin (2*rotStep (pauliR a) 1+1)) (h : Prefix a u db j.val),
    (∀ k, (request a u db p z h j k).Ready U) ∧
    trainPOVMWork db.P_pos u (fun i => online a u db p z j h (.estimate i)) R P
      (fieldBits U) ≤ pulseBudget (fieldBits U) ∧
    verifPOVMWork db.P_pos u (fun i => online a u db p z j h (.field i)) R P
      (fieldBits U) ≤ pulseBudget (fieldBits U)
  save : ∀ h : Prefix a u db (2*rotStep (pauliR a) 1+1),
    (∀ j k, (request a u db p z h j k).Ready U) ∧
    let cc := build a u hr db p z h
    (∀ j, trainReadoutWork cc.1 R P b (fieldBits U) j ≤ pulseBudget (fieldBits U)) ∧
    (∀ j, verifReadoutWork cc.2 R P b (fieldBits U) j ≤ pulseBudget (fieldBits U)) ∧
    (∀ j x y, bellCompareWork cc.2 R P b (fieldBits U) j x y ≤ pulseBudget (fieldBits U))
  tally : tallyWork n (pauliV a E) ≤ guardBudget U
  votes : voteWork u (pauliV a E) ≤ guardBudget U
  decisions : ∀ (i : Fin m) (ys : Fin (pauliV a E) → Fin n → Qubit × Qubit)
      (x y : Fin (pauliV a E) → Qubit),
    let q := UniformPair.tally (le_max_left 1 _) (db.P_pos i) ys
    guardWork (p i) q ≤ guardBudget U ∧
    passedWork (p i) q (vote u x) (vote u y) ≤ guardBudget U ∧
    signWork (vote u x) ≤ guardBudget U

variable {R P b E : ℕ}

theorem costed (hr : 2 ≤ pauliR a)
    (hn : n ≤ U) (hR : 1 ≤ R) (hRU : R ≤ U) (hP : 1 ≤ P) (hPU : P ≤ U) (hbu : b ≤ U)
    (hm : m ≤ U) (ht : db.tExp ≤ U) (hu : u ≤ U)
    (hG : G ≤ U) (hr' : pauliR a ≤ U) (hb : pairB a ≤ U) (hv : pauliV a E ≤ U)
    (hp : ∀ i, Small U (p i)) (hz : ∀ i, Small U (z i))
    (hg : ∀ g, db.mGrp g ≤ U ∧ VerifFits U (db.circ g)) :
    CostedTransition U a u E hr db p z R P b := by
  refine ⟨?_, ?_, ?_, ?_, ?_, tally_cost hn hv, vote_cost hu hv, ?_⟩
  · dsimp only [transitionBudget, transitionPrice, shotBudget]
    gcongr
  · intro k
    apply offsetWork_le
    split <;> assumption
  · intro g
    obtain ⟨hm',hu',hr'',_,hc⟩ := hg g
    exact verifReadoutWork_le _ (widen hn) (widen hm') (widen hu') (widen hr'')
      hR (widen hRU) hP (widen hPU) (widen hbu) hc
  · intro j h
    have hY : ∀ k : Fin j.val, pairExt a u db p z j h ⟨k.val, k.isLt.trans j.isLt⟩ =
        readings a u db p z h k := by
      intro k
      funext i
      dsimp only [pairExt, readings]
      rw [dite_eq_left k.isLt]
    have hx := request_ready p z h (j.isLt.le.trans (by rw [rotStep_one_eq]))
      (j := j) le_rfl (pairExt a u db p z j h) hY hm ht hu hr' hb hp hz
    exact ⟨hx, trainPOVMWork_le _ _ _ (widen hn) (widen hm) (widen hu)
      hR (widen hRU) hP (widen hPU) (fun i => (hx (.estimate i)).fits),
      verifPOVMWork_le _ _ _ (widen hn) (widen hm) (widen hu)
      hR (widen hRU) hP (widen hPU) (fun i => (hx (.field i)).fits)⟩
  · intro h
    refine ⟨fun j => request_ready p z h (by rw [rotStep_one_eq]) j.isLt.le
      (readings a u db p z h) (fun _ => rfl) hm ht hu hr' hb hp hz, ?_⟩
    rw [build_eq]
    let cc := detPairTransitionBuildCircuits a u hr db p z h
    obtain ⟨htc,_,hvc⟩ := build_fits a u hr db p z h hm ht hu hr' hb hp hz
    exact ⟨trainReadoutWork_le cc.1 (widen hn) (widen hm) (widen hu) (widen hr')
      hR (widen hRU) hP (widen hPU) (widen hbu) htc,
      verifReadoutWork_le cc.2 (widen hn) (widen hm) (widen hu) (widen hr')
      hR (widen hRU) hP (widen hPU) (widen hbu) hvc,
      bellCompareWork_le cc.2 (widen hn) (widen hm) (widen hu) (widen hr')
      hR (widen hRU) hP (widen hPU) (widen hbu) hvc⟩
  · intro i ys x y
    have htally : @tally = @bellTallyRat := by
      funext n V hV Q x
      exact tally_eq ..
    simp only [htally, vote_eq]
    obtain ⟨h1,h2⟩ := hp i
    obtain ⟨h3,h4⟩ := bell_small (le_max_left 1 _) (db.P_pos i) ys hv
    exact ⟨guard_cost h1 h2 h3 h4, passed_cost h1 h2 h3 h4 hu hv x y, sign_cost hu hv x⟩

/-- Counts only calls to the transition kernel. The finite outer
scheduler accounts for its maps, routing, and retry decisions separately. -/
inductive TransitionCalls (R P b U : ℕ) {n m : ℕ} :
    AdaptiveBatchProtocol (QubitVec n) (DetPairRetryOut n m) 2 → ℕ → Prop
  | halt (o : DetPairRetryOut n m) : TransitionCalls R P b U (.halt o) 0
  | step {M G : ℕ} (hm : 1 ≤ M) (aExp uExp E : ℕ) (fin : Bool)
      (ha : (2:ℝ)^(-(aExp:ℤ)) ≤ 1/8)
      (db : DetPairSavedBundle n M G) (p z : Fin M → RatPair)
      (f : DetPairTransitionOut n M → DetPairRetryOut n m)
      (hr : 2 ≤ pauliR ((2:ℝ)^(-(aExp:ℤ))))
      (cost : CostedTransition U ((2:ℝ)^(-(aExp:ℤ))) uExp E hr db p z R P b) :
      TransitionCalls R P b U
        (protoMap f (transition hm aExp uExp E fin ha db p z R P b)) (transitionBudget U)
  | map {S C} (f : DetPairRetryOut n m → DetPairRetryOut n m)
      (h : TransitionCalls R P b U S C) : TransitionCalls R P b U (protoMap f S) C
  | bind {S C D} {f : DetPairRetryOut n m → AdaptiveBatchProtocol (QubitVec n) (DetPairRetryOut n m) 2}
      (h : TransitionCalls R P b U S C)
      (hf : ∀ τ : S.Transcript, TransitionCalls R P b U (f (transcriptOut τ)) D) :
      TransitionCalls R P b U (protoBind S f) (C+D)
  | mono {S C D} (h : TransitionCalls R P b U S C) (hle : C ≤ D) :
      TransitionCalls R P b U S D

theorem Audit.transitions {S : AdaptiveBatchProtocol (QubitVec n) (DetPairRetryOut n m) 2}
    {C : ℕ} (h : Audit pulseSK R P b U S C) (hn : n ≤ U)
    (hR : 1 ≤ R) (hRU : R ≤ U) (hP : 1 ≤ P) (hPU : P ≤ U) (hbu : b ≤ U) :
    TransitionCalls R P b U S (C*transitionBudget U) := by
  induction h with
  | halt o => rw [zero_mul]; exact .halt o
  | step hm aExp uExp E fin ha db p z f hm' ht hu hG hr hb hv hp hz hg _ =>
    rw [one_mul, ← transition_eq]
    have h2 := pairRank_two (by positivity : 0 < (2:ℝ)^(-(aExp:ℤ))) ha ⟨aExp,rfl⟩
    exact .step hm aExp uExp E fin ha db p z f h2
      (costed h2 hn hR hRU hP hPU hbu hm' ht hu hG hr hb hv hp hz hg)
  | map f _ ih => exact .map f ih
  | bind _ _ ih ik => rw [add_mul]; exact .bind ih ik
  | mono _ hle ih => exact .mono ih (Nat.mul_le_mul_right _ hle)

end
end WUP.PauliTomography.UniformPair
