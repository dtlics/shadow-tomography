import WUP.PauliTomography.UniformPairTransitionCost
import WUP.PauliTomography.UniformPairMoves
import WUP.PauliTomography.UniformPairVoteAudit
import WUP.PauliTomography.UniformPairController
import WUP.PauliTomography.UniformPairLoadedCost
import WUP.PauliTomography.UniformPairRowCost
import WUP.PauliTomography.UniformDirectLoaded

/-! # Work along the paired controller, from packed inputs to median words -/
noncomputable section
namespace WUP.PauliTomography.UniformPair
open WUP.Foundations WUP.InfoGain WUP.WeakMeasurement WUP.FeedbackInfo UniformPublic
set_option maxHeartbeats 3200000
set_option maxRecDepth 4500
variable {n L M E F U : ℕ} {P : Fin M → PauliString n} {m : ℕ → ℕ}

def retryBudget (U : ℕ) := transitionBudget U + 3 * moveBudget U

lemma retryBudget_poly : Poly retryBudget :=
  transitionBudget_poly.add ((Poly.const 3).mul moveBudget_poly)

lemma retryBudget_covers (R U : ℕ) :
    8^R * transitionBudget U + 3 * 8^R * moveBudget U = 8^R * retryBudget U := by
  unfold retryBudget
  rw [mul_add, ← mul_assoc, Nat.mul_comm (8^R) 3]

def RoundSafe (U R e rt sk b : ℕ) (ha : 3 ≤ e)
    {n l : ℕ} (P : Fin l → PauliString n) (hm : 1 ≤ l) (p : Fin l → RatPair) :=
  let V := pauliV ((2:ℝ)^(-(e:ℤ))) (2^R)
  let C := detPairColdStartCircuit P ((2^R)^2) e
  l ≤ U ∧ V ≤ U ∧
  (∀ j z q, bellCompareWork C rt sk b (fieldBits U) j z q ≤ pulseBudget (fieldBits U)) ∧
  ∀ ys : Fin V → Fin n → Qubit × Qubit,
    let z := fun i => tally (le_max_left 1 _) (P i) ys
    let active := Finset.univ.filter fun i => initialPass (p i) (z i) = true
    let st : DetPairRetryState n l :=
      ⟨active, [⟨l,C⟩], fun i _ => ⟨⟨0,by simp⟩, i⟩, z⟩
    (∀ i, tallyWork n V + guardWork (p i) (z i) ≤ guardBudget U + guardBudget U) ∧
    let sub := retryCore @transition P R e (strength_le ha) hm p rt sk b R 0 true (2^R) st
    TransitionCalls rt sk b U sub (8^R * transitionBudget U) ∧
    Moves U sub (3 * 8^R * moveBudget U) ∧
    8^R * transitionBudget U + 3 * 8^R * moveBudget U ≤ 8^R * retryBudget U

theorem round_safe {l R e rt sk b : ℕ}
    (ha : 3 ≤ e) (P : Fin l → PauliString n) (hm : 1 ≤ l) (p : Fin l → RatPair)
    (hU : 2 ≤ U) (hn : n ≤ U) (hl : l ≤ U) (hν : 2^R ≤ U)
    (hr : pauliR ((2:ℝ)^(-(e:ℤ))) ≤ U) (hb : pairB ((2:ℝ)^(-(e:ℤ))) ≤ U)
    (hv : pauliV ((2:ℝ)^(-(e:ℤ))) (2^R) ≤ U)
    (ht : ∀ j, pauliScheduleStrengthExp ((2^R)^2) l e j ≤ U)
    (hs : pauliStartStrengthExp ((2^R)^2) l e ≤ U)
    (hR : 1 ≤ rt) (hrt : rt ≤ U) (hP : 1 ≤ sk) (hsk : sk ≤ U) (hbits : b ≤ U)
    (hp : ∀ i, Small U (p i)) :
    RoundSafe U R e rt sk b ha P hm p := by
  refine ⟨hl,hv,?_,?_⟩
  · obtain ⟨hu,hc,_,hf⟩ := cold_fits P hU hs
    exact bellCompareWork_le _ (widen hn) (widen hl) (widen hu) (widen hc)
      hR (widen hrt) hP (widen hsk) (widen hbits) hf
  · intro ys
    dsimp only
    rw [tally_ext,pass_ext,retryCore_eq pulseSK @transition transition_ext]
    constructor
    · intro i
      have hz := bell_small (le_max_left 1 _) (P i) ys hv
      exact Nat.add_le_add (tally_cost hn hv)
        (guard_cost (hp i).1 (hp i).2 hz.1 hz.2)
    · refine ⟨?_, round_moves P R e (strength_le ha) hm p rt sk b U hU hl hν
        hr hb ht hv hp hs hn ys, (retryBudget_covers R U).le⟩
      exact (round_audit pulseSK P R e (strength_le ha) hm p rt sk b U hU hl hν
        hr hb ht hv hp hs ys).2.1.transitions hn hR hrt hP hsk hbits

def VoteSafe (U : ℕ) (labels : Fin L → PauliString n) (e R T rt sk b V : ℕ) :=
  2*max 2 L ≤ U ∧ b ≤ U ∧
  (∀ ms : Fin (max 2 L) → ℕ, (∀ i, ms i ≤ U) → picksWork (max 2 L) ms b ≤ picksBudget U) ∧
  (∀ active : Fin L → Bool, ∀ votes : Fin T → Fin L → Option Bool,
    UniformRetry.pathOps R T active T (fun _ => 0) votes + T * rowWork L ≤
      UniformRetry.controllerBudget L R T) ∧
  ∀ (ha : 3 ≤ e) (hV : 0 < V) (ys : Fin V → Fin n → Qubit × Qubit),
    let f := family @transition n R e rt sk b ha
    VoteAudit L U b f (@RoundSafe U R e rt sk b ha n)
      (drive labels f R (UniformPilot.params labels ys hV)
        (UniformPilot.mask labels ys e) b T T (fun _ => 0))

theorem vote_safe {d : ℕ} {ε : ℝ} {prm : PairNoCapParams (max 2 L) d ε}
    (fit : PairFits U n M E F prm) (labels : Fin L → PauliString n) :
    VoteSafe U labels prm.aExp prm.hExp (16*prm.J/prm.ν)
      (sliceCount prm) (synthPrecision prm) (coinPrecision prm) (pauliV prm.a prm.J) := by
  have hU := fit.big
  have hl := fit.hm
  refine ⟨hl,fit.hbits,fun _ h => picksWork_le (by omega) h fit.hbits,
    paired_path_work _ _,?_⟩
  intro ha hV ys
  refine drive_audit _ _ _ _ _ _ _ _ ?_ hl ?_ _ _ (by simp)
  · intro l P hm q hm' hq
    refine round_safe ha P hm q (by omega) fit.hn (hm'.trans hl) fit.hnu ?_ ?_ ?_
      ?_ ?_ (le_max_left 1 _) fit.htrot (le_max_left 1 _) fit.hsk fit.hbits hq
    · rw [← prm.ha_eq]; exact fit.hR
    · rw [← prm.ha_eq]; exact fit.hB
    · rw [← prm.ha_eq]; exact fit.hVnu
    · intro j
      exact Nat.lt_two_pow_self.le.trans (fit.strength hm' j)
    · exact Nat.lt_two_pow_self.le.trans (fit.start hm')
  · rw [UniformPilot.params_spec]
    exact fun i => bell_small hV (labels i) ys fit.hV

/-- In the direct branch the shot controller reads the Pauli digits from the
packed input, including repeated and identity rows restored by the final map. -/
def DirectSafe (n M : ℕ) (m : ℕ → ℕ) :=
  let L := m (M*n)
  let K := m (schedAt n M + 21)
  let p := UniformDirect.loaded n M L K m
  m (schedAt n M + 19) = 1 →
    runFromMemoryWords n M m = protoMap (restore n M L K m) p ∧
    ResetTreeCert p (L*(K*1)) (L*(K*(3*n))) (2*n) (L*(K*(1+n))) ∧
    ∀ τ : p.Transcript, ∀ i, AdaptiveBatchProtocol.transcriptOut τ i ≤ 2*K

theorem direct_safe (hr : Ready P E F (Nat.ceil pairLambda) m) : DirectSafe n M m := by
  intro hf
  rw [hr.count,UniformDirect.loaded_eq hr.toUnique]
  refine ⟨?_,UniformDirect.direct_cert _ _,UniformDirect.direct_bound _ _⟩
  dsimp only [runFromMemoryWords,runWordsOnRows]
  rw [ite_eq_left hf,hr.count,readLabels_eq hr.toUnique]

def LoadedSafe (n M U : ℕ) (m : ℕ → ℕ) :=
  let z := fun i => m (schedAt n M + i)
  DirectSafe n M m ∧ VoteSafe U (readLabels n M (m (M*n)) m) (z 0) (z 3) (z 14) (z 16) (z 17) (z 18) (z 22)

theorem loaded_safe (he : 1 ≤ E) (hr : Ready P E F (Nat.ceil pairLambda) m)
    {prm : PairNoCapParams (max 2 (labelSet P).card) ((pauliCommMatrix P).rank/2)
      (min (dy E) (1/2))} (fit : PairFits U n M E F prm) :
    LoadedSafe n M U m := by
  let p := UniformPair.ofInput P E F
  have hM' : 2 ≤ p.M := le_max_left 2 _
  obtain ⟨ha,hh,hj,hν,_⟩ := Schedule.canonical p he prm
  have hs := schedule_exact p hM' rfl he prm
  simp only [Prod.mk.injEq] at hs
  obtain ⟨hR,hsk,hb,_,hV,_⟩ := hs
  dsimp only [LoadedSafe]
  refine ⟨direct_safe hr,?_⟩
  rw [hr.count,readLabels_eq hr.toUnique]
  rw [show m (schedAt n M + 0) = p.a from hr.values 0,
    show m (schedAt n M + 3) = p.h from hr.values 3,
    show m (schedAt n M + 14) = 16*p.J/2^p.h from hr.values 14,
    show m (schedAt n M + 16) = p.pairR from hr.values 16,
    show m (schedAt n M + 17) = p.pairSk from hr.values 17,
    show m (schedAt n M + 18) = p.pairBits from hr.values 18,
    show m (schedAt n M + 22) = Schedule.shots p.a p.J from hr.values 22]
  rw [← hsk,← hb,← hV,← hR,ha,hν,hh,hj]
  exact vote_safe fit (labels P)

def controllerWork :=
  loadedWork (fun u => pulseBudget (fieldBits u)) guardBudget picksBudget retryBudget

theorem algorithm_work :
    ∃ A d : ℕ, ∀ {n M E F U : ℕ} {P : Fin M → PauliString n},
      1 ≤ E → ∀ prm : PairNoCapParams (max 2 (labelSet P).card)
        ((pauliCommMatrix P).rank/2) (min (dy E) (1/2)), PairFits U n M E F prm →
      let m := publicMemory P E F
      LoadedSafe n M U m ∧ controllerWork n M E F U m ≤ A*(U+1)^d := by
  obtain ⟨a,d,h⟩ := loadedWork_poly (pulseBudget_poly.comp fieldBits_poly)
    guardBudget_poly picksBudget_poly retryBudget_poly
  refine ⟨a,d,?_⟩
  intro n M E F U P he prm fit
  have hr := memory_ready P E F
  exact ⟨loaded_safe he hr fit,h he hr prm fit⟩

end WUP.PauliTomography.UniformPair
