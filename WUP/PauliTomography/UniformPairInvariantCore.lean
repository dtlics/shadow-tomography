import WUP.PauliTomography.UniformPairTape
import WUP.PauliTomography.StructuralE4Retry

/-! All-history coefficient bounds for the paired retry tree. -/
namespace WUP.PauliTomography.UniformPair

open WUP.Foundations WUP.GeneralTomography WUP.InfoGain WUP.WeakMeasurement
open WUP.FeedbackInfo AdaptiveBatchProtocol
noncomputable section
set_option maxHeartbeats 2000000

variable {U n m G : ℕ}

def VerifFits (U : ℕ) (c : DetPairVerifCircuit n m) : Prop :=
  c.uExp ≤ U ∧ c.rRot ≤ U ∧ (∀ j, Fits U (c.c0 j)) ∧ (∀ j i, Fits U (c.cF j i))

def TrainFits (U : ℕ) (c : DetPairTrainCircuit n m) : Prop :=
  c.uExp ≤ U ∧ c.rRot ≤ U ∧ ∀ j i, Fits U (c.cHat j i)

def Invariant (U : ℕ) (st : DetPairRetryState n m) : Prop :=
  (∀ i, Small U (st.zPrev i)) ∧
    ∀ g : Fin st.groups.length, (st.groups.get g).1 ≤ U ∧ VerifFits U (st.groups.get g).2

lemma bell_small {V : ℕ} (hV : 0 < V) (P : PauliString n)
    (outs : Fin V → Fin n → Qubit × Qubit) (hu : V ≤ U) :
    Small U (bellTallyRat hV P outs) := by
  have ht : |bellTallyInt P outs| ≤ (V : ℤ) := by
    calc
      _ ≤ ∑ j, |bellPauliSignInt P (outs j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin V, (1 : ℤ) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have h : |(bellPauliSignInt P (outs j) : ℝ)| ≤ 1 := by
          rw [bellPauliSignInt_cast]
          exact abs_le.mpr (bellPauliSign_bounds _ _)
        exact_mod_cast h
      _ = _ := by simp
  change (bellTallyInt P outs).natAbs ≤ 4 * U ∧ 4 * V ≤ 4 * U
  have h : (bellTallyInt P outs).natAbs ≤ V := by
    exact_mod_cast (show ((bellTallyInt P outs).natAbs : ℤ) ≤ V by
      rw [Int.natCast_natAbs]; exact ht)
  omega

lemma Invariant.restrict {st : DetPairRetryState n m} (h : Invariant U st)
    (S : Finset (Fin m)) (hs : S ⊆ st.active) : Invariant U (st.restrict S hs) :=
  ⟨h.1, h.2⟩

lemma Invariant.merge {s t : DetPairRetryState n m} (hs : Invariant U s) (ht : Invariant U t) :
    Invariant U (s.merge t) := by
  constructor
  · intro i
    change Small U (if i ∈ s.active then s.zPrev i else t.zPrev i)
    split
    · exact hs.1 i
    · exact ht.1 i
  · intro g
    have hg : g.val < (s.groups ++ t.groups).length := g.isLt
    let Good := fun z : Σ m', DetPairVerifCircuit n m' => z.1 ≤ U ∧ VerifFits U z.2
    change Good ((s.groups ++ t.groups)[g.val]'hg)
    by_cases h : g.val < s.groups.length
    · rw [List.getElem_append_left h]
      exact hs.2 ⟨g.val,h⟩
    · rw [List.getElem_append_right (Nat.le_of_not_lt h)]
      exact ht.2 ⟨g.val - s.groups.length, by rw [List.length_append] at hg; omega⟩

def Built (U : ℕ) : Prop :=
  ∀ {n m G : ℕ} (a : ℝ) (uExp : ℕ) (hr : 2 ≤ pauliR a)
    (db : DetPairSavedBundle n m G) (p z : Fin m → RatPair)
    (h : DepPrefix (pairTransitionStepV a ((2 : ℝ) ^ (-(uExp : ℤ))) db.toIdeal)
      (2 * rotStep (pauliR a) 1 + 1)), m ≤ U → db.tExp ≤ U → uExp ≤ U →
    pauliR a ≤ U → pairB a ≤ U → (∀ i, Small U (p i)) → (∀ i, Small U (z i)) →
    let cc := detPairTransitionBuildCircuits a uExp hr db p z h
    TrainFits U cc.1 ∧ VerifFits U cc.2

def OutputFits (U : ℕ) (out : DetPairTransitionOut n m) : Prop :=
  TrainFits U out.outTrain ∧ VerifFits U out.outVerif ∧ ∀ i, Small U (out.zNew i)

/-- A derivation records every executed transition and both of its saved fields.
Each leaf contributes one call. Bind checks the next derivation for every actual
transcript of the first computation, including transcripts of probability zero. -/
inductive Audit (synth : UniformFiniteSynth1) (R_trot p_sk p_bits U : ℕ) {n m : ℕ} :
    AdaptiveBatchProtocol (QubitVec n) (DetPairRetryOut n m) 2 → ℕ → Prop
  | halt (o : DetPairRetryOut n m) : Audit synth R_trot p_sk p_bits U (.halt o) 0
  | step {M G : ℕ} (hm : 1 ≤ M) (aExp uExp E : ℕ) (fin : Bool)
      (ha : (2 : ℝ) ^ (-(aExp : ℤ)) ≤ 1 / 8)
      (db : DetPairSavedBundle n M G) (p z : Fin M → RatPair)
      (f : DetPairTransitionOut n M → DetPairRetryOut n m)
      (hm' : M ≤ U) (ht : db.tExp ≤ U) (hu : uExp ≤ U)
      (hG : G ≤ U) (hr : pauliR ((2 : ℝ)^(-(aExp:ℤ))) ≤ U)
      (hb : pairB ((2 : ℝ)^(-(aExp:ℤ))) ≤ U)
      (hv : pauliV ((2 : ℝ)^(-(aExp:ℤ))) E ≤ U)
      (hp : ∀ i, Small U (p i)) (hz : ∀ i, Small U (z i))
      (hg : ∀ g, db.mGrp g ≤ U ∧ VerifFits U (db.circ g))
      (hout : ∀ τ : (detPairTransitionProto synth hm aExp uExp E fin ha db p z R_trot p_sk p_bits).Transcript,
        OutputFits U (transcriptOut τ)) :
      Audit synth R_trot p_sk p_bits U (protoMap f (detPairTransitionProto synth hm aExp uExp E fin ha db p z R_trot p_sk p_bits)) 1
  | map {P : AdaptiveBatchProtocol (QubitVec n) (DetPairRetryOut n m) 2} {C} (f : DetPairRetryOut n m → DetPairRetryOut n m)
      (h : Audit synth R_trot p_sk p_bits U P C) : Audit synth R_trot p_sk p_bits U (protoMap f P) C
  | bind {P : AdaptiveBatchProtocol (QubitVec n) (DetPairRetryOut n m) 2} {C D} {f : DetPairRetryOut n m → AdaptiveBatchProtocol (QubitVec n) (DetPairRetryOut n m) 2}
      (h : Audit synth R_trot p_sk p_bits U P C) (hf : ∀ τ : P.Transcript, Audit synth R_trot p_sk p_bits U (f (transcriptOut τ)) D) :
      Audit synth R_trot p_sk p_bits U (protoBind P f) (C+D)
  | mono {P : AdaptiveBatchProtocol (QubitVec n) (DetPairRetryOut n m) 2} {C D} (h : Audit synth R_trot p_sk p_bits U P C) (hle : C ≤ D) : Audit synth R_trot p_sk p_bits U P D

def Sized (U L : ℕ) (st : DetPairRetryState n m) := Invariant U st ∧ st.groups.length ≤ L

lemma Sized.merge {s t : DetPairRetryState n m} {L : ℕ}
    (hs : Sized U L s) (ht : Sized U L t) : Sized U (2*L) (s.merge t) := by
  refine ⟨hs.1.merge ht.1, ?_⟩
  change (s.groups ++ t.groups).length ≤ 2*L
  rw [List.length_append, two_mul]
  exact Nat.add_le_add hs.2 ht.2

def Certified (synth : UniformFiniteSynth1) (rt sk bits U : ℕ) (P : AdaptiveBatchProtocol (QubitVec n) (DetPairRetryOut n m) 2) (C L : ℕ) :=
  Audit synth rt sk bits U P C ∧ ∀ τ : P.Transcript, Sized U L (transcriptOut τ).passedState

end
end WUP.PauliTomography.UniformPair
