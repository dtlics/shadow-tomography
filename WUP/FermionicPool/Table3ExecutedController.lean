import WUP.FermionicPool.Table3Rows12Core
import WUP.FermionicPool.Table3DetRAM

/-! # Executed Table 3 decisions
The decision program is fixed before acquisition. Each transcript pays the actual
cost of the path this program takes, even for an intermediate decision selecting
the next measurement. The entry state and output interpretation are explicit.
-/

noncomputable section
namespace WUP.FermionicPool
open WUP.Foundations CostedBatchProtocol
open scoped Classical

set_option maxHeartbeats 900000

variable {n B R M W : ℕ} {A Out : Type}

def runDecision (n B : ℕ) (p : SRamProg R M W) (st : SRamState R M W)
    (next : SRamState R M W → CostedBatchProtocol (QubitVec n) Out B) :
    CostedBatchProtocol (QubitVec n) Out B :=
  costedBind ((realizedDetRAM n B p).toCosted st) next

def attachDecision (P : CostedBatchProtocol (QubitVec n) A B)
    (p : SRamProg R M W) (init : A → SRamState R M W)
    (next : SRamState R M W → CostedBatchProtocol (QubitVec n) Out B) :
    CostedBatchProtocol (QubitVec n) Out B :=
  costedBind P (fun a => runDecision n B p (init a) next)

def finishDecision (P : CostedBatchProtocol (QubitVec n) A B)
    (p : SRamProg R M W) (init : A → SRamState R M W)
    (decode : SRamState R M W → Out) : CostedBatchProtocol (QubitVec n) Out B :=
  attachDecision P p init (fun st => .halt (decode st) 0 0)

theorem runDecision_exact (n B : ℕ) (p : SRamProg R M W) (hp : sramMaxCoins p = 0)
    (st : SRamState R M W) (next : SRamState R M W → CostedBatchProtocol (QubitVec n) Out B) :
    runDecision n B p st next =
      addEntryCost (sramBitOps p (fun _ => false) st) 0
        (next (sramFinalState p (fun _ => false) st)) := by
  obtain ⟨_,_,_,_,_,_,h⟩ := realizedDetRAM_spec n B p hp
  unfold runDecision
  rw [h st]
  rfl

theorem runDecision_pure (n B : ℕ) (p : SRamProg R M W) (hp : sramMaxCoins p = 0)
    (st : SRamState R M W) (next : SRamState R M W → CostedBatchProtocol (QubitVec n) Out B)
    (hn : ∀ s, IsPureCliffordRealizedTree (next s)) :
    IsPureCliffordRealizedTree (runDecision n B p st next) := by
  obtain ⟨hs,hd,_⟩ := realizedDetRAM_spec n B p hp
  exact .bindRealized _ st hs (hd st) next hn

private lemma bindEntry {d : Type} [Fintype d] [DecidableEq d] (b q : ℕ)
    (P : CostedBatchProtocol d A B) (K : A → CostedBatchProtocol d Out B) :
    costedBind (addEntryCost b q P) K = addEntryCost b q (costedBind P K) := by
  cases P with
  | halt a c r =>
    simp only [costedBind, addEntryCost]
    cases K a <;> simp only [addEntryCost, Nat.add_assoc, Nat.max_assoc]
  | step => rfl

lemma decisionBind_assoc {d X : Type} [Fintype d] [DecidableEq d]
    (P : CostedBatchProtocol d X B) (K : X → CostedBatchProtocol d A B)
    (L : A → CostedBatchProtocol d Out B) :
    costedBind (costedBind P K) L = costedBind P (fun a => costedBind (K a) L) := by
  induction P with
  | halt a b q => exact bindEntry b q (K a) L
  | step k hk m hm Λ g o b q next ih =>
    simp only [costedBind, ih]

/- The structural purity predicate concerns quantum gates. A one-bit RAM
   test can carry one unit of classical entry charge across its constructors.
   This observation proves only purity of the erased protocol. The actual
   computation and cost must be given separately. -/
theorem pureEntry (b : ℕ) {P : CostedBatchProtocol (QubitVec n) Out B}
    (h : IsPureCliffordRealizedTree P) :
    IsPureCliffordRealizedTree (addEntryCost b 0 P) := by
  induction b with
  | zero =>
    have he : addEntryCost 0 0 P = P := by cases P <;> simp [addEntryCost]
    rwa [he]
  | succ b ih =>
    let p : SRamProg 1 0 1 := .ifNz 0 .nop .nop
    let s := sramInitState 1 0 1 Fin.elim0
    let k : SRamState 1 0 1 → CostedBatchProtocol (QubitVec n) Out B :=
      fun _ => addEntryCost b 0 P
    have hh := runDecision_pure n B p (by rfl) s k (fun _ => ih)
    rw [runDecision_exact n B p (by rfl)] at hh
    change IsPureCliffordRealizedTree (addEntryCost 1 0 (addEntryCost b 0 P)) at hh
    have he : addEntryCost 1 0 (addEntryCost b 0 P) = addEntryCost (b+1) 0 P := by
      cases P <;> simp [addEntryCost, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
    rwa [he] at hh

/-- A generated shot consumes precisely the state built by the tableau
compiler. Its entry charge is the step count for this particular group. -/
noncomputable def generatedShot {k : ℕ} (H : FermionicObjective n) (i : Fin (2*n))
    (hi : 0 < H.commonWeight i) (G : Fin k → Finset (Fin (2*n))) (p : ℕ)
    (Q : RealizedProtocol n B 24 (grpMemSize n (Fintype.card H.ι) k)
      (shotW n (Fintype.card H.ι) k p))
    (next : SRamState 24 (grpMemSize n (Fintype.card H.ι) k)
      (shotW n (Fintype.card H.ι) k p) → CostedBatchProtocol (QubitVec n) Out B) :=
  let c := groupInit H i hi G p
  addEntryCost c.steps 0 (costedBind (Q.toCosted c.val) next)

/-- No free terminal annotations. Each charge comes from an actual RAM
step or the compiler supplying the following shot. -/
inductive IsExecutedShotTree {n B : ℕ} :
    {X : Type} → CostedBatchProtocol (QubitVec n) X B → Prop where
  | halt {X : Type} (x : X) : IsExecutedShotTree (.halt x 0 0)
  | bind {X : Type} {R M W : ℕ} (P : RealizedProtocol n B R M W)
      (st : SRamState R M W) (hs : isPureCliffordStatic P)
      (hd : AllExecutedCircuitsPureClifford P st)
      (next : SRamState R M W → CostedBatchProtocol (QubitVec n) X B)
      (hn : ∀ s, IsExecutedShotTree (next s)) :
      IsExecutedShotTree (costedBind (P.toCosted st) next)
  | generated {X : Type} {k : ℕ} (H : FermionicObjective n) (i : Fin (2*n))
      (hi : 0 < H.commonWeight i) (G : Fin k → Finset (Fin (2*n))) (p : ℕ)
      (Q : RealizedProtocol n B 24 (grpMemSize n (Fintype.card H.ι) k)
        (shotW n (Fintype.card H.ι) k p))
      (hs : isPureCliffordStatic Q)
      (hd : AllExecutedCircuitsPureClifford Q (groupInit H i hi G p).val)
      (next : SRamState 24 (grpMemSize n (Fintype.card H.ι) k)
        (shotW n (Fintype.card H.ι) k p) → CostedBatchProtocol (QubitVec n) X B)
      (hn : ∀ s, IsExecutedShotTree (next s)) :
      IsExecutedShotTree (generatedShot H i hi G p Q next)

theorem IsExecutedShotTree.pure {P : CostedBatchProtocol (QubitVec n) A B}
    (h : IsExecutedShotTree P) : IsPureCliffordRealizedTree P := by
  induction h with
  | halt x => exact .haltLeaf x 0
  | bind Q st hs hd next _ ih => exact .bindRealized Q st hs hd next ih
  | generated H i hi G p Q hs hd next _ ih =>
    exact pureEntry _ (.bindRealized Q _ hs hd next ih)

theorem IsExecutedShotTree.bindCosted {P : CostedBatchProtocol (QubitVec n) A B}
    (h : IsExecutedShotTree P) (K : A → CostedBatchProtocol (QubitVec n) Out B)
    (hK : ∀ a, IsExecutedShotTree (K a)) : IsExecutedShotTree (costedBind P K) := by
  induction h with
  | halt x =>
    have he : costedBind (.halt x 0 0) K = K x := by
      rw [costedBind]; cases K x <;> simp [addEntryCost]
    rw [he]; exact hK x
  | bind Q st hs hd next _ ih =>
    rw [decisionBind_assoc]
    exact .bind Q st hs hd _ (fun s => ih s)
  | generated H i hi G p Q hs hd next _ ih =>
    simp only [generatedShot, bindEntry, decisionBind_assoc]
    exact .generated H i hi G p Q hs hd _ ih

theorem IsExecutedShotTree.attach {P : CostedBatchProtocol (QubitVec n) A B}
    (h : IsExecutedShotTree P) (p : SRamProg R M W) (hp : sramMaxCoins p = 0)
    (init : A → SRamState R M W)
    (next : SRamState R M W → CostedBatchProtocol (QubitVec n) Out B)
    (hn : ∀ s, IsExecutedShotTree (next s)) :
    IsExecutedShotTree (attachDecision P p init next) := by
  obtain ⟨hs,hd,_⟩ := realizedDetRAM_spec n B p hp
  exact h.bindCosted _ (fun a => .bind _ _ hs (hd (init a)) next hn)

lemma terminal_pure {P : CostedBatchProtocol (QubitVec n) A B}
    (h : IsPureCliffordRealizedTree P) (f : A → Out) (c : A → ℕ) :
    IsPureCliffordRealizedTree (costedBind P (fun a => .halt (f a) (c a) 0)) := by
  induction h with
  | haltLeaf x b => exact .haltLeaf (f x) (b + c x)
  | bindRealized Q st hs hd next _ ih =>
    rw [decisionBind_assoc]
    exact .bindRealized Q st hs hd _ (fun s => ih s f c)

theorem finishDecision_exact (P : CostedBatchProtocol (QubitVec n) A B) (p : SRamProg R M W)
    (hp : sramMaxCoins p = 0) (init : A → SRamState R M W) (decode : SRamState R M W → Out) :
    finishDecision P p init decode = costedBind P (fun a =>
      .halt (decode (sramFinalState p (fun _ => false) (init a)))
        (sramBitOps p (fun _ => false) (init a)) 0) := by
  simp only [finishDecision, attachDecision, runDecision_exact n B p hp,
    addEntryCost, Nat.add_zero, max_self]

theorem finishDecision_resources (P : CostedBatchProtocol (QubitVec n) A B) (p : SRamProg R M W)
    (hp : sramMaxCoins p = 0) (init : A → SRamState R M W) (decode : SRamState R M W → Out)
    (τ : (finishDecision P p init decode).Transcript) :
    ∃ t : P.Transcript,
      transcriptOut τ = decode (sramFinalState p (fun _ => false) (init (transcriptOut t))) ∧
      transcriptCopies τ = transcriptCopies t ∧
      transcriptGates τ = transcriptGates t ∧
      transcriptOracleCalls τ = transcriptOracleCalls t ∧
      transcriptPeakQubits τ = transcriptPeakQubits t ∧
      transcriptBitOps τ = transcriptBitOps t + sramBitOps p (fun _ => false) (init (transcriptOut t)) ∧
      transcriptWork τ = transcriptWork t + sramBitOps p (fun _ => false) (init (transcriptOut t)) := by
  revert τ
  rw [finishDecision_exact P p hp init decode]
  intro τ
  let K : A → CostedBatchProtocol (QubitVec n) Out B := fun a =>
    .halt (decode (sramFinalState p (fun _ => false) (init a)))
      (sramBitOps p (fun _ => false) (init a)) 0
  refine ⟨(costedBindTranscriptEquiv P K τ).1, costedBind_transcriptOut P K τ, ?_, ?_, ?_, ?_,
    costedBind_transcriptBitOps P K τ, ?_⟩
  · exact costedBind_transcriptCopies P K τ
  · exact costedBind_transcriptGates P K τ
  · exact costedBind_transcriptOracleCalls P K τ
  · exact (costedBind_transcriptPeakQubits P K τ).trans (max_eq_left (Nat.zero_le _))
  · exact (costedBind_transcriptWork P K τ).trans (by simp [transcriptWork, K, transcriptGates,
      transcriptOracleCalls, transcriptBitOps])

theorem finishDecision_event (P : CostedBatchProtocol (QubitVec n) A B) (p : SRamProg R M W)
    (hp : sramMaxCoins p = 0) (init : A → SRamState R M W) (decode : SRamState R M W → Out)
    (sup : AdaptiveBatchProtocol.BatchSupply (QubitVec n) B) (E : Out → Prop) [DecidablePred E] :
    probEvent ((finishDecision P p init decode).transcriptLaw sup) (fun τ => E (transcriptOut τ)) =
    probEvent (P.transcriptLaw sup) (fun t =>
      E (decode (sramFinalState p (fun _ => false) (init (transcriptOut t))))) := by
  rw [finishDecision_exact P p hp, probEvent_eq_expect,
    costedBind_probExpect_out (g := fun y => if E y then (1 : ℝ) else 0), probEvent_eq_expect]
  refine congrArg (probExpect _) (funext fun t => ?_)
  exact probExpect_const (ProbDistribution.constant (PUnit.unit : PUnit)) _

theorem Rows12Spec.finish {P : CostedBatchProtocol (QubitVec n) A B}
    {C work δ : ℝ} {E : MState (QubitVec n) → A → Prop}
    (h : Rows12Spec P C work δ E) (p : SRamProg R M W) (hp : sramMaxCoins p = 0)
    (init : A → SRamState R M W) (decode : SRamState R M W → Out)
    {b : ℝ} (hb : (sramWorstBitOps p : ℝ) ≤ b) {F : MState (QubitVec n) → Out → Prop}
    (hf : ∀ ρ a, E ρ a → F ρ (decode (sramFinalState p (fun _ => false) (init a)))) :
    Rows12Spec (finishDecision P p init decode) C (work + b) δ F := by
  obtain ⟨ht,hc,hq,ho,hw,hs⟩ := h
  have hh := finishDecision_resources P p hp init decode
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [finishDecision_exact P p hp]; exact terminal_pure ht _ _
  · intro τ; obtain ⟨t,_,he,_⟩ := hh τ; rw [he]; exact hc t
  · intro τ; obtain ⟨t,_,_,_,_,he,_⟩ := hh τ; rw [he]; exact hq t
  · intro τ; obtain ⟨t,_,_,_,he,_⟩ := hh τ; rw [he]; exact ho t
  · intro τ; obtain ⟨t,_,_,_,_,_,_,he⟩ := hh τ
    rw [he, Nat.cast_add]
    exact add_le_add (hw t) ((Nat.cast_le.mpr (sramBitOps_le_worst p _ _)).trans hb)
  · intro ρ
    rw [finishDecision_event P p hp init decode (AdaptiveBatchProtocol.iidSupply ρ) (F ρ)]
    exact (hs ρ).trans (probEvent_mono _ (fun t => hf ρ (transcriptOut t)))

end WUP.FermionicPool
