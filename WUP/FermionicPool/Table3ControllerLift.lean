import WUP.FermionicPool.Table3AdaptiveController
import WUP.FermionicPool.Table3BatchLift

noncomputable section
namespace WUP.FermionicPool.Table3Controller
open BigOperators Matrix WUP.Foundations
open scoped Classical ComplexOrder Kronecker HermitianMat RealInnerProductSpace
open CostedBatchProtocol RealizedProtocol
variable {n B B' R L W : ℕ} {Out : Type}

private lemma liftEntry (hb : B ≤ B') (b q : ℕ)
    (P : CostedBatchProtocol (QubitVec n) Out B) :
    liftCostedBatch hb (addEntryCost b q P) = addEntryCost b q (liftCostedBatch hb P) := by
  cases P <;> rfl

private lemma liftRoot (hb : B ≤ B') (b : ℕ)
    (P : CostedBatchProtocol (QubitVec n) Out B) :
    liftCostedBatch hb (addRootBitOps b P) = addRootBitOps b (liftCostedBatch hb P) := by
  cases P <;> rfl

private lemma liftBind {α : Type} (hb : B ≤ B') (P : CostedBatchProtocol (QubitVec n) α B)
    (f : α → CostedBatchProtocol (QubitVec n) Out B) :
    liftCostedBatch hb (costedBind P f) =
      costedBind (liftCostedBatch hb P) (fun a => liftCostedBatch hb (f a)) := by
  induction P with
  | halt => exact liftEntry hb _ _ _
  | step k hk m hm Λ g o b q next ih =>
    simp only [costedBind, liftCostedBatch, ih]

private def liftRealizedBatch (hb : B ≤ B') :
    RealizedProtocol n B R L W → RealizedProtocol n B' R L W
  | .halt => .halt
  | .runSRam p c => .runSRam p (liftRealizedBatch hb c)
  | .ifRegNz r t e => .ifRegNz r (liftRealizedBatch hb t) (liftRealizedBatch hb e)
  | .seqLoop m body c => .seqLoop m (liftRealizedBatch hb body) (liftRealizedBatch hb c)
  | .qMeasureStatic s a c =>
    .qMeasureStatic ⟨s.k,s.hk.trans hb,s.q_anc,s.circuit⟩ a (liftRealizedBatch hb c)
  | .qMeasureDynamic k hk qa buf r m a c =>
    .qMeasureDynamic k (hk.trans hb) qa buf r m a (liftRealizedBatch hb c)

private lemma liftStatic (hb : B ≤ B') (P : RealizedProtocol n B R L W) :
    isPureCliffordStatic (liftRealizedBatch hb P) = isPureCliffordStatic P := by
  induction P <;> simp_all only [liftRealizedBatch, isPureCliffordStatic]

private lemma liftDynamic (hb : B ≤ B') (P : RealizedProtocol n B R L W) :
    AllExecutedCircuitsPureCliffordK (liftRealizedBatch hb P) =
      AllExecutedCircuitsPureCliffordK P := by
  induction P <;> funext st post <;>
    simp_all only [liftRealizedBatch, AllExecutedCircuitsPureCliffordK]

private lemma liftCompileK (hb : B ≤ B') (P : RealizedProtocol n B R L W)
    (st : SRamState R L W)
    (f : SRamState R L W → CostedBatchProtocol (QubitVec n) Out B) :
    liftCostedBatch hb (P.toCostedK st f) =
      (liftRealizedBatch hb P).toCostedK st (fun s => liftCostedBatch hb (f s)) := by
  induction P generalizing st f with
  | halt => rfl
  | runSRam p c ih =>
    simp only [liftRealizedBatch, toCostedK]
    split <;> simp only [CostedBatchProtocol.measure, liftCostedBatch, liftRoot, ih]
  | ifRegNz r t e iht ihe =>
    simp only [liftRealizedBatch, toCostedK, liftRoot]
    split <;> simp only [iht, ihe]
  | seqLoop m body c ihb ihc =>
    simp only [liftRealizedBatch, toCostedK]
    induction m generalizing st with
    | zero => exact ihc st f
    | succ m ih =>
      rw [iterK, iterK, ihb]
      exact congrArg (toCostedK (liftRealizedBatch hb body) st) (funext ih)
  | qMeasureStatic s a c ih =>
    simp only [liftRealizedBatch, toCostedK, CostedBatchProtocol.measure, liftCostedBatch, ih]
    rfl
  | qMeasureDynamic k hk qa buf r m a c ih =>
    simp only [liftRealizedBatch, toCostedK, CostedBatchProtocol.measure, liftCostedBatch, ih]
    rfl

private lemma liftCompile (hb : B ≤ B') (P : RealizedProtocol n B R L W)
    (st : SRamState R L W) :
    liftCostedBatch hb (P.toCosted st) = (liftRealizedBatch hb P).toCosted st :=
  liftCompileK hb P st (fun s => .halt s 0 0)

theorem liftExecuted {P : CostedBatchProtocol (QubitVec n) Out B}
    (h : IsExecutedShotTree P) (hb : B ≤ B') :
    IsExecutedShotTree (liftCostedBatch hb P) := by
  induction h with
  | halt out => exact .halt out
  | bind P st hs hd next _ ih =>
    rw [liftBind, liftCompile]
    refine .bind _ st ?_ ?_ _ ih
    · rwa [liftStatic]
    · unfold AllExecutedCircuitsPureClifford
      rw [liftDynamic]
      exact hd
  | generated H i hi G p Q hs hd next _ ih =>
    simp only [generatedShot, liftEntry, liftBind, liftCompile]
    refine .generated H i hi G p _ ?_ ?_ _ ih
    · rwa [liftStatic]
    · unfold AllExecutedCircuitsPureClifford
      rw [liftDynamic]
      exact hd

def lift (hb : B ≤ B') : {X : Type} → Table3Controller n B X → Table3Controller n B' X
  | _, .raw P h => .raw (liftCostedBatch hb P) (liftExecuted h hb)
  | _, .bits c => .bits c
  | _, .ram p hp s => .ram p hp s
  | _, .bind P K => .bind (lift hb P) (fun a => lift hb (K a))

theorem lift_erase (hb : B ≤ B') (P : Table3Controller n B Out) :
    (lift hb P).erase = liftCostedBatch hb P.erase := by
  induction P with
  | raw => rfl
  | bits => rfl
  | ram p hp s =>
    simp only [lift, erase, liftCompile]
    rfl
  | bind P K ih ik =>
    simp only [lift, erase, liftBind, ih, ik]

theorem lift_spec (hb : B ≤ B') {P : Table3Controller n B Out} {C work δ : ℝ}
    {E : MState (QubitVec n) → Out → Prop}
    (h : Rows12Spec P.erase C work δ E) :
    Rows12Spec (lift hb P).erase C work δ E := by
  rw [lift_erase]
  exact h.lift hb

end WUP.FermionicPool.Table3Controller
