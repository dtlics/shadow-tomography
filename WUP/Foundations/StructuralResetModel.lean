import WUP.Foundations.StructuralCostModel

noncomputable section
open scoped Classical
namespace WUP.Foundations
open BigOperators Matrix

/-- Only wire permutations may identify logical tensor factors with hardware. -/
def ResetLayout {d A : Type} {q a w : ℕ} (e : d ≃ QubitVec q)
    (eA : A ≃ QubitVec a) (pack : d × A ≃ QubitVec w) : Prop :=
  ∃ σ : Fin q ⊕ Fin a ≃ Fin w, (∀ x z i, pack (x,z) (σ (.inl i)) = e x i) ∧
    (∀ x z i, pack (x,z) (σ (.inr i)) = eA z i)

def resetKraus {d A d' A' : Type} [Zero A] {w : ℕ}
    (input : d × A ≃ QubitVec w) (output : d' × A' ≃ QubitVec w)
    (word : List (CliffordTGate w)) (o : A') : Matrix d' d ℂ :=
  Matrix.of fun x y => evalCliffordTWord word (output (x,o)) (input (y,0))

/-- Nonuniform finite decision trees. Each branch tests individual fair coins or measured
bits, including workspace readout. Leaves hold constants. The final SRAM write is separate. -/
inductive ResetEffects {Y : Type} [Fintype Y] :
    {d : Type} → [Fintype d] → [DecidableEq d] → {q : ℕ} →
    (d ≃ QubitVec q) → (Y → Matrix d d ℂ) → ℕ → ℕ → ℕ → Prop where
  | readout {d : Type} [Fintype d] [DecidableEq d] {q : ℕ} (e : d ≃ QubitVec q)
      (P : (Y → Matrix d d ℂ)) (g : d → Y)
      (h : ∀ y x z, P y x z = if x = z ∧ g x = y then 1 else 0) :
      ResetEffects e P 0 q q
  | mono {d : Type} [Fintype d] [DecidableEq d] {q : ℕ} {e : d ≃ QubitVec q}
      {P : (Y → Matrix d d ℂ)} {G Q D G' Q' D' : ℕ} (p : ResetEffects e P G Q D)
      (hg : G ≤ G') (hq : Q ≤ Q') (hd : D ≤ D') : ResetEffects e P G' Q' D'
  | coin {d : Type} [Fintype d] [DecidableEq d] {q : ℕ} {e : d ≃ QubitVec q}
      {P : (Y → Matrix d d ℂ)} {G Q D c : ℕ} (child : BitWord c → (Y → Matrix d d ℂ))
      (sub : ∀ b, ResetEffects e (child b) G Q D)
      (h : ∀ y, P y = ((2 : ℂ) ^ c)⁻¹ • ∑ b, child b y) :
      ResetEffects e P G Q (c + D)
  | pullback {d A d' A' : Type} [Fintype d] [DecidableEq d] [Zero A]
      [Fintype d'] [DecidableEq d'] [Fintype A'] {q a q' a' w G Q D : ℕ}
      {e : d ≃ QubitVec q} {e' : d' ≃ QubitVec q'} {P : (Y → Matrix d d ℂ)}
      (input : d × A ≃ QubitVec w) (output : d' × A' ≃ QubitVec w)
      (eA : A ≃ QubitVec a) (eA' : A' ≃ QubitVec a')
      (hz : eA 0 = 0) (hi : ResetLayout e eA input) (ho : ResetLayout e' eA' output)
      (word : List (CliffordTGate w)) (child : A' → (Y → Matrix d' d' ℂ))
      (sub : ∀ o, ResetEffects e' (child o) G Q D)
      (h : ∀ y, P y = ∑ o,
        (resetKraus input output word o)ᴴ * child o y * resetKraus input output word o) :
      ResetEffects e P (word.length + G) (max w Q) (a' + D)

abbrev ResetCert {Y d : Type} [Fintype Y] [Fintype d] [DecidableEq d] {q : ℕ}
    (e : d ≃ QubitVec q) (P : POVM Y d) (G Q D : ℕ) : Prop :=
  ResetEffects e (fun y => (P.mats y).mat) G Q D

structure RealizedResetStep (n B : ℕ) where
  k : ℕ
  hk : k ≤ B
  stepBits : ℕ
  stepPOVM : POVM (QubitVec stepBits) (Fin k → QubitVec n)
  stepGateCount : ℕ
  stepLiveQubits : ℕ
  stepBitOps : ℕ
  layout : (Fin k → QubitVec n) ≃ QubitVec (k * n)
  wires : ∃ σ : Fin k × Fin n ≃ Fin (k * n), ∀ x i j, layout x (σ (i,j)) = x i j
  cert : ResetCert layout stepPOVM stepGateCount stepLiveQubits stepBitOps

inductive RealizedResetProtocol (n B R M_mem W : ℕ) : Type where
  | halt
  | runSRam (prog : SRamProg R M_mem W) (cont : RealizedResetProtocol n B R M_mem W)
  | ifRegNz (rCond : Fin R) (thenP elseP : RealizedResetProtocol n B R M_mem W)
  | seqLoop (iters : ℕ) (body cont : RealizedResetProtocol n B R M_mem W)
  | qMeasureStatic (step : RealizedQuantumStep n B) (outAddr : ℕ)
      (cont : RealizedResetProtocol n B R M_mem W)
  | qMeasureDynamic (k : ℕ) (hk : k ≤ B) (q_anc : ℕ)
      (gateBufAddr : ℕ) (rLen : Fin R) (maxLen : ℕ) (outAddr : ℕ)
      (cont : RealizedResetProtocol n B R M_mem W)
  | qReset (step : RealizedResetStep n B) (outAddr : ℕ) (cont : RealizedResetProtocol n B R M_mem W)

namespace RealizedResetProtocol

/-- Structural CPS iteration helper (structurally recursive in `iters`, zero `termination_by`). -/
def iterK {α : Type} {β : Type 1} (step : α → (α → β) → β) : ℕ → α → (α → β) → β
  | 0, st, k => k st
  | m + 1, st, k => step st (fun st' => iterK step m st' k)

/-- Sequential composition of two `RealizedResetProtocol`s. -/
def compose {n B R M_mem W : ℕ} :
    RealizedResetProtocol n B R M_mem W → RealizedResetProtocol n B R M_mem W →
      RealizedResetProtocol n B R M_mem W
  | .halt, Q => Q
  | .runSRam p c, Q => .runSRam p (c.compose Q)
  | .ifRegNz r t e, Q => .ifRegNz r (t.compose Q) (e.compose Q)
  | .seqLoop m body c, Q => .seqLoop m body (c.compose Q)
  | .qMeasureStatic s outAddr c, Q => .qMeasureStatic s outAddr (c.compose Q)
  | .qMeasureDynamic k hk qa buf rL mL outAddr c, Q =>
      .qMeasureDynamic k hk qa buf rL mL outAddr (c.compose Q)
  | .qReset s a c, Q => .qReset s a (c.compose Q)

/-- Canonical CPS compiler from `RealizedResetProtocol` to `CostedBatchProtocol`.
    Every single quantum gate count, live qubit count, and classical bit-op count is structurally
    derived from the executed circuits and primitive `SRamProg` steps. -/
def toCostedK {n B R M_mem W : ℕ} {Out : Type} :
    RealizedResetProtocol n B R M_mem W →
    SRamState R M_mem W →
    (SRamState R M_mem W → CostedBatchProtocol (QubitVec n) Out B) →
    CostedBatchProtocol (QubitVec n) Out B
  | .halt, st, k => k st
  | .runSRam prog cont, st, k =>
      if sramMaxCoins prog = 0 then
        let res := execSRam prog (fun _ => false) st
        addRootBitOps res.2 (toCostedK cont res.1 k)
      else
        CostedBatchProtocol.measure (Nat.zero_le B) (realizedCoinPOVM n (sramMaxCoins prog))
          0 0 0 0 (fun cs =>
            let res := execSRam prog (sramCoinStream st.coinIdx (sramMaxCoins prog) cs) st
            addRootBitOps res.2 (toCostedK cont res.1 k))
  | .ifRegNz rCond thenP elseP, st, k =>
      addRootBitOps (sramWordWidth W)
        (if (st.regs rCond).val ≠ 0 then toCostedK thenP st k else toCostedK elseP st k)
  | .seqLoop iters body cont, st, k =>
      iterK (toCostedK body) iters st (fun st' => toCostedK cont st' k)
  | .qMeasureStatic step outAddr cont, st, k =>
      CostedBatchProtocol.measure step.hk step.stepPOVM
        step.stepGateCount 0 (step.stepLiveQubits * sramMemOpCost M_mem W) step.stepLiveQubits
        (fun y => toCostedK cont (writeMeasBits outAddr y st) k)
  | .qMeasureDynamic k_c hk q_anc gateBufAddr rLen maxLen outAddr cont, st, k =>
      let len := min (st.regs rLen).val maxLen
      let q := k_c * n + q_anc
      let circ := readGateBuf st gateBufAddr len q
      let step : RealizedQuantumStep n B := ⟨k_c, hk, q_anc, circ⟩
      CostedBatchProtocol.measure step.hk step.stepPOVM
        step.stepGateCount 0 ((len + q) * sramMemOpCost M_mem W) step.stepLiveQubits
        (fun y => toCostedK cont (writeMeasBits outAddr y st) k)
  | .qReset step outAddr cont, st, k =>
      CostedBatchProtocol.measure step.hk step.stepPOVM
        step.stepGateCount 0 (step.stepBits * sramMemOpCost M_mem W + step.stepBitOps) step.stepLiveQubits
        (fun y => toCostedK cont (writeMeasBits outAddr y st) k)

/-- Compile a `RealizedResetProtocol` starting from `init` into a `CostedBatchProtocol`. -/
def toCosted {n B R M_mem W : ℕ} (P : RealizedResetProtocol n B R M_mem W)
    (init : SRamState R M_mem W) :
    CostedBatchProtocol (QubitVec n) (SRamState R M_mem W) B :=
  toCostedK P init (fun st => .halt st 0 0)

/-- Compile a `RealizedResetProtocol` into an `AdaptiveBatchProtocol`. -/
def toAdaptive {n B R M_mem W : ℕ} (P : RealizedResetProtocol n B R M_mem W)
    (init : SRamState R M_mem W) :
    AdaptiveBatchProtocol (QubitVec n) (SRamState R M_mem W) B :=
  (P.toCosted init).toProtocol
/-! #### Static Worst-Case Structural Resource Bounds -/

/-- Static worst-case quantum copy consumption of `P`. -/
def worstCopies {n B R M_mem W : ℕ} : RealizedResetProtocol n B R M_mem W → ℕ
  | .halt => 0
  | .runSRam _ cont => cont.worstCopies
  | .ifRegNz _ t e => max t.worstCopies e.worstCopies
  | .seqLoop m body cont => m * body.worstCopies + cont.worstCopies
  | .qMeasureStatic s _ cont => s.k + cont.worstCopies
  | .qMeasureDynamic k_c _ _ _ _ _ _ cont => k_c + cont.worstCopies
  | .qReset s _ cont => s.k + cont.worstCopies

/-- Static worst-case Clifford+T gate count of `P`. -/
def worstGates {n B R M_mem W : ℕ} : RealizedResetProtocol n B R M_mem W → ℕ
  | .halt => 0
  | .runSRam _ cont => cont.worstGates
  | .ifRegNz _ t e => max t.worstGates e.worstGates
  | .seqLoop m body cont => m * body.worstGates + cont.worstGates
  | .qMeasureStatic s _ cont => s.stepGateCount + cont.worstGates
  | .qMeasureDynamic _ _ _ _ _ maxLen _ cont => maxLen + cont.worstGates
  | .qReset s _ cont => s.stepGateCount + cont.worstGates

/-- Static worst-case classical bit-operations of `P`. -/
def worstBitOps {n B R M_mem W : ℕ} : RealizedResetProtocol n B R M_mem W → ℕ
  | .halt => 0
  | .runSRam prog cont => sramWorstBitOps prog + cont.worstBitOps
  | .ifRegNz _ t e => sramWordWidth W + max t.worstBitOps e.worstBitOps
  | .seqLoop m body cont => m * body.worstBitOps + cont.worstBitOps
  | .qMeasureStatic s _ cont => s.stepLiveQubits * sramMemOpCost M_mem W + cont.worstBitOps
  | .qMeasureDynamic k_c _ q_anc _ _ maxLen _ cont =>
      (maxLen + (k_c * n + q_anc)) * sramMemOpCost M_mem W + cont.worstBitOps
  | .qReset s _ cont => s.stepBits * sramMemOpCost M_mem W + s.stepBitOps + cont.worstBitOps

/-- Static worst-case peak live qubits of `P`. -/
def worstPeakQubits {n B R M_mem W : ℕ} : RealizedResetProtocol n B R M_mem W → ℕ
  | .halt => 0
  | .runSRam _ cont => cont.worstPeakQubits
  | .ifRegNz _ t e => max t.worstPeakQubits e.worstPeakQubits
  | .seqLoop m body cont => if m = 0 then cont.worstPeakQubits else max body.worstPeakQubits cont.worstPeakQubits
  | .qMeasureStatic s _ cont => max s.stepLiveQubits cont.worstPeakQubits
  | .qMeasureDynamic k_c _ q_anc _ _ _ _ cont => max (k_c * n + q_anc) cont.worstPeakQubits
  | .qReset s _ cont => max s.stepLiveQubits cont.worstPeakQubits

end RealizedResetProtocol
end WUP.Foundations
end
