import WUP.GeneralTomography.StructuralGateSampler
import WUP.GeneralTomography.StructuralGateAnswers
import WUP.GeneralTomography.StructuralGatePadding
import WUP.GeneralTomography.StructuralFiniteRetainedSizes
import WUP.PauliTomography.UniformPairPolyBase

noncomputable section
namespace WUP.GeneralTomography
open WUP.Foundations WUP.BlockEncoding SynthesisWork WUP.PauliTomography.UniformPair
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000

/-- Fixed description-size polynomial and fixed binary-tape evaluator. -/
structure InputModel where
  machine : GateMachine
  factor : ℕ
  degree : ℕ

namespace InputModel

def limit (D : InputModel) (R : ℕ) := (D.factor+1)*(R+1)^D.degree

def cap (D : InputModel) (R : ℕ) :=
  4 * R * (R * (R * D.machine.gateBound (D.limit R + 2*(R+R)) (1000*R^45)))

theorem cap_poly (D : InputModel) : Poly D.cap := by
  change Poly (fun R => D.cap R)
  unfold cap GateMachine.gateBound GateMachine.queryBound GateMachine.clock limit
  pair_poly

variable {M S n : ℕ} {a : Fin M → ℕ}

def Supplies (D : InputModel) (c : (i : Fin M) → SourceCircuit (a i) n S)
    (C : (i : Fin M) → LocalGateCircuitDesc (a i) n S) (ε : ℝ) : Prop :=
  ∀ i, (c i).Supplies D.machine (D.limit (h3Size M n S ε)) (C i)

def work (D : InputModel) (c : (i : Fin M) → SourceCircuit (a i) n S)
    (k_q : ℕ) (ε : ℝ) :=
  D.machine.inputCost (fun i => (c i).pad) k_q ε


variable {D : InputModel} {c : (i : Fin M) → SourceCircuit (a i) n S}
  {C : (i : Fin M) → LocalGateCircuitDesc (a i) n S} {k_q : ℕ} {ε : ℝ}

lemma norm_of_zero {O : Fin M → HermitianMat (QubitVec n) ℂ}
    (hz : ∀ i, zeroBlock (evalLocalCircuit (C i)) = (O i).mat) (i : Fin M) :
    ‖(O i).mat‖ ≤ 1 := by
  rw [← hz i]
  exact zeroBlock_norm_le_one (evalLocalCircuit_mem_unitary (C i))

theorem Supplies.samplers (h : D.Supplies c C ε) {O : Fin M → HermitianMat (QubitVec n) ℂ}
    {j : Fin (peelingLevels ε)}
    {s : FreshLevelSampler (ε := ε) unconditionalFiniteSynthSpec (fun i => (C i).padToBudget)
      O k_q j.val (peelingLevels ε - 1 - j.val)}
    (hs : IsFiniteSampler j s) : IsSourceSampler D.machine (fun i => (c i).pad) j s :=
  hs.fromSource (fun i => (h i).pad)

theorem Supplies.work_le (h : D.Supplies c C ε)
    (hM : 1 ≤ M) (hS : 1 ≤ S)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (hkq : 1 ≤ k_q) (hkq_le : 2 ^ k_q ≤ max 2 M)
    {O : Fin M → HermitianMat (QubitVec n) ℂ}
    (hz : ∀ i, zeroBlock (evalLocalCircuit (C i)) = (O i).mat) :
    D.work c k_q ε ≤ D.cap (h3Size M n S ε) := by
  have pub := h3PublicBound (n:=n) hM hS hε0 hε1
  have hw := GateMachine.inputCost_le hM le_rfl hS hε0 hε1 hMeps2 hkq hkq_le
    (fun i => (C i).padToBudget) O (norm_of_zero hz)
    (fun i => (zeroBlock_padToBudget _).trans (hz i)) (fun i => (h i).pad)
  have hcl : Nat.clog 2 (S+n) ≤ h3Size M n S ε + h3Size M n S ε :=
    ((Nat.clog_le_iff_le_pow one_lt_two).mpr Nat.lt_two_pow_self.le).trans
      (Nat.add_le_add pub.hS pub.hn)
  have hj := (pub.levels hM hε0 hε1 hMeps2).1
  apply hw.trans
  unfold cap GateMachine.gateBound GateMachine.queryBound GateMachine.clock
  change _ ≤ 4 * h3Size M n S ε * _
  have hm := pub.hM
  have hs := pub.hS
  unfold budgetArg h3Size at *
  gcongr

theorem work_unpadded_le {m : ℕ} {model : InputModel}
    (hM : 1 ≤ M) (ha : m ≤ S) (hS : 1 ≤ S)
    (hη : 0 < ε) (he1 : ε ≤ 1) (hme : 2 ≤ (M : ℝ) / ε)
    (hk : 1 ≤ k_q) (hk' : 2 ^ k_q ≤ max 2 M)
    (E : Fin M → LocalGateCircuitDesc m n S)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hnorm : ∀ i, ‖(O i).mat‖ ≤ 1)
    (hz : ∀ i, zeroBlock (evalLocalCircuit (E i)) = (O i).mat)
    {src : Fin M → SourceCircuit m n S}
    (h : ∀ i, (src i).Supplies model.machine (model.limit (h3Size M n S ε)) (E i)) :
    model.machine.inputCost src k_q ε ≤ model.cap (h3Size M n S ε) := by
  have pub := h3PublicBound (n:=n) hM hS hη he1
  have hj := (pub.levels hM hη he1 hme).1
  have hm := pub.hM
  have hs := pub.hS
  apply (GateMachine.inputCost_le hM ha hS hη he1 hme hk hk' E O hnorm hz h).trans
  unfold InputModel.cap GateMachine.gateBound GateMachine.queryBound GateMachine.clock
  unfold budgetArg h3Size at *
  gcongr <;> omega

end InputModel
end WUP.GeneralTomography
