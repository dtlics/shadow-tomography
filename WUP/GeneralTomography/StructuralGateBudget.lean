import WUP.GeneralTomography.StructuralGateCompiler

noncomputable section
namespace WUP.GeneralTomography
open WUP.Foundations WUP.PauliTomography WUP.BlockEncoding SynthesisWork
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000

def levelGatePrecision {ε : ℝ} (M S k_q : ℕ) (j : Fin (peelingLevels ε)) :=
  withLevelParams M S k_q j fun p _ _ _ _ _ _ => p


private lemma gateLog {B : ℝ} (hB : 2 ≤ B) :
    paperLog B ≤ 2 * B := by
  unfold paperLog
  refine max_le (by linarith) ?_
  rw [Real.logb]
  have hlogB : Real.log B ≤ B - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_pos : (0 : ℝ) < Real.log 2 := by linarith
  rw [div_le_iff₀ hlog2_pos]
  nlinarith

theorem levelGatePrecision_le {n M a S k_q : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (haS : a ≤ S) (hS : 1 ≤ S)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (hkq : 1 ≤ k_q) (hkq_le : 2 ^ k_q ≤ max 2 M)
    (C : Fin M → LocalGateCircuitDesc a n S)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO_norm : ∀ i, ‖(O i).mat‖ ≤ 1)
    (hO_zb : ∀ i, zeroBlock (evalLocalCircuit (C i)) = (O i).mat)
    (j : Fin (peelingLevels ε)) :
    levelGatePrecision M S k_q j ≤ budgetArg M n S ε := by
  let l : ℕ := peelingLevels ε - 1 - j.val
  let kExp : ℕ := peelingKExp M k_q j.val l
  let xExp : ℕ := peelingAExp M l
  have hk1 : 1 ≤ kExp := le_max_left _ _
  have hx1 : 1 ≤ xExp := by dsimp only [xExp, peelingAExp]; omega
  have hpoly := peeling_polyK_bounds hM hε0 hε1 hMeps2 j.isLt hkq (kq_le_peelingAExp hkq_le l)
  let B := max 2 ((M:ℝ) * ((n+1:ℕ):ℝ) * S / ε)
  obtain ⟨_,_,_,_,_,_,hp',_,_⟩ :=
    (finiteRateCore unconditionalFiniteSynthSpec rfl kExp xExp hM haS hS hk1 hx1 hε0 hε1
      hMeps2 hpoly.1 hpoly.2 C O hO_norm hO_zb).1
  have hB2 : 2 ≤ B := le_max_left ..
  have hB1 : 1 ≤ B := by linarith only [hB2]
  have hBT : B^45 ≤ (⌈B⌉₊:ℝ)^45 := pow_le_pow_left₀ (by linarith only [hB1]) (Nat.le_ceil _) _
  have hB : B ≤ B^45 := le_self_pow₀ hB1 (by decide)
  have hT : (budgetArg M n S ε:ℝ) = 1000*(⌈B⌉₊:ℝ)^45 := by unfold budgetArg B; push_cast; rfl
  change (levelGatePrecision M S k_q j : ℝ) ≤ 95 * paperLog B at hp'
  apply (Nat.cast_le (α:=ℝ)).mp
  linarith only [hp',hT,hBT,hB,hB2,gateLog hB2]


def GateMachine.inputCost {a n S M : ℕ} (P : GateMachine) (c : Fin M → SourceCircuit a n S)
    (k_q : ℕ) (ε : ℝ) : ℕ :=
  ∑ j : Fin (peelingLevels ε), ∑ i, P.sourceCost (levelGatePrecision M S k_q j) (c i)

theorem GateMachine.inputCost_le {n M a S k_q : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (haS : a ≤ S) (hS : 1 ≤ S)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (hkq : 1 ≤ k_q) (hkq_le : 2 ^ k_q ≤ max 2 M)
    (C : Fin M → LocalGateCircuitDesc a n S)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO_norm : ∀ i, ‖(O i).mat‖ ≤ 1)
    (hO_zb : ∀ i, zeroBlock (evalLocalCircuit (C i)) = (O i).mat)
    {P : GateMachine} {L : ℕ} {c : Fin M → SourceCircuit a n S}
    (h : ∀ i, (c i).Supplies P L (C i)) :
    P.inputCost c k_q ε ≤ peelingLevels ε * (M * (S * P.gateBound L (budgetArg M n S ε))) := by
  have hi (j : Fin (peelingLevels ε)) (i : Fin M) := sourceCost_le (h i)
    (levelGatePrecision_le hM haS hS hε0 hε1 hMeps2 hkq hkq_le C O hO_norm hO_zb j)
  unfold inputCost
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using
    Finset.sum_le_sum (s:=Finset.univ) fun j _ =>
      Finset.sum_le_sum (s:=Finset.univ) fun i _ => hi j i

theorem GateMachine.inputCost_add_cache_le {n M a S k_q : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (haS : a ≤ S) (hS : 1 ≤ S)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (hkq : 1 ≤ k_q) (hkq_le : 2 ^ k_q ≤ max 2 M)
    (C : Fin M → LocalGateCircuitDesc a n S)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO_norm : ∀ i, ‖(O i).mat‖ ≤ 1)
    (hO_zb : ∀ i, zeroBlock (evalLocalCircuit (C i)) = (O i).mat)
    {P : GateMachine} {L : ℕ} {c : Fin M → SourceCircuit a n S}
    (h : ∀ i, (c i).Supplies P L (C i)) :
    P.inputCost c k_q ε + (∑ j : Fin (peelingLevels ε), levelCacheCost C k_q j) ≤
      peelingLevels ε * (M * (S * P.gateBound L (budgetArg M n S ε)) + budget (budgetArg M n S ε)) := by
  rw [mul_add]
  exact Nat.add_le_add (inputCost_le hM haS hS hε0 hε1 hMeps2 hkq hkq_le C O hO_norm hO_zb h)
    (sum_levelCache_le hM haS hS hε0 hε1 hMeps2 hkq hkq_le C O hO_norm hO_zb)

end WUP.GeneralTomography
