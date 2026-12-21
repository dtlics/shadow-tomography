import WUP.GeneralTomography.StructuralGateBudget
import WUP.GeneralTomography.StructuralFiniteSamplerSpec

noncomputable section
namespace WUP.GeneralTomography
open WUP.Foundations WUP.PauliTomography WUP.BlockEncoding SynthesisWork
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000

def responseAddress {M J q_b m_tay q_D a n S : ℕ}
     (p_g q_M : ℕ) (hqM : M ≤ 2 ^ q_M) (m_win c_win r_g : ℕ)
    (C : Fin M → ResponseCircuit a n S) (i : Fin M) :
    List (CliffordTGate (h1IdxTotal q_M J q_b m_tay q_D a n)) :=
  let w_addr := xorPatternWord (h1IdxAddrEmb q_M J q_b m_tay q_D a n) (natToQubitVec q_M i.val)
  w_addr ++ responseSampler (J := J) (q_b := q_b) (m_tay := m_tay) (q_D := q_D)
    p_g q_M hqM m_win c_win r_g C ++ w_addr

def IsSourceSampler {n M a S k_q : ℕ} {ε : ℝ}
    {C : Fin M → LocalGateCircuitDesc a n S} {O : Fin M → HermitianMat (QubitVec n) ℂ}
    (P : GateMachine) (c : Fin M → SourceCircuit a n S) (j : Fin (peelingLevels ε))
    (s : FreshLevelSampler (ε := ε) unconditionalFiniteSynthSpec C O k_q j.val (peelingLevels ε - 1 - j.val)) : Prop :=
    let l : ℕ := peelingLevels ε - 1 - j.val
    let kExp : ℕ := peelingKExp M k_q j.val l
    let xExp : ℕ := peelingAExp M l
    let q_M : ℕ := Nat.clog 2 M
    have hqM : M ≤ 2 ^ q_M := Nat.le_pow_clog (by norm_num) M
    let q_J : ℕ := kExp / 2
    let q_b : ℕ := kExp - kExp / 2
    let J_g : ℕ := 2 ^ q_J
    let K_raw : ℕ := J_g * 2 ^ q_b
    let c_win : ℕ := 1 + xExp
    let m_win : ℕ := 2 ^ Nat.clog 2 ⌈64 * Real.sqrt (K_raw : ℝ)⌉₊
    let q_D : ℕ := Nat.clog 2 (c_win * m_win)
    let D_val : ℕ := 2 ^ q_D
    let _s_dyad : ℕ := Nat.clog 2 ⌈4 * Real.sqrt (K_raw : ℝ)⌉₊
    let r_g : ℕ := max 1 ⌈2 * ((D_val : ℝ) / (J_g : ℝ))⌉₊
    let m_tay : ℕ := ⌈2 * Real.logb 2 (16 * (J_g : ℝ) * (r_g : ℝ) * ((2 ^ xExp : ℕ) : ℝ))⌉₊
    let p_g : ℕ := max 1 ⌈Real.logb 2 (4 * ((2 ^ xExp : ℕ) : ℝ) *
      (((q_D ^ 2 + D_val : ℕ) : ℝ) +
        3 * (J_g : ℝ) * (r_g : ℝ) * ((m_tay : ℝ) * ((M : ℝ) * (S : ℝ)) + 4 * ((m_tay : ℝ) + 2))))⌉₊

    HEq s.base.w_idx (responseSampler (J := J_g) (q_b := q_b) (m_tay := m_tay) (q_D := q_D)
        p_g q_M hqM m_win c_win r_g (fun i => (c i).read P p_g)) ∧
    ∀ i, HEq (s.base.w_at i) (responseAddress (J := J_g) (q_b := q_b) (m_tay := m_tay) (q_D := q_D)
        p_g q_M hqM m_win c_win r_g (fun i => (c i).read P p_g) i)


theorem IsFiniteSampler.fromSource {n M a S k_q L : ℕ} {ε : ℝ}
    {C : Fin M → LocalGateCircuitDesc a n S} {O : Fin M → HermitianMat (QubitVec n) ℂ}
    {P : GateMachine} {c : Fin M → SourceCircuit a n S} {j : Fin (peelingLevels ε)}
    {s : FreshLevelSampler (ε := ε) unconditionalFiniteSynthSpec C O k_q j.val (peelingLevels ε - 1 - j.val)}
    (hs : IsFiniteSampler j s) (h : ∀ i, (c i).Supplies P L (C i)) :
    IsSourceSampler P c j s := by
  have he := fun {J q_b m_tay q_D} p q_M hqM m_win c_win r_g =>
    (SourceCircuit.sampler_eq (J:=J) (q_b:=q_b) (m_tay:=m_tay) (q_D:=q_D)
      h p q_M hqM m_win c_win r_g).1
  simp only [IsSourceSampler, responseAddress, he]
  exact hs

end WUP.GeneralTomography
