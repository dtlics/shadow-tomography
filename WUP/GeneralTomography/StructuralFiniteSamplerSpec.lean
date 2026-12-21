import WUP.GeneralTomography.StructuralFiniteSampler

noncomputable section
namespace WUP.GeneralTomography
open BigOperators Matrix WUP.Foundations WUP.BlockEncoding WUP.PauliTomography SynthesisWork
open scoped Matrix.Norms.L2Operator

/-- Both the indexed list and its addressed wrappers are exactly the lists
obtained by the finite-weight construction. -/
def IsFiniteSampler {n M a S k_q : ℕ} {ε : ℝ}
    {C : Fin M → LocalGateCircuitDesc a n S} {O : Fin M → HermitianMat (QubitVec n) ℂ}
    (j : Fin (peelingLevels ε))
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

    HEq s.base.w_idx (finiteIndexedSampler (J := J_g) (q_b := q_b) (m_tay := m_tay) (q_D := q_D)
        p_g q_M hqM m_win c_win r_g C) ∧
    ∀ i, HEq (s.base.w_at i) (finiteAddressWrapper (J := J_g) (q_b := q_b) (m_tay := m_tay) (q_D := q_D)
        p_g q_M hqM m_win c_win r_g C i)

theorem exists_finite_sampler {n M a S k_q : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (haS : a ≤ S) (hS : 1 ≤ S)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (hkq : 1 ≤ k_q) (hkq_le : 2 ^ k_q ≤ max 2 M)
    (C : Fin M → LocalGateCircuitDesc a n S)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO_norm : ∀ i, ‖(O i).mat‖ ≤ 1)
    (hO_zb : ∀ i, zeroBlock (evalLocalCircuit (C i)) = (O i).mat)
    (j : Fin (peelingLevels ε)) :
    ∃ s : FreshLevelSampler (ε := ε) unconditionalFiniteSynthSpec C O k_q j.val (peelingLevels ε - 1 - j.val),
      IsFiniteSampler j s :=
  finite_fresh_level_sampler_exact hM haS hS hε0 hε1 hMeps2 hkq hkq_le C O hO_norm hO_zb j

end WUP.GeneralTomography

