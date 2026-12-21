import WUP.GeneralTomography.StructuralFiniteIndexed
import WUP.GeneralTomography.StructuralSynthesisCost
import WUP.GeneralTomography.StructuralFiniteSamplerCore


noncomputable section
namespace WUP.GeneralTomography.SynthesisWork
open BigOperators Matrix WUP.Foundations WUP.BlockEncoding WUP.PauliTomography
open scoped Matrix.Norms.L2Operator

set_option maxHeartbeats 8000000
set_option maxRecDepth 5000


/-- Exact finite-weight gate lists at both fixed and coherent addresses. -/
theorem finite_fresh_level_sampler_exact {n M a S k_q : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (haS : a ≤ S) (hS : 1 ≤ S)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (hkq : 1 ≤ k_q) (hkq_le : 2 ^ k_q ≤ max 2 M)
    (C : Fin M → LocalGateCircuitDesc a n S)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO_norm : ∀ i, ‖(O i).mat‖ ≤ 1)
    (hO_zb : ∀ i, zeroBlock (evalLocalCircuit (C i)) = (O i).mat)
    (j : Fin (peelingLevels ε)) :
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

    ∃ s : FreshLevelSampler (ε := ε) unconditionalFiniteSynthSpec C O k_q j.val l,
      HEq s.base.w_idx (finiteIndexedSampler (J := J_g) (q_b := q_b) (m_tay := m_tay) (q_D := q_D)
        p_g q_M hqM m_win c_win r_g C) ∧
      ∀ i, HEq (s.base.w_at i) (finiteAddressWrapper (J := J_g) (q_b := q_b) (m_tay := m_tay) (q_D := q_D)
        p_g q_M hqM m_win c_win r_g C i) := by
  intro l kExp xExp q_M hqM q_J q_b J_g K_raw c_win m_win q_D D_val s_dyad r_g m_tay p_g
  have hk1 : 1 ≤ kExp := le_max_left _ _
  have hx1 : 1 ≤ xExp := by dsimp only [xExp, peelingAExp]; omega
  have hpoly := peeling_polyK_bounds hM hε0 hε1 hMeps2 j.isLt hkq (kq_le_peelingAExp hkq_le l)
  have hmain := lem_finite_indexed_projective_phase kExp xExp hx1 C O hO_norm hO_zb
  have hasymp := lem_finite_indexed_projective_phase_asymptotic kExp xExp hM haS hS hk1 hx1
    hε0 hε1 hMeps2 hpoly.1 hpoly.2 C O hO_norm hO_zb
  have hK_eq : K_raw = peelingK M k_q j.val l := by
    change K_raw = 2 ^ kExp; exact hmain.1
  have hD_ge_raw : (1 + peelingAExp M l) * (2 ^ Nat.clog 2 ⌈64 * Real.sqrt (K_raw : ℝ)⌉₊) ≤ 2 ^ q_D :=
    Nat.le_pow_clog (by norm_num) _

  let w_idx := finiteIndexedSampler (J := J_g) (q_b := q_b) (m_tay := m_tay) (q_D := q_D)
    p_g q_M hqM m_win c_win r_g C
  let w_at := finiteAddressWrapper (J := J_g) (q_b := q_b) (m_tay := m_tay) (q_D := q_D)
    p_g q_M hqM m_win c_win r_g C
  let fsk := unconditionalFiniteSynthSpec
  have hcost (b c : ℕ) (hb : b ≤ c * xExp) :=
    finiteSamplerCoherentBounds (a := a) (n := n) fsk kExp xExp b c hM hS hε0 hε1
      hpoly.1 hpoly.2 hb w_idx.length hasymp.1 hasymp.2
  let h := transportFiniteSampler fsk C O hK_eq rfl hqM w_idx w_at
    hmain.2.2.1
    (h1IdxSplitEquiv q_M J_g q_b m_tay q_D a n)
    (h1IdxAddrEmb q_M J_g q_b m_tay q_D a n)
    (h1IdxJRegEmb q_M J_g q_b m_tay q_D a n)
    (fun av y xs r => h1IdxSplitEquiv_jReg q_M J_g q_b m_tay q_D a n av y xs r)
    (dyadicPhase s_dyad (2 ^ q_D))
    hD_ge_raw
    (fun ρ i => (hmain.2.2.2.2.2 i ρ).1)
    (fun ρ i => (hmain.2.2.2.2.2 i ρ).2)
    (fun i b_acc acc hacc flipOnReject =>

      evalCliffordTWord_compiledEffectWord
        (h1IdxSplitEquiv q_M J_g q_b m_tay q_D a n)
        (h1IdxJRegEmb q_M J_g q_b m_tay q_D a n)
        (h1IdxSplitEquiv_jReg q_M J_g q_b m_tay q_D a n)
        (w_at i) acc hacc flipOnReject)
    hasymp.1
    hasymp.2
    (fun b_acc c_acc hb acc hacc flipOnReject => by

      have hcoh := evalCliffordTWord_coherentIndexedEffectWord hqM
        (h1IdxSplitEquiv q_M J_g q_b m_tay q_D a n)
        (h1IdxAddrEmb q_M J_g q_b m_tay q_D a n)
        (h1IdxJRegEmb q_M J_g q_b m_tay q_D a n)
        (h1IdxSplitEquiv_jReg q_M J_g q_b m_tay q_D a n)
        (h1IdxSplitEquiv_xorAddr q_M J_g q_b m_tay q_D a n)
        (h1IdxSplitEquiv_addrZero q_M J_g q_b m_tay q_D a n)
        w_idx acc hacc flipOnReject
      have hbds := hcost b_acc c_acc hb
      refine ⟨?_, hbds.2, hcoh.2.2.1⟩
      apply le_trans (Nat.cast_le.mpr hcoh.1)
      refine le_trans (Nat.cast_le.mpr ?_) hbds.1
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_left (by decide : 51 ≤ 96) _)) _)
    (h1Idx_wire_aligned q_M J_g q_b m_tay q_D a n)
    (h1IdxSplitEquiv_xorAddr q_M J_g q_b m_tay q_D a n)
    (h1IdxSplitEquiv_addrZero q_M J_g q_b m_tay q_D a n)
    (fun _ => rfl)

    (by
      have h0 := (hcost 0 0 (Nat.zero_le _)).1
      simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.cast_one, mul_one] at h0
      apply h0.trans
      have hL1 := paperLog_ge_one (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε))
      have hC : 0 ≤ max 1 fsk.constC := le_trans zero_le_one (le_max_left _ _)
      gcongr <;> norm_num)
  exact ⟨h.val, h.property⟩

theorem finite_fresh_level_sampler {n M a S k_q : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (haS : a ≤ S) (hS : 1 ≤ S)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (hkq : 1 ≤ k_q) (hkq_le : 2 ^ k_q ≤ max 2 M)
    (C : Fin M → LocalGateCircuitDesc a n S)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO_norm : ∀ i, ‖(O i).mat‖ ≤ 1)
    (hO_zb : ∀ i, zeroBlock (evalLocalCircuit (C i)) = (O i).mat)
    (j : Fin (peelingLevels ε)) :
    Nonempty (FreshLevelSampler (ε := ε) unconditionalFiniteSynthSpec C O k_q j.val (peelingLevels ε - 1 - j.val)) := by

  obtain ⟨s, _⟩ := finite_fresh_level_sampler_exact hM haS hS hε0 hε1 hMeps2 hkq hkq_le
    C O hO_norm hO_zb j
  exact ⟨s⟩

end WUP.GeneralTomography.SynthesisWork
end
