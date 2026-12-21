import WUP.PauliTomography.StructuralRunPilot
import WUP.PauliTomography.StructuralMain1Run
import WUP.PauliTomography.StructuralMain1RoundCert

/-! # From deterministic Pauli runs to bounded fresh measurement trees -/

noncomputable section

namespace WUP.PauliTomography

open BigOperators Matrix MeasureTheory Set WUP.Foundations WUP.InfoGain WUP.WeakMeasurement
  WUP.FeedbackInfo WUP.GeneralTomography
open scoped ComplexOrder Kronecker HermitianMat RealInnerProductSpace Matrix.Norms.L2Operator

set_option maxHeartbeats 6000000

theorem detPauliRunProto_small_cert (synth : UniformFiniteSynth1) {n M : ℕ} (hM : 2 ≤ M)
    (P : Fin M → PauliString n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (R_trot p_sk : ℕ) :
    let labelSet : Finset (PauliString n) := (Finset.univ.image P).erase (pauliId n)
    let L := labelSet.card
    let M₀ := max 2 L
    let d₀ := (pauliCommMatrix P).rank / 2
    let prm := Classical.choice (exists_pairNoCapParams (show 2 ≤ M₀ by omega) d₀
      (lt_min hε0 (by norm_num : (0 : ℝ) < 1 / 2)) (lt_of_le_of_lt (min_le_right _ _) (by norm_num)))
    (M₀ : ℝ) ≤ prm.a⁻¹ ^ 2 →
    let K_dir := max 1 (Nat.ceil (40 * (prm.J : ℝ) / prm.a ^ 2))
    ResetTreeCert (detPauliRunProto synth hM P ε hε0 hε1 R_trot p_sk)
      (L * (K_dir * 1)) (L * (K_dir * (3*n))) (2*n) (L * (K_dir * (1+n))) := by
  intro labelSet L M₀ d₀ prm hsmall K_dir
  dsimp only [detPauliRunProto]
  rw [dite_eq_left hsmall]
  apply ResetTreeCert.map
  apply ResetTreeCert.seq
  intro l
  exact (det_pauliDirectStep_cert _).repeat K_dir

theorem detPauliRunProto_large_cert (synth : UniformFiniteSynth1) {n M : ℕ} (hM : 2 ≤ M)
    (P : Fin M → PauliString n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (R_trot p_sk : ℕ) (hR_trot : 1 ≤ R_trot) (hp_sk : 1 ≤ p_sk) :
    let labelSet : Finset (PauliString n) := (Finset.univ.image P).erase (pauliId n)
    let L := labelSet.card
    let M₀ := max 2 L
    let d₀ := (pauliCommMatrix P).rank / 2
    let prm := Classical.choice (exists_pairNoCapParams (show 2 ≤ M₀ by omega) d₀
      (lt_min hε0 (by norm_num : (0 : ℝ) < 1 / 2)) (lt_of_le_of_lt (min_le_right _ _) (by norm_num)))
    ¬ ((M₀ : ℝ) ≤ prm.a⁻¹ ^ 2) →
    ∀ hn4 : 4 ≤ n,
    let k_cs := (pauli_countsketch_width_le_two_n hn4).choose_spec.choose
    let m_max := 2 * M₀
    let t_min := pauliStartStrength ((2 ^ prm.hExp) ^ 2) m_max prm.a
    let L_max := pauliSlotCount m_max k_cs (pauliC1 * prm.a)
    let T := 16 * prm.J / prm.ν
    let C_loop : ℕ := max 1 (T * (11 * pauliN prm.a * (2 ^ prm.hExp) ^ 3))
    let s_a := pauliS prm.a
    let D_max : ℝ := 64 * (m_max : ℝ) * (s_a : ℝ) * Real.sqrt (L_max : ℝ) / t_min + 2 * (m_max : ℝ)
    let α_step : ℝ := (2 : ℝ) ^ (-(8 * (prm.J : ℤ))) / (2 * (C_loop : ℝ) * (L_max : ℝ))
    D_max ^ 2 / (2 * (R_trot : ℝ)) ≤ α_step / 2 →
    (R_trot : ℝ) * ((2 * m_max : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_sk : ℝ)) ≤ α_step / 2 →
    ∀ {eMax : ℕ}, (2 : ℝ) ^ (-(eMax : ℤ)) ≤ t_min →
    let B_coin : ℝ := (s_a : ℝ) + D_max + 2 * (L_max : ℝ) * (m_max : ℝ)
    let p_bits : ℕ := max 1 (Nat.ceil (Real.logb 2 (2 * (C_loop : ℝ) * (B_coin + 1) * (2 : ℝ) ^ (8 * prm.J))))
    let V_J := pauliV prm.a prm.J
    let cap := T * (11 * pauliN prm.a * (2 ^ prm.hExp) ^ 3)
    ResetTreeCert (detPauliRunProto synth hM P ε hε0 hε1 R_trot p_sk)
      (V_J*2 + cap) (V_J*(2*n) + cap * detGUnit synth n m_max L_max R_trot p_sk)
      (2*n) (V_J*(2*n+2*n) + cap * detDUnit n m_max L_max p_bits eMax) := by
  intro labelSet L M₀ d₀ prm hsmall hn4 k_cs m_max t_min L_max T C_loop s_a D_max α_step
    hD2 hsyn eMax htMax B_coin p_bits V_J cap
  have hcond : 4 ≤ n ∧ 2 ≤ prm.hExp := ⟨hn4, prm.hhExp_ge2⟩
  have hk := (pauli_countsketch_width_le_two_n hn4).choose_spec.choose_spec
  have hkp : k_cs = 2 ^ Nat.clog 2 k_cs := by
    refine le_antisymm (Nat.le_pow_clog (by norm_num) _) ?_
    exact (Nat.pow_le_pow_right (by norm_num : 0 < 2)
      (Nat.clog_le_of_le_pow hk.1.le)).trans hk.1.ge
  have ha_le : (2 : ℝ) ^ (-(prm.aExp : ℤ)) ≤ 1 / 8 := by
    rw [← prm.ha_eq]
    exact le_trans prm.ha_le (by linarith only [min_le_right ε (1 / 2 : ℝ)])
  have ht_pos : 0 < t_min := lt_of_lt_of_le (by positivity) htMax
  let labels : Fin L → PauliString n := fun l => (labelSet.pauliLabelOrder.symm l).1
  dsimp only [detPauliRunProto]
  rw [dite_eq_right hsmall, dite_eq_left hcond]
  apply ResetTreeCert.bind ((det_bellPilotStep_cert n).repeat V_J)
  intro pilotOuts
  apply ResetTreeCert.map
  let p := fun l => bellTallyRat (show 0 < V_J from le_max_left 1 _) (labels l) pilotOuts
  let mask := fun l => detPilotActive prm.aExp (p l)
  have hact : ∀ l, mask l = true → 0 < (p l).toReal := by
    intro l hl
    unfold mask detPilotActive at hl
    rw [RatPair.leCheck_eq_decide, RatPair.toReal_mul, RatPair.toReal_ofNat,
      RatPair.toReal_sq, RatPair.toReal_ofPow2Neg] at hl
    exact lt_of_lt_of_le (by positivity) (of_decide_eq_true hl)
  have h := detPauliVotingLoopProto_cert synth labels prm.hExp prm.aExp hcond.2 ha_le
    k_cs hk.2.1 hk.2.2.2.1 hkp p mask hact R_trot p_sk p_bits hR_trot hp_sk
    (L_max := L_max) (α_step := α_step) ht_pos (by rw [← prm.ha_eq])
    (by rw [← prm.ha_eq]) (by rw [← prm.ha_eq]; exact hD2) hsyn htMax
    T (fun _ => 0)
  rw [← prm.ha_eq] at h
  exact h

end WUP.PauliTomography
