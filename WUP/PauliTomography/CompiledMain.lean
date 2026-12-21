import WUP.PauliTomography.CompiledTree
import WUP.PauliTomography.MainIdeal

/-!
# Pauli Shadow Tomography — Compiled Main Theorem (WUP.PauliTomography.CompiledMain)

Section 5B.5b (`app_pauli_gates.tex:1–78`):
Compiled single Pauli run (`compiledPauliRunProto`) and Main Theorem 1 — Compiled
(`thm_main_pauli_compiled`) under `SolovayKitaevSpec` only, matching
`WUP.ADAPTGradients.PauliTomoCompiledOracle`.
-/

noncomputable section

namespace WUP.PauliTomography

open BigOperators Matrix MeasureTheory Set WUP.Foundations WUP.InfoGain WUP.WeakMeasurement
  WUP.FeedbackInfo WUP.GeneralTomography
open scoped ComplexOrder Kronecker HermitianMat RealInnerProductSpace Matrix.Norms.L2Operator

section MainTheorem1Compiled

/-- **Compiled single Pauli run (`compiledPauliRunProto`, `app_pauli_gates.tex:39–78`):**
    exact Clifford in Branch 1, and Clifford+T (0 extra ancillas, `≤ 2 n` live qubits) +
    `p_bits`-rounded coins & midpoint stopping quadrature in Branch 2! -/
noncomputable def compiledPauliRunProto (sk : SolovayKitaevSpec) {n M : ℕ} (_hM : 2 ≤ M)
    (P : Fin M → PauliString n) (ε : ℝ) (hε0 : 0 < ε) (_hε1 : ε < 1) :
    AdaptiveBatchProtocol (QubitVec n) (Fin M → ℝ) 2 :=
  let labelSet : Finset (PauliString n) := (Finset.univ.image P).erase (pauliId n)
  let L := labelSet.card
  let eL := labelSet.pauliLabelOrder
  let labels : Fin L → PauliString n := fun l => (eL.symm l).1
  let d := (pauliCommMatrix P).rank / 2
  let eps_eff := min ε (1 / 2)
  have heps0 : 0 < eps_eff := lt_min hε0 (by norm_num)
  have heps1 : eps_eff < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  let prm := Classical.choice (exists_pairNoCapParams (show 2 ≤ max 2 L by omega) d heps0 heps1)
  let M₀ := max 2 L
  let a := prm.a
  let J := prm.J
  let R := prm.hExp
  let ν := prm.ν
  let T := 16 * J / ν
  let mapBack : (Fin L → ℝ) → (Fin M → ℝ) := fun est i =>
    if hId : P i = pauliId n then 1
    else
      have hmem : P i ∈ labelSet := Finset.mem_erase.mpr ⟨hId, Finset.mem_image_of_mem P (Finset.mem_univ i)⟩
      est (eL ⟨P i, hmem⟩)
  if hsmall : (M₀ : ℝ) ≤ a⁻¹ ^ 2 then
    -- Branch 1: exact Clifford `pauliPOVM` (0 TV error!)
    let K_dir := max 1 (Nat.ceil (40 * (J : ℝ) / a ^ 2))
    protoMap (fun res : Fin L → Fin K_dir → Qubit =>
      mapBack fun l => (K_dir : ℝ)⁻¹ * ∑ s' : Fin K_dir, if res l s' = 0 then (1 : ℝ) else -1)
      (protoSeq L fun l => protoRepeat K_dir (pauliDirectStep (labels l)))
  else
    if hcond : 4 ≤ n ∧ 2 ≤ R then
      let k := (pauli_countsketch_width_le_two_n hcond.1).choose_spec.choose
      have hk : 1 ≤ k := (pauli_countsketch_width_le_two_n hcond.1).choose_spec.choose_spec.2.1
      have ha_pos : 0 < a := prm.ha_pos
      have ha_le : a ≤ 1 / 8 := le_trans prm.ha_le (by linarith [min_le_right ε (1 / 2 : ℝ)])
      have ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)) := ⟨prm.aExp, prm.ha_eq⟩
      have hH1 : 1 ≤ (2 ^ R) ^ 2 := Nat.one_le_pow 2 _ (Nat.one_le_pow R 2 (by norm_num))
      -- Choose uniform per-step precision `(α_slot, α_pulse, p_bits)` so total TV `≤ 2^(-8 J)`!
      let m_max := 2 * M₀
      let t_min := pauliStartStrength ((2 ^ R) ^ 2) m_max a
      have ht_min_pos : 0 < t_min := (pauliStartStrength_spec hH1 (by omega) ha_pos).1
      let L_max := pauliSlotCount m_max k (pauliC1 * a)
      have hL_max_pos : 1 ≤ L_max := (pauliSlotCount_spec hk _).1
      let M_max := max 1 (Nat.ceil (Real.sqrt (L_max : ℝ) / t_min))
      let C_loop : ℕ := max 1 (T * (11 * pauliN a * (2 ^ R) ^ 3))
      let s_a := pauliS a
      let D_max : ℝ := 64 * (m_max : ℝ) * (s_a : ℝ) * Real.sqrt (L_max : ℝ) / t_min + 2 * (m_max : ℝ)
      let B_coin : ℝ := (s_a : ℝ) + (L_max : ℝ) + D_max + (m_max : ℝ) * (L_max : ℝ) * (M_max : ℝ) + 2 * (L_max : ℝ) * (m_max : ℝ)
      let α_step : ℝ := (2 : ℝ) ^ (-(8 * (J : ℤ))) / (4 * (C_loop : ℝ) * (L_max : ℝ))
      have hα_pos : 0 < α_step := by
        have hC : (0 : ℝ) < (C_loop : ℝ) := Nat.cast_pos.mpr (le_max_left 1 _)
        have hL : (0 : ℝ) < (L_max : ℝ) := Nat.cast_pos.mpr hL_max_pos
        positivity
      let p_bits : ℕ := max 1 (Nat.ceil (Real.logb 2 (2 * (C_loop : ℝ) * (B_coin + 1) * (2 : ℝ) ^ (8 * J))))
      let V_J := pauliV a J
      protoBind (protoRepeat V_J (bellPilotStep n)) fun pilotOuts =>
        let p_pilot : Fin L → ℝ := fun l =>
          (V_J : ℝ)⁻¹ * ∑ s' : Fin V_J, bellPauliSign (labels l) (pilotOuts s') / 4
        let activeMask : Fin L → Bool := fun l => decide (2 * a ^ 2 ≤ p_pilot l)
        protoMap (fun roundVotes : Fin T → Fin L → Option Bool =>
          mapBack fun l =>
            if activeMask l = false then 0
            else
              let posVotes := (Finset.univ.filter fun t' : Fin T => roundVotes t' l = some true).card
              let negVotes := (Finset.univ.filter fun t' : Fin T => roundVotes t' l = some false).card
              let sgn : ℝ := if negVotes ≤ posVotes then 1 else -1
              let mag : ℝ := a * (Int.floor (2 * Real.sqrt (p_pilot l) / a) : ℝ)
              sgn * mag)
          (compiledPauliVotingLoopProto sk labels R hcond.2 a ha_pos ha_le ha_pow k hk p_pilot activeMask
            hα_pos hα_pos p_bits T (fun _ : Fin M₀ => 0))
    else
      .halt (fun _ => 0)

/-- Elementary `logb 2 u ≤ u` for `u ≥ 1` (used to bound synthesis bit lengths linearly in polynomial parameters). -/
lemma logb_two_le_self {u : ℝ} (hu : 1 ≤ u) : Real.logb 2 u ≤ u := by
  have h1 : u ≤ (2 : ℝ) ^ u := by
    have hlog2 : 1 / 2 ≤ Real.log 2 := log_two_ge_half
    have h2 : u * (1 / 2) ≤ u * Real.log 2 := mul_le_mul_of_nonneg_left hlog2 (by linarith only [hu])
    have hrpow : (2 : ℝ) ^ u = Real.exp (u * Real.log 2) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
    have hexp2 : 1 + u * Real.log 2 + (u * Real.log 2) ^ 2 / 2 ≤ Real.exp (u * Real.log 2) := by
      have hs := Real.sum_le_exp_of_nonneg (show 0 ≤ u * Real.log 2 by linarith only [hu, h2]) 3
      norm_num [Finset.sum_range_succ, Nat.factorial] at hs
      linarith only [hs]
    rw [hrpow]; nlinarith only [h2, hu, hexp2]
  have hlog := Real.logb_le_logb_of_le one_lt_two (by linarith only [hu]) h1
  rwa [Real.logb_rpow (by norm_num) (by norm_num)] at hlog

/-! ### Universal Resource Constants & Modular Helper Lemmas for `thm_main_pauli_compiled` -/

private def cmpKN : ℝ := 2 ^ 55 * pauliLambda
private def cmpKV : ℝ := 8192 / pauliC1 ^ 2
private def cmpCSingle (C_run : ℝ) : ℝ := max C_run ((2 * cmpKV + 176 * cmpKN) * 65536 * 64)
private def cmpKL : ℝ := 1 + 1 / (4 * pauliZeta)
private def cmpKtmin : ℝ := (2 : ℝ) ^ 73 / pauliC1
private def cmpKS : ℝ := 256 * (2 : ℝ) ^ 18 * 256
private def cmpKC : ℝ := max 1 (16 * 16 * 128 * 11 * cmpKN * 65536)
private def cmpKD : ℝ := 128 * cmpKS * cmpKL * cmpKtmin + 4
private def cmpKM : ℝ := 1 + cmpKL * cmpKtmin
private def cmpKB : ℝ := cmpKS + cmpKL + cmpKD + 2 * cmpKL * cmpKM + 4 * cmpKL + 1
private def cmpKα : ℝ := 4 * cmpKC * cmpKL * (4 : ℝ) ^ 32
private def cmpKR : ℝ := 1 + cmpKD + cmpKD ^ 2 * cmpKα
private def cmpKpsk : ℝ := 1 + 8 * cmpKR * cmpKα + 97
private def cmpKpb : ℝ := 1 + 2 * cmpKC * cmpKB * (4 : ℝ) ^ 32 + 47
private def cmpKsk (sk : SolovayKitaevSpec) : ℝ :=
  2 * sk.constC * (2 : ℝ) ^ sk.polyDeg * cmpKpsk ^ sk.polyDeg
private def cmpPolyDeg (sk : SolovayKitaevSpec) : ℕ := sk.polyDeg + 120
private def cmpTimeConst (sk : SolovayKitaevSpec) : ℝ :=
  max (100 * 65536) (6 * cmpKC * cmpKL * (4 * cmpKR * (16 + cmpKsk sk) + 2 * cmpKpb * cmpKM + 9))

private lemma cmpKN_pos : 0 < cmpKN := by
  have : (0 : ℝ) < pauliLambda := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  unfold cmpKN; positivity

private lemma cmpKV_pos : 0 < cmpKV := by
  have := pauliC1_pos; unfold cmpKV; positivity

private lemma cmpKL_pos : 0 < cmpKL := by
  have := pauliZeta_pos; unfold cmpKL; positivity

private lemma cmpKtmin_pos : 0 < cmpKtmin := by
  have := pauliC1_pos; unfold cmpKtmin; positivity

private lemma cmpKS_pos : 0 < cmpKS := by unfold cmpKS; positivity
private lemma cmpKC_pos : 0 < cmpKC := lt_of_lt_of_le (by norm_num) (le_max_left 1 _)
private lemma cmpKD_pos : 0 < cmpKD := by have := cmpKS_pos; have := cmpKL_pos; have := cmpKtmin_pos; unfold cmpKD; positivity
private lemma cmpKM_pos : 0 < cmpKM := by have := cmpKL_pos; have := cmpKtmin_pos; unfold cmpKM; positivity
private lemma cmpKB_pos : 0 < cmpKB := by
  have := cmpKS_pos; have := cmpKL_pos; have := cmpKD_pos; have := cmpKM_pos; unfold cmpKB; positivity
private lemma cmpKα_pos : 0 < cmpKα := by have := cmpKC_pos; have := cmpKL_pos; unfold cmpKα; positivity
private lemma cmpKR_pos : 0 < cmpKR := by have := cmpKD_pos; have := cmpKα_pos; unfold cmpKR; positivity
private lemma cmpKpsk_pos : 0 < cmpKpsk := by have := cmpKR_pos; have := cmpKα_pos; unfold cmpKpsk; positivity
private lemma cmpKpb_pos : 0 < cmpKpb := by have := cmpKC_pos; have := cmpKB_pos; unfold cmpKpb; positivity
private lemma cmpKsk_pos (sk : SolovayKitaevSpec) : 0 < cmpKsk sk := by
  have := sk.constC_pos; have := cmpKpsk_pos; unfold cmpKsk; positivity
private lemma cmpTimeConst_pos (sk : SolovayKitaevSpec) : 0 < cmpTimeConst sk :=
  lt_of_lt_of_le (by norm_num) (le_max_left _ _)

private lemma cmp_log_poly {X : ℝ} (hX1 : 1 ≤ X) (A : ℝ) (e : ℕ) (hA1 : 1 ≤ A) :
    Real.logb 2 (A * X ^ e) ≤ (A + (e : ℝ)) * X := by
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow]
  have h1 : Real.logb 2 A ≤ A := logb_two_le_self hA1
  have h2 : Real.logb 2 X ≤ X := logb_two_le_self hX1
  have he : (0 : ℝ) ≤ (e : ℝ) := Nat.cast_nonneg e
  nlinarith only [h1, h2, hX1, hA1, he]

private lemma cmp_branch1_work (sk : SolovayKitaevSpec) {n L b J : ℕ} {a X : ℝ}
    (hX4 : 4 ≤ X) (hJ1 : 1 ≤ J) (ha_pos : 0 < a) (ha_le8 : a ≤ 1 / 8)
    (ha_inv_X : a⁻¹ ≤ 16 * X) (hJ_le : (J : ℝ) ≤ 16 * X)
    (hb_le : (b : ℝ) ≤ 6 * X) (hL_X : (L : ℝ) ≤ X) (hn_X : (n : ℝ) ≤ X) :
    let K_dir := max 1 (Nat.ceil (40 * (J : ℝ) / a ^ 2))
    let workOps : ℕ := b * (L * K_dir * (8 * n + 1))
    (workOps : ℝ) ≤ cmpTimeConst sk * X ^ cmpPolyDeg sk := by
  intro K_dir workOps
  have hX1 : 1 ≤ X := by linarith only [hX4]
  have := cmpKN_pos; have := cmpKS_pos; have := cmpKL_pos; have := cmpKtmin_pos
  have := cmpKC_pos; have := cmpKD_pos; have := cmpKM_pos; have := cmpKB_pos
  have := cmpKα_pos; have := cmpKR_pos; have := cmpKpsk_pos; have := cmpKpb_pos
  have := cmpKsk_pos sk
  have hK_le : (K_dir : ℝ) ≤ 80 * (J : ℝ) * a⁻¹ ^ 2 := by
    have hbig : (1 : ℝ) ≤ 40 * (J : ℝ) / a ^ 2 := by
      have hJ1r : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ1
      rw [one_le_div (sq_pos_of_pos ha_pos)]
      nlinarith only [ha_pos, ha_le8, hJ1r]
    have hce : (K_dir : ℝ) ≤ 40 * (J : ℝ) / a ^ 2 + 1 := by
      dsimp only [K_dir]
      have hpos : 1 ≤ Nat.ceil (40 * (J : ℝ) / a ^ 2) :=
        Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith only [hbig])).ne'
      rw [max_eq_right hpos]; exact (Nat.ceil_lt_add_one (by linarith only [hbig])).le
    rw [div_eq_mul_inv, ← inv_pow] at hce hbig
    linarith only [hce, hbig]
  have hK_X : (K_dir : ℝ) ≤ 80 * (16 * X) * (256 * X ^ 2) := by
    have ha2 : a⁻¹ ^ 2 ≤ 256 * X ^ 2 := by
      have h1 := pow_le_pow_left₀ (inv_nonneg.mpr ha_pos.le) ha_inv_X 2
      rw [mul_pow, show (16 : ℝ) ^ 2 = 256 by norm_num] at h1; exact h1
    calc (K_dir : ℝ) ≤ 80 * (J : ℝ) * a⁻¹ ^ 2 := hK_le
      _ ≤ 80 * (16 * X) * (256 * X ^ 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hJ_le (by norm_num)) ha2 (by positivity) (by positivity)
  have hwork7 : (workOps : ℝ) ≤ (100 * 65536) * X ^ 7 := by
    dsimp only [workOps]; push_cast
    have h8n : 8 * (n : ℝ) + 1 ≤ 9 * X := by linarith only [hn_X, hX1]
    have h1 : (b : ℝ) * ((L : ℝ) * (K_dir : ℝ) * (8 * (n : ℝ) + 1)) ≤
        (6 * X) * (X * (80 * (16 * X) * (256 * X ^ 2)) * (9 * X)) :=
      mul_le_mul hb_le (mul_le_mul (mul_le_mul hL_X hK_X (Nat.cast_nonneg _) (by positivity))
        h8n (by positivity) (by positivity)) (by positivity) (by positivity)
    have h2 : (6 * X) * (X * (80 * (16 * X) * (256 * X ^ 2)) * (9 * X)) = 17694720 * X ^ 6 := by ring
    have h3 : (17694720 : ℝ) * X ^ 6 ≤ (100 * 65536) * X ^ 7 := by
      rw [show (100 * 65536 : ℝ) * X ^ 7 = (100 * 65536 * X) * X ^ 6 by ring]
      exact mul_le_mul_of_nonneg_right (by linarith only [hX4]) (by positivity)
    linarith only [h1, h2, h3]
  have hpow : X ^ 7 ≤ X ^ cmpPolyDeg sk :=
    pow_le_pow_right₀ hX1 (by unfold cmpPolyDeg; omega)
  exact hwork7.trans (mul_le_mul (le_max_left _ _) hpow (by positivity) (cmpTimeConst_pos sk).le)

private lemma cmp_branch2_work (sk : SolovayKitaevSpec) {n M M₀ d₀ b k_cs : ℕ} {ε X : ℝ}
    (prm : PairNoCapParams M₀ d₀ (min ε (1 / 2)))
    (hM₀_ge2 : 2 ≤ M₀) (hk1 : 1 ≤ k_cs) (hM₀_le_M : M₀ ≤ M) (hd₀_le_M : d₀ ≤ M)
    (_hε0 : 0 < ε) (hX4 : 4 ≤ X) (hM_X : (M : ℝ) ≤ X) (hn_X : (n : ℝ) ≤ X)
    (hεinv_X : ε⁻¹ ≤ X) (hb_le : (b : ℝ) ≤ 6 * X)
    (ha_le8 : prm.a ≤ 1 / 8) (ha_inv_le : prm.a⁻¹ ≤ 16 * ε⁻¹)
    (hJ_le : (prm.J : ℝ) ≤ 16 * X) (h2J_poly : (2 : ℝ) ^ (8 * prm.J) ≤ (4 * X) ^ 32) :
    let m_max := 2 * M₀
    let t_min := pauliStartStrength ((2 ^ prm.hExp) ^ 2) m_max prm.a
    let L_max := pauliSlotCount m_max k_cs (pauliC1 * prm.a)
    let M_max := max 1 (Nat.ceil (Real.sqrt (L_max : ℝ) / t_min))
    let T := 16 * prm.J / prm.ν
    let C_loop : ℕ := max 1 (T * (11 * pauliN prm.a * (2 ^ prm.hExp) ^ 3))
    let s_a := pauliS prm.a
    let D_max : ℝ := 64 * (m_max : ℝ) * (s_a : ℝ) * Real.sqrt (L_max : ℝ) / t_min + 2 * (m_max : ℝ)
    let B_coin : ℝ := (s_a : ℝ) + (L_max : ℝ) + D_max + (m_max : ℝ) * (L_max : ℝ) * (M_max : ℝ) + 2 * (L_max : ℝ) * (m_max : ℝ)
    let α_step : ℝ := (2 : ℝ) ^ (-(8 * (prm.J : ℤ))) / (4 * (C_loop : ℝ) * (L_max : ℝ))
    let p_bits : ℕ := max 1 (Nat.ceil (Real.logb 2 (2 * (C_loop : ℝ) * (B_coin + 1) * (2 : ℝ) ^ (8 * prm.J))))
    let R_max : ℕ := max 1 (Nat.ceil (D_max + D_max ^ 2 * α_step⁻¹))
    let p_sk : ℕ := max 1 (Nat.ceil (Real.logb 2 (2 * (R_max : ℝ) * ((4 * M₀ : ℕ) : ℝ) / α_step)))
    ((b * C_loop * L_max *
      (R_max * (4 * M₀) * (8 * (2 * n) + sk.gateCount 1 p_sk + sk.bitOps 1 p_sk) +
       p_bits * M_max * (2 * M₀) + 8 * n + 1) : ℕ) : ℝ) ≤ cmpTimeConst sk * X ^ cmpPolyDeg sk := by
  intro m_max t_min L_max M_max T C_loop s_a D_max B_coin α_step p_bits R_max p_sk
  have hX1 : 1 ≤ X := by linarith only [hX4]
  have := cmpKN_pos; have := cmpKS_pos; have := cmpKL_pos; have := cmpKtmin_pos
  have := cmpKC_pos; have := cmpKD_pos; have := cmpKM_pos; have := cmpKB_pos
  have := cmpKα_pos; have := cmpKR_pos; have := cmpKpsk_pos; have := cmpKpb_pos
  have := cmpKsk_pos sk
  have hX_mono : ∀ {a₁ a₂ : ℕ}, a₁ ≤ a₂ → X ^ a₁ ≤ X ^ a₂ := fun h => pow_le_pow_right₀ hX1 h
  have ha_pos : 0 < prm.a := prm.ha_pos
  have ha_pow : ∃ e : ℕ, prm.a = (2 : ℝ) ^ (-(e : ℤ)) := ⟨prm.aExp, prm.ha_eq⟩
  have hpb := pauliParams_bounds ha_pos ha_le8 ha_pow
  have hH1 : 1 ≤ (2 ^ prm.hExp) ^ 2 := Nat.one_le_pow 2 _ (Nat.one_le_pow prm.hExp 2 (by norm_num))
  have hm_max_pos : 1 ≤ m_max := by dsimp only [m_max]; omega
  have ht_min_pos : 0 < t_min := (pauliStartStrength_spec hH1 hm_max_pos ha_pos).1
  have hL_max_pos : 1 ≤ L_max := (pauliSlotCount_spec hk1 _).1
  have hα_pos : 0 < α_step := by
    have : (0 : ℝ) < (C_loop : ℝ) := Nat.cast_pos.mpr (le_max_left 1 _)
    have : (0 : ℝ) < (L_max : ℝ) := Nat.cast_pos.mpr hL_max_pos
    dsimp only [α_step]; positivity
  let workOps : ℕ := b * C_loop * L_max *
    (R_max * (4 * M₀) * (8 * (2 * n) + sk.gateCount 1 p_sk + sk.bitOps 1 p_sk) +
     p_bits * M_max * (2 * M₀) + 8 * n + 1)
  change (workOps : ℝ) ≤ cmpTimeConst sk * X ^ cmpPolyDeg sk
  have hM0_X : (M₀ : ℝ) ≤ X := le_trans (by exact_mod_cast hM₀_le_M) hM_X
  have hm_max_X : (m_max : ℝ) ≤ 2 * X := by dsimp only [m_max]; push_cast; linarith only [hM0_X]
  have ha_inv_X : prm.a⁻¹ ≤ 16 * X := ha_inv_le.trans (by linarith only [hεinv_X])
  have h2H_X : (2 : ℝ) ^ prm.H ≤ (2 : ℝ) ^ 68 * X ^ 4 := by
    have hR2 : 2 ≤ prm.hExp := prm.hhExp_ge2
    have hlt := prm.hH_min (prm.hExp - 1) (by omega)
    have hH_div : (prm.H : ℝ) = 4 * ((4 ^ (prm.hExp - 1) : ℕ) : ℝ) := by
      have : prm.H = 4 * 4 ^ (prm.hExp - 1) := by
        calc prm.H = 4 ^ prm.hExp := prm.hH_eq
          _ = 4 ^ ((prm.hExp - 1) + 1) := by congr 1; omega
          _ = 4 * 4 ^ (prm.hExp - 1) := pow_succ' 4 (prm.hExp - 1)
      exact_mod_cast this
    have hH_ub : (prm.H : ℝ) ≤ max 64 (4 * Real.logb 2 (1 + (d₀ : ℝ))) := by
      rcases max_cases (16 : ℝ) (Real.logb 2 (1 + (d₀ : ℝ))) with ⟨hm, _⟩ | ⟨hm, _⟩
      · rw [hm] at hlt; exact le_trans (by linarith only [hH_div, hlt]) (le_max_left _ _)
      · rw [hm] at hlt; exact le_trans (by linarith only [hH_div, hlt]) (le_max_right _ _)
    have h1d_X : 1 + (d₀ : ℝ) ≤ 2 * X := by
      have hd_M : (d₀ : ℝ) ≤ (M : ℝ) := by exact_mod_cast hd₀_le_M
      linarith only [hd_M, hM_X, hX1]
    have hpow_max : (2 : ℝ) ^ (prm.H : ℝ) ≤ max ((2 : ℝ) ^ (64 : ℝ)) ((2 : ℝ) ^ (4 * Real.logb 2 (1 + (d₀ : ℝ)))) := by
      rcases le_max_iff.mp hH_ub with h1 | h2
      · exact le_trans (Real.rpow_le_rpow_of_exponent_le one_le_two h1) (le_max_left _ _)
      · exact le_trans (Real.rpow_le_rpow_of_exponent_le one_le_two h2) (le_max_right _ _)
    have hright_le : (2 : ℝ) ^ (4 * Real.logb 2 (1 + (d₀ : ℝ))) ≤ (2 * X) ^ 4 := by
      rw [mul_comm 4, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by positivity),
        show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact pow_le_pow_left₀ (by positivity) h1d_X 4
    have hleft_le : (2 : ℝ) ^ (64 : ℝ) ≤ (2 : ℝ) ^ 68 * X ^ 4 := by
      rw [show (2 : ℝ) ^ (64 : ℝ) = (2 : ℝ) ^ (64 : ℕ) by norm_num]
      have hX4p : (1 : ℝ) ≤ X ^ 4 := one_le_pow₀ hX1
      nlinarith only [hX4p, show (0 : ℝ) < (2 : ℝ) ^ 64 by positivity, show (2 : ℝ) ^ 68 = 16 * (2 : ℝ) ^ 64 by norm_num]
    have hright_le2 : (2 * X) ^ 4 ≤ (2 : ℝ) ^ 68 * X ^ 4 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    rw [← Real.rpow_natCast]
    exact hpow_max.trans (max_le hleft_le (hright_le.trans hright_le2))
  have htmin_inv_X : t_min⁻¹ ≤ cmpKtmin * X ^ 5 := by
    have hts := pauliStartStrength_spec hH1 hm_max_pos ha_pos
    have hgt : pauliC1 * min (prm.a * (2 : ℝ) ^ (-((prm.H : ℕ) : ℤ))) (1 / Real.sqrt (m_max : ℝ)) < 2 * t_min := by
      have hH_eq : (2 ^ prm.hExp) ^ 2 = prm.H := by
        rw [prm.hH_eq, ← pow_mul, mul_comm prm.hExp 2, pow_mul]; norm_num
      simpa [t_min, hH_eq] using hts.2.2.1
    have hmin_pos : 0 < min (prm.a * (2 : ℝ) ^ (-((prm.H : ℕ) : ℤ))) (1 / Real.sqrt (m_max : ℝ)) := by
      have : (0 : ℝ) < (m_max : ℝ) := Nat.cast_pos.mpr hm_max_pos
      exact lt_min (by positivity) (by positivity)
    have hinv_le : t_min⁻¹ ≤ (2 / pauliC1) * (min (prm.a * (2 : ℝ) ^ (-((prm.H : ℕ) : ℤ))) (1 / Real.sqrt (m_max : ℝ)))⁻¹ := by
      have h1 : (2 * t_min)⁻¹ ≤ (pauliC1 * min (prm.a * (2 : ℝ) ^ (-((prm.H : ℕ) : ℤ))) (1 / Real.sqrt (m_max : ℝ)))⁻¹ :=
        inv_anti₀ (mul_pos pauliC1_pos hmin_pos) hgt.le
      rw [mul_inv, mul_inv] at h1
      have h2 : t_min⁻¹ ≤ 2 * (pauliC1⁻¹ * (min (prm.a * (2 : ℝ) ^ (-((prm.H : ℕ) : ℤ))) (1 / Real.sqrt (m_max : ℝ)))⁻¹) := by
        linarith only [h1]
      simpa [div_eq_mul_inv, mul_assoc] using h2
    have hmax_inv : (min (prm.a * (2 : ℝ) ^ (-((prm.H : ℕ) : ℤ))) (1 / Real.sqrt (m_max : ℝ)))⁻¹ ≤
        (2 : ℝ) ^ 72 * X ^ 5 := by
      rcases min_cases (prm.a * (2 : ℝ) ^ (-((prm.H : ℕ) : ℤ))) (1 / Real.sqrt (m_max : ℝ)) with ⟨hm, _⟩ | ⟨hm, _⟩
      · rw [hm, mul_inv, _root_.zpow_neg, inv_inv, zpow_natCast]
        calc prm.a⁻¹ * (2 : ℝ) ^ prm.H
            ≤ (16 * X) * ((2 : ℝ) ^ 68 * X ^ 4) := mul_le_mul ha_inv_X h2H_X (by positivity) (by positivity)
          _ = (2 : ℝ) ^ 72 * X ^ 5 := by ring
      · rw [hm, one_div, inv_inv]
        have h1 : (1 : ℝ) ≤ (m_max : ℝ) := by exact_mod_cast hm_max_pos
        have hsq : Real.sqrt (m_max : ℝ) ≤ (m_max : ℝ) := by
          nlinarith only [h1, Real.sq_sqrt (by linarith only [h1] : (0 : ℝ) ≤ (m_max : ℝ)), Real.sqrt_nonneg (m_max : ℝ)]
        have hX5 : X ≤ X ^ 5 := by simpa only [pow_one] using hX_mono (show 1 ≤ 5 by omega)
        nlinarith only [hsq, hm_max_X, hX5, hX1]
    calc t_min⁻¹ ≤ (2 / pauliC1) * ((2 : ℝ) ^ 72 * X ^ 5) :=
          hinv_le.trans (mul_le_mul_of_nonneg_left hmax_inv (by have := pauliC1_pos; positivity))
      _ = cmpKtmin * X ^ 5 := by unfold cmpKtmin; ring
  have hL_max_X : (L_max : ℝ) ≤ cmpKL * X := by
    have hLs := (pauliSlotCount_spec (m := m_max) hk1 (pauliC1 * prm.a)).2
    obtain ⟨eL, heL_eq, _, heL_min⟩ := hLs
    by_cases he0 : eL = 0
    · dsimp only [L_max]; rw [heL_eq, he0]; norm_num
      have hKL1 : (1 : ℝ) ≤ cmpKL := by unfold cmpKL; exact le_add_of_nonneg_right (by have := pauliZeta_pos; positivity)
      nlinarith only [hKL1, hX1]
    · have hprev := heL_min (eL - 1) (by omega)
      have h4eq : ((4 ^ eL : ℕ) : ℝ) = 4 * ((4 ^ (eL - 1) : ℕ) : ℝ) := by
        have : 4 ^ eL = 4 * 4 ^ (eL - 1) := by
          calc 4 ^ eL = 4 ^ ((eL - 1) + 1) := by congr 1; omega
            _ = 4 * 4 ^ (eL - 1) := pow_succ' 4 (eL - 1)
        exact_mod_cast this
      have hca : (pauliC1 * prm.a) ^ 2 ≤ 1 := by
        have h1 : 0 ≤ pauliC1 * prm.a := mul_nonneg pauliC1_pos.le ha_pos.le
        have h2 : pauliC1 * prm.a ≤ 1 := by unfold pauliC1; linarith only [ha_le8]
        nlinarith only [h1, h2]
      have hk1r : (1 : ℝ) ≤ (k_cs : ℝ) := by exact_mod_cast hk1
      have hzpos : 0 < pauliZeta := pauliZeta_pos
      have hdiv_lt : ((4 ^ (eL - 1) : ℕ) : ℝ) < (m_max : ℝ) * (pauliC1 * prm.a) ^ 2 / (32 * pauliZeta * (k_cs : ℝ)) := by
        rw [lt_div_iff₀ (by positivity)]
        have hlt' := (lt_div_iff₀ (by positivity : (0 : ℝ) < ((4 ^ (eL - 1) : ℕ) : ℝ))).mp hprev
        linarith only [hlt']
      have hL4 : (L_max : ℝ) ≤ 4 * ((m_max : ℝ) / (32 * pauliZeta)) := by
        dsimp only [L_max]; rw [heL_eq, h4eq]
        have hnum : (m_max : ℝ) * (pauliC1 * prm.a) ^ 2 ≤ (m_max : ℝ) := by
          nlinarith only [hca, Nat.cast_nonneg (α := ℝ) m_max]
        have hden : 32 * pauliZeta ≤ 32 * pauliZeta * (k_cs : ℝ) := by nlinarith only [hzpos, hk1r]
        have hstep : (m_max : ℝ) * (pauliC1 * prm.a) ^ 2 / (32 * pauliZeta * (k_cs : ℝ)) ≤
            (m_max : ℝ) / (32 * pauliZeta) :=
          (div_le_div_of_nonneg_right hnum (by positivity)).trans
            (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hden)
        linarith only [hdiv_lt, hstep]
      calc (L_max : ℝ) ≤ 4 * ((2 * X) / (32 * pauliZeta)) :=
            hL4.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hm_max_X (by positivity)) (by norm_num))
        _ = (1 / (4 * pauliZeta)) * X := by ring
        _ ≤ cmpKL * X := by unfold cmpKL; nlinarith only [hX1]
  have hsqrtL_X : Real.sqrt (L_max : ℝ) ≤ cmpKL * X := by
    have h1 : (1 : ℝ) ≤ (L_max : ℝ) := by exact_mod_cast hL_max_pos
    have hsq : Real.sqrt (L_max : ℝ) ≤ (L_max : ℝ) := by
      nlinarith only [h1, Real.sq_sqrt (by linarith only [h1] : (0 : ℝ) ≤ (L_max : ℝ)), Real.sqrt_nonneg (L_max : ℝ)]
    exact hsq.trans hL_max_X
  have hs_a_X : (s_a : ℝ) ≤ cmpKS * X ^ 2 := by
    have hs_eq : (s_a : ℝ) = 256 * (pauliR prm.a : ℝ) := by
      dsimp only [s_a, pauliS, rotStep]; rw [div_one, Nat.ceil_natCast]; push_cast; ring
    have ha2 : prm.a⁻¹ ^ 2 ≤ 256 * X ^ 2 := by
      have h1 := pow_le_pow_left₀ (inv_nonneg.mpr ha_pos.le) ha_inv_X 2
      rw [mul_pow, show (16 : ℝ) ^ 2 = 256 by norm_num] at h1; exact h1
    rw [hs_eq, hpb.2.1, div_eq_mul_inv, ← inv_pow]
    calc 256 * ((2 : ℝ) ^ 18 * prm.a⁻¹ ^ 2)
        ≤ 256 * ((2 : ℝ) ^ 18 * (256 * X ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha2 (by positivity)) (by norm_num)
      _ = cmpKS * X ^ 2 := by unfold cmpKS; ring
  have hC_loop_X : (C_loop : ℝ) ≤ cmpKC * X ^ 6 := by
    have hKC1 : (1 : ℝ) ≤ cmpKC := le_max_left 1 _
    have hH_X : (prm.H : ℝ) ≤ 128 * X := by
      have h2d_X : 2 + (d₀ : ℝ) ≤ 2 * X := by
        have hd_M : (d₀ : ℝ) ≤ (M : ℝ) := by exact_mod_cast hd₀_le_M
        linarith only [hd_M, hM_X, hX4]
      have hpl_X : paperLog (2 + (d₀ : ℝ)) ≤ 2 * X := by
        unfold paperLog
        exact max_le (by linarith only [hX1]) ((Real.logb_le_logb_of_le one_lt_two (by positivity) h2d_X).trans
          (logb_two_le_self (by linarith only [hX1])))
      linarith only [prm.hH_le, hpl_X]
    have hTν : ((T : ℕ) : ℝ) * ((2 ^ prm.hExp : ℕ) : ℝ) ^ 3 ≤ 16 * (prm.J : ℝ) * (prm.H : ℝ) := by
      have hν_eq : prm.ν = 2 ^ prm.hExp := prm.hν_eq
      have hH_eq : prm.H = (2 ^ prm.hExp) ^ 2 := by rw [prm.hH_eq, ← pow_mul, mul_comm prm.hExp 2, pow_mul]; norm_num
      have hdiv : T * prm.ν ≤ 16 * prm.J := Nat.div_mul_le_self (16 * prm.J) prm.ν
      have hmul : T * (2 ^ prm.hExp) ^ 3 ≤ 16 * prm.J * prm.H := by
        rw [hH_eq, show (2 ^ prm.hExp) ^ 3 = prm.ν * (2 ^ prm.hExp) ^ 2 by rw [hν_eq]; ring, ← mul_assoc]
        exact Nat.mul_le_mul_right _ hdiv
      exact_mod_cast hmul
    have hprod : ((T * (11 * pauliN prm.a * (2 ^ prm.hExp) ^ 3) : ℕ) : ℝ) ≤ cmpKC * X ^ 6 := by
      have ha4_X : prm.a⁻¹ ^ 4 ≤ 65536 * X ^ 4 := by
        have h1 := pow_le_pow_left₀ (inv_nonneg.mpr ha_pos.le) ha_inv_X 4
        rw [mul_pow, show (16 : ℝ) ^ 4 = 65536 by norm_num] at h1; exact h1
      have hN_X : (pauliN prm.a : ℝ) ≤ cmpKN * 65536 * X ^ 4 := by
        have h1 : (pauliN prm.a : ℝ) ≤ cmpKN * prm.a⁻¹ ^ 4 := hpb.2.2.2.2.2.1
        have h2 := h1.trans (mul_le_mul_of_nonneg_left ha4_X cmpKN_pos.le)
        linarith only [h2]
      push_cast at hTν ⊢
      calc (T : ℝ) * (11 * (pauliN prm.a : ℝ) * ((2 : ℝ) ^ prm.hExp) ^ 3)
          = 11 * (pauliN prm.a : ℝ) * ((T : ℝ) * ((2 : ℝ) ^ prm.hExp) ^ 3) := by ring
        _ ≤ 11 * (cmpKN * 65536 * X ^ 4) * (16 * (16 * X) * (128 * X)) := by
            have hT_X : (T : ℝ) * ((2 : ℝ) ^ prm.hExp) ^ 3 ≤ 16 * (16 * X) * (128 * X) :=
              hTν.trans (mul_le_mul (mul_le_mul_of_nonneg_left hJ_le (by norm_num)) hH_X (Nat.cast_nonneg _) (by positivity))
            exact mul_le_mul (mul_le_mul_of_nonneg_left hN_X (by norm_num)) hT_X (by positivity) (by positivity)
        _ = (16 * 16 * 128 * 11 * cmpKN * 65536) * X ^ 6 := by ring
        _ ≤ cmpKC * X ^ 6 := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    dsimp only [C_loop]
    rcases max_cases 1 (T * (11 * pauliN prm.a * (2 ^ prm.hExp) ^ 3)) with ⟨hm, _⟩ | ⟨hm, _⟩
    · rw [hm]; push_cast; nlinarith only [hKC1, one_le_pow₀ (n := 6) hX1]
    · rw [hm]; exact hprod
  have hD_max_X : D_max ≤ cmpKD * X ^ 9 := by
    dsimp only [D_max]; rw [div_eq_mul_inv]
    have h1 : 64 * (m_max : ℝ) * (s_a : ℝ) * Real.sqrt (L_max : ℝ) * t_min⁻¹ ≤
        64 * (2 * X) * (cmpKS * X ^ 2) * (cmpKL * X) * (cmpKtmin * X ^ 5) :=
      mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hm_max_X (by norm_num)) hs_a_X (Nat.cast_nonneg _) (by positivity))
        hsqrtL_X (Real.sqrt_nonneg _) (by positivity)) htmin_inv_X (inv_nonneg.mpr ht_min_pos.le) (by positivity)
    have h2 : 2 * (m_max : ℝ) ≤ 4 * X ^ 9 := by
      have hX19 : X ≤ X ^ 9 := by simpa only [pow_one] using hX_mono (show 1 ≤ 9 by omega)
      linarith only [hm_max_X, hX19]
    have h3 : 64 * (2 * X) * (cmpKS * X ^ 2) * (cmpKL * X) * (cmpKtmin * X ^ 5) + 4 * X ^ 9 = cmpKD * X ^ 9 := by
      unfold cmpKD; ring
    linarith only [h1, h2, h3]
  have hM_max_X : (M_max : ℝ) ≤ cmpKM * X ^ 6 := by
    have hceil : (M_max : ℝ) ≤ Real.sqrt (L_max : ℝ) * t_min⁻¹ + 1 := by
      dsimp only [M_max]
      have hnn : 0 ≤ Real.sqrt (L_max : ℝ) / t_min := by positivity
      rcases max_cases 1 (Nat.ceil (Real.sqrt (L_max : ℝ) / t_min)) with ⟨hm, _⟩ | ⟨hm, _⟩
      · rw [hm]; push_cast; linarith only [show 0 ≤ Real.sqrt (L_max : ℝ) * t_min⁻¹ by positivity]
      · rw [hm]; have h1 := (Nat.ceil_lt_add_one hnn).le; rwa [div_eq_mul_inv] at h1
    have hprod : Real.sqrt (L_max : ℝ) * t_min⁻¹ ≤ (cmpKL * cmpKtmin) * X ^ 6 := by
      calc Real.sqrt (L_max : ℝ) * t_min⁻¹ ≤ (cmpKL * X) * (cmpKtmin * X ^ 5) :=
            mul_le_mul hsqrtL_X htmin_inv_X (inv_nonneg.mpr ht_min_pos.le) (by positivity)
        _ = (cmpKL * cmpKtmin) * X ^ 6 := by ring
    have hX6 : (1 : ℝ) ≤ X ^ 6 := one_le_pow₀ hX1
    unfold cmpKM; nlinarith only [hceil, hprod, hX6]
  have hB_coin_X : B_coin + 1 ≤ cmpKB * X ^ 9 := by
    have hX29 : X ^ 2 ≤ X ^ 9 := hX_mono (by omega)
    have hX19 : X ≤ X ^ 9 := by simpa only [pow_one] using hX_mono (show 1 ≤ 9 by omega)
    have hX89 : X ^ 8 ≤ X ^ 9 := hX_mono (by omega)
    have hX09 : (1 : ℝ) ≤ X ^ 9 := one_le_pow₀ hX1
    have h1 : (s_a : ℝ) ≤ cmpKS * X ^ 9 := hs_a_X.trans (mul_le_mul_of_nonneg_left hX29 cmpKS_pos.le)
    have h2 : (L_max : ℝ) ≤ cmpKL * X ^ 9 := hL_max_X.trans (mul_le_mul_of_nonneg_left hX19 cmpKL_pos.le)
    have h3 : (m_max : ℝ) * (L_max : ℝ) * (M_max : ℝ) ≤ 2 * cmpKL * cmpKM * X ^ 9 := by
      have := cmpKM_pos; have := cmpKL_pos
      calc (m_max : ℝ) * (L_max : ℝ) * (M_max : ℝ)
          ≤ (2 * X) * (cmpKL * X) * (cmpKM * X ^ 6) :=
            mul_le_mul (mul_le_mul hm_max_X hL_max_X (Nat.cast_nonneg _) (by positivity)) hM_max_X (Nat.cast_nonneg _) (by positivity)
        _ = 2 * cmpKL * cmpKM * X ^ 8 := by ring
        _ ≤ 2 * cmpKL * cmpKM * X ^ 9 := mul_le_mul_of_nonneg_left hX89 (by positivity)
    have h4 : 2 * (L_max : ℝ) * (m_max : ℝ) ≤ 4 * cmpKL * X ^ 9 := by
      have := cmpKL_pos
      calc 2 * (L_max : ℝ) * (m_max : ℝ)
          ≤ 2 * (cmpKL * X) * (2 * X) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hL_max_X (by norm_num)) hm_max_X (Nat.cast_nonneg _) (by positivity)
        _ = 4 * cmpKL * X ^ 2 := by ring
        _ ≤ 4 * cmpKL * X ^ 9 := mul_le_mul_of_nonneg_left hX29 (by positivity)
    dsimp only [B_coin]; unfold cmpKB; linarith only [h1, h2, hD_max_X, h3, h4, hX09]
  have h8J : (8 * (prm.J : ℤ)) = ((8 * prm.J : ℕ) : ℤ) := by push_cast; rfl
  have hα_eq : α_step⁻¹ = 4 * (C_loop : ℝ) * (L_max : ℝ) * (2 : ℝ) ^ (8 * prm.J) := by
    dsimp only [α_step]; rw [h8J, div_eq_mul_inv, mul_inv, inv_inv, _root_.zpow_neg, inv_inv, zpow_natCast]; ring
  have hα_inv_X : α_step⁻¹ ≤ cmpKα * X ^ 39 := by
    rw [hα_eq]
    calc 4 * (C_loop : ℝ) * (L_max : ℝ) * (2 : ℝ) ^ (8 * prm.J)
        ≤ 4 * (cmpKC * X ^ 6) * (cmpKL * X) * (4 * X) ^ 32 :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hC_loop_X (by norm_num)) hL_max_X (Nat.cast_nonneg _) (by positivity))
            h2J_poly (by positivity) (by positivity)
      _ = cmpKα * X ^ 39 := by unfold cmpKα; ring
  have hR_max_X : (R_max : ℝ) ≤ cmpKR * X ^ 57 := by
    have hD_nn : 0 ≤ D_max := by dsimp only [D_max]; positivity
    have hceil : (R_max : ℝ) ≤ D_max + D_max ^ 2 * α_step⁻¹ + 1 := by
      dsimp only [R_max]
      rcases max_cases 1 (Nat.ceil (D_max + D_max ^ 2 * α_step⁻¹)) with ⟨hm, _⟩ | ⟨hm, _⟩
      · rw [hm]; push_cast; linarith only [show 0 ≤ D_max + D_max ^ 2 * α_step⁻¹ by positivity]
      · rw [hm]; exact (Nat.ceil_lt_add_one (by positivity)).le
    have hD2α : D_max ^ 2 * α_step⁻¹ ≤ cmpKD ^ 2 * cmpKα * X ^ 57 := by
      have hD2 : D_max ^ 2 ≤ (cmpKD * X ^ 9) ^ 2 := pow_le_pow_left₀ hD_nn hD_max_X 2
      have := cmpKD_pos; have := cmpKα_pos
      calc D_max ^ 2 * α_step⁻¹ ≤ (cmpKD * X ^ 9) ^ 2 * (cmpKα * X ^ 39) :=
            mul_le_mul hD2 hα_inv_X (inv_nonneg.mpr hα_pos.le) (by positivity)
        _ = cmpKD ^ 2 * cmpKα * X ^ 57 := by ring
    have hD57 : D_max ≤ cmpKD * X ^ 57 :=
      hD_max_X.trans (mul_le_mul_of_nonneg_left (hX_mono (by omega)) cmpKD_pos.le)
    have h157 : (1 : ℝ) ≤ X ^ 57 := one_le_pow₀ hX1
    unfold cmpKR; linarith only [hceil, hD2α, hD57, h157]
  have hp_sk_X : (p_sk : ℝ) ≤ cmpKpsk * X := by
    have harg_pos : 1 ≤ 2 * (R_max : ℝ) * ((4 * M₀ : ℕ) : ℝ) / α_step := by
      have hR1 : (1 : ℝ) ≤ (R_max : ℝ) := Nat.one_le_cast.mpr (le_max_left 1 _)
      have h4M1 : (1 : ℝ) ≤ ((4 * M₀ : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
      have hα1 : 1 ≤ α_step⁻¹ := by
        have hC1 : (1 : ℝ) ≤ (C_loop : ℝ) := Nat.one_le_cast.mpr (le_max_left 1 _)
        have hL1 : (1 : ℝ) ≤ (L_max : ℝ) := Nat.one_le_cast.mpr hL_max_pos
        have h2J1 : (1 : ℝ) ≤ (2 : ℝ) ^ (8 * prm.J) := one_le_pow₀ (by norm_num)
        rw [hα_eq]; nlinarith only [hC1, hL1, h2J1, mul_le_mul hC1 hL1 (by norm_num) (by linarith only [hC1])]
      rw [div_eq_mul_inv]
      nlinarith only [hR1, h4M1, hα1, mul_le_mul hR1 h4M1 (by norm_num) (by linarith only [hR1])]
    have hceil : (p_sk : ℝ) ≤ Real.logb 2 (8 * (R_max : ℝ) * (M₀ : ℝ) * α_step⁻¹) + 1 := by
      dsimp only [p_sk]
      have harg_eq : 2 * (R_max : ℝ) * ((4 * M₀ : ℕ) : ℝ) / α_step = 8 * (R_max : ℝ) * (M₀ : ℝ) * α_step⁻¹ := by
        push_cast; ring
      rw [harg_eq]
      have hnn : 0 ≤ Real.logb 2 (8 * (R_max : ℝ) * (M₀ : ℝ) * α_step⁻¹) :=
        Real.logb_nonneg one_lt_two (by linarith only [harg_pos, harg_eq])
      rcases max_cases 1 (Nat.ceil (Real.logb 2 (8 * (R_max : ℝ) * (M₀ : ℝ) * α_step⁻¹))) with ⟨hm, _⟩ | ⟨hm, _⟩
      · rw [hm]; push_cast; linarith only [hnn]
      · rw [hm]; exact (Nat.ceil_lt_add_one hnn).le
    have harg_ub : 8 * (R_max : ℝ) * (M₀ : ℝ) * α_step⁻¹ ≤ (8 * cmpKR * cmpKα) * X ^ 97 := by
      have := cmpKR_pos; have := cmpKα_pos
      calc 8 * (R_max : ℝ) * (M₀ : ℝ) * α_step⁻¹
          ≤ 8 * (cmpKR * X ^ 57) * X * (cmpKα * X ^ 39) :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hR_max_X (by norm_num)) hM0_X (Nat.cast_nonneg _) (by positivity))
              hα_inv_X (inv_nonneg.mpr hα_pos.le) (by positivity)
        _ = (8 * cmpKR * cmpKα) * X ^ 97 := by ring
    have h8_ge1 : (1 : ℝ) ≤ 8 * cmpKR * cmpKα := by
      have hKR1 : (1 : ℝ) ≤ cmpKR := by
        have := cmpKD_pos; have := cmpKα_pos; unfold cmpKR; linarith only [show 0 ≤ cmpKD + cmpKD ^ 2 * cmpKα by positivity]
      have hKα1 : (1 : ℝ) ≤ cmpKα := by
        have hKL1 : (1 : ℝ) ≤ cmpKL := by unfold cmpKL; exact le_add_of_nonneg_right (by have := pauliZeta_pos; positivity)
        have hKC1 : (1 : ℝ) ≤ cmpKC := le_max_left 1 _
        unfold cmpKα
        nlinarith only [hKL1, hKC1, mul_le_mul hKC1 hKL1 (by norm_num) (by linarith only [hKC1]), show (1 : ℝ) ≤ (4 : ℝ) ^ 32 by norm_num]
      nlinarith only [hKR1, hKα1]
    have hlb := (Real.logb_le_logb_of_le one_lt_two (by positivity) harg_ub).trans (cmp_log_poly hX1 (8 * cmpKR * cmpKα) 97 h8_ge1)
    unfold cmpKpsk; push_cast at hlb; linarith only [hceil, hlb, hX1]
  have hp_bits_X : (p_bits : ℝ) ≤ cmpKpb * X := by
    have hB_nn : 0 ≤ B_coin := by dsimp only [B_coin, D_max]; positivity
    have harg_ge1 : 1 ≤ 2 * (C_loop : ℝ) * (B_coin + 1) * (2 : ℝ) ^ (8 * prm.J) := by
      have hC1 : (1 : ℝ) ≤ (C_loop : ℝ) := Nat.one_le_cast.mpr (le_max_left 1 _)
      have hB1 : (1 : ℝ) ≤ B_coin + 1 := by linarith only [hB_nn]
      have h2J1 : (1 : ℝ) ≤ (2 : ℝ) ^ (8 * prm.J) := one_le_pow₀ (by norm_num)
      nlinarith only [hC1, hB1, h2J1, mul_le_mul hC1 hB1 (by norm_num) (by linarith only [hC1])]
    have hceil : (p_bits : ℝ) ≤ Real.logb 2 (2 * (C_loop : ℝ) * (B_coin + 1) * (2 : ℝ) ^ (8 * prm.J)) + 1 := by
      dsimp only [p_bits]
      have hnn : 0 ≤ Real.logb 2 (2 * (C_loop : ℝ) * (B_coin + 1) * (2 : ℝ) ^ (8 * prm.J)) :=
        Real.logb_nonneg one_lt_two harg_ge1
      rcases max_cases 1 (Nat.ceil (Real.logb 2 (2 * (C_loop : ℝ) * (B_coin + 1) * (2 : ℝ) ^ (8 * prm.J)))) with ⟨hm, _⟩ | ⟨hm, _⟩
      · rw [hm]; push_cast; linarith only [hnn]
      · rw [hm]; exact (Nat.ceil_lt_add_one hnn).le
    have harg_ub : 2 * (C_loop : ℝ) * (B_coin + 1) * (2 : ℝ) ^ (8 * prm.J) ≤
        (2 * cmpKC * cmpKB * (4 : ℝ) ^ 32) * X ^ 47 := by
      have := cmpKC_pos; have := cmpKB_pos
      calc 2 * (C_loop : ℝ) * (B_coin + 1) * (2 : ℝ) ^ (8 * prm.J)
          ≤ 2 * (cmpKC * X ^ 6) * (cmpKB * X ^ 9) * (4 * X) ^ 32 :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hC_loop_X (by norm_num)) hB_coin_X
              (by linarith only [hB_nn]) (by positivity)) h2J_poly (by positivity) (by positivity)
        _ = (2 * cmpKC * cmpKB * (4 : ℝ) ^ 32) * X ^ 47 := by ring
    have h2C_ge1 : (1 : ℝ) ≤ 2 * cmpKC * cmpKB * (4 : ℝ) ^ 32 := by
      have hKC1 : (1 : ℝ) ≤ cmpKC := le_max_left 1 _
      have hKB1 : (1 : ℝ) ≤ cmpKB := by
        have := cmpKS_pos; have := cmpKL_pos; have := cmpKD_pos; have := cmpKM_pos
        unfold cmpKB; linarith only [show 0 ≤ cmpKS + cmpKL + cmpKD + 2 * cmpKL * cmpKM + 4 * cmpKL by positivity]
      nlinarith only [hKC1, hKB1, mul_le_mul hKC1 hKB1 (by norm_num) (by linarith only [hKC1]), show (1 : ℝ) ≤ (4 : ℝ) ^ 32 by norm_num]
    have hlb := (Real.logb_le_logb_of_le one_lt_two (by positivity) harg_ub).trans (cmp_log_poly hX1 (2 * cmpKC * cmpKB * (4 : ℝ) ^ 32) 47 h2C_ge1)
    unfold cmpKpb; push_cast at hlb; linarith only [hceil, hlb, hX1]
  have hsk_X : (sk.gateCount 1 p_sk : ℝ) + (sk.bitOps 1 p_sk : ℝ) ≤ cmpKsk sk * X ^ sk.polyDeg := by
    have hpsk1 : 1 ≤ p_sk := le_max_left 1 _
    have hg := sk.gateCount_poly 1 p_sk hpsk1
    have hb := sk.bitOps_poly 1 p_sk hpsk1
    have hp_pow : (p_sk : ℝ) ^ sk.polyDeg ≤ cmpKpsk ^ sk.polyDeg * X ^ sk.polyDeg := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hp_sk_X sk.polyDeg
    calc (sk.gateCount 1 p_sk : ℝ) + (sk.bitOps 1 p_sk : ℝ)
        ≤ 2 * sk.constC * (2 : ℝ) ^ sk.polyDeg * (p_sk : ℝ) ^ sk.polyDeg := by
          have hg' : (sk.gateCount 1 p_sk : ℝ) ≤ sk.constC * (2 : ℝ) ^ sk.polyDeg * (p_sk : ℝ) ^ sk.polyDeg := by
            simpa [pow_one] using hg
          have hb' : (sk.bitOps 1 p_sk : ℝ) ≤ sk.constC * (2 : ℝ) ^ sk.polyDeg * (p_sk : ℝ) ^ sk.polyDeg := by
            simpa [pow_one] using hb
          linarith only [hg', hb']
      _ ≤ 2 * sk.constC * (2 : ℝ) ^ sk.polyDeg * (cmpKpsk ^ sk.polyDeg * X ^ sk.polyDeg) :=
          mul_le_mul_of_nonneg_left hp_pow (by have := sk.constC_pos; positivity)
      _ = cmpKsk sk * X ^ sk.polyDeg := by unfold cmpKsk; ring
  have hinner : ((R_max * (4 * M₀) * (8 * (2 * n) + sk.gateCount 1 p_sk + sk.bitOps 1 p_sk) +
        p_bits * M_max * (2 * M₀) + 8 * n + 1 : ℕ) : ℝ) ≤
      (4 * cmpKR * (16 + cmpKsk sk) + 2 * cmpKpb * cmpKM + 9) * X ^ (sk.polyDeg + 59) := by
    push_cast
    have ht1 : (R_max : ℝ) * (4 * (M₀ : ℝ)) * (8 * (2 * (n : ℝ)) + (sk.gateCount 1 p_sk : ℝ) + (sk.bitOps 1 p_sk : ℝ)) ≤
        4 * cmpKR * (16 + cmpKsk sk) * X ^ (sk.polyDeg + 59) := by
      have h16 : 8 * (2 * (n : ℝ)) + (sk.gateCount 1 p_sk : ℝ) + (sk.bitOps 1 p_sk : ℝ) ≤
          (16 + cmpKsk sk) * X ^ (sk.polyDeg + 1) := by
        have hX1p : X ≤ X ^ (sk.polyDeg + 1) := by
          simpa only [pow_one] using hX_mono (show 1 ≤ sk.polyDeg + 1 by omega)
        have hXp : X ^ sk.polyDeg ≤ X ^ (sk.polyDeg + 1) := hX_mono (by omega)
        have hKskp := cmpKsk_pos sk
        nlinarith only [hn_X, hsk_X, hX1p, hXp, hKskp]
      have := cmpKR_pos; have := cmpKsk_pos sk
      calc (R_max : ℝ) * (4 * (M₀ : ℝ)) * (8 * (2 * (n : ℝ)) + (sk.gateCount 1 p_sk : ℝ) + (sk.bitOps 1 p_sk : ℝ))
          ≤ (cmpKR * X ^ 57) * (4 * X) * ((16 + cmpKsk sk) * X ^ (sk.polyDeg + 1)) :=
            mul_le_mul (mul_le_mul hR_max_X (by linarith only [hM0_X]) (by positivity) (by positivity)) h16 (by positivity) (by positivity)
        _ = 4 * cmpKR * (16 + cmpKsk sk) * X ^ (sk.polyDeg + 59) := by
            rw [show sk.polyDeg + 59 = 57 + 1 + (sk.polyDeg + 1) by omega, pow_add, pow_add, pow_one]; ring
    have ht2 : (p_bits : ℝ) * (M_max : ℝ) * (2 * (M₀ : ℝ)) ≤ 2 * cmpKpb * cmpKM * X ^ (sk.polyDeg + 59) := by
      have := cmpKpb_pos; have := cmpKM_pos
      calc (p_bits : ℝ) * (M_max : ℝ) * (2 * (M₀ : ℝ))
          ≤ (cmpKpb * X) * (cmpKM * X ^ 6) * (2 * X) :=
            mul_le_mul (mul_le_mul hp_bits_X hM_max_X (Nat.cast_nonneg _) (by positivity)) (by linarith only [hM0_X]) (by positivity) (by positivity)
        _ = 2 * cmpKpb * cmpKM * X ^ 8 := by ring
        _ ≤ 2 * cmpKpb * cmpKM * X ^ (sk.polyDeg + 59) :=
            mul_le_mul_of_nonneg_left (hX_mono (by omega)) (by positivity)
    have ht3 : 8 * (n : ℝ) + 1 ≤ 9 * X ^ (sk.polyDeg + 59) := by
      have hX1p : X ≤ X ^ (sk.polyDeg + 59) := by
        simpa only [pow_one] using hX_mono (show 1 ≤ sk.polyDeg + 59 by omega)
      nlinarith only [hn_X, hX1, hX1p]
    linarith only [ht1, ht2, ht3]
  have hwork_bd : (workOps : ℝ) ≤
      (6 * cmpKC * cmpKL * (4 * cmpKR * (16 + cmpKsk sk) + 2 * cmpKpb * cmpKM + 9)) * X ^ (sk.polyDeg + 67) := by
    dsimp only [workOps]
    have hcast : ((b * C_loop * L_max * (R_max * (4 * M₀) * (8 * (2 * n) + sk.gateCount 1 p_sk + sk.bitOps 1 p_sk) +
          p_bits * M_max * (2 * M₀) + 8 * n + 1) : ℕ) : ℝ) =
        (b : ℝ) * (C_loop : ℝ) * (L_max : ℝ) *
          ((R_max * (4 * M₀) * (8 * (2 * n) + sk.gateCount 1 p_sk + sk.bitOps 1 p_sk) +
            p_bits * M_max * (2 * M₀) + 8 * n + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hcast]
    have := cmpKC_pos; have := cmpKL_pos
    calc (b : ℝ) * (C_loop : ℝ) * (L_max : ℝ) * _
        ≤ ((6 * X) * (cmpKC * X ^ 6) * (cmpKL * X)) *
          ((4 * cmpKR * (16 + cmpKsk sk) + 2 * cmpKpb * cmpKM + 9) * X ^ (sk.polyDeg + 59)) :=
          mul_le_mul (mul_le_mul (mul_le_mul hb_le hC_loop_X (Nat.cast_nonneg _) (by positivity))
            hL_max_X (Nat.cast_nonneg _) (by positivity)) hinner (Nat.cast_nonneg _) (by positivity)
      _ = (6 * cmpKC * cmpKL * (4 * cmpKR * (16 + cmpKsk sk) + 2 * cmpKpb * cmpKM + 9)) * X ^ (sk.polyDeg + 67) := by
          rw [show sk.polyDeg + 67 = 1 + 6 + 1 + (sk.polyDeg + 59) by omega, pow_add, pow_add, pow_add, pow_one]; ring
  have hpow : X ^ (sk.polyDeg + 67) ≤ X ^ cmpPolyDeg sk := hX_mono (by unfold cmpPolyDeg; omega)
  exact hwork_bd.trans (mul_le_mul (le_max_right _ _) hpow (by positivity) (cmpTimeConst_pos sk).le)

private lemma cmp_branch2_copies_tv (sk : SolovayKitaevSpec) {n M : ℕ} (hM : 2 ≤ M)
    (P : Fin M → PauliString n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {C_run : ℝ} (_hCrun_pos : 0 < C_run) :
    let labelSet : Finset (PauliString n) := (Finset.univ.image P).erase (pauliId n)
    let L := labelSet.card
    let M₀ := max 2 L
    let d₀ := (pauliCommMatrix P).rank / 2
    let prm := Classical.choice (exists_pairNoCapParams (show 2 ≤ M₀ by omega) d₀
      (lt_min hε0 (by norm_num : (0 : ℝ) < 1 / 2)) (lt_of_le_of_lt (min_le_right _ _) (by norm_num)))
    ¬ ((M₀ : ℝ) ≤ prm.a⁻¹ ^ 2) →
    (∀ τ : AdaptiveBatchProtocol.Transcript (compiledPauliRunProto sk hM P ε hε0 hε1),
      (AdaptiveBatchProtocol.transcriptCopies τ : ℝ) ≤
        cmpCSingle C_run * ε⁻¹ ^ 4 * (prm.J : ℝ) * paperLog (2 + (d₀ : ℝ))) ∧
    (∀ ρ : MState (QubitVec n),
      ProtoOutTVLe id (compiledPauliRunProto sk hM P ε hε0 hε1) (pauliRunProto hM P ε hε0 hε1)
        (AdaptiveBatchProtocol.iidSupply ρ) ((2 : ℝ) ^ (-(8 * (prm.J : ℤ))))) ∧
    4 ≤ n := by
  intro labelSet L M₀ d₀ prm hsmall
  let labels : Fin L → PauliString n := fun l => (labelSet.pauliLabelOrder.symm l).1
  have hJ1 : 1 ≤ prm.J := by rw [prm.hJ_eq]; exact Nat.one_le_pow _ 4 (by norm_num)
  have ha_pos : 0 < prm.a := prm.ha_pos
  have ha_le8 : prm.a ≤ 1 / 8 := le_trans prm.ha_le (by linarith only [min_le_right ε (1 / 2 : ℝ)])
  have ha_pow : ∃ e : ℕ, prm.a = (2 : ℝ) ^ (-(e : ℤ)) := ⟨prm.aExp, prm.ha_eq⟩
  have ha_ge_eps16 : ε / 16 ≤ prm.a := by
    have h1 : min ε (1 / 2) / 8 < prm.a := prm.ha_ge
    have hmin_ge : ε / 2 ≤ min ε (1 / 2) := le_min (by linarith only [hε0]) (by linarith only [hε1])
    linarith only [h1, hmin_ge]
  have ha_inv_le : prm.a⁻¹ ≤ 16 * ε⁻¹ := by
    have h := inv_anti₀ (by positivity) ha_ge_eps16
    rw [inv_div] at h; linarith only [h, show (16 : ℝ) / ε = 16 * ε⁻¹ from div_eq_mul_inv 16 ε]
  have ha_inv4 : prm.a⁻¹ ^ 4 ≤ 65536 * ε⁻¹ ^ 4 := by
    have h2 := pow_le_pow_left₀ (inv_nonneg.mpr ha_pos.le) ha_inv_le 4
    rw [mul_pow, show (16 : ℝ) ^ 4 = 65536 by norm_num] at h2; exact h2
  have hpb := pauliParams_bounds ha_pos ha_le8 ha_pow
  have hM0_gt64 : 64 < M₀ := by
    have ha8 : (8 : ℝ) ≤ prm.a⁻¹ := by
      have := inv_anti₀ ha_pos ha_le8; norm_num at this; exact this
    have hlt : (64 : ℝ) < (M₀ : ℝ) := by nlinarith only [ha8, not_le.mp hsmall]
    exact_mod_cast hlt
  have hn4 : 4 ≤ n := by
    have hL_lt : L < 4 ^ n := by
      calc L = labelSet.card := rfl
        _ < (Finset.univ : Finset (PauliString n)).card := Finset.card_lt_card
            (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h => by
              have hmem : pauliId n ∈ labelSet := h ▸ Finset.mem_univ (pauliId n)
              exact (Finset.mem_erase.mp hmem).1 rfl⟩)
        _ = 4 ^ n := by
            simp [PauliString, Fintype.card_fin, show Fintype.card Pauli1 = 4 by decide]
    have hM0_eq_L : M₀ = L := by dsimp only [M₀] at hM0_gt64 ⊢; exact max_eq_right (by omega)
    by_contra hlt
    have hn3 : n ≤ 3 := by omega
    have h4 : 4 ^ n ≤ 4 ^ 3 := Nat.pow_le_pow_right (by norm_num) hn3
    norm_num at h4; omega
  have hR2 : 2 ≤ prm.hExp := prm.hhExp_ge2
  have hcond : 4 ≤ n ∧ 2 ≤ prm.hExp := ⟨hn4, hR2⟩
  let k_cs := (pauli_countsketch_width_le_two_n hn4).choose_spec.choose
  have hk1 : 1 ≤ k_cs := (pauli_countsketch_width_le_two_n hn4).choose_spec.choose_spec.2.1
  have hH1 : 1 ≤ (2 ^ prm.hExp) ^ 2 := Nat.one_le_pow 2 _ (Nat.one_le_pow prm.hExp 2 (by norm_num))
  let m_max := 2 * M₀
  have hm_max_pos : 1 ≤ m_max := by dsimp only [m_max, M₀]; omega
  let t_min := pauliStartStrength ((2 ^ prm.hExp) ^ 2) m_max prm.a
  have ht_min_pos : 0 < t_min := (pauliStartStrength_spec hH1 hm_max_pos ha_pos).1
  let L_max := pauliSlotCount m_max k_cs (pauliC1 * prm.a)
  have hL_max_pos : 1 ≤ L_max := (pauliSlotCount_spec hk1 _).1
  let M_max := max 1 (Nat.ceil (Real.sqrt (L_max : ℝ) / t_min))
  let T := 16 * prm.J / prm.ν
  let C_loop : ℕ := max 1 (T * (11 * pauliN prm.a * (2 ^ prm.hExp) ^ 3))
  let s_a := pauliS prm.a
  let D_max : ℝ := 64 * (m_max : ℝ) * (s_a : ℝ) * Real.sqrt (L_max : ℝ) / t_min + 2 * (m_max : ℝ)
  let B_coin : ℝ := (s_a : ℝ) + (L_max : ℝ) + D_max + (m_max : ℝ) * (L_max : ℝ) * (M_max : ℝ) + 2 * (L_max : ℝ) * (m_max : ℝ)
  let α_step : ℝ := (2 : ℝ) ^ (-(8 * (prm.J : ℤ))) / (4 * (C_loop : ℝ) * (L_max : ℝ))
  have hα_pos : 0 < α_step := by
    have : (0 : ℝ) < (C_loop : ℝ) := Nat.cast_pos.mpr (le_max_left 1 _)
    have : (0 : ℝ) < (L_max : ℝ) := Nat.cast_pos.mpr hL_max_pos
    positivity
  let p_bits : ℕ := max 1 (Nat.ceil (Real.logb 2 (2 * (C_loop : ℝ) * (B_coin + 1) * (2 : ℝ) ^ (8 * prm.J))))
  have hc_eq : compiledPauliRunProto sk hM P ε hε0 hε1 =
      protoBind (protoRepeat (pauliV prm.a prm.J) (bellPilotStep n)) fun pilotOuts =>
        let p_pilot : Fin L → ℝ := fun l =>
          (pauliV prm.a prm.J : ℝ)⁻¹ * ∑ s' : Fin (pauliV prm.a prm.J), bellPauliSign (labels l) (pilotOuts s') / 4
        let activeMask : Fin L → Bool := fun l => decide (2 * prm.a ^ 2 ≤ p_pilot l)
        protoMap (fun roundVotes : Fin T → Fin L → Option Bool => fun i : Fin M =>
          if hId : P i = pauliId n then (1 : ℝ)
          else
            let l := (labelSet.pauliLabelOrder) ⟨P i, Finset.mem_erase.mpr ⟨hId, Finset.mem_image_of_mem P (Finset.mem_univ i)⟩⟩
            if activeMask l = false then 0
            else
              let posVotes := (Finset.univ.filter fun t' : Fin T => roundVotes t' l = some true).card
              let negVotes := (Finset.univ.filter fun t' : Fin T => roundVotes t' l = some false).card
              let sgn : ℝ := if negVotes ≤ posVotes then 1 else -1
              sgn * (prm.a * (Int.floor (2 * Real.sqrt (p_pilot l) / prm.a) : ℝ)))
          (compiledPauliVotingLoopProto sk labels prm.hExp hR2 prm.a ha_pos ha_le8 ha_pow k_cs hk1 p_pilot activeMask
            hα_pos hα_pos p_bits T (fun _ : Fin M₀ => 0)) := by
    dsimp only [compiledPauliRunProto]; rw [dite_eq_right hsmall, dite_eq_left hcond]
  have hi_eq : pauliRunProto hM P ε hε0 hε1 =
      protoBind (protoRepeat (pauliV prm.a prm.J) (bellPilotStep n)) fun pilotOuts =>
        let p_pilot : Fin L → ℝ := fun l =>
          (pauliV prm.a prm.J : ℝ)⁻¹ * ∑ s' : Fin (pauliV prm.a prm.J), bellPauliSign (labels l) (pilotOuts s') / 4
        let activeMask : Fin L → Bool := fun l => decide (2 * prm.a ^ 2 ≤ p_pilot l)
        protoMap (fun roundVotes : Fin T → Fin L → Option Bool => fun i : Fin M =>
          if hId : P i = pauliId n then (1 : ℝ)
          else
            let l := (labelSet.pauliLabelOrder) ⟨P i, Finset.mem_erase.mpr ⟨hId, Finset.mem_image_of_mem P (Finset.mem_univ i)⟩⟩
            if activeMask l = false then 0
            else
              let posVotes := (Finset.univ.filter fun t' : Fin T => roundVotes t' l = some true).card
              let negVotes := (Finset.univ.filter fun t' : Fin T => roundVotes t' l = some false).card
              let sgn : ℝ := if negVotes ≤ posVotes then 1 else -1
              sgn * (prm.a * (Int.floor (2 * Real.sqrt (p_pilot l) / prm.a) : ℝ)))
          (pauliVotingLoopProto labels prm.hExp hR2 prm.a ha_pos ha_le8 ha_pow k_cs hk1 p_pilot activeMask T (fun _ : Fin M₀ => 0)) := by
    dsimp only [pauliRunProto]; rw [dite_eq_right hsmall, dite_eq_left hcond]
  have htv_budget : (T : ℝ) * (((11 * pauliN prm.a * (2 ^ prm.hExp) ^ 3 : ℕ) : ℝ) *
      pauliCopyTVErr (pauliS prm.a) m_max L_max M_max t_min α_step α_step p_bits) ≤
      (2 : ℝ) ^ (-(8 * (prm.J : ℤ))) := by
    have hC_ge : (T : ℝ) * ((11 * pauliN prm.a * (2 ^ prm.hExp) ^ 3 : ℕ) : ℝ) ≤ (C_loop : ℝ) := by
      have : T * (11 * pauliN prm.a * (2 ^ prm.hExp) ^ 3) ≤ C_loop := le_max_right 1 _
      exact_mod_cast this
    have hC_pos : (0 : ℝ) < (C_loop : ℝ) := Nat.cast_pos.mpr (le_max_left 1 _)
    have hL_pos : (0 : ℝ) < (L_max : ℝ) := Nat.cast_pos.mpr hL_max_pos
    have hB_nn : 0 ≤ B_coin := by dsimp only [B_coin, D_max]; positivity
    have hB1_ne : B_coin + 1 ≠ 0 := by linarith only [hB_nn]
    have h8J : (8 * (prm.J : ℤ)) = ((8 * prm.J : ℕ) : ℤ) := by push_cast; rfl
    have h2p_le : (2 : ℝ) ^ (-(p_bits : ℝ)) ≤ (2 : ℝ) ^ (-(8 * (prm.J : ℤ))) / (2 * (C_loop : ℝ) * (B_coin + 1)) := by
      have hp_ge : Real.logb 2 (2 * (C_loop : ℝ) * (B_coin + 1) * (2 : ℝ) ^ (8 * prm.J)) ≤ (p_bits : ℝ) :=
        le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_right 1 _))
      have hpow : 2 * (C_loop : ℝ) * (B_coin + 1) * (2 : ℝ) ^ (8 * prm.J) ≤ (2 : ℝ) ^ (p_bits : ℝ) := by
        have := Real.rpow_le_rpow_of_exponent_le one_le_two hp_ge
        rwa [Real.rpow_logb (by norm_num) (by norm_num) (by positivity)] at this
      rw [h8J, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← one_div, _root_.zpow_neg, zpow_natCast,
        div_eq_mul_inv ((2 : ℝ) ^ (8 * prm.J))⁻¹, ← mul_inv, ← one_div,
        div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul]
      linarith only [hpow]
    have hpart1 : (C_loop : ℝ) * (B_coin * (2 : ℝ) ^ (-(p_bits : ℝ))) ≤ (2 : ℝ) ^ (-(8 * (prm.J : ℤ))) / 2 := by
      have h2 : (2 : ℝ) * (C_loop : ℝ) * (B_coin + 1) = 2 * ((C_loop : ℝ) * (B_coin + 1)) := by ring
      calc (C_loop : ℝ) * (B_coin * (2 : ℝ) ^ (-(p_bits : ℝ)))
          ≤ (C_loop : ℝ) * ((B_coin + 1) * ((2 : ℝ) ^ (-(8 * (prm.J : ℤ))) / (2 * (C_loop : ℝ) * (B_coin + 1)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul (by linarith only [hB_nn]) h2p_le (by positivity) (by linarith only [hB_nn])) hC_pos.le
        _ = ((C_loop : ℝ) * (B_coin + 1)) * ((C_loop : ℝ) * (B_coin + 1))⁻¹ * ((2 : ℝ) ^ (-(8 * (prm.J : ℤ))) / 2) := by
            rw [h2, ← div_div, div_eq_mul_inv]; ring
        _ = (2 : ℝ) ^ (-(8 * (prm.J : ℤ))) / 2 := by rw [mul_inv_cancel₀ (mul_ne_zero hC_pos.ne' hB1_ne), one_mul]
    have hpart2 : (C_loop : ℝ) * ((L_max : ℝ) * (α_step + α_step)) = (2 : ℝ) ^ (-(8 * (prm.J : ℤ))) / 2 := by
      dsimp only [α_step]
      have hne : (C_loop : ℝ) * (L_max : ℝ) ≠ 0 := mul_ne_zero hC_pos.ne' hL_pos.ne'
      have h4 : (4 : ℝ) * (C_loop : ℝ) * (L_max : ℝ) = 4 * ((C_loop : ℝ) * (L_max : ℝ)) := by ring
      have hhalf : (2 : ℝ) ^ (-(8 * (prm.J : ℤ))) / 4 + (2 : ℝ) ^ (-(8 * (prm.J : ℤ))) / 4 =
          (2 : ℝ) ^ (-(8 * (prm.J : ℤ))) / 2 := by ring
      calc (C_loop : ℝ) * ((L_max : ℝ) *
              ((2 : ℝ) ^ (-(8 * (prm.J : ℤ))) / (4 * (C_loop : ℝ) * (L_max : ℝ)) +
               (2 : ℝ) ^ (-(8 * (prm.J : ℤ))) / (4 * (C_loop : ℝ) * (L_max : ℝ))))
          = ((C_loop : ℝ) * (L_max : ℝ)) * ((C_loop : ℝ) * (L_max : ℝ))⁻¹ * ((2 : ℝ) ^ (-(8 * (prm.J : ℤ))) / 2) := by
            rw [h4, ← div_div, ← add_div, hhalf, div_eq_mul_inv]; ring
        _ = (2 : ℝ) ^ (-(8 * (prm.J : ℤ))) / 2 := by rw [mul_inv_cancel₀ hne, one_mul]
    have herr_nn : 0 ≤ pauliCopyTVErr (pauliS prm.a) m_max L_max M_max t_min α_step α_step p_bits := by
      unfold pauliCopyTVErr; positivity
    calc (T : ℝ) * (((11 * pauliN prm.a * (2 ^ prm.hExp) ^ 3 : ℕ) : ℝ) *
          pauliCopyTVErr (pauliS prm.a) m_max L_max M_max t_min α_step α_step p_bits)
        = ((T : ℝ) * ((11 * pauliN prm.a * (2 ^ prm.hExp) ^ 3 : ℕ) : ℝ)) *
          pauliCopyTVErr (pauliS prm.a) m_max L_max M_max t_min α_step α_step p_bits := by ring
      _ ≤ (C_loop : ℝ) * pauliCopyTVErr (pauliS prm.a) m_max L_max M_max t_min α_step α_step p_bits :=
          mul_le_mul_of_nonneg_right hC_ge herr_nn
      _ = (C_loop : ℝ) * (B_coin * (2 : ℝ) ^ (-(p_bits : ℝ))) + (C_loop : ℝ) * ((L_max : ℝ) * (α_step + α_step)) := by
          unfold pauliCopyTVErr; dsimp only [B_coin, D_max, s_a]; ring
      _ ≤ (2 : ℝ) ^ (-(8 * (prm.J : ℤ))) / 2 + (2 : ℝ) ^ (-(8 * (prm.J : ℤ))) / 2 := by linarith only [hpart1, hpart2]
      _ = (2 : ℝ) ^ (-(8 * (prm.J : ℤ))) := by ring
  have hcopies_comp : ∀ τ : AdaptiveBatchProtocol.Transcript (compiledPauliRunProto sk hM P ε hε0 hε1),
      (AdaptiveBatchProtocol.transcriptCopies τ : ℝ) ≤
        cmpCSingle C_run * ε⁻¹ ^ 4 * (prm.J : ℝ) * paperLog (2 + (d₀ : ℝ)) := by
    intro τ
    have hnat : AdaptiveBatchProtocol.transcriptCopies τ ≤
        2 * pauliV prm.a prm.J + T * (11 * pauliN prm.a * (2 ^ prm.hExp) ^ 3) := by
      refine transcriptCopies_le_nat_of_proto_eq hc_eq _ (fun τ' => ?_) τ
      refine protoBind_transcriptCopies_le _ _
        (fun τp => (protoRepeat_copies_le (pauliV prm.a prm.J) (bellPilotStep n) (C := 2)
          (fun τb => (twoCopyStep_copies _ τb).le) τp).trans_eq (by ring))
        (fun τp τl => by
          rw [protoMap_transcriptCopies]
          have hact_pos : ∀ l : Fin L, decide (2 * prm.a ^ 2 ≤ (pauliV prm.a prm.J : ℝ)⁻¹ *
              ∑ s' : Fin (pauliV prm.a prm.J), bellPauliSign (labels l) (τp s') / 4) = true →
              0 < (pauliV prm.a prm.J : ℝ)⁻¹ * ∑ s' : Fin (pauliV prm.a prm.J), bellPauliSign (labels l) (τp s') / 4 :=
            fun l hl => lt_of_lt_of_le (by positivity) (of_decide_eq_true hl)
          exact (compiledPauliVotingLoopProto_copies_and_tv sk labels prm.hExp hR2 prm.a ha_pos ha_le8 ha_pow
            k_cs hk1 _ _ hact_pos hα_pos hα_pos p_bits ht_min_pos le_rfl le_rfl le_rfl T (fun _ => 0)).1 _) τ'
    have hV_ub : (pauliV prm.a prm.J : ℝ) ≤ cmpKV * (prm.J : ℝ) * prm.a⁻¹ ^ 4 :=
      (hpb.2.2.2.2.2.2 prm.J hJ1).2
    have hN_ub : (pauliN prm.a : ℝ) ≤ cmpKN * prm.a⁻¹ ^ 4 := hpb.2.2.2.2.2.1
    have hTν : ((T : ℕ) : ℝ) * ((2 ^ prm.hExp : ℕ) : ℝ) ^ 3 ≤ 16 * (prm.J : ℝ) * (prm.H : ℝ) := by
      have hν_eq : prm.ν = 2 ^ prm.hExp := prm.hν_eq
      have hH_eq : prm.H = (2 ^ prm.hExp) ^ 2 := by rw [prm.hH_eq, ← pow_mul, mul_comm prm.hExp 2, pow_mul]; norm_num
      have hdiv : T * prm.ν ≤ 16 * prm.J := Nat.div_mul_le_self (16 * prm.J) prm.ν
      have hmul : T * (2 ^ prm.hExp) ^ 3 ≤ 16 * prm.J * prm.H := by
        rw [hH_eq, show (2 ^ prm.hExp) ^ 3 = prm.ν * (2 ^ prm.hExp) ^ 2 by rw [hν_eq]; ring, ← mul_assoc]
        exact Nat.mul_le_mul_right _ hdiv
      exact_mod_cast hmul
    have hH_le : (prm.H : ℝ) ≤ 64 * paperLog (2 + (d₀ : ℝ)) := prm.hH_le
    have hpl1 : 1 ≤ paperLog (2 + (d₀ : ℝ)) := paperLog_ge_one _
    have hnat_r : (AdaptiveBatchProtocol.transcriptCopies τ : ℝ) ≤
        2 * (pauliV prm.a prm.J : ℝ) + 11 * (pauliN prm.a : ℝ) * ((T : ℝ) * ((2 ^ prm.hExp : ℕ) : ℝ) ^ 3) := by
      have h1 : (AdaptiveBatchProtocol.transcriptCopies τ : ℝ) ≤
          2 * (pauliV prm.a prm.J : ℝ) + (T : ℝ) * (11 * (pauliN prm.a : ℝ) * ((2 ^ prm.hExp : ℕ) : ℝ) ^ 3) := by
        exact_mod_cast hnat
      linarith only [h1]
    have hpartV : 2 * (pauliV prm.a prm.J : ℝ) ≤ 2 * cmpKV * 65536 * 64 * ε⁻¹ ^ 4 * (prm.J : ℝ) * paperLog (2 + (d₀ : ℝ)) := by
      have hKVp := cmpKV_pos
      have h1 : 2 * (pauliV prm.a prm.J : ℝ) ≤ 2 * cmpKV * (prm.J : ℝ) * (65536 * ε⁻¹ ^ 4) := by
        calc 2 * (pauliV prm.a prm.J : ℝ)
            ≤ 2 * (cmpKV * (prm.J : ℝ) * prm.a⁻¹ ^ 4) := by linarith only [hV_ub]
          _ ≤ 2 * (cmpKV * (prm.J : ℝ) * (65536 * ε⁻¹ ^ 4)) := by gcongr
          _ = 2 * cmpKV * (prm.J : ℝ) * (65536 * ε⁻¹ ^ 4) := by ring
      have h64 : (1 : ℝ) ≤ 64 * paperLog (2 + (d₀ : ℝ)) := by linarith only [hpl1]
      calc 2 * (pauliV prm.a prm.J : ℝ)
          ≤ (2 * cmpKV * 65536 * ε⁻¹ ^ 4 * (prm.J : ℝ)) * 1 := by linarith only [h1]
        _ ≤ (2 * cmpKV * 65536 * ε⁻¹ ^ 4 * (prm.J : ℝ)) * (64 * paperLog (2 + (d₀ : ℝ))) :=
            mul_le_mul_of_nonneg_left h64 (by positivity)
        _ = 2 * cmpKV * 65536 * 64 * ε⁻¹ ^ 4 * (prm.J : ℝ) * paperLog (2 + (d₀ : ℝ)) := by ring
    have hpartN : 11 * (pauliN prm.a : ℝ) * ((T : ℝ) * ((2 ^ prm.hExp : ℕ) : ℝ) ^ 3) ≤
        176 * cmpKN * 65536 * 64 * ε⁻¹ ^ 4 * (prm.J : ℝ) * paperLog (2 + (d₀ : ℝ)) := by
      have hKNp := cmpKN_pos
      calc 11 * (pauliN prm.a : ℝ) * ((T : ℝ) * ((2 ^ prm.hExp : ℕ) : ℝ) ^ 3)
          ≤ 11 * (cmpKN * (65536 * ε⁻¹ ^ 4)) * (16 * (prm.J : ℝ) * (64 * paperLog (2 + (d₀ : ℝ)))) := by
            have hN2 : (pauliN prm.a : ℝ) ≤ cmpKN * (65536 * ε⁻¹ ^ 4) :=
              hN_ub.trans (mul_le_mul_of_nonneg_left ha_inv4 hKNp.le)
            have hT2 : (T : ℝ) * ((2 ^ prm.hExp : ℕ) : ℝ) ^ 3 ≤ 16 * (prm.J : ℝ) * (64 * paperLog (2 + (d₀ : ℝ))) :=
              hTν.trans (mul_le_mul_of_nonneg_left hH_le (by positivity))
            exact mul_le_mul (mul_le_mul_of_nonneg_left hN2 (by norm_num)) hT2 (by positivity) (by positivity)
        _ = 176 * cmpKN * 65536 * 64 * ε⁻¹ ^ 4 * (prm.J : ℝ) * paperLog (2 + (d₀ : ℝ)) := by ring
    have hCs : (2 * cmpKV + 176 * cmpKN) * 65536 * 64 ≤ cmpCSingle C_run := le_max_right _ _
    have hpl_nn : 0 ≤ paperLog (2 + (d₀ : ℝ)) := (paperLog_pos _).le
    calc (AdaptiveBatchProtocol.transcriptCopies τ : ℝ)
        ≤ ((2 * cmpKV + 176 * cmpKN) * 65536 * 64) * (ε⁻¹ ^ 4 * (prm.J : ℝ) * paperLog (2 + (d₀ : ℝ))) := by
          linarith only [hnat_r, hpartV, hpartN]
      _ ≤ cmpCSingle C_run * (ε⁻¹ ^ 4 * (prm.J : ℝ) * paperLog (2 + (d₀ : ℝ))) :=
          mul_le_mul_of_nonneg_right hCs (by positivity)
      _ = cmpCSingle C_run * ε⁻¹ ^ 4 * (prm.J : ℝ) * paperLog (2 + (d₀ : ℝ)) := by ring
  have htv_comp : ∀ ρ : MState (QubitVec n),
      ProtoOutTVLe id (compiledPauliRunProto sk hM P ε hε0 hε1) (pauliRunProto hM P ε hε0 hε1)
        (AdaptiveBatchProtocol.iidSupply ρ) ((2 : ℝ) ^ (-(8 * (prm.J : ℤ)))) := by
    intro ρ
    refine ProtoOutTVLe.of_proto_eq hc_eq hi_eq ?_
    refine (ProtoOutTVLe.protoBindVal (ProtoOutTVLe.refl _ _) fun pilotOuts => ?_).mono (by rw [zero_add])
    dsimp only [id_eq]
    let p_pilot : Fin L → ℝ := fun l =>
      (pauliV prm.a prm.J : ℝ)⁻¹ * ∑ s' : Fin (pauliV prm.a prm.J),
        bellPauliSign (labels l) (pilotOuts s') / 4
    let activeMask : Fin L → Bool := fun l => decide (2 * prm.a ^ 2 ≤ p_pilot l)
    have hact_pos : ∀ l : Fin L, activeMask l = true → 0 < p_pilot l :=
      fun l hl => lt_of_lt_of_le (by positivity) (of_decide_eq_true hl)
    have hloop := (compiledPauliVotingLoopProto_copies_and_tv sk labels prm.hExp hR2 prm.a ha_pos ha_le8 ha_pow
      k_cs hk1 p_pilot activeMask hact_pos hα_pos hα_pos p_bits ht_min_pos le_rfl le_rfl le_rfl
      T (fun _ => 0)).2 ρ
    exact ProtoOutTVLe.protoMap (π' := id) (hloop.mono htv_budget) (fun _ => rfl)
  exact ⟨hcopies_comp, htv_comp, hn4⟩

set_option maxHeartbeats 800000 in
/-- **Main Theorem 1 — Compiled with Explicit Register-Linked Live Qubits & Circuit-Linked Work
    (`thm:main-pauli`, `app_pauli_gates.tex:1–78`):**
    Binds the concrete median-amplified compiled protocol `protoMap (realMedian) (protoRepeat b (compiledPauliRunProto ...))`,
    explicitly certifying:
    1. Worst-case deterministic copy bound `≤ constC * ε⁻¹^4 * paperLog (2 + d₀) * paperLog (M / δ)`.
    2. Register-linked live qubits (`max (4 * k_cs + n) (n + n) = 2 * n` in Branch 2 with exact CountSketch
       width `k_cs` used by `compiledPauliRunProto`, 0 extra ancillas) AND circuit-linked worst-case
       Clifford+T gate + classical bit-op work formula (with synthesis precision `p_sk` dominating every
       `compiledSlotWord_spec` and `compiledBranchWord_spec` precision `p` since `s_F + m ≤ 4 * M₀`) bounded
       by `timeConst * (n + M + ε⁻¹ + paperLog (1 / δ)) ^ polyDeg`.
    3. Born-rule simultaneous accuracy `≤ ε` with probability `≥ 1 - δ` on EVERY `ρ : MState (QubitVec n)`. -/
theorem thm_main_pauli_compiled_resources (sk : SolovayKitaevSpec) :
    ∃ (constC : ℝ) (polyDeg : ℕ) (timeConst : ℝ),
      0 < constC ∧ 0 < timeConst ∧
      ∀ (n M : ℕ) (hM : 2 ≤ M) (P : Fin M → PauliString n)
        (ε δ : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2),
        let labelSet : Finset (PauliString n) := (Finset.univ.image P).erase (pauliId n)
        let L := labelSet.card
        let M₀ := max 2 L
        let d₀ : ℕ := (pauliCommMatrix P).rank / 2
        let prm := Classical.choice (exists_pairNoCapParams (show 2 ≤ M₀ by omega) d₀
          (lt_min hε0 (by norm_num : (0 : ℝ) < 1 / 2)) (lt_of_le_of_lt (min_le_right _ _) (by norm_num)))
        let Fδ : ℕ := 1 + Nat.ceil (Real.logb 2 (1 / δ))
        let kMed : ℕ := (Fδ / prm.J) / 2 + 1
        let b : ℕ := 2 * kMed + 1
        let prot : AdaptiveBatchProtocol (QubitVec n) (Fin M → ℝ) 2 :=
          protoMap (fun (xs : Fin b → Fin M → ℝ) (i : Fin M) => realMedian (fun r : Fin b => xs r i))
            (protoRepeat b (compiledPauliRunProto sk hM P ε hε0 hε1))
        (∀ τ : prot.Transcript,
          (AdaptiveBatchProtocol.transcriptCopies τ : ℝ) ≤
            constC * ε⁻¹ ^ 4 * paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) / δ)) ∧
        (if _hsmall : (M₀ : ℝ) ≤ prm.a⁻¹ ^ 2 then
          let K_dir := max 1 (Nat.ceil (40 * (prm.J : ℝ) / prm.a ^ 2))
          ((b * (L * K_dir * (8 * n + 1)) : ℕ) : ℝ) ≤
            timeConst * ((n : ℝ) + (M : ℝ) + ε⁻¹ + paperLog (1 / δ)) ^ polyDeg
         else
          ∃ (hn4 : 4 ≤ n),
            let k_cs := (pauli_countsketch_width_le_two_n hn4).choose_spec.choose
            let m_max := 2 * M₀
            let t_min := pauliStartStrength ((2 ^ prm.hExp) ^ 2) m_max prm.a
            let L_max := pauliSlotCount m_max k_cs (pauliC1 * prm.a)
            let M_max := max 1 (Nat.ceil (Real.sqrt (L_max : ℝ) / t_min))
            let T := 16 * prm.J / prm.ν
            let C_loop : ℕ := max 1 (T * (11 * pauliN prm.a * (2 ^ prm.hExp) ^ 3))
            let s_a := pauliS prm.a
            let D_max : ℝ := 64 * (m_max : ℝ) * (s_a : ℝ) * Real.sqrt (L_max : ℝ) / t_min + 2 * (m_max : ℝ)
            let B_coin : ℝ := (s_a : ℝ) + (L_max : ℝ) + D_max + (m_max : ℝ) * (L_max : ℝ) * (M_max : ℝ) + 2 * (L_max : ℝ) * (m_max : ℝ)
            let α_step : ℝ := (2 : ℝ) ^ (-(8 * (prm.J : ℤ))) / (4 * (C_loop : ℝ) * (L_max : ℝ))
            let p_bits : ℕ := max 1 (Nat.ceil (Real.logb 2 (2 * (C_loop : ℝ) * (B_coin + 1) * (2 : ℝ) ^ (8 * prm.J))))
            let R_max : ℕ := max 1 (Nat.ceil (D_max + D_max ^ 2 * α_step⁻¹))
            let p_sk : ℕ := max 1 (Nat.ceil (Real.logb 2 (2 * (R_max : ℝ) * ((4 * M₀ : ℕ) : ℝ) / α_step)))
            max (4 * k_cs + n) (n + n) = 2 * n ∧
            ((b * C_loop * L_max *
              (R_max * (4 * M₀) * (8 * (2 * n) + sk.gateCount 1 p_sk + sk.bitOps 1 p_sk) +
               p_bits * M_max * (2 * M₀) + 8 * n + 1) : ℕ) : ℝ) ≤
              timeConst * ((n : ℝ) + (M : ℝ) + ε⁻¹ + paperLog (1 / δ)) ^ polyDeg) ∧
        ∀ (ρ : MState (QubitVec n)),
          1 - δ ≤ probEvent (prot.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ)) (fun τ =>
            ∀ i : Fin M, |AdaptiveBatchProtocol.transcriptOut τ i - ρ.exp_val (pauliHerm (P i))| ≤ ε) := by
  obtain ⟨C_run, hCrun_pos, hrun⟩ := prop_pauli_run
  have hCsingle_pos : 0 < cmpCSingle C_run := lt_of_lt_of_le hCrun_pos (le_max_left _ _)
  refine ⟨52 * cmpCSingle C_run, cmpPolyDeg sk, cmpTimeConst sk, by positivity, cmpTimeConst_pos sk, ?_⟩
  intro n M hM P ε δ hε0 hε1 hδ0 hδ1 labelSet L M₀ d₀ prm Fδ kMed b prot
  let singleComp := compiledPauliRunProto sk hM P ε hε0 hε1
  have hrun_spec := hrun hM P hε0 hε1
  have hJ1 : 1 ≤ prm.J := by rw [prm.hJ_eq]; exact Nat.one_le_pow _ 4 (by norm_num)
  have hL_le_M : L ≤ M := (Finset.card_le_card (Finset.erase_subset _ _)).trans
    (by simpa using Finset.card_image_le (f := P) (s := Finset.univ))
  have hM₀_le_M : M₀ ≤ M := max_le hM hL_le_M
  have hM_r : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have ha_pos : 0 < prm.a := prm.ha_pos
  have ha_le8 : prm.a ≤ 1 / 8 := le_trans prm.ha_le (by linarith only [min_le_right ε (1 / 2 : ℝ)])
  have ha_ge_eps16 : ε / 16 ≤ prm.a := by
    have h1 : min ε (1 / 2) / 8 < prm.a := prm.ha_ge
    have hmin_ge : ε / 2 ≤ min ε (1 / 2) := le_min (by linarith only [hε0]) (by linarith only [hε1])
    linarith only [h1, hmin_ge]
  have ha_inv_le : prm.a⁻¹ ≤ 16 * ε⁻¹ := by
    have h := inv_anti₀ (by positivity) ha_ge_eps16
    rw [inv_div] at h; linarith only [h, show (16 : ℝ) / ε = 16 * ε⁻¹ from div_eq_mul_inv 16 ε]
  let X : ℝ := (n : ℝ) + (M : ℝ) + ε⁻¹ + paperLog (1 / δ)
  have hX_ge4 : 4 ≤ X := by
    have hε_gt1 : 1 < ε⁻¹ := (one_lt_inv₀ hε0).mpr hε1
    have hpl1 : 1 ≤ paperLog (1 / δ) := paperLog_ge_one _
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    dsimp only [X]; linarith only [hM_r, hε_gt1, hpl1, hn0]
  have hX_ge1 : 1 ≤ X := by linarith only [hX_ge4]
  have hM_le_X : (M : ℝ) ≤ X := by
    have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hεp : 0 < ε⁻¹ := inv_pos.mpr hε0
    have hplp : 0 < paperLog (1 / δ) := paperLog_pos _
    dsimp only [X]; linarith only [hn0, hεp, hplp]
  have hn_le_X : (n : ℝ) ≤ X := by
    have hεp : 0 < ε⁻¹ := inv_pos.mpr hε0
    have hplp : 0 < paperLog (1 / δ) := paperLog_pos _
    dsimp only [X]; linarith only [hM_r, hεp, hplp]
  have hεinv_le_X : ε⁻¹ ≤ X := by
    have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hplp : 0 < paperLog (1 / δ) := paperLog_pos _
    dsimp only [X]; linarith only [hn0, hM_r, hplp]
  have hplδ_le_X : paperLog (1 / δ) ≤ X := by
    have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hεp : 0 < ε⁻¹ := inv_pos.mpr hε0
    dsimp only [X]; linarith only [hn0, hM_r, hεp]
  have hFδ_le_4pl : (Fδ : ℝ) ≤ 4 * paperLog (1 / δ) := by
    have h1 : 1 < 1 / δ := by rw [one_lt_div hδ0]; linarith only [hδ1]
    have hlt : (Nat.ceil (Real.logb 2 (1 / δ)) : ℝ) < Real.logb 2 (1 / δ) + 1 :=
      Nat.ceil_lt_add_one (Real.logb_nonneg one_lt_two h1.le)
    have hpl : Real.logb 2 (1 / δ) ≤ paperLog (1 / δ) := logb_two_le_paperLog _
    have hpl1 : 1 ≤ paperLog (1 / δ) := paperLog_ge_one _
    dsimp only [Fδ]; push_cast; linarith only [hlt, hpl, hpl1]
  have hb_le_6X : (b : ℝ) ≤ 6 * X := by
    have hb_nat : b ≤ Fδ + 3 := by dsimp only [b, kMed]; have := Nat.div_le_self Fδ prm.J; omega
    have hb_r : (b : ℝ) ≤ (Fδ : ℝ) + 3 := by exact_mod_cast hb_nat
    linarith only [hb_r, hFδ_le_4pl, hplδ_le_X, hX_ge4]
  have hd₀_le_M : d₀ ≤ M := by
    have h := pauliCommMatrix_rank_le P; dsimp only [d₀]; omega
  have hJ_le : (prm.J : ℝ) ≤ 16 * X := by
    have h2M : 2 * (prm.M₀ : ℝ) + 2 ≤ 4 * X := by
      have h1 : (prm.M₀ : ℝ) ≤ (M : ℝ) := by rw [prm.hM₀_eq]; exact_mod_cast max_le hM hM₀_le_M
      linarith only [h1, hM_le_X, hX_ge1]
    have h1 : Real.logb 2 (2 * (prm.M₀ : ℝ) + 2) ≤ 4 * X :=
      (Real.logb_le_logb_of_le one_lt_two (by positivity) h2M).trans (logb_two_le_self (by linarith only [hX_ge1]))
    linarith only [prm.hJ_lt, h1]
  have h2J_poly : (2 : ℝ) ^ (8 * prm.J) ≤ (4 * X) ^ 32 := by
    have h2M : 2 * (prm.M₀ : ℝ) + 2 ≤ 4 * X := by
      have h1 : (prm.M₀ : ℝ) ≤ (M : ℝ) := by rw [prm.hM₀_eq]; exact_mod_cast max_le hM hM₀_le_M
      linarith only [h1, hM_le_X, hX_ge1]
    have hlt : (8 * prm.J : ℝ) ≤ 32 * Real.logb 2 (4 * X) := by
      have h1 : Real.logb 2 (2 * (prm.M₀ : ℝ) + 2) ≤ Real.logb 2 (4 * X) :=
        Real.logb_le_logb_of_le one_lt_two (by positivity) h2M
      linarith only [prm.hJ_lt, h1]
    calc (2 : ℝ) ^ (8 * prm.J)
        = (2 : ℝ) ^ ((8 * prm.J : ℕ) : ℝ) := (Real.rpow_natCast 2 _).symm
      _ ≤ (2 : ℝ) ^ (32 * Real.logb 2 (4 * X)) := Real.rpow_le_rpow_of_exponent_le one_le_two (by push_cast; exact hlt)
      _ = ((2 : ℝ) ^ (Real.logb 2 (4 * X))) ^ (32 : ℕ) := by
          rw [show (32 : ℝ) * Real.logb 2 (4 * X) = Real.logb 2 (4 * X) * ((32 : ℕ) : ℝ) by push_cast; ring,
            Real.rpow_mul (by norm_num), Real.rpow_natCast]
      _ = (4 * X) ^ 32 := by rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
  have hsingle_all :
      (∀ τ : AdaptiveBatchProtocol.Transcript singleComp,
        (AdaptiveBatchProtocol.transcriptCopies τ : ℝ) ≤
          cmpCSingle C_run * ε⁻¹ ^ 4 * (prm.J : ℝ) * paperLog (2 + (d₀ : ℝ))) ∧
      (∀ ρ : MState (QubitVec n),
        ProtoOutTVLe id singleComp (pauliRunProto hM P ε hε0 hε1)
          (AdaptiveBatchProtocol.iidSupply ρ) ((2 : ℝ) ^ (-(8 * (prm.J : ℤ))))) ∧
      (if _hsmall : (M₀ : ℝ) ≤ prm.a⁻¹ ^ 2 then
        let K_dir := max 1 (Nat.ceil (40 * (prm.J : ℝ) / prm.a ^ 2))
        ((b * (L * K_dir * (8 * n + 1)) : ℕ) : ℝ) ≤ cmpTimeConst sk * X ^ cmpPolyDeg sk
       else
        ∃ (hn4 : 4 ≤ n),
          let k_cs := (pauli_countsketch_width_le_two_n hn4).choose_spec.choose
          let m_max := 2 * M₀
          let t_min := pauliStartStrength ((2 ^ prm.hExp) ^ 2) m_max prm.a
          let L_max := pauliSlotCount m_max k_cs (pauliC1 * prm.a)
          let M_max := max 1 (Nat.ceil (Real.sqrt (L_max : ℝ) / t_min))
          let T := 16 * prm.J / prm.ν
          let C_loop : ℕ := max 1 (T * (11 * pauliN prm.a * (2 ^ prm.hExp) ^ 3))
          let s_a := pauliS prm.a
          let D_max : ℝ := 64 * (m_max : ℝ) * (s_a : ℝ) * Real.sqrt (L_max : ℝ) / t_min + 2 * (m_max : ℝ)
          let B_coin : ℝ := (s_a : ℝ) + (L_max : ℝ) + D_max + (m_max : ℝ) * (L_max : ℝ) * (M_max : ℝ) + 2 * (L_max : ℝ) * (m_max : ℝ)
          let α_step : ℝ := (2 : ℝ) ^ (-(8 * (prm.J : ℤ))) / (4 * (C_loop : ℝ) * (L_max : ℝ))
          let p_bits : ℕ := max 1 (Nat.ceil (Real.logb 2 (2 * (C_loop : ℝ) * (B_coin + 1) * (2 : ℝ) ^ (8 * prm.J))))
          let R_max : ℕ := max 1 (Nat.ceil (D_max + D_max ^ 2 * α_step⁻¹))
          let p_sk : ℕ := max 1 (Nat.ceil (Real.logb 2 (2 * (R_max : ℝ) * ((4 * M₀ : ℕ) : ℝ) / α_step)))
          max (4 * k_cs + n) (n + n) = 2 * n ∧
          ((b * C_loop * L_max *
            (R_max * (4 * M₀) * (8 * (2 * n) + sk.gateCount 1 p_sk + sk.bitOps 1 p_sk) +
             p_bits * M_max * (2 * M₀) + 8 * n + 1) : ℕ) : ℝ) ≤ cmpTimeConst sk * X ^ cmpPolyDeg sk) := by
    by_cases hsmall : (M₀ : ℝ) ≤ prm.a⁻¹ ^ 2
    · have heq : singleComp = pauliRunProto hM P ε hε0 hε1 := by
        dsimp only [singleComp, compiledPauliRunProto, pauliRunProto]
        rw [dite_eq_left hsmall, dite_eq_left hsmall]
      have hcop_b1 : ∀ τ : AdaptiveBatchProtocol.Transcript singleComp,
          (AdaptiveBatchProtocol.transcriptCopies τ : ℝ) ≤
            cmpCSingle C_run * ε⁻¹ ^ 4 * (prm.J : ℝ) * paperLog (2 + (d₀ : ℝ)) := by
        intro τ
        have htr : AdaptiveBatchProtocol.transcriptCopies τ =
            AdaptiveBatchProtocol.transcriptCopies (heq ▸ τ) := by
          have : ∀ {P₁ P₂ : AdaptiveBatchProtocol (QubitVec n) (Fin M → ℝ) 2} (h : P₁ = P₂)
              (τ' : P₁.Transcript), AdaptiveBatchProtocol.transcriptCopies τ' =
              AdaptiveBatchProtocol.transcriptCopies (h ▸ τ') := fun h _ => by subst h; rfl
          exact this heq τ
        rw [htr]
        have h1 : (AdaptiveBatchProtocol.transcriptCopies (heq ▸ τ) : ℝ) ≤
            C_run * ε⁻¹ ^ 4 * (prm.J : ℝ) * paperLog (2 + (d₀ : ℝ)) := hrun_spec.1 (heq ▸ τ)
        exact h1.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left C_run _) (by positivity))
            (Nat.cast_nonneg _)) (paperLog_pos _).le)
      have hL_X : (L : ℝ) ≤ X := le_trans (by exact_mod_cast hL_le_M) hM_le_X
      have ha_inv_X : prm.a⁻¹ ≤ 16 * X := ha_inv_le.trans (by linarith only [hεinv_le_X])
      refine ⟨hcop_b1,
        fun ρ => by rw [heq]; exact (ProtoOutTVLe.refl _ _).mono (by positivity), ?_⟩
      rw [dite_eq_left hsmall]
      exact cmp_branch1_work sk hX_ge4 hJ1 ha_pos ha_le8 ha_inv_X hJ_le hb_le_6X hL_X hn_le_X
    · obtain ⟨hcop2, htv2, hn4⟩ := cmp_branch2_copies_tv sk hM P hε0 hε1 hCrun_pos hsmall
      have hk_spec := (pauli_countsketch_width_le_two_n hn4).choose_spec.choose_spec
      have hk1 : 1 ≤ (pauli_countsketch_width_le_two_n hn4).choose_spec.choose := hk_spec.2.1
      have hlive : max (4 * (pauli_countsketch_width_le_two_n hn4).choose_spec.choose + n) (n + n) = 2 * n :=
        hk_spec.2.2.2.2.2
      have hwork2 := cmp_branch2_work sk prm (show 2 ≤ M₀ by dsimp only [M₀]; omega) hk1
        hM₀_le_M hd₀_le_M hε0 hX_ge4 hM_le_X hn_le_X hεinv_le_X hb_le_6X ha_le8 ha_inv_le hJ_le h2J_poly
      refine ⟨hcop2, htv2, ?_⟩
      rw [dite_eq_right hsmall]
      exact ⟨hn4, hlive, hwork2⟩
  obtain ⟨hsingle_copies, hsingle_tv, hwork_res⟩ := hsingle_all
  have h1_div_δ_ge2 : (2 : ℝ) < 1 / δ := by rw [lt_div_iff₀ hδ0]; linarith only [hδ1]
  have hpLog_ge1 : 1 ≤ paperLog ((M : ℝ) / δ) := paperLog_ge_one _
  have hlogb_M_le : Real.logb 2 (M : ℝ) ≤ paperLog ((M : ℝ) / δ) :=
    (Real.logb_le_logb_of_le one_lt_two (by positivity)
      (show (M : ℝ) ≤ (M : ℝ) / δ by rw [le_div_iff₀ hδ0]; nlinarith only [hM_r, hδ0, hδ1])).trans (logb_two_le_paperLog _)
  have hlogb_invδ_le : Real.logb 2 (1 / δ) ≤ paperLog ((M : ℝ) / δ) :=
    (Real.logb_le_logb_of_le one_lt_two (by positivity)
      (show 1 / δ ≤ (M : ℝ) / δ by rw [div_le_div_iff₀ hδ0 hδ0]; nlinarith only [hM_r, hδ0])).trans (logb_two_le_paperLog _)
  have hJ_bound : (prm.J : ℝ) ≤ 16 * paperLog ((M : ℝ) / δ) := by
    have h2M : 2 * (prm.M₀ : ℝ) + 2 ≤ 4 * (M : ℝ) := by
      have h1 : (prm.M₀ : ℝ) ≤ (M : ℝ) := by rw [prm.hM₀_eq]; exact_mod_cast max_le hM hM₀_le_M
      linarith only [h1, hM_r]
    have hlb : Real.logb 2 (2 * (prm.M₀ : ℝ) + 2) ≤ 4 * paperLog ((M : ℝ) / δ) := by
      calc Real.logb 2 (2 * (prm.M₀ : ℝ) + 2)
          ≤ Real.logb 2 (4 * (M : ℝ)) := Real.logb_le_logb_of_le one_lt_two (by positivity) h2M
        _ = Real.logb 2 4 + Real.logb 2 (M : ℝ) := Real.logb_mul (by norm_num) (by positivity)
        _ = 2 + Real.logb 2 (M : ℝ) := by
            congr 1; rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow,
              Real.logb_self_eq_one one_lt_two]; norm_num
        _ ≤ 4 * paperLog ((M : ℝ) / δ) := by linarith only [hpLog_ge1, hlogb_M_le]
    linarith only [prm.hJ_lt, hlb]
  have hFδ_bound : (Fδ : ℝ) ≤ 4 * paperLog ((M : ℝ) / δ) := by
    have hlt : (Nat.ceil (Real.logb 2 (1 / δ)) : ℝ) < Real.logb 2 (1 / δ) + 1 :=
      Nat.ceil_lt_add_one (Real.logb_nonneg one_lt_two (by linarith only [h1_div_δ_ge2]))
    dsimp only [Fδ]; push_cast; linarith only [hlt, hlogb_invδ_le, hpLog_ge1]
  refine ⟨?_, hwork_res, ?_⟩
  · intro τ
    dsimp only [prot] at τ
    rw [protoMap_transcriptCopies]
    have hpl_pos : 0 < paperLog (2 + (d₀ : ℝ)) := paperLog_pos _
    have hcap_nat : ∃ C_s : ℕ, (C_s : ℝ) ≤ cmpCSingle C_run * ε⁻¹ ^ 4 * (prm.J : ℝ) * paperLog (2 + (d₀ : ℝ)) ∧
        ∀ τs : AdaptiveBatchProtocol.Transcript singleComp, AdaptiveBatchProtocol.transcriptCopies τs ≤ C_s := by
      refine ⟨Nat.floor (cmpCSingle C_run * ε⁻¹ ^ 4 * (prm.J : ℝ) * paperLog (2 + (d₀ : ℝ))),
        Nat.floor_le (by positivity), fun τs => Nat.le_floor (hsingle_copies τs)⟩
    obtain ⟨C_s, hCs_le, hCs_cap⟩ := hcap_nat
    have hrep := protoRepeat_copies_le b singleComp hCs_cap (protoBindTranscriptEquiv _ _ τ).1
    have hrep_r : ((AdaptiveBatchProtocol.transcriptCopies (protoBindTranscriptEquiv _ _ τ).1 : ℕ) : ℝ) ≤
        (b : ℝ) * (C_s : ℝ) := by exact_mod_cast hrep
    have hbJ_le : (b : ℝ) * (prm.J : ℝ) ≤ 52 * paperLog ((M : ℝ) / δ) := by
      have hb_nat : b ≤ Fδ / prm.J + 3 := by dsimp only [b, kMed]; omega
      have hmul : b * prm.J ≤ (Fδ / prm.J) * prm.J + 3 * prm.J := by
        calc b * prm.J ≤ (Fδ / prm.J + 3) * prm.J := Nat.mul_le_mul_right _ hb_nat
          _ = (Fδ / prm.J) * prm.J + 3 * prm.J := by ring
      have hnat : b * prm.J ≤ 3 * prm.J + Fδ := by
        have := Nat.div_mul_le_self Fδ prm.J; omega
      have hr : (b : ℝ) * (prm.J : ℝ) ≤ 3 * (prm.J : ℝ) + (Fδ : ℝ) := by exact_mod_cast hnat
      linarith only [hr, hJ_bound, hFδ_bound]
    have hfac_nn : 0 ≤ cmpCSingle C_run * ε⁻¹ ^ 4 * paperLog (2 + (d₀ : ℝ)) := by positivity
    calc (AdaptiveBatchProtocol.transcriptCopies (protoBindTranscriptEquiv _ _ τ).1 : ℝ)
        ≤ (b : ℝ) * (C_s : ℝ) := hrep_r
      _ ≤ (b : ℝ) * (cmpCSingle C_run * ε⁻¹ ^ 4 * (prm.J : ℝ) * paperLog (2 + (d₀ : ℝ))) :=
          mul_le_mul_of_nonneg_left hCs_le (Nat.cast_nonneg b)
      _ = (cmpCSingle C_run * ε⁻¹ ^ 4 * paperLog (2 + (d₀ : ℝ))) * ((b : ℝ) * (prm.J : ℝ)) := by ring
      _ ≤ (cmpCSingle C_run * ε⁻¹ ^ 4 * paperLog (2 + (d₀ : ℝ))) * (52 * paperLog ((M : ℝ) / δ)) :=
          mul_le_mul_of_nonneg_left hbJ_le hfac_nn
      _ = 52 * cmpCSingle C_run * ε⁻¹ ^ 4 * paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) / δ) := by ring
  · intro ρ
    let truth : Fin M → ℝ := fun i => ρ.exp_val (pauliHerm (P i))
    have hsingle_out : probEvent (AdaptiveBatchProtocol.transcriptLaw singleComp (AdaptiveBatchProtocol.iidSupply ρ))
        (fun τ => ∃ i : Fin M, ε < |AdaptiveBatchProtocol.transcriptOut τ i - truth i|) ≤
        5 * (2 : ℝ) ^ (-(8 * (prm.J : ℤ))) := by
      have htv_ev := (hsingle_tv ρ).probEvent_le (fun est : Fin M → ℝ => ∃ i : Fin M, ε < |est i - truth i|)
      have hideal := hrun_spec.2 ρ
      dsimp only [id_eq] at htv_ev
      linarith only [htv_ev, hideal]
    have hamp := (pauli_median_amplification hJ1 hδ0 hδ1
      (AdaptiveBatchProtocol.transcriptLaw singleComp (AdaptiveBatchProtocol.iidSupply ρ))
      (fun τ => AdaptiveBatchProtocol.transcriptOut τ) truth hsingle_out).2.2
    have hbad_lt : probEvent (AdaptiveBatchProtocol.transcriptLaw prot (AdaptiveBatchProtocol.iidSupply ρ))
        (fun τ => ∃ i : Fin M, ε < |AdaptiveBatchProtocol.transcriptOut τ i - truth i|) < δ := by
      dsimp only [prot]
      rw [protoMap_probEvent_out (E := fun est : Fin M → ℝ => ∃ i : Fin M, ε < |est i - truth i|),
        protoRepeat_probEvent_out b singleComp (AdaptiveBatchProtocol.iidSupply ρ)
          (fun xs => ∃ i : Fin M, ε < |realMedian (fun r : Fin b => xs r i) - truth i|)]
      exact hamp
    have hcompl := probEvent_compl (AdaptiveBatchProtocol.transcriptLaw prot (AdaptiveBatchProtocol.iidSupply ρ))
      (fun τ => ∀ i : Fin M, |AdaptiveBatchProtocol.transcriptOut τ i - truth i| ≤ ε)
    have hnot_eq : probEvent (AdaptiveBatchProtocol.transcriptLaw prot (AdaptiveBatchProtocol.iidSupply ρ))
        (fun τ => ¬ ∀ i : Fin M, |AdaptiveBatchProtocol.transcriptOut τ i - truth i| ≤ ε) =
        probEvent (AdaptiveBatchProtocol.transcriptLaw prot (AdaptiveBatchProtocol.iidSupply ρ))
          (fun τ => ∃ i : Fin M, ε < |AdaptiveBatchProtocol.transcriptOut τ i - truth i|) := by
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_le]
    rw [hnot_eq] at hcompl
    linarith only [hcompl, hbad_lt]

/-- **Main Theorem 1 — Compiled (`thm:main-pauli`, `app_pauli_gates.tex:1–78`):**
    Under `SolovayKitaevSpec` ONLY, constructs ONE state-independent compiled Clifford+T
    `AdaptiveBatchProtocol` (`B ≤ 2`, `liveQubits ≤ 2 * n`, 0 extra ancillas) with
    - identical copy bound `≤ constC * ε⁻¹^4 * paperLog (2 + d₀) * paperLog (M / δ)`,
    - worst-case total Clifford+T + classical work `≤ timeConst * (n + M + ε⁻¹ + paperLog (1 / δ)) ^ polyDeg`,
    - Born-rule simultaneous accuracy `≤ ε` with probability `≥ 1 - δ` on EVERY `ρ : MState (QubitVec n)`.
    Exact signature match for `WUP.ADAPTGradients.PauliTomoCompiledOracle sk` (proved as a direct
    projection of `thm_main_pauli_compiled_resources`). -/
theorem thm_main_pauli_compiled (sk : SolovayKitaevSpec) :
    ∃ (constC : ℝ) (polyDeg : ℕ) (timeConst : ℝ),
      0 < constC ∧ 0 < timeConst ∧
      ∀ (n M : ℕ) (_hM : 2 ≤ M) (P : Fin M → PauliString n)
        (ε δ : ℝ) (_hε0 : 0 < ε) (_hε1 : ε < 1) (_hδ0 : 0 < δ) (_hδ1 : δ < 1 / 2),
        let d₀ : ℕ := (pauliCommMatrix P).rank / 2
        ∃ (B liveQubits workOps : ℕ) (prot : AdaptiveBatchProtocol (QubitVec n) (Fin M → ℝ) B),
          (∀ τ : prot.Transcript,
            (AdaptiveBatchProtocol.transcriptCopies τ : ℝ) ≤
              constC * ε⁻¹ ^ 4 * paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) / δ)) ∧
          B ≤ 2 ∧
          liveQubits ≤ 2 * n ∧
          (workOps : ℝ) ≤ timeConst * ((n : ℝ) + (M : ℝ) + ε⁻¹ + paperLog (1 / δ)) ^ polyDeg ∧
          ∀ (ρ : MState (QubitVec n)),
            1 - δ ≤ probEvent (prot.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ)) (fun τ =>
              ∀ i : Fin M, |AdaptiveBatchProtocol.transcriptOut τ i - ρ.exp_val (pauliHerm (P i))| ≤ ε) := by
  obtain ⟨constC, polyDeg, timeConst, hC, htC, hres⟩ := thm_main_pauli_compiled_resources sk
  refine ⟨constC, polyDeg, timeConst, hC, htC, ?_⟩
  intro n M hM P ε δ hε0 hε1 hδ0 hδ1 d₀
  obtain ⟨hcop, hwork_if, hacc⟩ := hres n M hM P ε δ hε0 hε1 hδ0 hδ1
  let labelSet : Finset (PauliString n) := (Finset.univ.image P).erase (pauliId n)
  let M₀ := max 2 labelSet.card
  let prm := Classical.choice (exists_pairNoCapParams (show 2 ≤ M₀ by omega) d₀
    (lt_min hε0 (by norm_num : (0 : ℝ) < 1 / 2)) (lt_of_le_of_lt (min_le_right _ _) (by norm_num)))
  by_cases hsmall : (M₀ : ℝ) ≤ prm.a⁻¹ ^ 2
  · rw [dite_eq_left hsmall] at hwork_if
    exact ⟨2, 2 * n, _, _, hcop, le_rfl, le_rfl, hwork_if, hacc⟩
  · rw [dite_eq_right hsmall] at hwork_if
    obtain ⟨_hn4, _hlive, hwork⟩ := hwork_if
    exact ⟨2, 2 * n, _, _, hcop, le_rfl, le_rfl, hwork, hacc⟩

end MainTheorem1Compiled

end WUP.PauliTomography
