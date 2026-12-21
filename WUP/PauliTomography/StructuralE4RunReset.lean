import WUP.PauliTomography.StructuralE4Run
import WUP.PauliTomography.StructuralE4RetryReset
import WUP.PauliTomography.StructuralRunPilot
import WUP.PauliTomography.StructuralOffsetCert

/-! Fresh reset-tree accounting for paired E.4 voting and the two run branches. -/
noncomputable section
namespace WUP.PauliTomography
open BigOperators Matrix WUP.Foundations WUP.InfoGain WUP.WeakMeasurement
  WUP.FeedbackInfo WUP.GeneralTomography
open scoped ComplexOrder Kronecker HermitianMat RealInnerProductSpace Matrix.Norms.L2Operator

set_option maxHeartbeats 2400000

def detPairRunCopies {n M : ℕ} (_hM : 2 ≤ M) (P : Fin M → PauliString n)
    (ε : ℝ) (hε0 : 0 < ε) (_hε1 : ε < 1) :
    ℕ :=
  let labelSet : Finset (PauliString n) := (Finset.univ.image P).erase (pauliId n)
  let L := labelSet.card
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
  if (M₀ : ℝ) ≤ a⁻¹ ^ 2 then
    let K_dir := max 1 (Nat.ceil (40 * (J : ℝ) / a ^ 2))
    L * (K_dir * 1)
  else
    pauliV a J * 2 + T * (9 * pairN a * (2 ^ R) ^ 3)

def detPairRunGates (synth : UniformFiniteSynth1) {n M : ℕ} (_hM : 2 ≤ M) (P : Fin M → PauliString n)
    (ε : ℝ) (hε0 : 0 < ε) (_hε1 : ε < 1) :
    ℕ :=
  let labelSet : Finset (PauliString n) := (Finset.univ.image P).erase (pauliId n)
  let L := labelSet.card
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
  if (M₀ : ℝ) ≤ a⁻¹ ^ 2 then
    let K_dir := max 1 (Nat.ceil (40 * (J : ℝ) / a ^ 2))
    L * (K_dir * (3*n))
  else
    let m_max := 2 * M₀
    let t_min := pauliStartStrength ((2 ^ R) ^ 2) m_max a
    let C_loop : ℕ := max 1 (T * (18 * pairN a * (2 ^ R) ^ 3))
    let α_pulse : ℝ := (2 : ℝ) ^ (-(8 * (J : ℤ))) / (2 * (C_loop : ℝ))
    let D := pairPulseD ((2 : ℝ) ^ (-(prm.aExp : ℤ))) m_max
      (pauliStartStrength ((2 ^ R) ^ 2) m_max ((2 : ℝ) ^ (-(prm.aExp : ℤ)))) 1
    let r := e4Trotter D α_pulse
    let p := e4SynthBits r m_max α_pulse
    pauliV a J * (2*n) + T * (9 * pairN a * (2 ^ R) ^ 3 * detPairGateUnit synth n m_max r p)

def detPairRunDraws {n M : ℕ} (_hM : 2 ≤ M) (P : Fin M → PauliString n)
    (ε : ℝ) (hε0 : 0 < ε) (_hε1 : ε < 1) :
    ℕ :=
  let labelSet : Finset (PauliString n) := (Finset.univ.image P).erase (pauliId n)
  let L := labelSet.card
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
  if (M₀ : ℝ) ≤ a⁻¹ ^ 2 then
    let K_dir := max 1 (Nat.ceil (40 * (J : ℝ) / a ^ 2))
    L * (K_dir * (1+n))
  else
    let m_max := 2 * M₀
    let t_min := pauliStartStrength ((2 ^ R) ^ 2) m_max a
    let C_loop : ℕ := max 1 (T * (18 * pairN a * (2 ^ R) ^ 3))
    let B_coin : ℝ := (pauliS a : ℝ) + (m_max : ℝ) * (max 1 (Nat.ceil (1 / t_min)) : ℝ) +
      pairVerifFieldBound a m_max t_min 1 + (m_max : ℝ) / 2
    let p_bits : ℕ := max 1 (Nat.ceil (Real.logb 2 (2 * (C_loop : ℝ) * (B_coin + 1) * (2 : ℝ) ^ (8 * J))))
    let Emax := pauliStartStrengthExp ((2 ^ R)^2) m_max prm.aExp
    pauliV a J * (2*n+2*n) + T *
      (9 * pairN a * (2 ^ R) ^ 3 * detPairDrawUnit n m_max Emax p_bits + M₀*p_bits)


lemma e4Picks_cert {n B Q : ℕ} (S : ℕ) (M : Fin S → ℕ)
    (hM : ∀ q, 0 < M q) (p : ℕ) :
    ResetTreeCert (compiledOffsetCellsProto (d := QubitVec n) (B := B) S M hM p) 0 0 Q (S*p) := by
  induction S with
  | zero => rw [compiledOffsetCellsProto]; exact ResetTreeCert.halt _
  | succ S ih =>
    rw [compiledOffsetCellsProto, Nat.succ_mul]
    apply ResetTreeCert.bind (C' := 0) (G' := 0)
      (ih (fun q => M q.castSucc) (fun q => hM q.castSucc))
    intro pref
    apply ResetTreeCert.map
    apply protoConstRand_bits_cert (read := fun b =>
      (ramSampleCDF_RAM _ p (hM (Fin.last S)) (cumTableNatToWords (unifCumTableNat _ p) p) b).val)
    exact ramSampleCDF_RAM_unifCumTable_eq_roundCumProbDist _ _

theorem detPairVotingLoopProto_reset {n L : ℕ} (labels : Fin L → PauliString n)
    (F : E4RoundFamily n) (R p_bits : ℕ) (p_pilot : Fin L → RatPair) (activeMask : Fin L → Bool)
    {C G D : ℕ}
    (hF : ∀ {m : ℕ} (P : Fin m → PauliString n) (hm : 1 ≤ m), m ≤ 2 * max 2 L →
      ∀ p, ResetTreeCert (F.run P hm p) C G (2*n + 2*max 2 L) D)
    (tLeft : ℕ) (voteCounts : Fin (max 2 L) → ℕ) :
    ResetTreeCert (detPairVotingLoopProto labels F R p_bits p_pilot activeMask tLeft voteCounts)
      (tLeft*C) (tLeft*G) (2*n + 2*max 2 L) (tLeft*(D + max 2 L*p_bits)) := by
  let M₀ := max 2 L
  let m_max := 2 * M₀
  let ν : ℕ := 2 ^ R
  induction tLeft generalizing voteCounts with
  | zero => rw [detPairVotingLoopProto]; exact ResetTreeCert.halt _
  | succ tLeft ih =>
      let w : Fin M₀ → ℝ := fun i => ((2 : ℝ) ^ (-(2 * (ν : ℤ)))) ^ (voteCounts i)
      let r_cnt : Fin M₀ → ℕ := fun i =>
        if hi : i.val < L then
          if activeMask ⟨i.val, hi⟩ = true then pauliPositionCount M₀ w i else 0
        else 0
      let m₀ := ∑ i : Fin M₀, r_cnt i
      by_cases hm₀ : 1 ≤ m₀
      · have hc_eq := detPairVotingLoopProto_succ_pos labels F R p_bits p_pilot
          activeMask tLeft voteCounts hm₀
        have hw_pos : ∀ i : Fin M₀, 0 < w i := fun i => by dsimp only [w]; positivity
        have hW_pos : 0 < ∑ j : Fin M₀, w j :=
          Finset.sum_pos (fun j _ => hw_pos j) ⟨⟨0, by dsimp only [M₀]; omega⟩, Finset.mem_univ _⟩
        have hpc := (pauliPositionCount_spec (show 1 ≤ M₀ by dsimp only [M₀]; omega) w
          (fun i => (hw_pos i).le) hW_pos).2
        have hm₀_le : m₀ ≤ m_max := by
          calc m₀ ≤ ∑ i : Fin M₀, pauliPositionCount M₀ w i :=
                Finset.sum_le_sum fun i _ => by dsimp only [r_cnt]; split_ifs <;> omega
            _ ≤ 2 * M₀ := hpc

        rw [hc_eq]
        rw [show (tLeft+1)*C = C + (0 + tLeft*C) by ring,
            show (tLeft+1)*G = G + (0 + tLeft*G) by ring,
            show (tLeft+1)*(D + max 2 L*p_bits) =
              D + (max 2 L*p_bits + tLeft*(D + max 2 L*p_bits)) by ring]
        apply ResetTreeCert.bind (hF _ hm₀ hm₀_le _)
        intro out
        apply ResetTreeCert.bind (e4Picks_cert _ _ _ _)
        intro picks
        apply ResetTreeCert.map
        exact ih _
      · rw [detPairVotingLoopProto_succ_neg labels F R p_bits p_pilot activeMask tLeft voteCounts hm₀]
        exact ResetTreeCert.halt _

set_option maxRecDepth 5000 in
theorem detPairRunCopies_le :
    ∃ (C_pair : ℝ), 0 < C_pair ∧
    ∀ {n M : ℕ} (hM : 2 ≤ M) (P : Fin M → PauliString n)
      {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1),
      let labelSet : Finset (PauliString n) := (Finset.univ.image P).erase (pauliId n)
      let M₀ := max 2 labelSet.card
      let d₀ := (pauliCommMatrix P).rank / 2
      let prm := Classical.choice (exists_pairNoCapParams (show 2 ≤ M₀ by omega) d₀
        (lt_min hε0 (by norm_num : (0 : ℝ) < 1 / 2)) (lt_of_le_of_lt (min_le_right _ _) (by norm_num)))
      (detPairRunCopies hM P ε hε0 hε1 : ℝ) ≤
          C_pair * ε⁻¹ ^ 4 * (prm.J : ℝ) * paperLog (2 + (d₀ : ℝ)) := by
  let C_pair : ℝ := (2 : ℝ)^90 * pairLambda
  refine ⟨C_pair, by have := pairLambda_pos; positivity, ?_⟩
  intro n M hM P ε hε0 hε1 labelSet M₀ d₀ prm
  let L := labelSet.card
  have hpl_ge1 : 1 ≤ paperLog (2 + (d₀ : ℝ)) := paperLog_ge_one _
  have hJ1 : 1 ≤ prm.J := by rw [prm.hJ_eq]; exact Nat.one_le_pow _ 4 (by norm_num)
  have ha_pos : 0 < prm.a := prm.ha_pos
  have ha_le8 : prm.a ≤ 1 / 8 := le_trans prm.ha_le (by linarith only [min_le_right ε (1 / 2 : ℝ)])
  have ha_pow : ∃ e : ℕ, prm.a = (2 : ℝ) ^ (-(e : ℤ)) := ⟨prm.aExp, prm.ha_eq⟩
  have hpb := pairParams_bounds ha_pos ha_le8 ha_pow
  have ha_inv_le : prm.a⁻¹ ≤ 16 * ε⁻¹ := by
    have h1 : min ε (1 / 2) / 8 < prm.a := prm.ha_ge
    have hmin : ε / 2 ≤ min ε (1 / 2) := le_min (by linarith only [hε0]) (by linarith only [hε1])
    have h := inv_anti₀ (by positivity) (show ε / 16 ≤ prm.a by linarith only [h1, hmin])
    rw [inv_div] at h; linarith only [h, show (16 : ℝ) / ε = 16 * ε⁻¹ from div_eq_mul_inv 16 ε]
  have ha4 : prm.a⁻¹ ^ 4 ≤ (16 : ℝ) ^ 4 * ε⁻¹ ^ 4 := by
    calc prm.a⁻¹ ^ 4 ≤ (16 * ε⁻¹) ^ 4 := pow_le_pow_left₀ (by positivity) ha_inv_le 4
      _ = 16 ^ 4 * ε⁻¹ ^ 4 := by ring

  dsimp only [detPairRunCopies]
  by_cases hsmall : (M₀ : ℝ) ≤ prm.a⁻¹ ^ 2
  · rw [ite_eq_left hsmall]
    let K_dir := max 1 (Nat.ceil (40 * (prm.J : ℝ) / prm.a ^ 2))
    change ((L * (K_dir * 1) : ℕ) : ℝ) ≤ _
    rw [mul_one, Nat.cast_mul]
    have hK_le : (K_dir : ℝ) ≤ 41 * (prm.J : ℝ) * prm.a⁻¹ ^ 2 := by
      have hbig : (1 : ℝ) ≤ 40 * (prm.J : ℝ) / prm.a ^ 2 := by
        have hJ1 : (1 : ℝ) ≤ (prm.J : ℝ) := by exact_mod_cast hJ1
        rw [le_div_iff₀ (sq_pos_of_pos ha_pos)]; nlinarith [ha_pos, ha_le8]
      have hpos : 1 ≤ Nat.ceil (40 * (prm.J : ℝ) / prm.a ^ 2) :=
        Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
      dsimp only [K_dir]; rw [max_eq_right hpos]
      have hlt := (Nat.ceil_lt_add_one (by linarith : 0 ≤ 40 * (prm.J : ℝ) / prm.a ^ 2)).le
      have hrew : 40 * (prm.J : ℝ) / prm.a ^ 2 = 40 * (prm.J : ℝ) * prm.a⁻¹ ^ 2 := by field_simp [ha_pos.ne']
      rw [hrew] at hlt ⊢
      have h1 : (1 : ℝ) ≤ (prm.J : ℝ) * prm.a⁻¹ ^ 2 := by
        have hJ1 : (1 : ℝ) ≤ (prm.J : ℝ) := by exact_mod_cast hJ1
        have ha1 : (1 : ℝ) ≤ prm.a⁻¹ := (one_le_inv₀ ha_pos).mpr (by linarith)
        nlinarith [sq_nonneg prm.a⁻¹]
      linarith
    have hL_le : (L : ℝ) ≤ prm.a⁻¹ ^ 2 := le_trans (by exact_mod_cast le_max_right 2 L) hsmall
    calc (L : ℝ) * (K_dir : ℝ)
        ≤ (L : ℝ) * (K_dir : ℝ) := le_rfl
      _ ≤ prm.a⁻¹ ^ 2 * (41 * (prm.J : ℝ) * prm.a⁻¹ ^ 2) :=
          mul_le_mul hL_le hK_le (Nat.cast_nonneg _) (by positivity)
      _ = 41 * prm.a⁻¹ ^ 4 * (prm.J : ℝ) := by ring
      _ ≤ 41 * (16 ^ 4 * ε⁻¹ ^ 4) * (prm.J : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha4 (by norm_num)) (Nat.cast_nonneg _)
      _ ≤ C_pair * ε⁻¹ ^ 4 * (prm.J : ℝ) * paperLog (2 + (d₀ : ℝ)) := by
          have hC : 41 * (16 : ℝ) ^ 4 ≤ C_pair := by
            dsimp only [C_pair]; nlinarith [pairLambda_ge_2_36]
          have hfac : 0 ≤ ε⁻¹ ^ 4 * (prm.J : ℝ) := by positivity
          calc 41 * (16 ^ 4 * ε⁻¹ ^ 4) * (prm.J : ℝ)
              = (41 * (16 : ℝ) ^ 4) * (ε⁻¹ ^ 4 * (prm.J : ℝ)) * 1 := by ring
            _ ≤ C_pair * (ε⁻¹ ^ 4 * (prm.J : ℝ)) * paperLog (2 + (d₀ : ℝ)) :=
                mul_le_mul (mul_le_mul_of_nonneg_right hC hfac) hpl_ge1 (by norm_num)
                  (by have := pairLambda_pos; dsimp only [C_pair]; positivity)
            _ = C_pair * ε⁻¹ ^ 4 * (prm.J : ℝ) * paperLog (2 + (d₀ : ℝ)) := by ring

  · rw [ite_eq_right hsmall]
    let V_J := pauliV prm.a prm.J
    let T := 16 * prm.J / prm.ν
    let N := V_J * 2 + T * (9 * pairN prm.a * (2 ^ prm.hExp) ^ 3)
    have hnat : N ≤ 2 * V_J + T * (9 * pairN prm.a * (2 ^ prm.hExp) ^ 3) := by
      dsimp only [N]
      rw [mul_comm V_J 2]
    change (N : ℝ) ≤ _
    have hTν3 : (T : ℝ) * ((2 ^ prm.hExp : ℕ) : ℝ) ^ 3 ≤ 16 * (prm.J : ℝ) * (prm.H : ℝ) := by
      have hH_eq : prm.H = (2 ^ prm.hExp) ^ 2 := by rw [prm.hH_eq, ← pow_mul, mul_comm prm.hExp 2, pow_mul]; norm_num
      have hmul : T * (2 ^ prm.hExp) ^ 3 ≤ 16 * prm.J * prm.H := by
        rw [hH_eq, show (2 ^ prm.hExp) ^ 3 = prm.ν * (2 ^ prm.hExp) ^ 2 by rw [prm.hν_eq]; ring, ← mul_assoc]
        exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self (16 * prm.J) prm.ν)
      exact_mod_cast hmul
    have htot_r : (N : ℝ) ≤
        2 * (V_J : ℝ) + 9 * (pairN prm.a : ℝ) * ((T : ℝ) * ((2 ^ prm.hExp : ℕ) : ℝ) ^ 3) := by
      have h1 : (N : ℝ) ≤
          2 * (V_J : ℝ) + (T : ℝ) * (9 * (pairN prm.a : ℝ) * ((2 ^ prm.hExp : ℕ) : ℝ) ^ 3) := by
        exact_mod_cast hnat
      linarith only [h1]
    have hVJ_fac : 2 * (V_J : ℝ) ≤ (16384 / pauliC1 ^ 2) * prm.a⁻¹ ^ 4 * (prm.J : ℝ) * paperLog (2 + (d₀ : ℝ)) := by
      have h1 := (hpb.2.2.2.2.2.2 prm.J hJ1).2
      have hnn : 0 ≤ (16384 / pauliC1 ^ 2) * prm.a⁻¹ ^ 4 * (prm.J : ℝ) := by have := pauliC1_pos; positivity
      have h2 : 2 * (V_J : ℝ) ≤ (16384 / pauliC1 ^ 2) * prm.a⁻¹ ^ 4 * (prm.J : ℝ) := by
        have hrew : 2 * (8192 / pauliC1 ^ 2 * (prm.J : ℝ) * prm.a⁻¹ ^ 4) =
            (16384 / pauliC1 ^ 2) * prm.a⁻¹ ^ 4 * (prm.J : ℝ) := by ring
        linarith only [h1, hrew]
      nlinarith only [h2, hnn, hpl_ge1]
    have hloop_r : 9 * (pairN prm.a : ℝ) * ((T : ℝ) * ((2 ^ prm.hExp : ℕ) : ℝ) ^ 3) ≤
        (144 * 64 * (2 : ℝ) ^ 55 * pairLambda) * prm.a⁻¹ ^ 4 * (prm.J : ℝ) * paperLog (2 + (d₀ : ℝ)) := by
      calc 9 * (pairN prm.a : ℝ) * ((T : ℝ) * ((2 ^ prm.hExp : ℕ) : ℝ) ^ 3)
          ≤ 9 * ((2 : ℝ) ^ 55 * pairLambda * prm.a⁻¹ ^ 4) * (16 * (prm.J : ℝ) * (64 * paperLog (2 + (d₀ : ℝ)))) := by
            have hT2 : (T : ℝ) * ((2 ^ prm.hExp : ℕ) : ℝ) ^ 3 ≤ 16 * (prm.J : ℝ) * (64 * paperLog (2 + (d₀ : ℝ))) :=
              hTν3.trans (mul_le_mul_of_nonneg_left prm.hH_le (by positivity))
            exact mul_le_mul (mul_le_mul_of_nonneg_left hpb.2.2.2.2.2.1 (by norm_num)) hT2
              (by positivity) (by have := pairLambda_pos; positivity)
        _ = (144 * 64 * (2 : ℝ) ^ 55 * pairLambda) * prm.a⁻¹ ^ 4 * (prm.J : ℝ) * paperLog (2 + (d₀ : ℝ)) := by ring
    have hconst_sum : (16384 / pauliC1 ^ 2 + 144 * 64 * (2 : ℝ) ^ 55 * pairLambda) * (16 : ℝ) ^ 4 ≤
        (2 : ℝ) ^ 90 * pairLambda := by
      have h1 : 16384 / pauliC1 ^ 2 = (2 : ℝ) ^ 46 := by unfold pauliC1; norm_num
      rw [h1]; nlinarith [pairLambda_ge_2_36]
    calc (N : ℝ)
        ≤ (16384 / pauliC1 ^ 2 + 144 * 64 * (2 : ℝ) ^ 55 * pairLambda) * prm.a⁻¹ ^ 4 * (prm.J : ℝ) * paperLog (2 + (d₀ : ℝ)) := by
          linarith only [htot_r, hVJ_fac, hloop_r]
      _ ≤ (16384 / pauliC1 ^ 2 + 144 * 64 * (2 : ℝ) ^ 55 * pairLambda) * ((16 : ℝ) ^ 4 * ε⁻¹ ^ 4) * (prm.J : ℝ) * paperLog (2 + (d₀ : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha4
            (by have := pauliC1_pos; have := pairLambda_pos; positivity)) (Nat.cast_nonneg _)) (by linarith only [hpl_ge1])
      _ = ((16384 / pauliC1 ^ 2 + 144 * 64 * (2 : ℝ) ^ 55 * pairLambda) * (16 : ℝ) ^ 4) * ε⁻¹ ^ 4 * (prm.J : ℝ) * paperLog (2 + (d₀ : ℝ)) := by ring
      _ ≤ ((2 : ℝ) ^ 90 * pairLambda) * ε⁻¹ ^ 4 * (prm.J : ℝ) * paperLog (2 + (d₀ : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hconst_sum (by positivity))
            (Nat.cast_nonneg _)) (by linarith only [hpl_ge1])


private theorem e4Round_reset (synth : UniformFiniteSynth1) (n m R e p : ℕ) (α a : ℝ)
    (ha : a = (2 : ℝ) ^ (-(e : ℤ))) (ha_le : a ≤ 1 / 8) (hR : 2 ≤ R) :
    let F := (e4DetCompiler synth).build n m R e p α (ha ▸ ha_le)
    let D := pairPulseD ((2 : ℝ) ^ (-(e : ℤ))) m
      (pauliStartStrength ((2 ^ R)^2) m ((2 : ℝ) ^ (-(e : ℤ)))) 1
    let r := e4Trotter D α
    let Emax := pauliStartStrengthExp ((2 ^ R)^2) m e
    let cap := 9 * pairN a * (2 ^ R)^3
    ∀ {m₀ : ℕ} (P : Fin m₀ → PauliString n) (hm₀ : 1 ≤ m₀), m₀ ≤ m →
      ∀ q, ResetTreeCert (F.run P hm₀ q) cap
        (cap * detPairGateUnit synth n m r (e4SynthBits r m α)) (2*n+m)
        (cap * detPairDrawUnit n m Emax p) := by
  subst a
  intro F D r Emax cap m₀ P hm₀ hle q
  exact detPairRoundProto_reset synth P R hR e ha_le hm₀ hle q r (e4SynthBits r m α) p
    (le_max_left 1 _) (le_max_left 1 _)

theorem detPairRunProto_reset (synth : UniformFiniteSynth1)
    {n M : ℕ} (hM : 2 ≤ M) (P : Fin M → PauliString n) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ResetTreeCert (detPairRunProto synth hM P ε hε0 hε1)
      (detPairRunCopies hM P ε hε0 hε1) (detPairRunGates synth hM P ε hε0 hε1)
      (2*n+2*M) (detPairRunDraws hM P ε hε0 hε1) := by
  let labelSet : Finset (PauliString n) := (Finset.univ.image P).erase (pauliId n)
  let L := labelSet.card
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

  have hL : L ≤ M := (Finset.card_le_card (Finset.erase_subset _ _)).trans
    (by simpa using Finset.card_image_le (f := P) (s := Finset.univ))
  have hM₀ : M₀ ≤ M := max_le hM hL
  dsimp only [detPairRunProto, e4Run, detPairRunCopies, detPairRunGates, detPairRunDraws]
  by_cases hsmall : (M₀ : ℝ) ≤ a⁻¹ ^ 2
  · rw [dite_eq_left hsmall, ite_eq_left hsmall, ite_eq_left hsmall, ite_eq_left hsmall]
    apply ResetTreeCert.map
    apply ResetTreeCert.seq
    intro l
    apply ResetTreeCert.repeat
    exact (det_pauliDirectStep_cert _).mono le_rfl le_rfl (by omega) le_rfl
  · rw [dite_eq_right hsmall, ite_eq_right hsmall, ite_eq_right hsmall, ite_eq_right hsmall]
    have ha_le : a ≤ 1 / 8 := le_trans prm.ha_le (by linarith [min_le_right ε (1 / 2 : ℝ)])
    let m_max := 2 * M₀
    let t_min := pauliStartStrength ((2 ^ R) ^ 2) m_max a
    let C_loop : ℕ := max 1 (T * (18 * pairN a * (2 ^ R) ^ 3))
    let B_coin : ℝ := (pauliS a : ℝ) + (m_max : ℝ) * (max 1 (Nat.ceil (1 / t_min)) : ℝ) +
      pairVerifFieldBound a m_max t_min 1 + (m_max : ℝ) / 2
    let α_pulse : ℝ := (2 : ℝ) ^ (-(8 * (J : ℤ))) / (2 * (C_loop : ℝ))
    let p_bits : ℕ := max 1 (Nat.ceil (Real.logb 2 (2 * (C_loop : ℝ) * (B_coin + 1) * (2 : ℝ) ^ (8 * J))))
    let V_J := pauliV a J

    have hF {m₀ : ℕ} (P₀ : Fin m₀ → PauliString n) := e4Round_reset synth n m_max R prm.aExp p_bits α_pulse a prm.ha_eq ha_le prm.hhExp_ge2 P₀
    apply ResetTreeCert.bind (((det_bellPilotStep_cert n).mono le_rfl le_rfl
      (show 2*n ≤ 2*n+2*M by omega) le_rfl).repeat V_J)
    intro po
    apply ResetTreeCert.map
    refine ResetTreeCert.mono ?_ le_rfl le_rfl (show 2*n+2*max 2 L ≤ 2*n+2*M by omega) le_rfl
    exact detPairVotingLoopProto_reset _ _ R p_bits _ _ hF T _

end WUP.PauliTomography
