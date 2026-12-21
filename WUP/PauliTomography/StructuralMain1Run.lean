import WUP.PauliTomography.StructuralMain1Round

/-! # One deterministic Pauli run

Pilot thresholding uses integer cross multiplication and the returned magnitude
uses an integer square root. Only the mathematical output decoder uses reals.
The public precisions are uniform across pilot outcomes and retry histories.
-/

noncomputable section

namespace WUP.PauliTomography

open BigOperators Matrix MeasureTheory Set WUP.Foundations WUP.InfoGain WUP.WeakMeasurement
  WUP.FeedbackInfo WUP.GeneralTomography
open scoped ComplexOrder Kronecker HermitianMat RealInnerProductSpace Matrix.Norms.L2Operator

set_option maxHeartbeats 6000000

def detPilotActive (e : ℕ) (p : RatPair) : Bool :=
  ((RatPair.ofNat 2).mul (RatPair.ofPow2Neg e).sq).leCheck p

lemma detPilotActive_eq {a : ℝ} {e : ℕ} (ha : a = (2 : ℝ) ^ (-(e : ℤ)))
    {n V : ℕ} (hV : 0 < V) (P : PauliString n) (outs : Fin V → Fin n → Qubit × Qubit) :
    detPilotActive e (bellTallyRat hV P outs) =
      decide (2 * a ^ 2 ≤ (V : ℝ)⁻¹ * ∑ s' : Fin V, bellPauliSign P (outs s') / 4) := by
  rw [detPilotActive, RatPair.leCheck_eq_decide, RatPair.toReal_mul, RatPair.toReal_ofNat,
    RatPair.toReal_sq, RatPair.toReal_ofPow2Neg, bellTallyRat_toReal, ha]
  norm_num

lemma detPilotMag_eq {a : ℝ} {e : ℕ} (ha : a = (2 : ℝ) ^ (-(e : ℤ)))
    {n V : ℕ} (hV : 0 < V) (P : PauliString n) (outs : Fin V → Fin n → Qubit × Qubit) :
    ((pilotMagNat e V (bellTallyInt P outs) : ℕ) : ℤ) =
      Int.floor (2 * Real.sqrt ((V : ℝ)⁻¹ * ∑ s' : Fin V, bellPauliSign P (outs s') / 4) / a) := by
  rw [← bellTallyRat_toReal hV, ha]
  by_cases hS : 0 ≤ bellTallyInt P outs
  · exact pilotMagNat_eq_floor hV hS
  · have hn : (bellTallyRat hV P outs).toReal ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr (le_of_not_ge hS)) (Nat.cast_nonneg _)
    rw [Real.sqrt_eq_zero_of_nonpos hn]
    simp [pilotMagNat, Int.toNat_of_nonpos (le_of_not_ge hS)]

/-- Single-run protocol with deterministic finite synthesis and exact pilot decisions. -/
noncomputable def detPauliRunProto (synth : UniformFiniteSynth1) {n M : ℕ} (_hM : 2 ≤ M)
    (P : Fin M → PauliString n) (ε : ℝ) (hε0 : 0 < ε) (_hε1 : ε < 1) (R_trot p_sk : ℕ) :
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
      let m_max := 2 * M₀
      let t_min := pauliStartStrength ((2 ^ R) ^ 2) m_max a
      let L_max := pauliSlotCount m_max k (pauliC1 * a)
      let C_loop : ℕ := max 1 (T * (11 * pauliN a * (2 ^ R) ^ 3))
      let s_a := pauliS a
      let D_max : ℝ := 64 * (m_max : ℝ) * (s_a : ℝ) * Real.sqrt (L_max : ℝ) / t_min + 2 * (m_max : ℝ)
      let B_coin : ℝ := (s_a : ℝ) + D_max + 2 * (L_max : ℝ) * (m_max : ℝ)
      let p_bits : ℕ := max 1 (Nat.ceil (Real.logb 2 (2 * (C_loop : ℝ) * (B_coin + 1) * (2 : ℝ) ^ (8 * J))))
      let V_J := pauliV a J
      protoBind (protoRepeat V_J (bellPilotStep n)) fun pilotOuts =>
        let p_rat := fun l => bellTallyRat (show 0 < V_J from le_max_left 1 _) (labels l) pilotOuts
        let activeMask := fun l => detPilotActive prm.aExp (p_rat l)
        protoMap (fun roundVotes : Fin T → Fin L → Option Bool =>
          mapBack fun l =>
            if activeMask l = false then 0
            else
              let posVotes := (Finset.univ.filter fun t' : Fin T => roundVotes t' l = some true).card
              let negVotes := (Finset.univ.filter fun t' : Fin T => roundVotes t' l = some false).card
              let sgn : ℝ := if negVotes ≤ posVotes then 1 else -1
              let mag : ℝ := a * (((pilotMagNat prm.aExp V_J (bellTallyInt (labels l) pilotOuts) : ℕ) : ℤ) : ℝ)
              sgn * mag)
          (detPauliVotingLoopProto synth labels R prm.aExp k hk p_rat activeMask
            R_trot p_sk p_bits T (fun _ : Fin M₀ => 0))
    else
      .halt (fun _ => 0)

def detRunKN : ℝ := 2 ^ 55 * pauliLambda
def detRunKV : ℝ := 8192 / pauliC1 ^ 2
def detCSingle (C_run : ℝ) : ℝ := max C_run ((2 * detRunKV + 176 * detRunKN) * 65536 * 64)

lemma detRunKN_pos : 0 < detRunKN := by
  have : (0 : ℝ) < pauliLambda := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  unfold detRunKN; positivity

lemma detRunKV_pos : 0 < detRunKV := by
  have := pauliC1_pos; unfold detRunKV; positivity

lemma det_large_n {n M : ℕ} (_hM : 2 ≤ M)
    (P : Fin M → PauliString n) {ε : ℝ} (hε0 : 0 < ε) (_hε1 : ε < 1)
    :
    let labelSet : Finset (PauliString n) := (Finset.univ.image P).erase (pauliId n)
    let L := labelSet.card
    let M₀ := max 2 L
    let d₀ := (pauliCommMatrix P).rank / 2
    let prm := Classical.choice (exists_pairNoCapParams (show 2 ≤ M₀ by omega) d₀
      (lt_min hε0 (by norm_num : (0 : ℝ) < 1 / 2)) (lt_of_le_of_lt (min_le_right _ _) (by norm_num)))
    ¬ ((M₀ : ℝ) ≤ prm.a⁻¹ ^ 2) →
    4 ≤ n := by
  intro labelSet L M₀ d₀ prm hsmall
  have ha_pos : 0 < prm.a := prm.ha_pos
  have ha_le8 : prm.a ≤ 1 / 8 := le_trans prm.ha_le (by linarith only [min_le_right ε (1 / 2 : ℝ)])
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
  exact hn4


lemma detPilotLoop_copies_and_tv (synth : UniformFiniteSynth1) {n L V : ℕ}
    (labels : Fin L → PauliString n) (R e : ℕ) (hR : 2 ≤ R) (a : ℝ)
    (ha : a = (2 : ℝ) ^ (-(e : ℤ))) (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8)
    (k : ℕ) (hk : 1 ≤ k) (hV : 0 < V) (outs : Fin V → Fin n → Qubit × Qubit)
    (R_trot p_sk p_bits : ℕ) (hR_trot : 1 ≤ R_trot) (hp_sk : 1 ≤ p_sk)
    {L_max : ℕ} {t_min α_step : ℝ} (ht_min_pos : 0 < t_min)
    (ht_min_le : t_min ≤ pauliStartStrength ((2 ^ R) ^ 2) (2 * max 2 L) a)
    (hL_max : pauliSlotCount (2 * max 2 L) k (pauliC1 * a) ≤ L_max) :
    let m_max := 2 * max 2 L
    let D_max := 64 * (m_max : ℝ) * (pauliS a : ℝ) * Real.sqrt (L_max : ℝ) / t_min + 2 * (m_max : ℝ)
    D_max ^ 2 / (2 * (R_trot : ℝ)) ≤ α_step / 2 →
    (R_trot : ℝ) * ((2 * m_max : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_sk : ℝ)) ≤ α_step / 2 →
    ∀ T : ℕ,
      let p_real := fun l => (V : ℝ)⁻¹ * ∑ s' : Fin V, bellPauliSign (labels l) (outs s') / 4
      let p_rat := fun l => bellTallyRat hV (labels l) outs
      let mask := fun l => decide (2 * a ^ 2 ≤ p_real l)
      let dLoop := detPauliVotingLoopProto synth labels R e k hk p_rat mask R_trot p_sk p_bits T (fun _ => 0)
      let iLoop := pauliVotingLoopProto labels R hR a ha_pos ha_le ⟨e, ha⟩ k hk p_real mask T (fun _ => 0)
      (∀ τ : AdaptiveBatchProtocol.Transcript dLoop,
        AdaptiveBatchProtocol.transcriptCopies τ ≤ T * (11 * pauliN a * (2 ^ R) ^ 3)) ∧
      ∀ (ρ : MState (QubitVec n)),
        ProtoOutTVLe id dLoop iLoop (AdaptiveBatchProtocol.iidSupply ρ)
          ((T : ℝ) * (((11 * pauliN a * (2 ^ R) ^ 3 : ℕ) : ℝ) *
            detCopyTVErr (pauliS a) m_max L_max D_max α_step p_bits)) := by
  subst a
  intro m_max D_max hD2 hsyn T p_real p_rat mask
  have hp : (fun l => (p_rat l).toReal) = p_real :=
    funext fun l => bellTallyRat_toReal hV (labels l) outs
  have hact : ∀ l, mask l = true → 0 < (p_rat l).toReal := by
    intro l hl
    rw [congrFun hp l]
    exact lt_of_lt_of_le (by positivity) (of_decide_eq_true hl)
  have h := detPauliVotingLoopProto_copies_and_tv synth labels R e hR ha_le k hk p_rat mask hact
    R_trot p_sk p_bits hR_trot hp_sk ht_min_pos ht_min_le hL_max hD2 hsyn T (fun _ => 0)
  rw [hp] at h
  exact h

theorem detPauliRunProto_cap_le {n M : ℕ} (_hM : 2 ≤ M)
    (P : Fin M → PauliString n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {C_run : ℝ} (_hCrun_pos : 0 < C_run) :
    let labelSet : Finset (PauliString n) := (Finset.univ.image P).erase (pauliId n)
    let L := labelSet.card
    let M₀ := max 2 L
    let d₀ := (pauliCommMatrix P).rank / 2
    let prm := Classical.choice (exists_pairNoCapParams (show 2 ≤ M₀ by omega) d₀
      (lt_min hε0 (by norm_num : (0 : ℝ) < 1 / 2)) (lt_of_le_of_lt (min_le_right _ _) (by norm_num)))
    let T := 16 * prm.J / prm.ν
    let V_J := pauliV prm.a prm.J
    let cap := T * (11 * pauliN prm.a * (2 ^ prm.hExp) ^ 3)
    ((V_J * 2 + cap : ℕ) : ℝ) ≤
      detCSingle C_run * ε⁻¹ ^ 4 * (prm.J : ℝ) * paperLog (2 + (d₀ : ℝ)) := by
  intro labelSet L M₀ d₀ prm T V_J cap
  have hnat : V_J * 2 + cap ≤ 2 * pauliV prm.a prm.J + T * (11 * pauliN prm.a * (2 ^ prm.hExp) ^ 3) := by
    exact le_of_eq (congrArg (fun k => k + cap) (Nat.mul_comm V_J 2))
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
  have hV_ub : (pauliV prm.a prm.J : ℝ) ≤ detRunKV * (prm.J : ℝ) * prm.a⁻¹ ^ 4 :=
    (hpb.2.2.2.2.2.2 prm.J hJ1).2
  have hN_ub : (pauliN prm.a : ℝ) ≤ detRunKN * prm.a⁻¹ ^ 4 := hpb.2.2.2.2.2.1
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
  have hnat_r : ((V_J * 2 + cap : ℕ) : ℝ) ≤
      2 * (pauliV prm.a prm.J : ℝ) + 11 * (pauliN prm.a : ℝ) * ((T : ℝ) * ((2 ^ prm.hExp : ℕ) : ℝ) ^ 3) := by
    have h1 : ((V_J * 2 + cap : ℕ) : ℝ) ≤
        2 * (pauliV prm.a prm.J : ℝ) + (T : ℝ) * (11 * (pauliN prm.a : ℝ) * ((2 ^ prm.hExp : ℕ) : ℝ) ^ 3) := by
      exact_mod_cast hnat
    linarith only [h1]
  have hpartV : 2 * (pauliV prm.a prm.J : ℝ) ≤ 2 * detRunKV * 65536 * 64 * ε⁻¹ ^ 4 * (prm.J : ℝ) * paperLog (2 + (d₀ : ℝ)) := by
    have hKVp := detRunKV_pos
    have h1 : 2 * (pauliV prm.a prm.J : ℝ) ≤ 2 * detRunKV * (prm.J : ℝ) * (65536 * ε⁻¹ ^ 4) := by
      calc 2 * (pauliV prm.a prm.J : ℝ)
          ≤ 2 * (detRunKV * (prm.J : ℝ) * prm.a⁻¹ ^ 4) := by linarith only [hV_ub]
        _ ≤ 2 * (detRunKV * (prm.J : ℝ) * (65536 * ε⁻¹ ^ 4)) := by gcongr
        _ = 2 * detRunKV * (prm.J : ℝ) * (65536 * ε⁻¹ ^ 4) := by ring
    have h64 : (1 : ℝ) ≤ 64 * paperLog (2 + (d₀ : ℝ)) := by linarith only [hpl1]
    calc 2 * (pauliV prm.a prm.J : ℝ)
        ≤ (2 * detRunKV * 65536 * ε⁻¹ ^ 4 * (prm.J : ℝ)) * 1 := by linarith only [h1]
      _ ≤ (2 * detRunKV * 65536 * ε⁻¹ ^ 4 * (prm.J : ℝ)) * (64 * paperLog (2 + (d₀ : ℝ))) :=
          mul_le_mul_of_nonneg_left h64 (by positivity)
      _ = 2 * detRunKV * 65536 * 64 * ε⁻¹ ^ 4 * (prm.J : ℝ) * paperLog (2 + (d₀ : ℝ)) := by ring
  have hpartN : 11 * (pauliN prm.a : ℝ) * ((T : ℝ) * ((2 ^ prm.hExp : ℕ) : ℝ) ^ 3) ≤
      176 * detRunKN * 65536 * 64 * ε⁻¹ ^ 4 * (prm.J : ℝ) * paperLog (2 + (d₀ : ℝ)) := by
    have hKNp := detRunKN_pos
    calc 11 * (pauliN prm.a : ℝ) * ((T : ℝ) * ((2 ^ prm.hExp : ℕ) : ℝ) ^ 3)
        ≤ 11 * (detRunKN * (65536 * ε⁻¹ ^ 4)) * (16 * (prm.J : ℝ) * (64 * paperLog (2 + (d₀ : ℝ)))) := by
          have hN2 : (pauliN prm.a : ℝ) ≤ detRunKN * (65536 * ε⁻¹ ^ 4) :=
            hN_ub.trans (mul_le_mul_of_nonneg_left ha_inv4 hKNp.le)
          have hT2 : (T : ℝ) * ((2 ^ prm.hExp : ℕ) : ℝ) ^ 3 ≤ 16 * (prm.J : ℝ) * (64 * paperLog (2 + (d₀ : ℝ))) :=
            hTν.trans (mul_le_mul_of_nonneg_left hH_le (by positivity))
          exact mul_le_mul (mul_le_mul_of_nonneg_left hN2 (by norm_num)) hT2 (by positivity) (by positivity)
      _ = 176 * detRunKN * 65536 * 64 * ε⁻¹ ^ 4 * (prm.J : ℝ) * paperLog (2 + (d₀ : ℝ)) := by ring
  have hCs : (2 * detRunKV + 176 * detRunKN) * 65536 * 64 ≤ detCSingle C_run := le_max_right _ _
  have hpl_nn : 0 ≤ paperLog (2 + (d₀ : ℝ)) := (paperLog_pos _).le
  calc ((V_J * 2 + cap : ℕ) : ℝ)
      ≤ ((2 * detRunKV + 176 * detRunKN) * 65536 * 64) * (ε⁻¹ ^ 4 * (prm.J : ℝ) * paperLog (2 + (d₀ : ℝ))) := by
        linarith only [hnat_r, hpartV, hpartN]
    _ ≤ detCSingle C_run * (ε⁻¹ ^ 4 * (prm.J : ℝ) * paperLog (2 + (d₀ : ℝ))) :=
        mul_le_mul_of_nonneg_right hCs (by positivity)
    _ = detCSingle C_run * ε⁻¹ ^ 4 * (prm.J : ℝ) * paperLog (2 + (d₀ : ℝ)) := by ring

theorem detPauliRunProto_copies_and_tv (synth : UniformFiniteSynth1) {n M : ℕ} (hM : 2 ≤ M)
    (P : Fin M → PauliString n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {C_run : ℝ} (_hCrun_pos : 0 < C_run) (R_trot p_sk : ℕ) (hR_trot : 1 ≤ R_trot) (hp_sk : 1 ≤ p_sk) :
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
    (∀ τ : AdaptiveBatchProtocol.Transcript (detPauliRunProto synth hM P ε hε0 hε1 R_trot p_sk),
      (AdaptiveBatchProtocol.transcriptCopies τ : ℝ) ≤
        detCSingle C_run * ε⁻¹ ^ 4 * (prm.J : ℝ) * paperLog (2 + (d₀ : ℝ))) ∧
    (∀ ρ : MState (QubitVec n),
      ProtoOutTVLe id (detPauliRunProto synth hM P ε hε0 hε1 R_trot p_sk) (pauliRunProto hM P ε hε0 hε1)
        (AdaptiveBatchProtocol.iidSupply ρ) ((2 : ℝ) ^ (-(8 * (prm.J : ℤ))))) ∧
    4 ≤ n := by
  intro labelSet L M₀ d₀ prm hsmall hn4 k_cs m_max t_min L_max T C_loop s_a D_max α_step hD2 hsyn
  let labels : Fin L → PauliString n := fun l => (labelSet.pauliLabelOrder.symm l).1
  have ha_pos : 0 < prm.a := prm.ha_pos
  have ha_le8 : prm.a ≤ 1 / 8 := le_trans prm.ha_le (by linarith only [min_le_right ε (1 / 2 : ℝ)])
  have ha_pow : ∃ e : ℕ, prm.a = (2 : ℝ) ^ (-(e : ℤ)) := ⟨prm.aExp, prm.ha_eq⟩
  have hR2 : 2 ≤ prm.hExp := prm.hhExp_ge2
  have hcond : 4 ≤ n ∧ 2 ≤ prm.hExp := ⟨hn4, hR2⟩
  have hk1 : 1 ≤ k_cs := (pauli_countsketch_width_le_two_n hn4).choose_spec.choose_spec.2.1
  have hH1 : 1 ≤ (2 ^ prm.hExp) ^ 2 := Nat.one_le_pow 2 _ (Nat.one_le_pow prm.hExp 2 (by norm_num))
  have hm_max_pos : 1 ≤ m_max := by dsimp only [m_max, M₀]; omega
  have ht_min_pos : 0 < t_min := (pauliStartStrength_spec hH1 hm_max_pos ha_pos).1
  have hL_max_pos : 1 ≤ L_max := (pauliSlotCount_spec hk1 _).1
  let B_coin : ℝ := (s_a : ℝ) + D_max + 2 * (L_max : ℝ) * (m_max : ℝ)
  have hα_pos : 0 < α_step := by
    have : (0 : ℝ) < (C_loop : ℝ) := Nat.cast_pos.mpr (le_max_left 1 _)
    have : (0 : ℝ) < (L_max : ℝ) := Nat.cast_pos.mpr hL_max_pos
    positivity
  let p_bits : ℕ := max 1 (Nat.ceil (Real.logb 2 (2 * (C_loop : ℝ) * (B_coin + 1) * (2 : ℝ) ^ (8 * prm.J))))
  have hc_eq : detPauliRunProto synth hM P ε hε0 hε1 R_trot p_sk =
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
          (detPauliVotingLoopProto synth labels prm.hExp prm.aExp k_cs hk1
            (fun l => bellTallyRat (le_max_left 1 _) (labels l) pilotOuts)
            activeMask R_trot p_sk p_bits T (fun _ : Fin M₀ => 0)) := by
    dsimp only [detPauliRunProto]
    rw [dite_eq_right hsmall, dite_eq_left hcond]
    congr 1
    funext pilotOuts
    let V := pauliV prm.a prm.J
    have hV : 0 < V := le_max_left 1 _
    have ha' : (fun l => detPilotActive prm.aExp (bellTallyRat hV (labels l) pilotOuts)) =
        (fun l => decide (2 * prm.a ^ 2 ≤ (V : ℝ)⁻¹ * ∑ s' : Fin V, bellPauliSign (labels l) (pilotOuts s') / 4)) :=
      funext fun l => detPilotActive_eq prm.ha_eq hV (labels l) pilotOuts
    congr 1
    · funext votes i
      by_cases hId : P i = pauliId n
      · rw [dite_eq_left hId, dite_eq_left hId]
      · rw [dite_eq_right hId, dite_eq_right hId]
        let l := labelSet.pauliLabelOrder ⟨P i, Finset.mem_erase.mpr ⟨hId, Finset.mem_image_of_mem P (Finset.mem_univ i)⟩⟩
        let pos := (Finset.univ.filter fun t : Fin T => votes t l = some true).card
        let neg := (Finset.univ.filter fun t : Fin T => votes t l = some false).card
        exact congrArg₂ (fun (mask : Bool) (m : ℤ) => if mask = false then (0 : ℝ) else
          (if neg ≤ pos then (1 : ℝ) else -1) * (prm.a * (m : ℝ)))
          (congrFun ha' l) (detPilotMag_eq prm.ha_eq hV (labels l) pilotOuts)
    · exact congrArg (fun mask => detPauliVotingLoopProto synth labels prm.hExp prm.aExp k_cs hk1
        (fun l => bellTallyRat hV (labels l) pilotOuts) mask R_trot p_sk p_bits T (fun _ : Fin M₀ => 0)) ha'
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
      detCopyTVErr (pauliS prm.a) m_max L_max D_max α_step p_bits) ≤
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
    have hpart2 : (C_loop : ℝ) * ((L_max : ℝ) * α_step) = (2 : ℝ) ^ (-(8 * (prm.J : ℤ))) / 2 := by
      dsimp only [α_step]
      field_simp
    have herr_nn : 0 ≤ detCopyTVErr (pauliS prm.a) m_max L_max D_max α_step p_bits := by
      unfold detCopyTVErr; positivity
    calc (T : ℝ) * (((11 * pauliN prm.a * (2 ^ prm.hExp) ^ 3 : ℕ) : ℝ) *
          detCopyTVErr (pauliS prm.a) m_max L_max D_max α_step p_bits)
        = ((T : ℝ) * ((11 * pauliN prm.a * (2 ^ prm.hExp) ^ 3 : ℕ) : ℝ)) *
          detCopyTVErr (pauliS prm.a) m_max L_max D_max α_step p_bits := by ring
      _ ≤ (C_loop : ℝ) * detCopyTVErr (pauliS prm.a) m_max L_max D_max α_step p_bits :=
          mul_le_mul_of_nonneg_right hC_ge herr_nn
      _ = (C_loop : ℝ) * (B_coin * (2 : ℝ) ^ (-(p_bits : ℝ))) + (C_loop : ℝ) * ((L_max : ℝ) * α_step) := by
          unfold detCopyTVErr; dsimp only [B_coin, D_max, s_a]; ring
      _ ≤ (2 : ℝ) ^ (-(8 * (prm.J : ℤ))) / 2 + (2 : ℝ) ^ (-(8 * (prm.J : ℤ))) / 2 := by linarith only [hpart1, hpart2]
      _ = (2 : ℝ) ^ (-(8 * (prm.J : ℤ))) := by ring
  have hcopies_comp : ∀ τ : AdaptiveBatchProtocol.Transcript (detPauliRunProto synth hM P ε hε0 hε1 R_trot p_sk),
      (AdaptiveBatchProtocol.transcriptCopies τ : ℝ) ≤
        detCSingle C_run * ε⁻¹ ^ 4 * (prm.J : ℝ) * paperLog (2 + (d₀ : ℝ)) := by
    intro τ
    have hnat : AdaptiveBatchProtocol.transcriptCopies τ ≤
        2 * pauliV prm.a prm.J + T * (11 * pauliN prm.a * (2 ^ prm.hExp) ^ 3) := by
      refine transcriptCopies_le_nat_of_proto_eq hc_eq _ (fun τ' => ?_) τ
      refine protoBind_transcriptCopies_le _ _
        (fun τp => (protoRepeat_copies_le (pauliV prm.a prm.J) (bellPilotStep n) (C := 2)
          (fun τb => (twoCopyStep_copies _ τb).le) τp).trans_eq (by ring))
        (fun τp τl => by
          rw [protoMap_transcriptCopies]
          exact (detPilotLoop_copies_and_tv synth labels prm.hExp prm.aExp hR2 prm.a prm.ha_eq
            ha_pos ha_le8 k_cs hk1 (show 0 < pauliV prm.a prm.J from le_max_left 1 _) τp
            R_trot p_sk p_bits hR_trot hp_sk ht_min_pos le_rfl le_rfl hD2 hsyn T).1 _) τ'
    have hcap := detPauliRunProto_cap_le hM P hε0 hε1 _hCrun_pos
    rw [mul_comm 2 (pauliV prm.a prm.J)] at hnat
    exact le_trans (Nat.cast_le.mpr hnat) hcap
  have htv_comp : ∀ ρ : MState (QubitVec n),
      ProtoOutTVLe id (detPauliRunProto synth hM P ε hε0 hε1 R_trot p_sk) (pauliRunProto hM P ε hε0 hε1)
        (AdaptiveBatchProtocol.iidSupply ρ) ((2 : ℝ) ^ (-(8 * (prm.J : ℤ)))) := by
    intro ρ
    refine ProtoOutTVLe.of_proto_eq hc_eq hi_eq ?_
    refine (ProtoOutTVLe.protoBindVal (ProtoOutTVLe.refl _ _) fun pilotOuts => ?_).mono (by rw [zero_add])
    dsimp only [id_eq]
    have hloop := (detPilotLoop_copies_and_tv synth labels prm.hExp prm.aExp hR2 prm.a prm.ha_eq
      ha_pos ha_le8 k_cs hk1 (show 0 < pauliV prm.a prm.J from le_max_left 1 _) pilotOuts
      R_trot p_sk p_bits hR_trot hp_sk ht_min_pos le_rfl le_rfl hD2 hsyn T).2 ρ
    exact ProtoOutTVLe.protoMap (π' := id) (hloop.mono htv_budget) (fun _ => rfl)
  exact ⟨hcopies_comp, htv_comp, hn4⟩

def detPauliOutDen {n M : ℕ} (_hM : 2 ≤ M) (P : Fin M → PauliString n)
    (ε : ℝ) (hε0 : 0 < ε) (_hε1 : ε < 1) : ℕ :=
  let labelSet : Finset (PauliString n) := (Finset.univ.image P).erase (pauliId n)
  let L := labelSet.card
  let M₀ := max 2 L
  let d := (pauliCommMatrix P).rank / 2
  let prm := Classical.choice (exists_pairNoCapParams (show 2 ≤ M₀ by omega) d
    (lt_min hε0 (by norm_num : (0 : ℝ) < 1 / 2)) (lt_of_le_of_lt (min_le_right _ _) (by norm_num)))
  if (M₀ : ℝ) ≤ prm.a⁻¹ ^ 2 then
    max 1 (Nat.ceil (40 * (prm.J : ℝ) / prm.a ^ 2))
  else if 4 ≤ n ∧ 2 ≤ prm.hExp then
    2 ^ prm.aExp
  else 1

lemma detPauliOutDen_pos {n M : ℕ} (hM : 2 ≤ M) (P : Fin M → PauliString n)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    0 < detPauliOutDen hM P ε hε0 hε1 := by
  unfold detPauliOutDen; dsimp only
  split_ifs
  · exact le_max_left 1 _
  · exact Nat.two_pow_pos _
  · omega
private lemma detDirect_exact_rat {K : ℕ} (x : Fin K → Qubit) :
    ∃ z : ℤ, z.natAbs ≤ K ∧
      (K : ℝ)⁻¹ * (∑ j, if x j = 0 then (1 : ℝ) else -1) = (z : ℝ) / (K : ℝ) := by
  let z : ℤ := ∑ j, if x j = 0 then (1 : ℤ) else -1
  have hz : |z| ≤ (K : ℤ) := by
    calc |z| ≤ ∑ j, |(if x j = 0 then (1 : ℤ) else -1)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ _j : Fin K, (1 : ℤ) := Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
      _ = (K : ℤ) := by simp
  refine ⟨z, by exact_mod_cast (show (z.natAbs : ℤ) ≤ K by rw [Int.natCast_natAbs]; exact hz), ?_⟩
  rw [inv_mul_eq_div]
  congr 1
  simp [z, apply_ite Int.cast]

private lemma detVoted_exact_rat {n V D : ℕ} (P : PauliString n)
    (xs : Fin V → Fin n → Qubit × Qubit) (hV : 0 < V)
    {a : ℝ} (ha : 0 < a) (he : a = 1 / (D : ℝ)) (positive : Prop) [Decidable positive] :
    let p : ℝ := (V : ℝ)⁻¹ * ∑ j, bellPauliSign P (xs j) / 4
    ∃ z : ℤ, z.natAbs ≤ D ∧
      (if positive then (1 : ℝ) else -1) * (a * (⌊2 * Real.sqrt p / a⌋ : ℤ)) = (z : ℝ) / (D : ℝ) := by
  intro p
  have hp : p ≤ 1 / 4 := by
    dsimp only [p]
    rw [inv_mul_eq_div, div_le_iff₀ (Nat.cast_pos.mpr hV : (0 : ℝ) < V)]
    calc ∑ j, bellPauliSign P (xs j) / 4
        ≤ ∑ _j : Fin V, (1 / 4 : ℝ) := Finset.sum_le_sum fun j _ => by
          linarith [(bellPauliSign_bounds P (xs j)).2]
      _ = _ := by simp [mul_comm]
  have hs : Real.sqrt p ≤ 1 / 2 := by
    apply (Real.sqrt_le_iff).mpr
    constructor <;> linarith
  let m : ℤ := ⌊2 * Real.sqrt p / a⌋
  have hm : 0 ≤ m := Int.floor_nonneg.mpr (by positivity)
  have hm' : m ≤ (D : ℤ) := by
    have h : (m : ℝ) ≤ (D : ℝ) := by
      apply (Int.floor_le _).trans
      rw [he, one_div, div_inv_eq_mul]
      nlinarith [Nat.cast_nonneg (α := ℝ) D]
    exact_mod_cast h
  refine ⟨if positive then m else -m, by split_ifs <;> omega, ?_⟩
  change (if positive then (1 : ℝ) else -1) * (a * (m : ℝ)) = _
  rw [he]
  split_ifs <;> simp [div_eq_mul_inv, mul_comm]

set_option maxHeartbeats 2000000 in
lemma detPauliRunProto_out_exact_rat (synth : UniformFiniteSynth1)
    {n M : ℕ} (hM : 2 ≤ M) (P : Fin M → PauliString n)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (R_trot p_sk : ℕ) (τ : (detPauliRunProto synth hM P ε hε0 hε1 R_trot p_sk).Transcript) (i : Fin M) :
    let D := detPauliOutDen hM P ε hε0 hε1
    ∃ z : ℤ, z.natAbs ≤ D ∧
      AdaptiveBatchProtocol.transcriptOut τ i = (z : ℝ) / (D : ℝ) := by
  intro D
  revert τ
  unfold detPauliRunProto
  dsimp only [D, detPauliOutDen]
  set prm := Classical.choice (exists_pairNoCapParams
    (show 2 ≤ max 2 ((Finset.image P Finset.univ).erase (pauliId n)).card by omega)
    ((pauliCommMatrix P).rank / 2)
    (lt_min hε0 (by norm_num : (0 : ℝ) < 1 / 2))
    (lt_of_le_of_lt (min_le_right _ _) (by norm_num)))
  by_cases hsmall : ((max 2 ((Finset.image P Finset.univ).erase (pauliId n)).card : ℕ) : ℝ) ≤ prm.a⁻¹ ^ 2
  · rw [dite_eq_left hsmall, ite_eq_left hsmall]
    intro τ
    let K_dir := max 1 (Nat.ceil (40 * (prm.J : ℝ) / prm.a ^ 2))
    have hKpos : 0 < K_dir := le_max_left 1 _
    rw [congrFun (protoMap_transcriptOut _ _ τ) i]
    split
    · refine ⟨(K_dir : ℤ), by rw [Int.natAbs_natCast], ?_⟩
      have hKR : (K_dir : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hKpos.ne'
      change (1 : ℝ) = ((K_dir : ℤ) : ℝ) / (K_dir : ℝ)
      simp [div_self hKR]
    · exact detDirect_exact_rat _
  · rw [dite_eq_right hsmall, ite_eq_right hsmall]
    by_cases hcond : 4 ≤ n ∧ 2 ≤ prm.hExp
    · rw [dite_eq_left hcond, ite_eq_left hcond]
      intro τ
      set D₂ := 2 ^ prm.aExp
      have hDpos : 0 < D₂ := Nat.two_pow_pos _
      have ha_eq : prm.a = 1 / (D₂ : ℝ) := by
        dsimp only [D₂]; rw [prm.ha_eq, _root_.zpow_neg, zpow_natCast]; simp [one_div]
      have hV_pos : 0 < pauliV prm.a prm.J := le_max_left 1 _
      obtain ⟨τp, τv, hτ⟩ := protoBind_transcriptOut_exists _ _ τ
      rw [hτ, congrFun (protoMap_transcriptOut _ _ τv) i]
      split
      · refine ⟨(D₂ : ℤ), by simp, ?_⟩
        have hDR : (D₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hDpos.ne'
        simp
      · split
        · exact ⟨0, Nat.zero_le _, by simp⟩
        · rw [detPilotMag_eq prm.ha_eq hV_pos]
          exact detVoted_exact_rat _ _ hV_pos prm.ha_pos ha_eq _
    · rw [dite_eq_right hcond, ite_eq_right hcond]
      intro τ
      cases τ
      exact ⟨0, Nat.zero_le _, by change (0 : ℝ) = (0 : ℤ) / ((1 : ℕ) : ℝ); simp⟩


end WUP.PauliTomography
