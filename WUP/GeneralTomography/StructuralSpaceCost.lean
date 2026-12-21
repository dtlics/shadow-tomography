import WUP.GeneralTomography.StructuralSpaceH8Slot

noncomputable section
namespace WUP.GeneralTomography

open BigOperators Matrix WUP.Foundations WUP.BlockEncoding WUP.WeakMeasurement
set_option maxRecDepth 4096
set_option maxHeartbeats 3200000

/-- Accuracy required of the common contraction block before taking powers. -/
def slotCostDelta (n K M q X : ℕ) (W ξ : ℝ) :=
  hashedXiSlot n K M q X W (ξ / 4) / (2 * (X : ℝ) * ((2 : ℝ)^87 * (M : ℝ)^2 * (q : ℝ)^2 * (X : ℝ)^4))

private lemma slotPrec {a ξ : ℝ} (ha : 0 ≤ a) (hξ : 0 < ξ) :
    let p := ⌈a * (1 / ξ)⌉₊ + 1
    1 ≤ p ∧ (p:ℝ) ≤ a * (1 / ξ) + 2 ∧ a * (2:ℝ)^(-(p:ℝ)) ≤ ξ := by
  intro p
  refine ⟨by unfold p; omega, ?_, ?_⟩
  · change ((⌈a * (1 / ξ)⌉₊ + 1 : ℕ):ℝ) ≤ _
    push_cast
    linarith [Nat.ceil_lt_add_one (show 0 ≤ a * (1 / ξ) by positivity)]
  · rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, mul_inv_le_iff₀ (by positivity), mul_comm ξ]
    apply (div_le_iff₀ hξ).mp
    calc
      a / ξ = a * (1 / ξ) := by ring
      _ ≤ (p:ℝ) := (Nat.le_ceil _).trans (by unfold p; push_cast; linarith)
      _ ≤ 2 ^ p := by exact_mod_cast (Nat.lt_two_pow_self (n := p)).le

private lemma slotTrunc {r m : ℕ} {ξ : ℝ} (hr : 0 < (r:ℝ)) (hξ : 0 < ξ)
    (hm : 2 * Real.logb 2 (4 * (r:ℝ) / ξ) ≤ (m:ℝ)) :
    (r:ℝ) * Real.sqrt (16 * (2:ℝ)^(-(m:ℤ))) ≤ ξ := by
  have hp : (4 * (r:ℝ) / ξ)^2 ≤ (2:ℝ)^(m:ℝ) := by
    refine le_of_eq_of_le ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hm)
    rw [mul_comm (2:ℝ), Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
        Real.rpow_logb (by norm_num) (by norm_num) (by positivity), Real.rpow_two]
  rw [Real.rpow_natCast] at hp
  rw [mul_comm, ← le_div_iff₀ hr, Real.sqrt_le_iff, _root_.zpow_neg, zpow_natCast,
      mul_inv_le_iff₀ (by positivity)]
  refine ⟨by positivity, ?_⟩
  calc
    (16:ℝ) = (ξ / r)^2 * (4 * (r:ℝ) / ξ)^2 := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hp (sq_nonneg _)


private lemma slotAdd {R a b : ℝ} {i j : ℕ} (hR : 2 ≤ R) (ha : a ≤ R^i) (hb : b ≤ R^j) :
    a + b ≤ R^(max i j + 1) := by
  have h1 : 1 ≤ R := by linarith
  rw [pow_succ]
  have hx := ha.trans (pow_le_pow_right₀ h1 (le_max_left i j))
  have hy := hb.trans (pow_le_pow_right₀ h1 (le_max_right i j))
  nlinarith [show 0 ≤ R ^ max i j by positivity]

private lemma slotMul {R a b : ℝ} {i j : ℕ} (hR : 2 ≤ R) (hb0 : 0 ≤ b)
    (ha : a ≤ R^i) (hb : b ≤ R^j) : a * b ≤ R^(i+j) := by
  rw [pow_add]
  exact mul_le_mul ha hb hb0 (by positivity)

private lemma slotBase {R a : ℝ} (ha : a ≤ R) : a ≤ R^(1:ℕ) := by simpa

private lemma slotFinish {R a : ℝ} {i j : ℕ} (hR : 2 ≤ R) (ha : a ≤ R^i) (hij : i ≤ j) :
    a ≤ R^j := ha.trans (pow_le_pow_right₀ (by linarith) hij)

local macro "costpoly" h:ident hb:ident : tactic =>
  `(tactic| (apply slotFinish $h
             · repeat' first
               | assumption
               | apply slotBase; assumption
               | apply slotMul $h; positivity
               | apply slotAdd $h
               | apply slotBase; linarith only [$hb]
             · omega))

/-- The exact two precision choices used in the resource proof. Their
integer implementation is proved equivalent in the public schedule. -/
def slotPrecisions (fsk : FiniteSynthSpec) (M q X q_M a_C j_t G_C G_E m : ℕ) (x : ℝ) : ℕ × ℕ :=
  let r := hashedRSlot M q X
  let p := ⌈3 * (r:ℝ) * ((m:ℝ) * (2 * (2:ℝ)^(q_M + 1)) + 2 * (2:ℝ)^h7QLen m) * (1/x)⌉₊ + 1
  let H := 2 * j_t * G_C + G_E +
      (2 * j_t + 1) * (108 * a_C + 31 * counterBits (2 * j_t + 1) + 24) +
      M * (324 * (q_M + 1) + 47) +
      2 * (2 ^ (q_M + 1) * (fsk.gateCount 2 p + 108 * (q_M + 1) + 12))
  (p, ⌈3 * (r:ℝ) * (m:ℝ) * H * (1/x)⌉₊ + 1)

/-- A precision and resource envelope for the reset-based slot sequence. Choose
the selection and simulation precision first, then set the control precision
using the resulting Hamiltonian gate count. The exponent only depends on the
fixed synthesis specification. Work includes the classical coin draws and
wire resets. Only the data and the four sketch registers per bucket have
to be added to the displayed ancillary width. -/
theorem slotCost_bounds_plus_fixed (fsk : FiniteSynthSpec) :
    ∃ D : ℕ, ∀ {n K M k_q X j_t a_C q_M L k G_C G_E : ℕ} {W ξ R : ℝ},
    1 ≤ M → 1 ≤ k_q → 2 ^ 12 * M ^ 3 ≤ X → 0 < ξ → ξ < 1 →
    j_t ≤ X → (L : ℝ) ≤ 2^56 * (M : ℝ) →
    1024 ≤ R → fsk.constC ≤ R → (M : ℝ) ≤ R → ((2 ^ k_q : ℕ) : ℝ) ≤ R →
    (X : ℝ) ≤ R → 1 / ξ ≤ R → (L : ℝ) ≤ R → (k : ℝ) ≤ R →
    (G_C : ℝ) ≤ R → (G_E : ℝ) ≤ R → (a_C : ℝ) ≤ R → (2 : ℝ)^q_M ≤ R →
    ∃ p_sel p_ctrl p_g : ℕ,
    (p_sel,p_ctrl,p_g) = (let pp := slotPrecisions fsk M (2^k_q) X q_M a_C j_t G_C G_E (hashedMSlot n K M (2^k_q) X W (ξ/4)) (hashedXiSlot n K M (2^k_q) X W (ξ/4)); (pp.1,pp.2,pp.1)) ∧
    let q : ℕ := 2 ^ k_q
    let r_sim := hashedRSlot M q X
    let m_sim := hashedMSlot n K M q X W (ξ / 4)
    let p_coin := hashedPCoin n K M q X W (ξ / 4)
    let a_qeq := fixProdAncWidth (2 * j_t + 1) a_C
    let a_ham := slotHamAncWidth a_qeq q_M
    let q_work := h7AncCount m_sim a_ham
    let G_qeq := 2 * j_t * G_C + G_E +
      (2 * j_t + 1) * (108 * a_C + 31 * counterBits (2 * j_t + 1) + 24)
    let G_ham := G_qeq + M * (324 * (q_M + 1) + 47) +
      2 * (2 ^ (q_M + 1) * (fsk.gateCount 2 p_sel + 108 * (q_M + 1) + 12))
    let ξ_sim : ℝ :=
      3 * (r_sim : ℝ) *
        ((m_sim : ℝ) * ((G_ham : ℝ) * (2 : ℝ) ^ (-(p_ctrl : ℝ)) +
            2 * ((2 : ℝ) ^ (q_M + 1) * (2 : ℝ) ^ (-(p_sel : ℝ)))) +
          2 * ((2 : ℝ) ^ h7QLen m_sim * (2 : ℝ) ^ (-(p_g : ℝ)))) +
      (r_sim : ℝ) * Real.sqrt (16 * (2 : ℝ) ^ (-(m_sim : ℤ)))
    let G_slot := r_sim * (3 * (m_sim * (G_ham * ctrlCTGateMaxLen fsk p_ctrl + 120 * h7QLen m_sim +
          108 * a_ham + 31 * counterBits m_sim + 28) +
        2 * (2 ^ h7QLen m_sim * (fsk.gateCount 2 p_g + 108 * h7QLen m_sim + 12)) +
        54 * h7QLen m_sim + 8) + 2 * (108 * h7CoreAncCount m_sim a_ham + 16)) + 16 * k
    1 ≤ p_sel ∧ 1 ≤ p_ctrl ∧ 1 ≤ p_g ∧
    (p_sel:ℝ) ≤ R^D ∧ (p_ctrl:ℝ) ≤ R^D ∧ (p_g:ℝ) ≤ R^D ∧
    (m_sim:ℝ) ≤ R^D ∧ (r_sim:ℝ) ≤ R^D ∧ (G_ham:ℝ) ≤ R^D ∧
    (q_work : ℝ) ≤ 100 * ((a_C : ℝ) + q_M + counterBits (2*j_t+1) +
       paperLog (max 2 ((M:ℝ)*X*q/(ξ/4)))) ∧
    ((L * (G_slot + q_work + 4*k) + L*M*(Nat.clog 2 k + 3 + p_coin) : ℕ) : ℝ) ≤ R^D ∧
    ∀ α δ_C : ℝ, 0 ≤ α → α ≤ 2^87 * (M:ℝ)^2 * (q:ℝ)^2 * (X:ℝ)^4 →
      δ_C ≤ slotCostDelta n K M q X W ξ →
      (L : ℝ) * (ξ_sim + α * (2 * (j_t : ℝ) * δ_C)) +
        2 * (M : ℝ) * (L : ℝ) * (2 : ℝ) ^ (-(p_coin : ℝ)) ≤ ξ / (hashedBTotal n K M q X W : ℝ) := by
  let e := fsk.polyDeg
  let A := 1000 + 1000*e
  let B := 2000 + 2*A
  let D := B*e + B + 5000
  refine ⟨D, ?_⟩
  intro n K M k_q X j_t a_C q_M L k G_C G_E W ξ R hM hkq hX hξ hξ1 hj hL
    hRbig hf hMR hqR hXR hiR hLR hkR hCR hER haR hMR2
  have hR : 2 ≤ R := by linarith
  have hR1 : 1 ≤ R := by linarith
  let q : ℕ := 2 ^ k_q
  let r := hashedRSlot M q X
  let m := hashedMSlot n K M q X W (ξ / 4)
  let pc := hashedPCoin n K M q X W (ξ / 4)
  let x := hashedXiSlot n K M q X W (ξ / 4)
  let T := hashedBTotal n K M q X W
  let P := paperLog (max 2 ((M:ℝ)*X*q/(ξ/4)))
  have hP : 1 ≤ P := paperLog_ge_one _
  have hq : 2 ≤ q := Nat.pow_le_pow_right (n := 2) (i := 1) (by norm_num) hkq
  have hX0 : 0 < X := by have : 1 ≤ M ^ 3 := Nat.one_le_pow 3 M hM; omega
  have hr : 0 < (r:ℝ) := by exact_mod_cast (show 1 ≤ r from le_max_left _ _)
  obtain ⟨hT, _, hT'⟩ := hashedTotalShots_bounds (n:=n) (K:=K) (W:=W) hM hq hX
  have hT0 : 0 < (T:ℝ) := by exact_mod_cast (show 1 ≤ T from hT)
  obtain ⟨⟨hx, _⟩, hr', hm, hlen, hcb, hpc, _, hcoin, _⟩ :=
    hashedSimParams_bounds (n:=n) (K:=K) (W:=W) (ξ_stage:=ξ/4) hM hkq hX (by positivity) (by linarith)
  change 0 < x at hx
  let p := ⌈3 * (r:ℝ) * ((m:ℝ) * (2 * (2:ℝ)^(q_M + 1)) + 2 * (2:ℝ)^h7QLen m) * (1/x)⌉₊ + 1
  obtain ⟨hp, hpR, hpErr⟩ := slotPrec
    (a := 3 * (r:ℝ) * ((m:ℝ) * (2 * (2:ℝ)^(q_M + 1)) + 2 * (2:ℝ)^h7QLen m))
    (by positivity) hx
  let H := 2 * j_t * G_C + G_E +
      (2 * j_t + 1) * (108 * a_C + 31 * counterBits (2 * j_t + 1) + 24) +
      M * (324 * (q_M + 1) + 47) +
      2 * (2 ^ (q_M + 1) * (fsk.gateCount 2 p + 108 * (q_M + 1) + 12))
  let c := ⌈3 * (r:ℝ) * (m:ℝ) * H * (1/x)⌉₊ + 1
  obtain ⟨hc, hcR, hcErr⟩ := slotPrec (a := 3 * (r:ℝ) * (m:ℝ) * H) (by positivity) hx
  refine ⟨p, c, p, rfl, ?_⟩
  intro q' r' m' pc' a_qeq a_ham work G_qeq G_ham err G_slot
  have hqMq : (q_M:ℝ) ≤ R := le_trans (by exact_mod_cast (Nat.lt_two_pow_self (n:=q_M)).le) hMR2
  have hjR : (j_t:ℝ) ≤ R := (Nat.cast_le.mpr hj).trans hXR
  have hclog : (Nat.clog 2 k:ℝ) ≤ R := (Nat.cast_le.mpr
    (Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n:=k)).le)).trans hkR
  have hct : (counterBits (2*j_t+1):ℝ) ≤ R^6 := by
    refine (Nat.cast_le.mpr (Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n:=2*j_t+1+1)).le)).trans ?_
    push_cast
    costpoly hR hRbig
  have hqM' : (2:ℝ)^(q_M+1) ≤ R^2 := by
    rw [pow_succ]
    costpoly hR hRbig
  change (q:ℝ) ≤ R at hqR
  have hPR : P ≤ R^6 := by
    refine (paperLog_le_self_of_ge_one (le_trans one_le_two (le_max_left _ _))).trans (max_le ?_ ?_)
    · costpoly hR hRbig
    · rw [show (M:ℝ)*X*q/(ξ/4) = (M:ℝ)*X*q*4*(1/ξ) by ring]
      costpoly hR hRbig
  have hmR : (m:ℝ) ≤ R^7 := by
    refine hm.trans ?_
    change 66 * P ≤ _
    costpoly hR hRbig
  have hpcR : (pc:ℝ) ≤ R^7 := by
    refine hpc.trans ?_
    change 25 * P ≤ _
    costpoly hR hRbig
  have hlenR : (h7QLen m:ℝ) ≤ R^6 := hlen.trans hPR
  have hcbR : (counterBits m:ℝ) ≤ R^6 := hcb.trans hPR
  have hpowR : (2:ℝ)^h7QLen m ≤ R^10 := by
    have hh : (2:ℝ)^h7QLen m ≤ 2*((m:ℝ)+2) := by exact_mod_cast h7QLen_pow_le m
    refine hh.trans ?_
    costpoly hR hRbig
  have hTR : (T:ℝ) ≤ R^190 := by
    refine hT'.trans ?_
    calc
      _ ≤ R^185 * R^2 * R^3 := by gcongr
      _ = _ := by rw [← pow_add, ← pow_add]
  have hrR : (r:ℝ) ≤ R^97 := by
    refine hr'.trans ?_
    calc
      _ ≤ R^89 * R^2 * R^2 * R^4 := by gcongr
      _ = _ := by rw [← pow_add, ← pow_add, ← pow_add]
  have hxR : 1/x ≤ R^260 := by
    rw [show 1/x = 3 * (T:ℝ) * ((2:ℝ)^56 * M) * 4 * (1/ξ) by
      change 1 / (ξ/4 / (3*(T:ℝ)*((2:ℝ)^56*M))) = _
      field_simp]
    have h3 : 3 ≤ R := by linarith
    have h4 : 4 ≤ R := by linarith
    calc
      _ ≤ R * R^190 * (R^56 * R) * R * R := by gcongr
      _ = R^250 := by ring
      _ ≤ _ := pow_le_pow_right₀ hR1 (by norm_num)
  have hp' : (p:ℝ) ≤ R^400 := by
    refine hpR.trans ?_
    costpoly hR hRbig
  have hgate {u v t : ℕ} (hu : 1 ≤ u) (hv : v ≤ 3) (ht : (u:ℝ) ≤ R^t) :
      (fsk.gateCount v u:ℝ) ≤ R^(1 + e + t*e) := by
    refine (fsk.gateCount_poly v u hu).trans ?_
    rw [pow_add, pow_add, pow_one, pow_mul]
    have h2 : (2:ℝ)^v ≤ R := le_trans (pow_le_pow_right₀ one_le_two hv) (by linarith)
    have hf0 := fsk.constC_pos
    unfold e
    gcongr
  have hg := hgate hp (show 2 ≤ 3 by norm_num) hp'
  have hH : (H:ℝ) ≤ R^A := by
    unfold H
    push_cast
    unfold A
    costpoly hR hRbig
  have hc' : (c:ℝ) ≤ R^B := by
    refine hcR.trans ?_
    unfold B
    costpoly hR hRbig
  have hgctrl : (ctrlCTGateMaxLen fsk c:ℝ) ≤ R^(1 + e + B*e) := by
    unfold ctrlCTGateMaxLen ctrlLocalGateCount
    rw [Nat.cast_max, Nat.cast_max]
    exact max_le (by push_cast; costpoly hR hRbig)
      (max_le (hgate hc (by norm_num) hc') (hgate hc le_rfl hc'))
  have hah : (a_ham:ℝ) ≤ R^20 := by
    unfold a_ham a_qeq slotHamAncWidth fixProdAncWidth
    push_cast
    costpoly hR hRbig
  have hw : (work:ℝ) ≤ R^30 := by
    change (h7AncCount m a_ham:ℝ) ≤ _
    rw [h7AncCount_formula]
    push_cast
    costpoly hR hRbig
  have hw' : (h7CoreAncCount m a_ham:ℝ) ≤ R^30 :=
    (Nat.cast_le.mpr (show h7CoreAncCount m a_ham ≤ h7AncCount m a_ham by
      unfold h7AncCount; omega)).trans hw
  have hAB : A + e ≤ B := by unfold B A; omega
  have heA : 1 + e + 400*e ≤ A := by unfold A; omega
  have h400 : 400 ≤ D := by unfold D; omega
  have hpD := hp'.trans (pow_le_pow_right₀ hR1 h400)
  refine ⟨hp, hc, hp, hpD, hc'.trans (pow_le_pow_right₀ hR1 (by unfold D; omega)), hpD,
    hmR.trans (pow_le_pow_right₀ hR1 (by omega)), hrR.trans (pow_le_pow_right₀ hR1 (by omega)),
    hH.trans (pow_le_pow_right₀ hR1 (by unfold D; omega)), ?_, ?_, ?_⟩
  · change (h7AncCount m (slotHamAncWidth (fixProdAncWidth (2*j_t+1) a_C) q_M):ℝ) ≤ _
    rw [h7AncCount_formula]
    unfold slotHamAncWidth fixProdAncWidth
    push_cast
    change (h7QLen m:ℝ) ≤ P at hlen
    change (counterBits m:ℝ) ≤ P at hcb
    change _ ≤ 100 * ((a_C:ℝ) + q_M + counterBits (2*j_t+1) + P)
    linarith [Nat.cast_nonneg (α:=ℝ) a_C, Nat.cast_nonneg (α:=ℝ) q_M,
      Nat.cast_nonneg (α:=ℝ) (counterBits (2*j_t+1))]
  · unfold G_slot D
    change (h7CoreAncCount m' a_ham:ℝ) ≤ R^30 at hw'
    generalize ctrlCTGateMaxLen fsk c = ctrl at hgctrl ⊢
    generalize h7CoreAncCount m' a_ham = core at hw' ⊢
    push_cast
    costpoly hR hRbig
  · intro α δ hα0 hα hδ
    have htr : (r:ℝ) * Real.sqrt (16 * (2:ℝ)^(-(m:ℤ))) ≤ x :=
      slotTrunc hr hx (Nat.le_ceil _)
    have herr : err ≤ 3*x := by
      unfold err
      change 3 * (r:ℝ) * ((m:ℝ) * ((H:ℝ) * (2:ℝ)^(-(c:ℝ)) +
        2 * ((2:ℝ)^(q_M+1) * (2:ℝ)^(-(p:ℝ)))) +
        2 * ((2:ℝ)^h7QLen m * (2:ℝ)^(-(p:ℝ)))) +
        (r:ℝ) * Real.sqrt (16 * (2:ℝ)^(-(m:ℤ))) ≤ 3*x
      linarith only [hpErr, hcErr, htr]
    have hδ' : α * (2 * (j_t:ℝ) * δ) ≤ x := by
      let Z := (2:ℝ)^87 * (M:ℝ)^2 * (q:ℝ)^2 * (X:ℝ)^4
      have hZ : 0 < Z := by unfold Z; positivity
      calc
        _ ≤ α * (2 * (j_t:ℝ) * (x / (2 * (X:ℝ) * Z))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδ (by positivity)) hα0
        _ ≤ Z * (2 * (X:ℝ) * (x / (2 * (X:ℝ) * Z))) := by gcongr
        _ = x := by field_simp
    let U := (2:ℝ)^56 * M
    have hU : 0 < U := by unfold U; positivity
    calc
      _ ≤ U * (3*x + x) + 2 * (M:ℝ) * U * (ξ / 4 / (6 * (T:ℝ) * M * U)) := by
        apply add_le_add
        · exact (mul_le_mul_of_nonneg_left (add_le_add herr hδ') (by positivity : 0 ≤ (L:ℝ))).trans (mul_le_mul_of_nonneg_right hL (by positivity))
        · exact mul_le_mul (mul_le_mul_of_nonneg_left hL (by positivity)) hcoin
            (by positivity) (by positivity)
      _ = 5/12 * (ξ / (T:ℝ)) := by
        change U * (3*(ξ/4 / (3*(T:ℝ)*U)) + ξ/4 / (3*(T:ℝ)*U)) + _ = _
        field_simp
        ring
      _ ≤ ξ / (T:ℝ) := mul_le_of_le_one_left (by positivity) (by norm_num)

theorem slotCost_bounds_plus (fsk : FiniteSynthSpec) :
    ∃ D : ℕ, ∀ {n K M k_q X j_t a_C q_M L k G_C G_E : ℕ} {W ξ R : ℝ},
    1 ≤ M → 1 ≤ k_q → 2 ^ 12 * M ^ 3 ≤ X → 0 < ξ → ξ < 1 →
    j_t ≤ X → (L : ℝ) ≤ 2^56 * (M : ℝ) →
    1024 ≤ R → fsk.constC ≤ R → (M : ℝ) ≤ R → ((2 ^ k_q : ℕ) : ℝ) ≤ R →
    (X : ℝ) ≤ R → 1 / ξ ≤ R → (L : ℝ) ≤ R → (k : ℝ) ≤ R →
    (G_C : ℝ) ≤ R → (G_E : ℝ) ≤ R → (a_C : ℝ) ≤ R → (2 : ℝ)^q_M ≤ R →
    ∃ p_sel p_ctrl p_g : ℕ,
    let q : ℕ := 2 ^ k_q
    let r_sim := hashedRSlot M q X
    let m_sim := hashedMSlot n K M q X W (ξ / 4)
    let p_coin := hashedPCoin n K M q X W (ξ / 4)
    let a_qeq := fixProdAncWidth (2 * j_t + 1) a_C
    let a_ham := slotHamAncWidth a_qeq q_M
    let q_work := h7AncCount m_sim a_ham
    let G_qeq := 2 * j_t * G_C + G_E +
      (2 * j_t + 1) * (108 * a_C + 31 * counterBits (2 * j_t + 1) + 24)
    let G_ham := G_qeq + M * (324 * (q_M + 1) + 47) +
      2 * (2 ^ (q_M + 1) * (fsk.gateCount 2 p_sel + 108 * (q_M + 1) + 12))
    let ξ_sim : ℝ :=
      3 * (r_sim : ℝ) *
        ((m_sim : ℝ) * ((G_ham : ℝ) * (2 : ℝ) ^ (-(p_ctrl : ℝ)) +
            2 * ((2 : ℝ) ^ (q_M + 1) * (2 : ℝ) ^ (-(p_sel : ℝ)))) +
          2 * ((2 : ℝ) ^ h7QLen m_sim * (2 : ℝ) ^ (-(p_g : ℝ)))) +
      (r_sim : ℝ) * Real.sqrt (16 * (2 : ℝ) ^ (-(m_sim : ℤ)))
    let G_slot := r_sim * (3 * (m_sim * (G_ham * ctrlCTGateMaxLen fsk p_ctrl + 120 * h7QLen m_sim +
          108 * a_ham + 31 * counterBits m_sim + 28) +
        2 * (2 ^ h7QLen m_sim * (fsk.gateCount 2 p_g + 108 * h7QLen m_sim + 12)) +
        54 * h7QLen m_sim + 8) + 2 * (108 * h7CoreAncCount m_sim a_ham + 16)) + 16 * k
    1 ≤ p_sel ∧ 1 ≤ p_ctrl ∧ 1 ≤ p_g ∧
    (p_sel:ℝ) ≤ R^D ∧ (p_ctrl:ℝ) ≤ R^D ∧ (p_g:ℝ) ≤ R^D ∧
    (m_sim:ℝ) ≤ R^D ∧ (r_sim:ℝ) ≤ R^D ∧ (G_ham:ℝ) ≤ R^D ∧
    (q_work : ℝ) ≤ 100 * ((a_C : ℝ) + q_M + counterBits (2*j_t+1) +
       paperLog (max 2 ((M:ℝ)*X*q/(ξ/4)))) ∧
    ((L * (G_slot + q_work + 4*k) + L*M*(Nat.clog 2 k + 3 + p_coin) : ℕ) : ℝ) ≤ R^D ∧
    ∀ α δ_C : ℝ, 0 ≤ α → α ≤ 2^87 * (M:ℝ)^2 * (q:ℝ)^2 * (X:ℝ)^4 →
      δ_C ≤ slotCostDelta n K M q X W ξ →
      (L : ℝ) * (ξ_sim + α * (2 * (j_t : ℝ) * δ_C)) +
        2 * (M : ℝ) * (L : ℝ) * (2 : ℝ) ^ (-(p_coin : ℝ)) ≤ ξ / (hashedBTotal n K M q X W : ℝ) := by
  obtain ⟨D,hD⟩ := slotCost_bounds_plus_fixed fsk
  refine ⟨D, ?_⟩
  intro n K M k_q X j_t a_C q_M L k G_C G_E W ξ R hM hkq hX hξ hξ1 hj hL
    hRbig hf hMR hqR hXR hiR hLR hkR hCR hER haR hMR2
  obtain ⟨p,c,g,_,h⟩ := hD (n:=n) (K:=K) (W:=W) hM hkq hX hξ hξ1 hj hL hRbig hf
    hMR hqR hXR hiR hLR hkR hCR hER haR hMR2
  exact ⟨p,c,g,h⟩

theorem slotCost_bounds (fsk : FiniteSynthSpec) :
    ∃ D : ℕ, ∀ {n K M k_q X j_t a_C q_M L k G_C G_E : ℕ} {W ξ R : ℝ},
    1 ≤ M → 1 ≤ k_q → 2 ^ 12 * M ^ 3 ≤ X → 0 < ξ → ξ < 1 →
    j_t ≤ X → (L : ℝ) ≤ 2^56 * (M : ℝ) →
    1024 ≤ R → fsk.constC ≤ R → (M : ℝ) ≤ R → ((2 ^ k_q : ℕ) : ℝ) ≤ R →
    (X : ℝ) ≤ R → 1 / ξ ≤ R → (L : ℝ) ≤ R → (k : ℝ) ≤ R →
    (G_C : ℝ) ≤ R → (G_E : ℝ) ≤ R → (a_C : ℝ) ≤ R → (2 : ℝ)^q_M ≤ R →
    ∃ p_sel p_ctrl p_g : ℕ,
    let q : ℕ := 2 ^ k_q
    let r_sim := hashedRSlot M q X
    let m_sim := hashedMSlot n K M q X W (ξ / 4)
    let p_coin := hashedPCoin n K M q X W (ξ / 4)
    let a_qeq := fixProdAncWidth (2 * j_t + 1) a_C
    let a_ham := slotHamAncWidth a_qeq q_M
    let q_work := h7AncCount m_sim a_ham
    let G_qeq := 2 * j_t * G_C + G_E +
      (2 * j_t + 1) * (108 * a_C + 31 * counterBits (2 * j_t + 1) + 24)
    let G_ham := G_qeq + M * (324 * (q_M + 1) + 47) +
      2 * (2 ^ (q_M + 1) * (fsk.gateCount 2 p_sel + 108 * (q_M + 1) + 12))
    let ξ_sim : ℝ :=
      3 * (r_sim : ℝ) *
        ((m_sim : ℝ) * ((G_ham : ℝ) * (2 : ℝ) ^ (-(p_ctrl : ℝ)) +
            2 * ((2 : ℝ) ^ (q_M + 1) * (2 : ℝ) ^ (-(p_sel : ℝ)))) +
          2 * ((2 : ℝ) ^ h7QLen m_sim * (2 : ℝ) ^ (-(p_g : ℝ)))) +
      (r_sim : ℝ) * Real.sqrt (16 * (2 : ℝ) ^ (-(m_sim : ℤ)))
    let G_slot := r_sim * (3 * (m_sim * (G_ham * ctrlCTGateMaxLen fsk p_ctrl + 120 * h7QLen m_sim +
          108 * a_ham + 31 * counterBits m_sim + 28) +
        2 * (2 ^ h7QLen m_sim * (fsk.gateCount 2 p_g + 108 * h7QLen m_sim + 12)) +
        54 * h7QLen m_sim + 8) + 2 * (108 * h7CoreAncCount m_sim a_ham + 16)) + 16 * k
    1 ≤ p_sel ∧ 1 ≤ p_ctrl ∧ 1 ≤ p_g ∧
    (q_work : ℝ) ≤ 100 * ((a_C : ℝ) + q_M + counterBits (2*j_t+1) +
       paperLog (max 2 ((M:ℝ)*X*q/(ξ/4)))) ∧
    ((L * (G_slot + q_work + 4*k) + L*M*(Nat.clog 2 k + 3 + p_coin) : ℕ) : ℝ) ≤ R^D ∧
    ∀ α δ_C : ℝ, 0 ≤ α → α ≤ 2^87 * (M:ℝ)^2 * (q:ℝ)^2 * (X:ℝ)^4 →
      δ_C ≤ slotCostDelta n K M q X W ξ →
      (L : ℝ) * (ξ_sim + α * (2 * (j_t : ℝ) * δ_C)) +
        2 * (M : ℝ) * (L : ℝ) * (2 : ℝ) ^ (-(p_coin : ℝ)) ≤ ξ / (hashedBTotal n K M q X W : ℝ) := by
  obtain ⟨D,hd⟩ := slotCost_bounds_plus fsk
  refine ⟨D, ?_⟩
  intro n K M k_q X j_t a_C q_M L k G_C G_E W ξ R hM hkq hX hξ hξ1 hj hL
    hRbig hf hMR hqR hXR hiR hLR hkR hCR hER haR hMR2
  obtain ⟨p,c,g,hp,hc,hg,_,_,_,_,_,_,hrest⟩ := hd (n:=n) (K:=K) (W:=W)
    hM hkq hX hξ hξ1 hj hL hRbig hf hMR hqR hXR hiR hLR hkR hCR hER haR hMR2
  exact ⟨p,c,g,hp,hc,hg,hrest⟩

end WUP.GeneralTomography
