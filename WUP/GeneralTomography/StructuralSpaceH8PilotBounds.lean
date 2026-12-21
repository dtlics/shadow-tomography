import WUP.GeneralTomography.StructuralSpaceCost

noncomputable section
namespace WUP.GeneralTomography

open BigOperators Matrix WUP.Foundations WUP.BlockEncoding WUP.WeakMeasurement
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
def pilotPrepPrec (r : ℕ) : ℕ := max 1 (Nat.clog 2 (r^450))
def pilotCtrlPrec (r e : ℕ) : ℕ := max 1 (Nat.clog 2 (r^(2000+2*(1000+1000*e))))

private lemma pilotPrec {r : ℕ} {R : ℝ} (hR : 2 ≤ R) (hr : R ≤ r) (hr' : (r:ℝ) ≤ R^2)
    (a : ℕ) :
    let p := max 1 (Nat.clog 2 (r^a))
    1 ≤ p ∧ (p:ℝ) ≤ R^(2*a) ∧ ∀ b ξ : ℝ, 0 < ξ → b * (1/ξ) ≤ R^a →
      b * (2:ℝ)^(-(p:ℝ)) ≤ ξ := by
  intro p
  have hn : 1 ≤ r := by exact_mod_cast (show (1:ℝ) ≤ r by linarith)
  refine ⟨le_max_left _ _,?_,?_⟩
  · have hp : p ≤ r^a := max_le (Nat.one_le_pow _ _ hn)
      (Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n:=r^a)).le)
    rw [pow_mul]
    exact (Nat.cast_le.mpr hp).trans (by push_cast; gcongr)
  · intro b ξ hξ hb
    have hpow : r^a ≤ 2^p := (Nat.le_pow_clog (by decide : 1 < 2) _).trans
      (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
    have h : b/ξ ≤ (2:ℝ)^p := by
      rw [← mul_one_div]
      exact hb.trans ((show R^a ≤ (r:ℝ)^a by gcongr).trans (by exact_mod_cast hpow))
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, mul_inv_le_iff₀ (by positivity), mul_comm ξ]
    exact (div_le_iff₀ hξ).mp h

private lemma pilotAdd {R a b : ℝ} {i j : ℕ} (hR : 2 ≤ R) (ha : a ≤ R^i) (hb : b ≤ R^j) :
    a + b ≤ R^(max i j + 1) := by
  have h1 : 1 ≤ R := by linarith
  rw [pow_succ]
  have hx := ha.trans (pow_le_pow_right₀ h1 (le_max_left i j))
  have hy := hb.trans (pow_le_pow_right₀ h1 (le_max_right i j))
  nlinarith [show 0 ≤ R ^ max i j by positivity]

private lemma pilotMul {R a b : ℝ} {i j : ℕ} (hR : 2 ≤ R) (hb0 : 0 ≤ b)
    (ha : a ≤ R^i) (hb : b ≤ R^j) : a * b ≤ R^(i+j) := by
  rw [pow_add]
  exact mul_le_mul ha hb hb0 (by positivity)

private lemma pilotBase {R a : ℝ} (ha : a ≤ R) : a ≤ R^(1:ℕ) := by simpa

private lemma pilotFinish {R a : ℝ} {i j : ℕ} (hR : 2 ≤ R) (ha : a ≤ R^i) (hij : i ≤ j) :
    a ≤ R^j := ha.trans (pow_le_pow_right₀ (by linarith) hij)

local macro "pilotpoly" h:ident hb:ident : tactic =>
  `(tactic| (apply pilotFinish $h
             · repeat' first
               | assumption
               | apply pilotBase; assumption
               | apply pilotMul $h; positivity
               | apply pilotAdd $h
               | apply pilotBase; linarith only [$hb]
             · omega))

theorem pilotCost_precision_bounds (fsk : FiniteSynthSpec) :
    ∃ D : ℕ, ∀ {n K M k_q X a_C q_M q_D I r : ℕ} {W ξ R : ℝ},
    1 ≤ M → 1 ≤ k_q → 2 ^ 12 * M ^ 3 ≤ X → 0 < ξ →
    4096 ≤ R → fsk.constC ≤ R → (M : ℝ) ≤ R → ((2 ^ k_q : ℕ) : ℝ) ≤ R →
    (X : ℝ) ≤ R → 1 / ξ ≤ R → (n : ℝ) ≤ R → (K : ℝ) ≤ R → (a_C : ℝ) ≤ R →
    (2 : ℝ)^q_M ≤ R →
    ((2 * I + 2 * q_M + 2 ^ q_M * 2 ^ q_D * (108 * (q_M + q_D) + 96) : ℕ) : ℝ) ≤ R →
    R ≤ (r:ℝ) → (r:ℝ) ≤ R^2 →
    let p := pilotPrepPrec r
    let c := pilotCtrlPrec r fsk.polyDeg
    let H := 4096 * (1+k_q)
    let G_C := 2 * I + 2 * q_M + 2 * 0 +
      2 ^ q_M * 2 ^ q_D * (108 * (q_M + q_D) + 120 * 0 + 51) +
      2 * (2 ^ q_M * (fsk.gateCount 2 p + 108 * q_M + 12))
    let δ_C := 2 * ((2:ℝ)^q_M * (2:ℝ)^(-(p:ℝ)))
    1 ≤ p ∧ 1 ≤ c ∧ (p:ℝ) ≤ R^D ∧ (c:ℝ) ≤ R^D ∧ δ_C ≤ slotCostDelta n K M (2^k_q) X W ((ξ / 2) / 2) ∧
    (G_C : ℝ) ≤ R^D ∧ ∀ L : ℕ, L ≤ G_C →
    let G := (X - 1) * (L * max 15 (ctrlLocalGateCount fsk c) + 108 * a_C +
      139 * counterBits (X - 1) + 36)
    let Q := K*n + pilotAncWidth X a_C
    ((H*G : ℕ) : ℝ) ≤ R^D ∧ ((H*Q : ℕ) : ℝ) ≤ R^D ∧
    (H:ℝ) * (((X - 1 : ℕ) : ℝ) * (L : ℝ) * (2 : ℝ) ^ (-(c : ℝ)) +
      (X : ℝ) * ((X - 1 : ℕ) : ℝ) * δ_C) ≤ ξ/2 := by
  let e := fsk.polyDeg
  let A := 1000 + 1000*e
  let B := 2000 + 2*A
  let D := (2*B)*e+2*B+5000
  refine ⟨D, ?_⟩
  intro n K M k_q X a_C q_M q_D I r W ξ R hM hkq hX hξ hRbig hf hMR hqR hXR hiR hnR hKR haR hMR2 hI hr hr' p c
  have hR : 2 ≤ R := by linarith
  let q : ℕ := 2^k_q
  let H := 4096 * (1+k_q)
  let T := hashedBTotal n K M q X W
  let x := slotCostDelta n K M q X W ((ξ/2)/2)
  let y := ξ / (4*(H:ℝ)*X*X)
  have hq : 2 ≤ q := Nat.pow_le_pow_right (n := 2) (by norm_num) hkq
  have hX0 : 0 < X := by have : 1 ≤ M ^ 3 := Nat.one_le_pow 3 M hM; omega
  obtain ⟨hT, _, hT'⟩ := hashedTotalShots_bounds (n:=n) (K:=K) (W:=W) hM hq hX
  have hT0 : 0 < (T:ℝ) := by exact_mod_cast (show 1 ≤ T from hT)
  have hx : 0 < x := by
    unfold x slotCostDelta hashedXiSlot
    change 0 < ξ / 2 / 2 / 4 / (3 * (T:ℝ) * ((2:ℝ)^56*M)) / _
    positivity
  have hH0 : 0 < H := by unfold H; positivity
  have hy : 0 < y := by unfold y; positivity
  obtain ⟨hp,hp',hpE⟩ := pilotPrec hR hr hr' 450
  obtain ⟨hc,hc',hcE⟩ := pilotPrec hR hr hr' B
  change (p:ℝ) ≤ R^900 at hp'
  change (c:ℝ) ≤ R^(2*B) at hc'
  let I' := 2 * I + 2 * q_M + 2 * 0 +
      2 ^ q_M * 2 ^ q_D * (108 * (q_M + q_D) + 120 * 0 + 51)
  let G_C := I' + 2 * (2 ^ q_M * (fsk.gateCount 2 p + 108 * q_M + 12))
  have hkR : (k_q:ℝ) ≤ R := (Nat.cast_le.mpr (Nat.lt_two_pow_self (n:=k_q)).le).trans hqR
  have hqMq : (q_M:ℝ) ≤ R := le_trans (by exact_mod_cast (Nat.lt_two_pow_self (n:=q_M)).le) hMR2
  have hHR : (H:ℝ) ≤ R^5 := by
    unfold H
    push_cast
    pilotpoly hR hRbig
  change (q:ℝ) ≤ R at hqR
  have hTR : (T:ℝ) ≤ R^190 := by
    refine hT'.trans ?_
    calc
      _ ≤ R^185 * R^2 * R^3 := by gcongr
      _ = _ := by rw [← pow_add, ← pow_add]
  have hxR : 1/x ≤ R^400 := by
    have h56 : (2:ℝ)^56 ≤ R^56 := by gcongr
    have h87 : (2:ℝ)^87 ≤ R^87 := by gcongr
    have hM2 : (M:ℝ)^2 ≤ R^2 := by gcongr
    have hq2 : (q:ℝ)^2 ≤ R^2 := by gcongr
    have hX4 : (X:ℝ)^4 ≤ R^4 := by gcongr
    rw [show 1/x = (2*(X:ℝ)*((2:ℝ)^87*(M:ℝ)^2*(q:ℝ)^2*(X:ℝ)^4)) *
        (3 * (T:ℝ) * ((2:ℝ)^56*M)) * 16 * (1/ξ) by
      unfold x slotCostDelta hashedXiSlot
      change 1/(ξ/2/2/4/(3*(T:ℝ)*((2:ℝ)^56*M)) / _) = _
      field_simp; ring]
    pilotpoly hR hRbig
  have hyR : 1/y ≤ R^400 := by
    rw [show 1/y = 4*(H:ℝ)*X*X*(1/ξ) by unfold y; field_simp]
    pilotpoly hR hRbig
  have hxyR : 1/min x y ≤ R^400 := by
    rcases min_choice x y with h|h
    · rwa [h]
    · rwa [h]
  have hpErr := hpE (2*(2:ℝ)^q_M) _ (lt_min hx hy) (by pilotpoly hR hRbig)
  rw [mul_assoc] at hpErr
  have hgate {u v t : ℕ} (hu : 1 ≤ u) (hv : v ≤ 3) (ht : (u:ℝ) ≤ R^t) :
      (fsk.gateCount v u:ℝ) ≤ R^(1 + e + t*e) := by
    refine (fsk.gateCount_poly v u hu).trans ?_
    rw [pow_add, pow_add, pow_one, pow_mul]
    have h2 : (2:ℝ)^v ≤ R := le_trans (pow_le_pow_right₀ one_le_two hv) (by linarith)
    have hf0 := fsk.constC_pos
    unfold e
    gcongr
  have hg := hgate hp (show 2 ≤ 3 by norm_num) hp'
  have hI' : (I':ℝ) ≤ R := by
    refine le_trans (Nat.cast_le.mpr ?_) hI
    unfold I'
    simp only [mul_zero, add_zero]
    gcongr; omega
  have hGC : (G_C:ℝ) ≤ R^A := by
    unfold G_C A
    push_cast
    pilotpoly hR hRbig
  have hcErr : (H:ℝ)*X*G_C*(2:ℝ)^(-(c:ℝ)) ≤ ξ/4 := by
    apply hcE _ _ (by positivity)
    have hi : 1/(ξ/4) ≤ R^3 := by
      rw [show 1/(ξ/4) = 4*(1/ξ) by ring]
      pilotpoly hR hRbig
    unfold B
    pilotpoly hR hRbig
  have hgctrl : ((max 15 (ctrlLocalGateCount fsk c):ℕ):ℝ) ≤ R^(1 + e + (2*B)*e) := by
    unfold ctrlLocalGateCount
    rw [Nat.cast_max,Nat.cast_max]
    exact max_le (by push_cast; pilotpoly hR hRbig)
      (max_le (hgate hc (by norm_num) hc') (hgate hc le_rfl hc'))
  intro H' G' δ
  refine ⟨hp,hc,pilotFinish hR hp' (by unfold D; omega), pilotFinish hR hc' (by unfold D; omega), (le_min_iff.mp hpErr).1,pilotFinish hR hGC (by unfold D B; omega),?_⟩
  intro L hL G Q
  have hLR : (L:ℝ) ≤ R^A := (Nat.cast_le.mpr hL).trans hGC
  have hXm : ((X-1:ℕ):ℝ) ≤ (X:ℝ) := by exact_mod_cast Nat.sub_le X 1
  have hXmR := hXm.trans hXR
  have hcb : (counterBits (X-1):ℝ) ≤ R := by
    unfold counterBits
    rw [Nat.sub_add_cancel hX0]
    exact (Nat.cast_le.mpr (Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n:=X)).le)).trans hXR
  refine ⟨?_,?_,?_⟩
  · change ((H * G : ℕ):ℝ) ≤ _
    unfold G D
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
    have hAB : A ≤ B := by unfold B; omega
    pilotpoly hR hRbig
  · change (↑(H * (K*n + pilotAncWidth X a_C)) : ℝ) ≤ _
    unfold pilotAncWidth D
    push_cast
    pilotpoly hR hRbig
  · have hd : (H:ℝ) * X * X * δ ≤ ξ/4 := by
      have ht := (le_div_iff₀ (by positivity : 0 < 4*(H:ℝ)*X*X)).mp
        (show δ ≤ y from (le_min_iff.mp hpErr).2)
      linarith only [ht]
    change (H:ℝ) * _ ≤ _
    rw [mul_add]
    calc
      _ ≤ (H:ℝ) * X * G_C * (2:ℝ)^(-(c:ℝ)) + (H:ℝ)*X*X*δ := by
        have hL' : (L:ℝ) ≤ G_C := Nat.cast_le.mpr hL
        have hd0 : 0 ≤ δ := by unfold δ; positivity
        simp only [mul_assoc]
        gcongr
      _ ≤ ξ/2 := by linarith only [hcErr, hd]

theorem pilotCost_bounds (fsk : FiniteSynthSpec) :
    ∃ D : ℕ, ∀ {n K M k_q X a_C q_M q_D I : ℕ} {W ξ R : ℝ},
    1 ≤ M → 1 ≤ k_q → 2 ^ 12 * M ^ 3 ≤ X → 0 < ξ →
    4096 ≤ R → fsk.constC ≤ R → (M : ℝ) ≤ R → ((2 ^ k_q : ℕ) : ℝ) ≤ R →
    (X : ℝ) ≤ R → 1 / ξ ≤ R → (n : ℝ) ≤ R → (K : ℝ) ≤ R → (a_C : ℝ) ≤ R →
    (2 : ℝ)^q_M ≤ R →
    ((2 * I + 2 * q_M + 2 ^ q_M * 2 ^ q_D * (108 * (q_M + q_D) + 96) : ℕ) : ℝ) ≤ R →
    ∃ p c : ℕ,
    let H := 4096 * (1+k_q)
    let G_C := 2 * I + 2 * q_M + 2 * 0 +
      2 ^ q_M * 2 ^ q_D * (108 * (q_M + q_D) + 120 * 0 + 51) +
      2 * (2 ^ q_M * (fsk.gateCount 2 p + 108 * q_M + 12))
    let δ_C := 2 * ((2:ℝ)^q_M * (2:ℝ)^(-(p:ℝ)))
    1 ≤ p ∧ 1 ≤ c ∧ δ_C ≤ slotCostDelta n K M (2^k_q) X W ((ξ / 2) / 2) ∧
    (G_C : ℝ) ≤ R^D ∧ ∀ L : ℕ, L ≤ G_C →
    let G := (X - 1) * (L * max 15 (ctrlLocalGateCount fsk c) + 108 * a_C +
      139 * counterBits (X - 1) + 36)
    let Q := K*n + pilotAncWidth X a_C
    ((H*G : ℕ) : ℝ) ≤ R^D ∧ ((H*Q : ℕ) : ℝ) ≤ R^D ∧
    (H:ℝ) * (((X - 1 : ℕ) : ℝ) * (L : ℝ) * (2 : ℝ) ^ (-(c : ℝ)) +
      (X : ℝ) * ((X - 1 : ℕ) : ℝ) * δ_C) ≤ ξ/2 := by
  obtain ⟨D,h⟩ := pilotCost_precision_bounds fsk
  refine ⟨D, ?_⟩
  intro n K M k_q X a_C q_M q_D I W ξ R hM hkq hX hξ hR hf hMR hqR hXR hiR hnR hKR haR hMR2 hI
  have hrr : (⌈R⌉₊:ℝ) ≤ R^2 := by nlinarith [Nat.ceil_lt_add_one (show 0 ≤ R by linarith)]
  obtain ⟨hp,hc,_,_,hrest⟩ := h (r:=⌈R⌉₊) (W:=W) (I:=I) (q_D:=q_D) hM hkq hX hξ hR hf hMR hqR
    hXR hiR hnR hKR haR hMR2 hI (Nat.le_ceil _) hrr
  exact ⟨pilotPrepPrec ⌈R⌉₊,pilotCtrlPrec ⌈R⌉₊ fsk.polyDeg,hp,hc,hrest⟩

end WUP.GeneralTomography



