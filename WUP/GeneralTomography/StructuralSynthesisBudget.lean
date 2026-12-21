import WUP.GeneralTomography.StructuralSynthesisCost

/-! A polynomial compilation budget at an upper bound T for each sampler parameter. -/
noncomputable section
namespace WUP.GeneralTomography.SynthesisWork
open WUP.Foundations WUP.PauliTomography WUP.BlockEncoding
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 8000000
set_option maxRecDepth 5000

def cacheRegs (T : ℕ) := 32*(T+1)^2 + 4*(T+2) + 4
def cacheMem (T : ℕ) := 4*(T+2) + 4
def cacheBits (T : ℕ) := T*T + T + 4
def cacheWidth (T : ℕ) :=
  cacheBits T * cacheRegs T + cacheMem T + T + 2*T*T + (1 + T*(T*T+T)) + 1

def skCap (T : ℕ) :=
  ⌈(skSramOverhead:ℝ)*finiteConstC*(16:ℝ)^finitePolyDeg⌉₊ * T^finitePolyDeg


theorem skCap_le {q p T : ℕ} (hq : q ≤ 4) (hp : 1 ≤ p) (hpT : p ≤ T) :
    structuralSKBitOps q p ≤ skCap T := by
  have hq' : (2:ℝ)^q ≤ 16 :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hq).trans (by norm_num)
  have hC := finiteConstC_pos
  unfold skCap
  rw [← Nat.cast_le (α := ℝ), Nat.cast_mul, Nat.cast_pow]
  refine (structuralSKBitOps_poly q p hp).trans (mul_le_mul ?_ ?_ (by positivity) (by positivity))
  · refine le_trans ?_ (Nat.le_ceil _)
    gcongr
  · gcongr

def unitCap (T : ℕ) :=
  let W := cacheWidth T + 1
  4*(4*W) + (cacheMem T + 1 + W) + W + 16*W^2

lemma unitCap_le (T : ℕ) : NatExpr.unitCost (cacheMem T) (cacheWidth T) ≤ unitCap T := by
  have h : Nat.clog 2 (cacheMem T) ≤ cacheMem T :=
    (Nat.clog_le_iff_le_pow one_lt_two).mpr Nat.lt_two_pow_self.le
  simp only [unitCap, NatExpr.unitCost, sramAluCost, sramWordWidth, sramMemOpCost, sramMulCost, sramAddrWidth]
  gcongr <;> omega

def prepCap (T : ℕ) :=
  2*(T+2) * (128 * 300 * ((2*(T+48)+16) + (1 + T*(T*T+T) + T + 2*T*T + 7) + 16)^2 + skCap T)

def budget (T : ℕ) :=
  let D := 2*(T+2)
  let U := unitCap T
  let R := cacheRegs T
  D*((R+1)*U) + (D+T*(2*D+1)+D)*((R+1)*U) +
    D*(2*((2*D+2)*U)) + D*(2*((2*D+2)*U)) +
    (T*T*skCap T + prepCap T + prepCap T + T^2*(128*(100*T+300)*(T+48+26)^2 + skCap T))


lemma prepCap_le {T p q L : ℕ} (hp : 1 ≤ p) (hpT : p ≤ T) (hq : 2^q ≤ 2*(T+2))
    (hL : L ≤ 1 + T*(T*T+T) + T + 2*T*T) :
    prepWorkCap p q L ≤ prepCap T := by
  have hs := skCap_le (by decide : 2 ≤ 4) hp hpT
  have hb : finiteEntryBits 2 p ≤ T+48 := by unfold finiteEntryBits; omega
  have hm : max (2 * finiteEntryBits 2 p + 16) (L+7) ≤
      2*(T+48)+16 + (1 + T*(T*T+T) + T + 2*T*T + 7) := by omega
  unfold prepWorkCap prepCap
  exact Nat.mul_le_mul hq (Nat.add_le_add
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hm _) 2)) hs)


/-- The two scratch words follow the input weights and are reused at every
prefix. The output retains the entire input table. -/
def MassReady {q : ℕ} (R B W base : ℕ) (w : QubitVec q → ℕ) : Prop :=
  ∀ (cs : ℕ → Bool) (st : SRamState (R+1) B W),
    (∀ v, (st.readMemNat (base + qubitVecToNat v)).val = w v) →
    ∀ (k : ℕ) (hk : k < q) (p : QubitVec k),
      let d := base+2^q
      let s₀ := sramFinalState (massProg R B W base d (k+1) hk (Fin.snoc p (0:Qubit))) cs st
      let s₁ := sramFinalState (massProg R B W base (d+1) (k+1) hk (Fin.snoc p (1:Qubit))) cs s₀
      let a := (s₁.readMemNat d).val
      let b := (s₁.readMemNat (d+1)).val
      (if a+b=0 then (1,0) else (a,b)) = branchMasses w k hk p ∧
      ∀ v, (s₁.readMemNat (base + qubitVecToNat v)).val = w v

theorem massReady_of_bounds {q R B W base : ℕ} (w : QubitVec q → ℕ)
    (hL : Nat.log 2 (∑ x, w x) < W) (hB : base + 2^q + 1 < B)
    (hM : B < 2^W) (hR : 2*2^q+1 ≤ R) : MassReady R B W base w := by
  intro cs st h k hk p d s₀ s₁ a b
  have hd : d+1 < B := hB
  have h₀ := (massProg_spec base d (k+1) hk (Fin.snoc p (0:Qubit)) w hL
    (by omega) (by omega) hM hR cs st h).2.2
  have keep₀ (v : QubitVec q) : (s₀.readMemNat (base + qubitVecToNat v)).val = w v := by
    have hv : base + qubitVecToNat v < d := Nat.add_lt_add_left (qubitVecToNat_lt _) _
    exact (h₀ _ (by omega)).trans ((ite_eq_right hv.ne).trans (h v))
  have h₁ := (massProg_spec base (d+1) (k+1) hk (Fin.snoc p (1:Qubit)) w hL
    (by omega) hd hM hR cs s₀ keep₀).2.2
  have ha : a = prefixMass w (k+1) hk (Fin.snoc p (0:Qubit)) :=
    (h₁ d (by omega)).trans ((ite_eq_right (by omega)).trans ((h₀ d (by omega)).trans (ite_eq_left rfl)))
  have hb : b = prefixMass w (k+1) hk (Fin.snoc p (1:Qubit)) :=
    (h₁ _ hd).trans (ite_eq_left rfl)
  refine ⟨by rw [ha,hb]; rfl, ?_⟩
  intro v
  have hv : base + qubitVecToNat v < d := Nat.add_lt_add_left (qubitVecToNat_lt _) _
  exact (h₁ _ (by omega)).trans ((ite_eq_right (by omega)).trans (keep₀ v))

def CacheReady (T J r m q u c : ℕ) : Prop :=
  MassReady (cacheRegs T) (cacheMem T) (cacheWidth T) 2 (taylorPrepWeight m (2^q) (J*r)) ∧
  MassReady (cacheRegs T) (cacheMem T) (cacheWidth T) 0 (fejerPrepWeight u c q)

lemma cacheBudget {M a n S : ℕ} (T p J r m q u c : ℕ)
    (C : Fin M → LocalGateCircuitDesc a n S)
    (hp : 1 ≤ p) (hJ : 0 < J) (hr : 0 < r) (hm : 0 < u) (hc : 0 < c)
    (hD : c*u ≤ 2^q) (hle : |(-((2^q:ℕ):ℝ) / J) / r| ≤ 1/2)
    (hM : M ≤ T) (hS : S ≤ T) (hJT : J ≤ T) (hrT : r ≤ T)
    (hDT : 2^q ≤ T) (hmT : m ≤ T) (hpT : p ≤ T) (hcT : c ≤ T) (hqT : q ≤ T) :
    cacheCost (cacheRegs T) (cacheMem T) (cacheWidth T) p J r m q u c C ≤ budget T ∧
    CacheReady T J r m q u c := by
  have hm' := h7QLen_pow_le m
  have hD' : 2^h7QLen m ≤ 2*(T+2) := by omega
  have hD'' : 2^q ≤ 2*(T+2) := by omega
  have hR : taylorPrepRegs m ≤ cacheRegs T := by
    unfold taylorPrepRegs cacheRegs
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hmT 1) 2)).trans (by omega)
  have hR' : 3 ≤ cacheRegs T := by unfold cacheRegs; omega
  have hB : 2 + 2^h7QLen m ≤ cacheMem T := by unfold cacheMem; omega
  have hB' : 2*2^q+1 ≤ cacheMem T := by unfold cacheMem; omega

  have hW : cacheBits T * taylorPrepRegs m ≤ cacheWidth T :=
    (Nat.mul_le_mul_left _ hR).trans (by unfold cacheWidth; omega)
  have hW' : 2*c*q < cacheWidth T := by
    have h : 2*c*q ≤ 2*T*T := by gcongr
    unfold cacheWidth
    omega
  have hT2 : J*r ≤ T*T := Nat.mul_le_mul hJT hrT
  have hb : cacheBits T < 2^cacheBits T := Nat.lt_two_pow_self
  have hcl (v : ℕ) : Nat.clog 2 v ≤ v := (Nat.clog_le_iff_le_pow one_lt_two).mpr Nat.lt_two_pow_self.le
  have hT : 1 + m * (Nat.clog 2 (J*r) + Nat.clog 2 m) ≤ 1 + T*(T*T+T) := by
    exact Nat.add_le_add_left (Nat.mul_le_mul hmT
      (Nat.add_le_add ((hcl _).trans hT2) ((hcl _).trans hmT))) _
  have hF : q+2*c*q ≤ T+2*T*T := by gcongr
  constructor
  case right =>
    have hx : |(-((2^q:ℕ):ℝ) / J) / r| = ((2^q:ℕ):ℝ) / ((J*r:ℕ):ℝ) := by
      rw [neg_div, neg_div, abs_neg, abs_of_pos (by positivity), div_div, Nat.cast_mul]
    obtain ⟨_, _, _, ht⟩ := taylorPrepWeight_spec m (2^q) (J*r) (by positivity) hx hle
    obtain ⟨_, _, _, hf⟩ := fejerPrepWeight_spec hm hc hD
    have hmem : cacheMem T < 2^cacheWidth T :=
      lt_of_le_of_lt (by unfold cacheWidth; omega) Nat.lt_two_pow_self
    exact ⟨massReady_of_bounds _ ((ht.trans hT).trans_lt (by unfold cacheWidth; omega))
        (by unfold cacheMem; omega) hmem (by unfold cacheRegs; omega),
      massReady_of_bounds _ ((hf.trans hF).trans_lt (by unfold cacheWidth; omega))
        (by unfold cacheMem; omega) hmem (by unfold cacheRegs; omega)⟩
  refine (cacheCost_le (cacheRegs T) (cacheMem T) (cacheWidth T) p J r m q u c C
    hp hJ hr hm hc hD hle (b := cacheBits T) (by unfold cacheBits; omega)
    (lt_of_le_of_lt (by unfold cacheBits; omega) hb)
    (lt_of_le_of_lt (by unfold cacheBits; omega) hb)
    (lt_of_le_of_lt (by unfold cacheBits; omega) hb) hR hR' hB hB' hW hW').trans ?_
  have ht := prepCap_le hp hpT hD' (hT.trans (by omega))
  have hf := prepCap_le hp hpT hD'' (hF.trans (by omega))
  have hs := max_le (skCap_le (by decide : 3 ≤ 4) hp hpT) (skCap_le (by decide : 4 ≤ 4) hp hpT)
  have hv := skCap_le (by decide : 2 ≤ 4) hp hpT
  have hu := unitCap_le T
  have he : finiteEntryBits 2 p ≤ T+48 := by unfold finiteEntryBits; omega
  dsimp only [budget]
  gcongr


private lemma budgetLog {B : ℝ} (hB : 2 ≤ B) :
    paperLog B ≤ 2 * B := by
  unfold paperLog
  refine max_le (by linarith) ?_
  rw [Real.logb]
  have hlogB : Real.log B ≤ B - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_pos : (0 : ℝ) < Real.log 2 := by linarith
  rw [div_le_iff₀ hlog2_pos]
  nlinarith

theorem lem_finite_indexed_projective_phase_work {M a n S : ℕ} {ε : ℝ}
    (kExp xExp : ℕ) (hM : 1 ≤ M) (haS : a ≤ S) (hS : 1 ≤ S)
    (hk1 : 1 ≤ kExp) (hx1 : 1 ≤ xExp) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (hK_poly : ((2 ^ kExp : ℕ) : ℝ) ≤ ((M : ℝ) / ε) ^ (29 : ℕ))
    (hX_poly : ((2 ^ xExp : ℕ) : ℝ) ≤ ((M : ℝ) / ε) ^ (29 : ℕ))
    (C : Fin M → LocalGateCircuitDesc a n S)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO_norm : ∀ i, ‖(O i).mat‖ ≤ 1)
    (hO_zb : ∀ i, zeroBlock (evalLocalCircuit (C i)) = (O i).mat) :
    let q_M : ℕ := Nat.clog 2 M
    let _hqM : M ≤ 2 ^ q_M := Nat.le_pow_clog (by norm_num) M
    let q_J : ℕ := kExp / 2
    let q_b : ℕ := kExp - kExp / 2
    let J : ℕ := 2 ^ q_J
    let K : ℕ := J * 2 ^ q_b
    let X : ℕ := 2 ^ xExp
    let c_win : ℕ := 1 + xExp
    let m_win : ℕ := 2 ^ Nat.clog 2 ⌈64 * Real.sqrt (K : ℝ)⌉₊
    let q_D : ℕ := Nat.clog 2 (c_win * m_win)
    let D : ℕ := 2 ^ q_D
    let r_g : ℕ := max 1 ⌈2 * ((D : ℝ) / (J : ℝ))⌉₊
    let m_tay : ℕ := ⌈2 * Real.logb 2 (16 * (J : ℝ) * (r_g : ℝ) * (X : ℝ))⌉₊
    let p_g : ℕ := max 1 ⌈Real.logb 2 (4 * (X : ℝ) *
      (((q_D ^ 2 + D : ℕ) : ℝ) +
        3 * (J : ℝ) * (r_g : ℝ) * ((m_tay : ℝ) * ((M : ℝ) * (S : ℝ)) + 4 * ((m_tay : ℝ) + 2))))⌉₊
    let B := max 2 ((M:ℝ) * ((n+1:ℕ):ℝ) * S / ε)
    let T := 1000 * ⌈B⌉₊ ^ 45
    cacheCost (cacheRegs T) (cacheMem T) (cacheWidth T) p_g J r_g m_tay q_D m_win c_win C ≤ budget T ∧
    CacheReady T J r_g m_tay q_D m_win c_win := by
  intro q_M _hqM q_J q_b J K X c_win m_win q_D D r_g m_tay p_g B T
  obtain ⟨hM',hS',hJ',hD',hr',hm',hp',hc',hq'⟩ :=
    (finiteRateCore unconditionalFiniteSynthSpec rfl kExp xExp hM haS hS hk1 hx1 hε0 hε1
      hMeps2 hK_poly hX_poly C O hO_norm hO_zb).1
  have hJ_pos : 0 < J := Nat.pow_pos Nat.zero_lt_two
  have hm_win_pos : 0 < m_win := Nat.pow_pos Nat.zero_lt_two
  have hc_win_pos : 0 < c_win := by dsimp only [c_win]; omega
  have hD_win : c_win * m_win ≤ D := Nat.le_pow_clog (by norm_num) _
  have hr_g1 : 1 ≤ r_g := le_max_left 1 _
  have hp_g1 : 1 ≤ p_g := le_max_left 1 _
  have hJ_posR : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr hJ_pos
  have hr_posR : (0 : ℝ) < (r_g : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx_step : |(-((2 ^ q_D : ℕ) : ℝ) / (J : ℝ)) / (r_g : ℝ)| ≤ 1 / 2 := by
    have hceil : 2 * ((D : ℝ) / (J : ℝ)) ≤ (⌈2 * ((D : ℝ) / (J : ℝ))⌉₊ : ℝ) := Nat.le_ceil _
    have hrmax : (⌈2 * ((D : ℝ) / (J : ℝ))⌉₊ : ℝ) ≤ (r_g : ℝ) := by exact_mod_cast le_max_right 1 _
    rw [abs_div, neg_div, abs_neg, abs_of_pos (by positivity : 0 < ((2 ^ q_D : ℕ) : ℝ) / (J : ℝ)),
      abs_of_pos hr_posR, div_le_iff₀ hr_posR]
    dsimp only [D] at hceil; linarith
  have hB2 : 2 ≤ B := le_max_left ..
  have hB1 : 1 ≤ B := by linarith only [hB2]
  have hBT : B^45 ≤ (⌈B⌉₊:ℝ)^45 := pow_le_pow_left₀ (by linarith only [hB1]) (Nat.le_ceil _) _
  have hB : B ≤ B^45 := le_self_pow₀ hB1 (by decide)
  have hJ1 : B^29 ≤ B^45 := pow_le_pow_right₀ hB1 (by decide)
  have hr1 : B^17 ≤ B^45 := pow_le_pow_right₀ hB1 (by decide)
  have hT : (T:ℝ) = 1000*(⌈B⌉₊:ℝ)^45 := by unfold T; push_cast; rfl
  have hlog := budgetLog hB2
  refine cacheBudget T p_g J r_g m_tay q_D m_win c_win C hp_g1 hJ_pos hr_g1 hm_win_pos
    hc_win_pos hD_win hx_step ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals apply (Nat.cast_le (α:=ℝ)).mp
  · linarith only [hM',hT,hBT,hB,hB2,hJ1,hr1,hlog]
  · linarith only [hS',hT,hBT,hB,hB2,hJ1,hr1,hlog]
  · linarith only [hJ',hT,hBT,hB,hB2,hJ1,hr1,hlog]
  · linarith only [hr',hT,hBT,hB,hB2,hJ1,hr1,hlog]
  · linarith only [hD',hT,hBT,hB,hB2,hJ1,hr1,hlog]
  · linarith only [hm',hT,hBT,hB,hB2,hJ1,hr1,hlog]
  · linarith only [hp',hT,hBT,hB,hB2,hJ1,hr1,hlog]
  · linarith only [hc',hT,hBT,hB,hB2,hJ1,hr1,hlog]
  · linarith only [hq',hT,hBT,hB,hB2,hJ1,hr1,hlog]


set_option maxHeartbeats 500000

def budgetArg (M n S : ℕ) (ε : ℝ) :=
  1000 * ⌈max 2 ((M:ℝ) * ((n+1:ℕ):ℝ) * S / ε)⌉₊ ^ 45

def withLevelParams {α : Type} {ε : ℝ} (M S k_q : ℕ) (j : Fin (peelingLevels ε))
    (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → α) : α :=
    let l : ℕ := peelingLevels ε - 1 - j.val
    let kExp : ℕ := peelingKExp M k_q j.val l
    let xExp : ℕ := peelingAExp M l
    let _q_M : ℕ := Nat.clog 2 M
    have _hqM : M ≤ 2 ^ _q_M := Nat.le_pow_clog (by norm_num) M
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
    f p_g J_g r_g m_tay q_D m_win c_win

def levelCacheCost {M a n S : ℕ} {ε : ℝ} (C : Fin M → LocalGateCircuitDesc a n S)
    (k_q : ℕ) (j : Fin (peelingLevels ε)) : ℕ :=
  let T := budgetArg M n S ε
  withLevelParams M S k_q j fun p J r m q u c =>
    cacheCost (cacheRegs T) (cacheMem T) (cacheWidth T) p J r m q u c C

def LevelCacheReady {ε : ℝ} (M n S k_q : ℕ) (j : Fin (peelingLevels ε)) : Prop :=
  withLevelParams M S k_q j fun _ J r m q u c =>
    CacheReady (budgetArg M n S ε) J r m q u c

/-- Constituent synthesis costs and reusable prefix tables at one level. -/
theorem levelCache_le {n M a S k_q : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (haS : a ≤ S) (hS : 1 ≤ S)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (hkq : 1 ≤ k_q) (hkq_le : 2 ^ k_q ≤ max 2 M)
    (C : Fin M → LocalGateCircuitDesc a n S)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO_norm : ∀ i, ‖(O i).mat‖ ≤ 1)
    (hO_zb : ∀ i, zeroBlock (evalLocalCircuit (C i)) = (O i).mat)
    (j : Fin (peelingLevels ε)) :
    levelCacheCost C k_q j ≤ budget (budgetArg M n S ε) ∧ LevelCacheReady M n S k_q j := by
  let l : ℕ := peelingLevels ε - 1 - j.val
  let kExp : ℕ := peelingKExp M k_q j.val l
  let xExp : ℕ := peelingAExp M l
  have hk1 : 1 ≤ kExp := le_max_left _ _
  have hx1 : 1 ≤ xExp := by dsimp only [xExp, peelingAExp]; omega
  have hpoly := peeling_polyK_bounds hM hε0 hε1 hMeps2 j.isLt hkq (kq_le_peelingAExp hkq_le l)
  exact lem_finite_indexed_projective_phase_work kExp xExp hM haS hS hk1 hx1
    hε0 hε1 hMeps2 hpoly.1 hpoly.2 C O hO_norm hO_zb

/-- Total cost of constructing the sampler constituents once per level. -/
theorem sum_levelCache_le {n M a S k_q : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (haS : a ≤ S) (hS : 1 ≤ S)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (hkq : 1 ≤ k_q) (hkq_le : 2 ^ k_q ≤ max 2 M)
    (C : Fin M → LocalGateCircuitDesc a n S)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO_norm : ∀ i, ‖(O i).mat‖ ≤ 1)
    (hO_zb : ∀ i, zeroBlock (evalLocalCircuit (C i)) = (O i).mat) :
    (∑ j : Fin (peelingLevels ε), levelCacheCost C k_q j) ≤
      peelingLevels ε * budget (budgetArg M n S ε) := by
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using (Finset.sum_le_sum (s := Finset.univ)
    (fun (j : Fin (peelingLevels ε)) _ =>
      (levelCache_le hM haS hS hε0 hε1 hMeps2 hkq hkq_le C O hO_norm hO_zb j).1))

end WUP.GeneralTomography.SynthesisWork
