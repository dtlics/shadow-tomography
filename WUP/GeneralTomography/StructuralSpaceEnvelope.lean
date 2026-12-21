import WUP.GeneralTomography.StructuralFreshSampler
import WUP.GeneralTomography.StructuralSpaceH8Core
import WUP.GeneralTomography.CompiledMain
noncomputable section
namespace WUP.GeneralTomography
open BigOperators Matrix WUP.Foundations WUP.WeakMeasurement WUP.BlockEncoding
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
private lemma envAdd {R a b : ℝ} {i j : ℕ} (hR : 2 ≤ R) (ha : a ≤ R^i) (hb : b ≤ R^j) :
    a + b ≤ R^(max i j + 1) := by
  have h1 : 1 ≤ R := by linarith
  rw [pow_succ]
  have hx := ha.trans (pow_le_pow_right₀ h1 (le_max_left i j))
  have hy := hb.trans (pow_le_pow_right₀ h1 (le_max_right i j))
  nlinarith [show 0 ≤ R ^ max i j by positivity]

private lemma envMul {R a b : ℝ} {i j : ℕ} (hR : 2 ≤ R) (hb0 : 0 ≤ b)
    (ha : a ≤ R^i) (hb : b ≤ R^j) : a * b ≤ R^(i+j) := by
  rw [pow_add]
  exact mul_le_mul ha hb hb0 (by positivity)

private lemma envBase {R a : ℝ} (ha : a ≤ R) : a ≤ R^(1:ℕ) := by simpa

private lemma envFinish {R a : ℝ} {i j : ℕ} (hR : 2 ≤ R) (ha : a ≤ R^i) (hij : i ≤ j) :
    a ≤ R^j := ha.trans (pow_le_pow_right₀ (by linarith) hij)

local macro "envpoly" h:ident hb:ident : tactic =>
  `(tactic| (apply envFinish $h
             · repeat' first
               | assumption
               | apply envBase; assumption
               | apply envMul $h; positivity
               | apply envAdd $h
               | apply envBase; linarith only [$hb]
             · omega))



def spaceBase (fsk : FiniteSynthSpec) : ℝ := max ((2 : ℝ)^200) fsk.constC
def spaceDeg (fsk : FiniteSynthSpec) : ℕ := 1000 + 3 * fsk.polyDeg
lemma spaceBase_big (fsk : FiniteSynthSpec) : (2:ℝ)^200 ≤ spaceBase fsk := le_max_left _ _


lemma space_meps {n M S : ℕ} {ε : ℝ} (hM : 1 ≤ M) (hS : 1 ≤ S)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let P := ((n:ℝ)+1)*M*S/ε
    (M:ℝ)/ε ≤ P ∧ (M:ℝ) ≤ P ∧ (n:ℝ)+1 ≤ P ∧ (S:ℝ) ≤ P := by
  intro P
  have hm : 1 ≤ (M:ℝ) := by exact_mod_cast hM
  have hs : 1 ≤ (S:ℝ) := by exact_mod_cast hS
  have hn : 1 ≤ (n:ℝ)+1 := by simp
  have h : ((n:ℝ)+1)*M*S ≤ P := (le_div_iff₀ hε0).mpr (mul_le_of_le_one_right (by positivity) hε1)
  have hu := (le_mul_of_one_le_right (show 0 ≤ ((n:ℝ)+1)*M by positivity) hs).trans h
  have hx : (M:ℝ) ≤ ((n:ℝ)+1)*M := le_mul_of_one_le_left (by positivity) hn
  exact ⟨div_le_div_of_nonneg_right (hx.trans (le_mul_of_one_le_right (by positivity) hs)) hε0.le,
    hx.trans hu,(le_mul_of_one_le_right (by positivity) hm).trans hu,
    (le_mul_of_one_le_left (by positivity) (hm.trans hx)).trans h⟩

lemma spaceStageCount {M k_q : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M:ℝ)/ε)
    (hkq : 1 ≤ k_q) (hkq_le : 2^k_q ≤ max 2 M)
    (j : Fin (peelingLevels ε)) :
    (peelingStages M k_q (peelingLevels ε - 1 - j.val) : ℝ) ≤ 36 * ((M:ℝ)/ε) := by
  have h := (peelingStages_bounds hkq (kq_le_peelingAExp hkq_le (peelingLevels ε - 1 - j.val))).2.2.1
  have hk : 1 ≤ (k_q:ℝ) := by exact_mod_cast hkq
  have h' := h.trans (div_le_self (by positivity) hk)
  linarith [peelingAExp_le_18_paperLog_Meps hM hε0 hε1 hMeps2 j,
    paperLog_le_self_of_ge_one (show 1 ≤ (M:ℝ)/ε by linarith)]

theorem spaceEnvelope {n M a S k_q : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (hS : 1 ≤ S)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M:ℝ)/ε)
    (hkq : 1 ≤ k_q) (hkq_le : 2^k_q ≤ max 2 M)
    {fsk : FiniteSynthSpec} {C : Fin M → LocalGateCircuitDesc a n S}
    {O : Fin M → HermitianMat (QubitVec n) ℂ}
    (j : Fin (peelingLevels ε))
    (r : FreshLevelSampler (ε:=ε) fsk C O k_q j.val (peelingLevels ε - 1 - j.val)) :
    let l := peelingLevels ε - 1 - j.val
    let X := peelingX M l
    let K := peelingK M k_q j.val l
    let q : ℕ := 2^k_q
    let ξ := stageTVBudget M k_q ε j
    let a_C := lcuAncWidth r.base.w_anc r.base.q_M r.base.q_D 0
    let P := ((n:ℝ)+1)*M*S/ε
    let R := (spaceBase fsk * P)^spaceDeg fsk
    (2:ℝ)^200 ≤ R ∧ fsk.constC ≤ R ∧ (M:ℝ) ≤ R ∧ (q:ℝ) ≤ R ∧ (X:ℝ) ≤ R ∧
    1/ξ ≤ R ∧ (n:ℝ) ≤ R ∧ (K:ℝ) ≤ R ∧ (a_C:ℝ) ≤ R ∧
    (2:ℝ)^r.base.q_M ≤ R ∧
    ((2 * r.base.w_idx.length + 2 * r.base.q_M + 2 ^ r.base.q_M * 2 ^ r.base.q_D *
      (108 * (r.base.q_M + r.base.q_D) + 96) : ℕ) : ℝ) ≤ R ∧ ξ < 1 := by
  intro l X K q ξ a_C P R
  let A := spaceBase fsk * P
  obtain ⟨hm, hM', hn', hs'⟩ := space_meps (n:=n) hM hS hε0 hε1
  have hp : 2 ≤ P := hMeps2.trans hm
  have hb := spaceBase_big fsk
  have hPA : P ≤ A := le_mul_of_one_le_left (by linarith) (by linarith)
  have hba : spaceBase fsk ≤ A := le_mul_of_one_le_right (by linarith) (by linarith)
  have hbig := hb.trans hba
  have hA : 2 ≤ A := by linarith only [hbig]
  have h1 : 1 ≤ A := by linarith
  have hM1 : (M:ℝ) ≤ A := hM'.trans hPA
  have hn1 : (n:ℝ) ≤ A := (show (n:ℝ) ≤ (n:ℝ)+1 by linarith).trans (hn'.trans hPA)
  have hs1 : (S:ℝ) ≤ A := hs'.trans hPA
  have hq1 : (q:ℝ) ≤ A := by
    have : (q:ℝ) ≤ max 2 (M:ℝ) := by exact_mod_cast hkq_le
    exact this.trans (max_le hA hM1)
  have hkm := peeling_polyK_bounds hM hε0 hε1 hMeps2 j.isLt hkq (kq_le_peelingAExp hkq_le l)
  have hK : (K:ℝ) ≤ A ^ (29:ℕ) := hkm.1.trans (pow_le_pow_left₀ (by positivity) (hm.trans hPA) _)
  have hX : (X:ℝ) ≤ A ^ (29:ℕ) := hkm.2.trans (pow_le_pow_left₀ (by positivity) (hm.trans hPA) _)
  have hPL : paperLog ((M:ℝ)/ε) ≤ A :=
    (paperLog_le_self_of_ge_one (by linarith only [hMeps2])).trans (hm.trans hPA)
  have hJ := (peelingLevels_le_four_paperLog hM hε0 hε1 hMeps2).trans
    (mul_le_mul_of_nonneg_left hPL (by norm_num))
  have ht := (spaceStageCount hM hε0 hε1 hMeps2 hkq hkq_le j).trans
    (mul_le_mul_of_nonneg_left (hm.trans hPA) (by norm_num))
  have hI := r.hgate_coh
  have hf : max 1 fsk.constC ≤ A := max_le h1 ((le_max_right _ _).trans hba)
  have hlog : paperLog (max 2 ((M:ℝ)*((n+1:ℕ):ℝ)*S/ε)) ≤ A := by
    rw [show ((n+1:ℕ):ℝ) = (n:ℝ)+1 by push_cast; rfl, mul_comm (M:ℝ), max_eq_right hp]
    exact (paperLog_le_self_of_ge_one (by linarith only [hp])).trans hPA
  have hlogP := pow_le_pow_left₀ ((paperLog_ge_one _).trans' zero_le_one) hlog (fsk.polyDeg+3)
  have hsP := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1520) (by linarith only [hbig] : (1520:ℝ) ≤ A) fsk.polyDeg
  have hsK : Real.sqrt (K:ℝ) ≤ A ^ (29:ℕ) := by
    have hk : 1 ≤ (K:ℝ) := by exact_mod_cast (show 1 ≤ K from Nat.one_le_pow _ _ (by norm_num))
    exact (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩).trans hK
  let I := 2 * r.base.w_idx.length + 2 * r.base.q_M + 2 ^ r.base.q_M * 2 ^ r.base.q_D *
      (108 * (r.base.q_M + r.base.q_D) + 96)
  have hI' : (I:ℝ) ≤ A ^ (100 + 3 * fsk.polyDeg) := by
    have hpl : 0 ≤ paperLog (max 2 ((M:ℝ)*((n+1:ℕ):ℝ)*S/ε)) :=
      (paperLog_ge_one _).trans' zero_le_one
    refine hI.trans ?_
    envpoly hA hbig
  have hqm : (2:ℝ)^r.base.q_M ≤ 2 * (M:ℝ) := by
    rw [r.base.hqM_eq]; exact_mod_cast pow_clog_two_le_two_mul hM
  have hanc : (a_C:ℝ) ≤ 75 * ((S:ℝ)+450*A) + 10*(I:ℝ)+10 := by
    have ha := r.base.haux_actual
    have hi : (r.base.q_D:ℝ)+r.base.q_M ≤ (I:ℝ) := by
      have hle : 1 ≤ 2 ^ r.base.q_M * 2 ^ r.base.q_D := Nat.one_le_iff_ne_zero.mpr (by positivity)
      have h := le_mul_of_one_le_left (show 0 ≤ 108 * (r.base.q_M+r.base.q_D) + (96:ℕ) by omega) hle
      exact_mod_cast (show r.base.q_D+r.base.q_M ≤ I by unfold I; omega)
    unfold a_C lcuAncWidth effExtraWidth
    push_cast
    linarith
  have haa : A ≤ A := le_rfl
  have hAR : A ≤ R := le_self_pow₀ h1 (by unfold spaceDeg; omega)
  refine ⟨hbig.trans hAR, (le_max_right _ _).trans (hba.trans hAR), hM1.trans hAR, hq1.trans hAR,
    hX.trans (pow_le_pow_right₀ h1 (by unfold spaceDeg; omega)), ?_, hn1.trans hAR,
    hK.trans (pow_le_pow_right₀ h1 (by unfold spaceDeg; omega)), ?_, ?_,
    hI'.trans (pow_le_pow_right₀ h1 (by unfold spaceDeg; omega)), ?_⟩
  · unfold ξ stageTVBudget R spaceDeg
    rw [one_div_one_div]
    have hJ' : (peelingLevels ε:ℝ) ≤ A^2 := by nlinarith
    have ht' : (peelingStages M k_q (peelingLevels ε - 1 - j.val):ℝ) ≤ A^2 := by nlinarith
    have hm' := pow_le_pow_left₀ (by positivity) hM1 2
    envpoly hA hbig
  · clear hAR
    refine hanc.trans ?_
    unfold R spaceDeg
    envpoly hA hbig
  · refine hqm.trans ?_
    unfold R spaceDeg
    envpoly hA hbig
  · have hj1 : 1 ≤ (peelingLevels ε:ℝ) := by exact_mod_cast (show 1 ≤ peelingLevels ε by have := j.isLt; omega)
    have hl1 : 1 ≤ (peelingStages M k_q l:ℝ) := by
      exact_mod_cast (peelingStages_bounds hkq (kq_le_peelingAExp hkq_le l)).1
    have hm1 : 1 ≤ (M:ℝ) := by exact_mod_cast hM
    unfold ξ stageTVBudget
    rw [div_lt_iff₀ (by unfold l at hl1; positivity), one_mul]
    have h20 : 1 < 20 * (M:ℝ)^2 := by nlinarith
    exact lt_of_lt_of_le (lt_of_lt_of_le h20 (le_mul_of_one_le_right (by positivity) hj1))
      (le_mul_of_one_le_right (by positivity) hl1)

end WUP.GeneralTomography

