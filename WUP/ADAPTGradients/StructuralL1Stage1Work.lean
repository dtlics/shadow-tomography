import WUP.ADAPTGradients.StructuralL1Calibration
import WUP.ADAPTGradients.StructuralL1Controller

/-! Recycled calibration work for every measurement record, including
controller evaluation, dyadic phase preparation and gate synthesis. -/

namespace WUP.ADAPTGradients
open BigOperators Matrix WUP.Foundations WUP.BlockEncoding WUP.GeneralTomography

noncomputable section

variable {M B_tied w_in : ℕ}

def sL1OracleBits (inp : GradApproxOracleInput M B_tied w_in) : ℕ :=
  inp.oracleBitOps (approxInputLamPrec inp) + M * B_tied * inp.oracleBitOps (approxInputBetaPrec inp)

namespace L1Calibration

def ctrlOps (f : GradFiniteInput M B_tied w_in) (m k : ℕ)
    (runs : Fin (2 * k + 1) → Fin (2 ^ m)) : ℕ :=
  let d := (ramFoldedMedian m k runs).val
  let r := wordToNat (ramLeastOddAmp m d).val
  (ramFoldedMedian m k runs).cost.totalOps + (ramCheckStage1Stop f m d).cost.totalOps +
    (ramLeastOddAmp m d).cost.totalOps +
    (ramComputeClampedScaleAndY f m d (2 * r + 1) (calibTrigPrec m)).cost.totalOps

def ctrlMax (f : GradFiniteInput M B_tied w_in) (m k : ℕ) : ℕ :=
  Finset.univ.sup (ctrlOps f m k)

theorem ctrlOps_le (f : GradFiniteInput M B_tied w_in) (m k : ℕ)
    (runs : Fin (2 * k + 1) → Fin (2 ^ m)) :
    ctrlOps f m k runs ≤ ctrlMax f m k :=
  Finset.le_sup (f := ctrlOps f m k) (Finset.mem_univ runs)

def phaseOps (sk : FiniteSynthSpec) (m p : ℕ) :=
  2 ^ 19 * (sk.entryBits 1 p + m + 25) ^ 3

lemma phaseOps_spec (sk : FiniteSynthSpec) (m p s : ℕ) (hp : 1 ≤ p) (hs : s < m)
    (hist : QubitVec s) :
    feedbackPhasePrepBitOps s (sk.entryBits 1 p) +
      sk.synthSteps 1 p (feedbackPhaseDyadicMat s hist (sk.entryBits 1 p)) ≤
      phaseOps sk m p + sk.bitOps 1 p := by
  apply Nat.add_le_add _ (sCompiledPhase1Word_spec sk s hist p hp).2.1
  apply (feedbackPhasePrepBitOps_le _ _).trans
  unfold phaseOps
  gcongr

end L1Calibration

open L1Calibration

def sL1Stage1Bits (inp : GradApproxOracleInput M B_tied w_in) : ℕ :=
  let f := l1Finite inp
  let m := sL1CalibBits f
  let k := sL1MedReps f
  let p := sL1QftPrec f
  let sk := unconditionalFiniteSynthSpec
  (ramCheckEarlyA f).cost.totalOps + (2 * k + 1) * m * sk.bitOps 1 p +
    (2 * k + 1) * m * phaseOps sk m p + ctrlMax f m k + sL1OracleBits inp

namespace L1Calibration

private lemma synthesis_le (sk : FiniteSynthSpec)
    {n M a_H B_tied w_in : ℕ}
    (inp : GradFiniteInput M B_tied w_in) (hV : inp.Valid)
    {S_base : ℝ} (hS_ge4 : 4 ≤ S_base)
    (hna_S : ((n + a_H : ℕ) : ℝ) ≤ S_base) (hw_S : (w_in : ℝ) ≤ S_base)
    (hM_S : (M : ℝ) ≤ S_base)
    (h1βL_S : 1 + inp.beta * inp.L ≤ S_base) (hδ_S : paperLog (1 / inp.delta) ≤ S_base)
    {m_bits k_med p_qft : ℕ}
    (hm_eq : m_bits = Nat.clog 2 (Nat.ceil (8192 * inp.A)))
    (hk_eq : k_med = Nat.clog 2 (Nat.ceil (4 / inp.delta)))
    (hp_eq : p_qft = max 1 (Nat.clog 2 (Nat.ceil (8 * (((2 * k_med + 1) * m_bits + 1 : ℕ) : ℝ) / inp.delta)))) :
    let st1Gates := (2 * k_med + 1) * (m_bits * (2 + sk.gateCount 1 p_qft) + 12 * (2 ^ m_bits - 1) * (n + a_H + 1))
    let st1Oracles := (2 * k_med + 1) * (2 + 6 * (2 ^ m_bits - 1))
    let st1BitOps := (ramCheckEarlyA inp).cost.totalOps + (2 * k_med + 1) * m_bits * sk.bitOps 1 p_qft
    ((st1Gates + st1Oracles + st1BitOps : ℕ) : ℝ) ≤
      30000000 * (1 + sk.constC) * (12 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3) := by
  intro st1Gates st1Oracles st1BitOps
  have hp1 : 1 ≤ p_qft := by rw [hp_eq]; exact le_max_left _ _
  have hS0 : 0 ≤ S_base := by linarith
  have hS1 : 1 ≤ S_base := by linarith
  have hpar := param_bounds inp hV hS_ge4 hw_S hM_S h1βL_S hδ_S
  have hm_bd : (m_bits : ℝ) ≤ 5 * S_base := hm_eq ▸ hpar.2.2.1
  have hkmed_bd : ((2 * k_med + 1 : ℕ) : ℝ) ≤ 11 * S_base := hk_eq ▸ hpar.2.2.2.1
  have hp_bd : (p_qft : ℝ) ≤ 6 * S_base := by rw [hp_eq, hk_eq, hm_eq]; exact hpar.2.2.2.2.1
  have hA_le2S : inp.A ≤ 2 * S_base := by rw [hV.A_eq]; linarith
  have h2m_bd : ((2 ^ m_bits - 1 : ℕ) : ℝ) ≤ 32770 * S_base := by
    have hle : 2 ^ m_bits ≤ 2 * Nat.ceil (8192 * inp.A) := by
      rw [hm_eq]
      by_cases h1 : Nat.ceil (8192 * inp.A) = 1
      · rw [h1]; norm_num
      · have hpos : 1 ≤ Nat.ceil (8192 * inp.A) := Nat.one_le_iff_ne_zero.mpr
          (Nat.ceil_pos.mpr (by have := hV.A_pos; positivity)).ne'
        have hgt : 1 < Nat.ceil (8192 * inp.A) := by omega
        have hc_pos : 1 ≤ Nat.clog 2 (Nat.ceil (8192 * inp.A)) := Nat.clog_pos (by norm_num) hgt
        have hlt := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) hgt
        rw [Nat.pred_eq_sub_one] at hlt
        have heq : 2 ^ Nat.clog 2 (Nat.ceil (8192 * inp.A)) =
            2 * 2 ^ (Nat.clog 2 (Nat.ceil (8192 * inp.A)) - 1) := by
          rw [← pow_succ']; congr 1; omega
        omega
    have hleR : ((2 ^ m_bits : ℕ) : ℝ) ≤ 2 * (Nat.ceil (8192 * inp.A) : ℝ) := by exact_mod_cast hle
    have hcl : (Nat.ceil (8192 * inp.A) : ℝ) ≤ 8192 * inp.A + 1 := (Nat.ceil_lt_add_one (by have := hV.A_pos; positivity)).le
    have hsub : ((2 ^ m_bits - 1 : ℕ) : ℝ) ≤ ((2 ^ m_bits : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le _ 1
    linarith
  have hsk_g : (sk.gateCount 1 p_qft : ℝ) ≤ sk.constC * (12 : ℝ) ^ sk.polyDeg * S_base ^ sk.polyDeg := by
    have h1 := sk.gateCount_poly 1 p_qft hp1
    have h2 : ((2 ^ (1 : ℕ) : ℝ) ^ sk.polyDeg) * (p_qft : ℝ) ^ sk.polyDeg ≤ (12 : ℝ) ^ sk.polyDeg * S_base ^ sk.polyDeg := by
      rw [pow_one, ← mul_pow, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) sk.polyDeg
    have h3 : sk.constC * ((2 ^ (1 : ℕ) : ℝ) ^ sk.polyDeg) * (p_qft : ℝ) ^ sk.polyDeg ≤
        sk.constC * (12 : ℝ) ^ sk.polyDeg * S_base ^ sk.polyDeg := by
      rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_left h2 sk.constC_pos.le
    exact h1.trans h3
  have hsk_b : (sk.bitOps 1 p_qft : ℝ) ≤ sk.constC * (12 : ℝ) ^ sk.polyDeg * S_base ^ sk.polyDeg := by
    have h1 := sk.bitOps_poly 1 p_qft hp1
    have h2 : ((2 ^ (1 : ℕ) : ℝ) ^ sk.polyDeg) * (p_qft : ℝ) ^ sk.polyDeg ≤ (12 : ℝ) ^ sk.polyDeg * S_base ^ sk.polyDeg := by
      rw [pow_one, ← mul_pow, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) sk.polyDeg
    have h3 : sk.constC * ((2 ^ (1 : ℕ) : ℝ) ^ sk.polyDeg) * (p_qft : ℝ) ^ sk.polyDeg ≤
        sk.constC * (12 : ℝ) ^ sk.polyDeg * S_base ^ sk.polyDeg := by
      rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_left h2 sk.constC_pos.le
    exact h1.trans h3
  have hpow_mono : ∀ d : ℕ, d ≤ sk.polyDeg + 3 →
      S_base ^ d ≤ (12 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3) := fun d hd => by
    have h12 : (1 : ℝ) ≤ (12 : ℝ) ^ sk.polyDeg := one_le_pow₀ (by norm_num)
    have hSp : S_base ^ d ≤ S_base ^ (sk.polyDeg + 3) := pow_le_pow_right₀ hS1 hd
    nlinarith only [h12, hSp, pow_nonneg hS0 (sk.polyDeg + 3)]
  have hS_pow_sk2 : S_base ^ sk.polyDeg * S_base ^ 2 ≤ S_base ^ (sk.polyDeg + 3) := by
    rw [← pow_add]; exact pow_le_pow_right₀ hS1 (by omega)
  have hearly : ((ramCheckEarlyA inp).cost.totalOps : ℝ) ≤ 14700 * S_base ^ 2 := by
    have h1 : ((ramCheckEarlyA inp).cost.totalOps : ℝ) ≤ 300 * (earlyCheckWidth w_in : ℝ) ^ 2 := by
      exact_mod_cast ramCheckEarlyA_totalOps_le inp
    have hW : (earlyCheckWidth w_in : ℝ) ≤ 7 * S_base := by
      unfold earlyCheckWidth; push_cast; linarith
    have hsq : (earlyCheckWidth w_in : ℝ) ^ 2 ≤ (7 * S_base) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hW 2
    nlinarith only [h1, hsq]
  have horac : (st1Oracles : ℝ) ≤ 2200000 * S_base ^ 2 := by
    dsimp only [st1Oracles]
    rw [Nat.cast_mul]
    have hr : ((2 + 6 * (2 ^ m_bits - 1) : ℕ) : ℝ) = 2 + 6 * ((2 ^ m_bits - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat]
    rw [hr]
    have h1 : (2 : ℝ) + 6 * ((2 ^ m_bits - 1 : ℕ) : ℝ) ≤ 200000 * S_base := by linarith
    have h2 : ((2 * k_med + 1 : ℕ) : ℝ) * (2 + 6 * ((2 ^ m_bits - 1 : ℕ) : ℝ)) ≤
        (11 * S_base) * (200000 * S_base) := mul_le_mul hkmed_bd h1 (by positivity) (by positivity)
    linarith only [h2, show (11 * S_base) * (200000 * S_base) = 2200000 * S_base ^ 2 by ring]
  have hgates : (st1Gates : ℝ) ≤
      (9000000 + 55 * sk.constC) * (12 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3) := by
    dsimp only [st1Gates]
    rw [Nat.cast_mul]
    have hr : ((m_bits * (2 + sk.gateCount 1 p_qft) + 12 * (2 ^ m_bits - 1) * (n + a_H + 1) : ℕ) : ℝ) =
        (m_bits : ℝ) * (2 + (sk.gateCount 1 p_qft : ℝ)) +
        12 * ((2 ^ m_bits - 1 : ℕ) : ℝ) * (((n + a_H : ℕ) : ℝ) + 1) := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat,
        Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
    rw [hr]
    have hna1 : ((n + a_H : ℕ) : ℝ) + 1 ≤ 2 * S_base := by linarith
    have ht1 : ((2 * k_med + 1 : ℕ) : ℝ) * ((m_bits : ℝ) * (2 + (sk.gateCount 1 p_qft : ℝ))) ≤
        (110 + 55 * sk.constC) * (12 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3) := by
      have hkm : ((2 * k_med + 1 : ℕ) : ℝ) * (m_bits : ℝ) ≤ 55 * S_base ^ 2 := by
        have h1 := mul_le_mul hkmed_bd hm_bd (Nat.cast_nonneg _) (by positivity)
        linarith only [h1, show 11 * S_base * (5 * S_base) = 55 * S_base ^ 2 by ring]
      have ha : ((2 * k_med + 1 : ℕ) : ℝ) * (m_bits : ℝ) * 2 ≤
          110 * (12 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3) := by
        have hS2 := hpow_mono 2 (by omega)
        linarith only [hkm, hS2]
      have hb : ((2 * k_med + 1 : ℕ) : ℝ) * (m_bits : ℝ) * (sk.gateCount 1 p_qft : ℝ) ≤
          55 * sk.constC * (12 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3) := by
        have hmul := mul_le_mul hkm hsk_g (Nat.cast_nonneg _) (by positivity)
        have hrew : 55 * S_base ^ 2 * (sk.constC * (12 : ℝ) ^ sk.polyDeg * S_base ^ sk.polyDeg) =
            55 * sk.constC * (12 : ℝ) ^ sk.polyDeg * (S_base ^ sk.polyDeg * S_base ^ 2) := by ring
        rw [hrew] at hmul
        exact hmul.trans (mul_le_mul_of_nonneg_left hS_pow_sk2
          (mul_nonneg (mul_nonneg (by norm_num) sk.constC_pos.le) (by positivity)))
      have hrew_t1 : ((2 * k_med + 1 : ℕ) : ℝ) * ((m_bits : ℝ) * (2 + (sk.gateCount 1 p_qft : ℝ))) =
          ((2 * k_med + 1 : ℕ) : ℝ) * (m_bits : ℝ) * 2 +
          ((2 * k_med + 1 : ℕ) : ℝ) * (m_bits : ℝ) * (sk.gateCount 1 p_qft : ℝ) := by ring
      have hrew_r : (110 + 55 * sk.constC) * (12 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3) =
          110 * (12 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3) +
          55 * sk.constC * (12 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3) := by ring
      linarith only [ha, hb, hrew_t1, hrew_r]
    have ht2 : ((2 * k_med + 1 : ℕ) : ℝ) * (12 * ((2 ^ m_bits - 1 : ℕ) : ℝ) * (((n + a_H : ℕ) : ℝ) + 1)) ≤
        8700000 * (12 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3) := by
      have h1 : 12 * ((2 ^ m_bits - 1 : ℕ) : ℝ) * (((n + a_H : ℕ) : ℝ) + 1) ≤
          12 * (32770 * S_base) * (2 * S_base) := by
        have h12 : 12 * ((2 ^ m_bits - 1 : ℕ) : ℝ) ≤ 12 * (32770 * S_base) := by linarith only [h2m_bd]
        exact mul_le_mul h12 hna1 (by positivity) (by positivity)
      have h2 := mul_le_mul hkmed_bd h1 (by positivity) (by positivity)
      have hS3 := hpow_mono 3 (by omega)
      have hS3_nn : 0 ≤ S_base ^ 3 := pow_nonneg hS0 3
      linarith only [h2, hS3, hS3_nn, show 11 * S_base * (12 * (32770 * S_base) * (2 * S_base)) = 8651280 * S_base ^ 3 by ring]
    have hbase_nn : 0 ≤ (12 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3) := by positivity
    have heq1 : ((2 * k_med + 1 : ℕ) : ℝ) * ((m_bits : ℝ) * (2 + (sk.gateCount 1 p_qft : ℝ)) +
          12 * ((2 ^ m_bits - 1 : ℕ) : ℝ) * (((n + a_H : ℕ) : ℝ) + 1)) =
        ((2 * k_med + 1 : ℕ) : ℝ) * ((m_bits : ℝ) * (2 + (sk.gateCount 1 p_qft : ℝ))) +
        ((2 * k_med + 1 : ℕ) : ℝ) * (12 * ((2 ^ m_bits - 1 : ℕ) : ℝ) * (((n + a_H : ℕ) : ℝ) + 1)) := by ring
    have heq2 : (9000000 + 55 * sk.constC) * (12 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3) -
        ((110 + 55 * sk.constC) * (12 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3) +
         8700000 * (12 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3)) =
        299890 * ((12 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3)) := by ring
    rw [heq1]; linarith only [ht1, ht2, hbase_nn, heq2]
  have hbits : (st1BitOps : ℝ) ≤
      (14700 + 55 * sk.constC) * (12 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3) := by
    dsimp only [st1BitOps]
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
    have hkm : ((2 * k_med + 1 : ℕ) : ℝ) * (m_bits : ℝ) ≤ 55 * S_base ^ 2 := by
      have h1 := mul_le_mul hkmed_bd hm_bd (Nat.cast_nonneg _) (by positivity)
      linarith only [h1, show 11 * S_base * (5 * S_base) = 55 * S_base ^ 2 by ring]
    have hb : ((2 * k_med + 1 : ℕ) : ℝ) * (m_bits : ℝ) * (sk.bitOps 1 p_qft : ℝ) ≤
        55 * sk.constC * (12 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3) := by
      have hmul := mul_le_mul hkm hsk_b (Nat.cast_nonneg _) (by positivity)
      have hrew : 55 * S_base ^ 2 * (sk.constC * (12 : ℝ) ^ sk.polyDeg * S_base ^ sk.polyDeg) =
          55 * sk.constC * (12 : ℝ) ^ sk.polyDeg * (S_base ^ sk.polyDeg * S_base ^ 2) := by ring
      rw [hrew] at hmul
      exact hmul.trans (mul_le_mul_of_nonneg_left hS_pow_sk2
        (mul_nonneg (mul_nonneg (by norm_num) sk.constC_pos.le) (by positivity)))
    have hS2 := hpow_mono 2 (by omega)
    have h1 : ((ramCheckEarlyA inp).cost.totalOps : ℝ) ≤
        14700 * (12 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3) := by linarith only [hearly, hS2]
    have hrew_r : (14700 + 55 * sk.constC) * (12 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3) =
        14700 * (12 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3) +
        55 * sk.constC * (12 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3) := by ring
    linarith only [h1, hb, hrew_r]
  have horac2 : (st1Oracles : ℝ) ≤ 2200000 * (12 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3) := by
    have hS2 := hpow_mono 2 (by omega); linarith only [horac, hS2]
  have hbase_nn : 0 ≤ (12 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3) := by positivity
  have hsk_nn : 0 ≤ sk.constC * ((12 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3)) :=
    mul_nonneg sk.constC_pos.le hbase_nn
  have hdiff : 30000000 * (1 + sk.constC) * (12 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3) -
      ((9000000 + 55 * sk.constC) * (12 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3) +
       2200000 * (12 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3) +
       (14700 + 55 * sk.constC) * (12 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3)) =
      18785300 * ((12 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3)) +
      29999890 * (sk.constC * ((12 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3))) := by ring
  rw [Nat.cast_add, Nat.cast_add]
  linarith only [hgates, horac2, hbits, hbase_nn, hsk_nn, hdiff]

private lemma clog_nat_le_self (j : ℕ) : Nat.clog 2 j ≤ j :=
  (Nat.clog_le_iff_le_pow (by norm_num)).mpr (Nat.lt_two_pow_self (n := j)).le

private lemma ctrlWork (inp : GradFiniteInput M B_tied w_in)
    {m_bits k_med : ℕ} {S_base : ℝ} (hS_ge4 : 4 ≤ S_base)
    (hw_S : (w_in : ℝ) ≤ S_base) (hm_bd : (m_bits : ℝ) ≤ 5 * S_base)
    (hkmed_bd : ((2 * k_med + 1 : ℕ) : ℝ) ≤ 11 * S_base) :
    (ctrlMax inp m_bits k_med : ℝ) ≤ 180000000 * S_base ^ 3 := by
  let : NeZero (2 ^ m_bits) := ⟨(Nat.two_pow_pos _).ne'⟩
  unfold ctrlMax
  obtain ⟨runs, _, hruns⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (ctrlOps inp m_bits k_med)
  rw [hruns]
  let d_med := (ramFoldedMedian m_bits k_med runs).val
  let r := wordToNat (ramLeastOddAmp m_bits d_med).val
  let k := 2 * r + 1
  let S_trig := calibTrigPrec m_bits
  have hS0 : 0 ≤ S_base := by linarith
  have hS1 : 1 ≤ S_base := by linarith
  have hr : r < 2 ^ (m_bits + 5) := wordToNat_lt _
  have hk : k + 1 ≤ 2 ^ (m_bits + 6) := by unfold k; rw [pow_succ]; omega
  have hWy_bd : (calibYWidth w_in m_bits k S_trig : ℝ) ≤ 83 * S_base :=
    (widths hS_ge4 hw_S hm_bd hk).2
  -- Bound `ramFoldedMedian`
  have hmed_ops : ((ramFoldedMedian m_bits k_med runs).cost.totalOps : ℝ) ≤ 15000 * S_base ^ 3 := by
    have h0 : ((ramFoldedMedian m_bits k_med runs).cost.totalOps : ℝ) ≤
        ((2 * k_med + 1 : ℕ) : ℝ) * (16 * ((m_bits : ℝ) + 1) +
          ((max 1 (Nat.clog 2 (max 2 (2 * k_med + 1)) + (m_bits + 1)) : ℕ) : ℝ)) +
        ((m_bits : ℝ) + 1) * (((2 * k_med + 1 : ℕ) : ℝ) *
          (12 + 4 * ((max 1 (Nat.clog 2 (max 2 (2 * k_med + 1)) + (m_bits + 1)) : ℕ) : ℝ) +
                4 * ((max 1 (Nat.clog 2 (max 2 (2 * k_med + 1)) + 1) : ℕ) : ℝ)) +
          18 * ((Nat.clog 2 ((2 * k_med + 1) + 1) : ℕ) + 1 : ℝ) + 1) := by
      have h := ramFoldedMedian_totalOps_le m_bits k_med runs
      exact_mod_cast h
    have hcl1 : (Nat.clog 2 (max 2 (2 * k_med + 1)) : ℝ) ≤ 12 * S_base := by
      have h1 : Nat.clog 2 (max 2 (2 * k_med + 1)) ≤ max 2 (2 * k_med + 1) := clog_nat_le_self _
      have h2 : ((max 2 (2 * k_med + 1) : ℕ) : ℝ) ≤ 12 * S_base := by
        rw [Nat.cast_max]; exact max_le (by push_cast; linarith) (by linarith)
      exact (by exact_mod_cast h1 : (Nat.clog 2 (max 2 (2 * k_med + 1)) : ℝ) ≤ _).trans h2
    have hcl2 : (Nat.clog 2 ((2 * k_med + 1) + 1) : ℝ) ≤ 12 * S_base := by
      have h1 : Nat.clog 2 ((2 * k_med + 1) + 1) ≤ (2 * k_med + 1) + 1 := clog_nat_le_self _
      have h2 : ((Nat.clog 2 ((2 * k_med + 1) + 1) : ℕ) : ℝ) ≤ ((2 * k_med + 1 : ℕ) : ℝ) + 1 := by exact_mod_cast h1
      linarith
    have hmx1 : ((max 1 (Nat.clog 2 (max 2 (2 * k_med + 1)) + (m_bits + 1)) : ℕ) : ℝ) ≤ 18 * S_base := by
      rw [Nat.cast_max]; exact max_le (by push_cast; linarith) (by push_cast; linarith)
    have hmx2 : ((max 1 (Nat.clog 2 (max 2 (2 * k_med + 1)) + 1) : ℕ) : ℝ) ≤ 13 * S_base := by
      rw [Nat.cast_max]; exact max_le (by push_cast; linarith) (by push_cast; linarith)
    have hA1 : ((2 * k_med + 1 : ℕ) : ℝ) * (16 * ((m_bits : ℝ) + 1) +
        ((max 1 (Nat.clog 2 (max 2 (2 * k_med + 1)) + (m_bits + 1)) : ℕ) : ℝ)) ≤
        (11 * S_base) * (102 * S_base) :=
      mul_le_mul hkmed_bd (by linarith) (by positivity) (by positivity)
    have hB1 : ((2 * k_med + 1 : ℕ) : ℝ) *
        (12 + 4 * ((max 1 (Nat.clog 2 (max 2 (2 * k_med + 1)) + (m_bits + 1)) : ℕ) : ℝ) +
              4 * ((max 1 (Nat.clog 2 (max 2 (2 * k_med + 1)) + 1) : ℕ) : ℝ)) ≤
        (11 * S_base) * (127 * S_base) :=
      mul_le_mul hkmed_bd (by linarith) (by positivity) (by positivity)
    have hB2 : ((m_bits : ℝ) + 1) * (((2 * k_med + 1 : ℕ) : ℝ) *
          (12 + 4 * ((max 1 (Nat.clog 2 (max 2 (2 * k_med + 1)) + (m_bits + 1)) : ℕ) : ℝ) +
                4 * ((max 1 (Nat.clog 2 (max 2 (2 * k_med + 1)) + 1) : ℕ) : ℝ)) +
          18 * ((Nat.clog 2 ((2 * k_med + 1) + 1) : ℕ) + 1 : ℝ) + 1) ≤
        (6 * S_base) * (1620 * S_base ^ 2) :=
      mul_le_mul (by linarith) (by nlinarith only [hB1, hcl2, hS_ge4]) (by positivity) (by positivity)
    nlinarith only [h0, hA1, hB2, hS_ge4]
  -- Bound `ramCheckStage1Stop`
  have hstop_ops : ((ramCheckStage1Stop inp m_bits d_med).cost.totalOps : ℝ) ≤ 57600 * S_base ^ 2 := by
    have h1 : ((ramCheckStage1Stop inp m_bits d_med).cost.totalOps : ℝ) ≤
        400 * (stage1StopWidth w_in m_bits : ℝ) ^ 2 := by exact_mod_cast ramCheckStage1Stop_totalOps_le inp m_bits d_med
    have hW : (stage1StopWidth w_in m_bits : ℝ) ≤ 12 * S_base := by
      unfold stage1StopWidth; push_cast; linarith
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hW 2
    nlinarith only [h1, hsq]
  have hStrig_bd : (S_trig : ℝ) ≤ 16 * S_base := by
    dsimp only [S_trig, calibTrigPrec]; push_cast; linarith
  have hodd_ops : ((ramLeastOddAmp m_bits d_med).cost.totalOps : ℝ) ≤ 5000 * S_base ^ 2 := by
    have h1 : ((ramLeastOddAmp m_bits d_med).cost.totalOps : ℝ) ≤ 96 * ((m_bits : ℝ) + 5) ^ 2 := by
      exact_mod_cast ramLeastOddAmp_totalOps_le m_bits d_med
    have h2 : ((m_bits : ℝ) + 5) ^ 2 ≤ (7 * S_base) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    nlinarith only [h1, h2]
  have hsc_ops : ((ramComputeClampedScaleAndY inp m_bits d_med k S_trig).cost.totalOps : ℝ) ≤
      170000000 * S_base ^ 3 := by
    have h1 : ((ramComputeClampedScaleAndY inp m_bits d_med k S_trig).cost.totalOps : ℝ) ≤
        1400 * ((S_trig : ℝ) + 1) * (calibYWidth w_in m_bits k S_trig : ℝ) ^ 2 := by
      exact_mod_cast ramComputeClampedScaleAndY_totalOps_le inp m_bits d_med k S_trig
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hWy_bd 2
    have h2 := mul_le_mul (show 1400 * ((S_trig : ℝ) + 1) ≤ 1400 * (17 * S_base) by linarith) hsq
      (sq_nonneg _) (by positivity)
    nlinarith only [h1, h2, hS0]
  change (((ramFoldedMedian m_bits k_med runs).cost.totalOps +
      (ramCheckStage1Stop inp m_bits d_med).cost.totalOps +
      (ramLeastOddAmp m_bits d_med).cost.totalOps +
      (ramComputeClampedScaleAndY inp m_bits d_med k S_trig).cost.totalOps : ℕ) : ℝ) ≤ _
  simp only [Nat.cast_add]
  nlinarith only [hmed_ops, hstop_ops, hodd_ops, hsc_ops, pow_nonneg hS0 2,
    pow_le_pow_right₀ hS1 (show 2 ≤ 3 by decide)]

def phaseConst (sk : FiniteSynthSpec) : ℝ :=
  55 * 2 ^ 19 * (sk.constC * 2 ^ sk.polyDeg * 6 + 12) ^ 3

private lemma phaseWork (sk : FiniteSynthSpec) {m k p : ℕ} {S : ℝ} (hS : 4 ≤ S)
    (hm : (m : ℝ) ≤ 5 * S) (hk : ((2 * k + 1 : ℕ) : ℝ) ≤ 11 * S)
    (hp : (p : ℝ) ≤ 6 * S) (hp1 : 1 ≤ p) :
    (((2 * k + 1) * m * phaseOps sk m p : ℕ) : ℝ) ≤ phaseConst sk * S ^ 5 := by
  have hS0 : 0 ≤ S := by linarith
  have hC := sk.constC_pos
  have hb := sk.entryBits_linear 1 p hp1
  rw [pow_one] at hb
  have hsum : (sk.entryBits 1 p : ℝ) + m + 25 ≤ (sk.constC * 2 ^ sk.polyDeg * 6 + 12) * S := by
    linarith [mul_le_mul_of_nonneg_left hp (show 0 ≤ sk.constC * 2 ^ sk.polyDeg by positivity)]
  have hmul := mul_le_mul hk hm (Nat.cast_nonneg _) (by positivity)
  have hpow := pow_le_pow_left₀ (by positivity) hsum 3
  have htot := mul_le_mul hmul (mul_le_mul_of_nonneg_left hpow (show (0 : ℝ) ≤ 2 ^ 19 by positivity))
    (by positivity) (by positivity)
  unfold phaseOps phaseConst
  push_cast at htot ⊢
  linarith only [htot]

end L1Calibration

def sL1Stage1Const : ℝ :=
  let sk := unconditionalFiniteSynthSpec
  40 * (30000000 * (1 + sk.constC) * (12 : ℝ) ^ sk.polyDeg) +
    phaseConst sk + 180000000

def sL1Stage1Deg : ℕ := unconditionalFiniteSynthSpec.polyDeg + 5

theorem sL1Stage1Const_nonneg : 0 ≤ sL1Stage1Const := by
  have h := unconditionalFiniteSynthSpec.constC_pos
  dsimp only [sL1Stage1Const, phaseConst]
  positivity

theorem sL1OracleBits_le (n a_H : ℕ) (inp : GradApproxOracleInput M B_tied w_in) (hV : inp.Valid)
    (C : ℝ) (d : ℕ) (hC : 0 < C)
    (hops : ∀ p : ℕ, (inp.oracleBitOps p : ℝ) ≤ C * ((w_in + p + 1 : ℕ) : ℝ)^d) :
    (sL1OracleBits inp : ℝ) ≤ 2 * C * (64 * sL1Base n a_H inp)^(d+2) := by
  let S := 64 * sL1Base n a_H inp
  obtain ⟨h4, _, hw, hM, hB, _⟩ := sL1Base_spec n a_H inp hV
  have hS : 1 ≤ S := by unfold S; linarith
  have hS0 : 0 ≤ S := by linarith
  have ho : ∀ p, w_in + p + 1 ≤ approxInputFiniteWidth inp → (inp.oracleBitOps p : ℝ) ≤ C * S ^ d := by
    intro p hp
    apply (hops p).trans
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) ((Nat.cast_le.mpr hp).trans hw) d) hC.le
  have hl := ho (approxInputLamPrec inp) (by unfold approxInputFiniteWidth; omega)
  have hb := ho (approxInputBetaPrec inp) (by unfold approxInputFiniteWidth; omega)
  have hh : (M : ℝ) * B_tied ≤ S ^ 2 := by rw [sq]; exact mul_le_mul hM hB (Nat.cast_nonneg _) hS0
  have htot := mul_le_mul hh hb (Nat.cast_nonneg _) (sq_nonneg _)
  have hdeg := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hS (show d ≤ d + 2 by omega)) hC.le
  change (sL1OracleBits inp : ℝ) ≤ 2 * C * S ^ (d + 2)
  unfold sL1OracleBits
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, pow_add]
  rw [pow_add] at hdeg
  linarith only [hl, htot, hdeg]

private lemma structuralGate_overhead (m k n a g : ℕ) :
    (2 * k + 1) * (m * (2 + g) + (2 ^ m - 1) * (400 * (1 + a + n) + 60)) ≤
    40 * ((2 * k + 1) * (m * (2 + g) + 12 * (2 ^ m - 1) * (n + a + 1))) := by
  rw [mul_left_comm 40]
  apply Nat.mul_le_mul_left
  rw [mul_add 40]
  apply Nat.add_le_add (by omega)
  have h := Nat.mul_le_mul_left (2 ^ m - 1) (show 400 * (1 + a + n) + 60 ≤ 480 * (n + a + 1) by omega)
  exact h.trans (by ring_nf; exact le_rfl)


set_option maxHeartbeats 1000000 in
theorem sL1Stage1Work_le (n a_H : ℕ) (inp : GradApproxOracleInput M B_tied w_in) (hV : inp.Valid) :
    let f := l1Finite inp
    let m := sL1CalibBits f
    let k := sL1MedReps f
    let p := sL1QftPrec f
    let sk := unconditionalFiniteSynthSpec
    let S := 64 * sL1Base n a_H inp
    (((2 * k + 1) * (m * (2 + sk.gateCount 1 p) + (2 ^ m - 1) * (400 * (1 + a_H + n) + 60)) +
      (2 * k + 1) * (2 + 6 * (2 ^ m - 1)) + sL1Stage1Bits inp : ℕ) : ℝ) ≤
      sL1Stage1Const * S ^ sL1Stage1Deg + (sL1OracleBits inp : ℝ) := by
  intro f m k p sk S
  obtain ⟨h4, hn, hw, hM, _, hL, hd⟩ := sL1Base_spec n a_H inp hV
  obtain ⟨_, _, hm, hk, hp, _⟩ := sL1_params n a_H inp hV
  rw [← (l1Finite_fields inp hV).2.2.2.2.2.1] at hd
  have hs := synthesis_le sk (m_bits := m) (k_med := k) (p_qft := p) f (l1Finite_valid inp hV)
    h4 hn hw hM hL hd rfl rfl rfl
  have hc := ctrlWork f (m_bits := m) (k_med := k) h4 hw hm hk
  have hf := phaseWork sk (m := m) (k := k) (p := p) h4 hm hk hp (le_max_left 1 _)
  have hS : 1 ≤ S := by unfold S; linarith
  have hC := sk.constC_pos
  have hph : 0 ≤ phaseConst sk := by unfold phaseConst; positivity
  have h1 := pow_le_pow_right₀ hS (show 3 ≤ sk.polyDeg + 5 by omega)
  have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hS (show 5 ≤ sk.polyDeg + 5 by omega)) hph
  have h3 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hS (show sk.polyDeg + 3 ≤ sk.polyDeg + 5 by omega))
    (show 0 ≤ 30000000 * (1 + sk.constC) * (12 : ℝ) ^ sk.polyDeg by positivity)

  have hg := structuralGate_overhead m k n a_H (sk.gateCount 1 p)
  let G := (2 * k + 1) * (m * (2 + sk.gateCount 1 p) + 12 * (2 ^ m - 1) * (n + a_H + 1))
  let O := (2 * k + 1) * (2 + 6 * (2 ^ m - 1))
  let B := (ramCheckEarlyA f).cost.totalOps + (2 * k + 1) * m * sk.bitOps 1 p
  let F := (2 * k + 1) * m * phaseOps sk m p
  have hnat : (2 * k + 1) * (m * (2 + sk.gateCount 1 p) + (2 ^ m - 1) * (400 * (1 + a_H + n) + 60)) +
      O + sL1Stage1Bits inp ≤ 40 * (G + O + B) + F + ctrlMax f m k + sL1OracleBits inp := by
    change _ + O + (B + F + ctrlMax f m k + sL1OracleBits inp) ≤ _
    unfold G
    omega
  refine (Nat.cast_le.mpr hnat).trans ?_
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  change _ ≤ (40 * (30000000 * (1 + sk.constC) * (12 : ℝ) ^ sk.polyDeg) + phaseConst sk + 180000000)
    * S ^ (sk.polyDeg + 5) + (sL1OracleBits inp : ℝ)
  have hs' : ((G + O + B : ℕ) : ℝ) ≤ 30000000 * (1 + sk.constC) * (12 : ℝ) ^ sk.polyDeg * S ^ (sk.polyDeg + 3) := hs
  have hf' : (F : ℝ) ≤ phaseConst sk * S ^ 5 := hf
  have hc' : (ctrlMax f m k : ℝ) ≤ 180000000 * S ^ 3 := hc
  linarith only [hs', hf', hc', h1, h2, h3]

end
end WUP.ADAPTGradients
