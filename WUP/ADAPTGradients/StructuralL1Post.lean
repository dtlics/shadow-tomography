import WUP.ADAPTGradients.StructuralL1Controller

/-! End-to-end tied output processing for the structural gradient controller. -/
namespace WUP.ADAPTGradients
open WUP.Foundations

variable {M B w W : ℕ}

def l1PostWidth (M B w W D : ℕ) := 20 * (M+B+w+W+Nat.clog 2 D+10)

def l1PostInt (inp : GradApproxOracleInput M B w) (f : RatWord (W+1))
    (D : ℕ) (z : Fin M → ℤ) : Fin B → ℤ :=
  sramClipScaleTiedOutInt M B (l1PostWidth M B w W D) D false
    (wordToNat inp.T_w.num) (wordToNat f.num) (tiedPostOutPrec inp)
    (2 ^ approxInputBetaPrec inp * wordToNat inp.T_w.den * wordToNat f.den * D)
    z (inp.betaApprox (approxInputBetaPrec inp))

noncomputable def l1Post (inp : GradApproxOracleInput M B w) (f : RatWord (W+1))
    (D : ℕ) (z : Fin M → ℤ) (b : Fin B) : ℝ :=
  (l1PostInt inp f D z b : ℝ) / 2 ^ (2 * tiedPostOutPrec inp)

def l1PostBits (_inp : GradApproxOracleInput M B w) (W D : ℕ) : ℕ :=
  let L := l1PostWidth M B w W D
  (B+1)*(M+1)*(64*(sramWordWidth L)^2 + 200*sramWordWidth L +
    6*sramMemOpCost (tiedPostMemSize M B) L)

theorem l1PostBits_covers (inp : GradApproxOracleInput M B w) (f : RatWord (W+1)) (D : ℕ) :
    sramWorstBitOps (sramClipScaleTiedAllProg M B (l1PostWidth M B w W D) D false
      (wordToNat inp.T_w.num) (wordToNat f.num) (tiedPostOutPrec inp)
      (2 ^ approxInputBetaPrec inp * wordToNat inp.T_w.den * wordToNat f.den * D)) ≤
      l1PostBits inp W D :=
  sramClipScaleTiedAllProg_worstBitOps_le _ _ _ _ _ _ _ _ _

private lemma postPow (x : ℕ) : x ≤ 2 ^ x := (Nat.lt_two_pow_self).le

private lemma postMem (M B : ℕ) : tiedPostMemSize M B < 2 ^ (M+B+5) := by
  have hm := (postPow M).trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right M B))
  have hb := (postPow B).trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_left B M))
  have hmb : B * M ≤ 2 ^ (M+B) := by
    rw [add_comm, pow_add]
    exact Nat.mul_le_mul (postPow B) (postPow M)
  have hp := Nat.two_pow_pos (M+B)
  unfold tiedPostMemSize
  rw [mul_assoc 2 B M, pow_add]
  omega

theorem l1PostBits_le (inp : GradApproxOracleInput M B w) (_hv : inp.Valid) (W D : ℕ) :
    (l1PostBits inp W D : ℝ) ≤ 1000000 * (((M+B+w+W+Nat.clog 2 D+10 : ℕ):ℝ) ^ 4) := by
  suffices l1PostBits inp W D ≤ 1000000 * (M+B+w+W+Nat.clog 2 D+10) ^ 4 by exact_mod_cast this
  let X := M+B+w+W+Nat.clog 2 D+10
  have ha : Nat.clog 2 (tiedPostMemSize M B) ≤ M+B+5 := Nat.clog_le_of_le_pow (postMem M B).le
  have hw : sramWordWidth (l1PostWidth M B w W D) = 20 * X := by
    unfold sramWordWidth l1PostWidth X
    omega
  have hmc : sramMemOpCost (tiedPostMemSize M B) (l1PostWidth M B w W D) ≤ 21*X := by
    unfold sramMemOpCost sramAddrWidth
    rw [hw]
    unfold X
    omega
  have hX : 1 ≤ X := by unfold X; omega
  have hX2 : X ≤ X^2 := by nlinarith
  unfold l1PostBits
  dsimp only
  rw [hw]
  calc
    _ ≤ (X * X) * (1000000 * X^2) := Nat.mul_le_mul
      (Nat.mul_le_mul (by unfold X; omega) (by unfold X; omega)) (by nlinarith)
    _ = 1000000 * X^4 := by ring

set_option maxHeartbeats 1000000

private lemma postBeta (inp : GradApproxOracleInput M B w) (hV : inp.Valid)
    (p_beta : ℕ) (b : Fin B) (j : Fin M) :
    (inp.betaApprox p_beta b j).natAbs ≤ 2 ^ (w+p_beta+1) := by
  have hbeta_le_pow : inp.beta ≤ (2 : ℝ) ^ w := by
    unfold GradApproxOracleInput.beta ratWordToReal
    have hnum_lt : intWordToInt inp.beta_w.num < (2 : ℤ) ^ w := by
      have h1 := wordToNat_eq_intWordToInt_of_nonneg inp.beta_w.num hV.beta_num_pos.le
      have h2 := wordToNat_lt_half_of_nonneg inp.beta_w.num hV.beta_num_pos.le
      rw [← h1]; exact_mod_cast h2
    have hden_ge : (1 : ℝ) ≤ (wordToNat inp.beta_w.den : ℝ) := by exact_mod_cast hV.beta_den_pos
    have hnumR : (intWordToInt inp.beta_w.num : ℝ) ≤ (2 : ℝ) ^ w := by exact_mod_cast hnum_lt.le
    exact (div_le_self (by exact_mod_cast hV.beta_num_pos.le) hden_ge).trans hnumR
  have hbj_abs : |inp.betaMat b j| ≤ (2 : ℝ) ^ w :=
    ((Finset.single_le_sum (fun j' _ => abs_nonneg (inp.betaMat b j')) (Finset.mem_univ j)).trans
      (hV.beta_row b)).trans hbeta_le_pow
  have happrox_abs : |(inp.betaApprox p_beta b j : ℝ)| ≤ (2 : ℝ) ^ w * (2 : ℝ) ^ p_beta + 1 := by
    have herr := hV.betaApprox_err p_beta b j
    have htri := abs_sub_abs_le_abs_sub ((inp.betaApprox p_beta b j : ℝ) / (2 : ℝ) ^ p_beta) (inp.betaMat b j)
    have h2p : (0 : ℝ) < (2 : ℝ) ^ p_beta := by positivity
    rw [abs_div, abs_of_pos h2p] at htri
    have h1 : |(inp.betaApprox p_beta b j : ℝ)| / (2 : ℝ) ^ p_beta ≤ |inp.betaMat b j| + 1 / (2 : ℝ) ^ p_beta := by
      linarith
    have hmul := (div_le_iff₀ h2p).mp h1
    rw [add_mul, one_div, inv_mul_cancel₀ h2p.ne'] at hmul
    have h2 := mul_le_mul_of_nonneg_right hbj_abs h2p.le
    linarith
  have h : |(inp.betaApprox p_beta b j : ℝ)| ≤ (2 : ℝ) ^ (w+p_beta+1) := by
    rw [pow_succ, pow_add]
    have h2 : (1 : ℝ) ≤ 2^(w+p_beta) := one_le_pow₀ (by norm_num)
    rw [pow_add] at h2
    linarith
  have hz : |inp.betaApprox p_beta b j| ≤ (2 : ℤ) ^ (w+p_beta+1) := by exact_mod_cast h
  rw [← Int.natCast_natAbs] at hz
  exact_mod_cast hz

private lemma postPrec (inp : GradApproxOracleInput M B w) (hv : inp.Valid) (b : Fin B) :
    approxInputBetaPrec inp ≤ 6*w + M + 30 := by
  by_cases h : M = 0
  · subst M
    unfold approxInputBetaPrec
    simp only [mul_zero, zero_mul, zero_add]
    apply Nat.clog_le_of_le_pow
    generalize max 1 _ = d
    have hd : (d-1)/d = 0 := by
      by_cases he : d = 0
      · simp [he]
      exact Nat.div_eq_of_lt (by omega)
    rw [hd]
    exact (show max 4 0 ≤ 2^2 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hc : Nat.clog 2 (max 2 M) ≤ M+2 :=
    Nat.clog_le_of_le_pow ((show max 2 M ≤ M+2 by omega).trans (postPow _))
  have hp := (approx_betaHat_err_le (by omega) inp hv b ⟨0, by omega⟩).2
  omega

theorem l1Post_exact (inp : GradApproxOracleInput M B w) (hv : inp.Valid)
    (f : RatWord (W+1)) (hf : 0 ≤ intWordToInt f.num) (hfd : 0 < wordToNat f.den)
    (D : ℕ) (hD : 0 < D) (z : Fin M → ℤ) (hz : ∀ j, (z j).natAbs ≤ D) (b : Fin B) :
    l1PostInt inp f D z b =
      ((∑ j, inp.betaApprox (approxInputBetaPrec inp) b j * clampInt D (z j)) *
        (wordToNat inp.T_w.num : ℤ) * (wordToNat f.num : ℤ) *
        ((2^(2*tiedPostOutPrec inp) : ℕ) : ℤ)) /
        ((2 ^ approxInputBetaPrec inp * wordToNat inp.T_w.den * wordToNat f.den * D : ℕ) : ℤ) ∧
    |l1Post inp f D z b - ∑ j : Fin M, inp.betaHat b j *
      (inp.T * ratWordToReal f * max (-1 : ℝ) (min 1 ((z j : ℝ) / D)))| ≤ inp.eps / 8 := by
  let p := approxInputBetaPrec inp
  let s := tiedPostOutPrec inp
  let L := l1PostWidth M B w W D
  let d := Nat.clog 2 D
  have hd : D ≤ 2^d := Nat.le_pow_clog (by decide) _
  have hp : p ≤ 6*w+M+30 := postPrec inp hv b
  have hs : s ≤ w+5 := (tiedPostOutPrec_spec inp hv).2
  have hL : L = 20*(M+B+w+W+d+10) := rfl
  have ht : wordToNat inp.T_w.num < 2^(w+1) := wordToNat_lt _
  have hfn : wordToNat f.num < 2^(W+1) := wordToNat_lt _
  have hDlt : D < 2^L := hd.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  have hden : 2^p * wordToNat inp.T_w.den * wordToNat f.den * D < 2^L := by
    calc
      _ ≤ 2^p * 2^(w+1) * 2^(W+1) * 2^d :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (wordToNat_lt _).le)
          (wordToNat_lt _).le) hd
      _ < _ := by simp only [← pow_add]; exact Nat.pow_lt_pow_right (by decide) (by omega)
  have hfit : ∀ a : Fin B, (∑ j : Fin M, (inp.betaApprox p a j).natAbs * D) *
      max 1 (wordToNat inp.T_w.num) * max 1 (wordToNat f.num) * 2^(2*s) < 2^L := by
    intro a
    have hsum : (∑ j : Fin M, (inp.betaApprox p a j).natAbs * D) ≤
        2^M * (2^(w+p+1)*2^d) := by
      calc
        _ ≤ ∑ _j : Fin M, 2^(w+p+1)*2^d :=
          Finset.sum_le_sum (fun j _ => Nat.mul_le_mul (postBeta inp hv p a j) hd)
        _ = M * (2^(w+p+1)*2^d) := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ (postPow _)
    calc
      _ ≤ 2^M * (2^(w+p+1)*2^d) * 2^(w+1) * 2^(W+1) * 2^(2*s) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul hsum (by omega)) (by omega))
      _ < _ := by simp only [← pow_add]; exact Nat.pow_lt_pow_right (by decide) (by omega)
  have he := (sramClipScaleTiedAllProg_spec (W := L) (p_beta := p) (s_out := s)
    (TNum := wordToNat inp.T_w.num) (fNum := wordToNat f.num)
    (by omega) hD hv.T_den_pos hfd false z (inp.betaApprox p)
    ((postMem M B).trans_le (Nat.pow_le_pow_right (by decide) (by omega))) hDlt
    (fun j => (hz j).trans_lt hDlt)
    (fun a j => (postBeta inp hv p a j).trans_lt (Nat.pow_lt_pow_right (by decide) (by omega)))
    (ht.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
    (hfn.trans_le (Nat.pow_le_pow_right (by decide) (by omega))) hden hfit).2 b
  refine ⟨he.1, ?_⟩
  apply le_trans _ (tiedPostOutPrec_spec inp hv).1
  unfold GradApproxOracleInput.T ratWordToReal
  rw [← wordToNat_eq_intWordToInt_of_nonneg inp.T_w.num hv.T_num_pos.le,
    ← wordToNat_eq_intWordToInt_of_nonneg f.num hf]
  push_cast
  exact he.2

theorem l1Post_spec (inp : GradApproxOracleInput M B w) (hv : inp.Valid)
    (f : RatWord (W+1)) (hf : 0 ≤ intWordToInt f.num) (hfd : 0 < wordToNat f.den)
    (D : ℕ) (hD : 0 < D) (z : Fin M → ℤ) (hz : ∀ j, (z j).natAbs ≤ D) (b : Fin B) :
    |l1Post inp f D z b - ∑ j : Fin M, inp.betaHat b j *
      (inp.T * ratWordToReal f * max (-1 : ℝ) (min 1 ((z j : ℝ) / D)))| ≤ inp.eps / 8 :=
  (l1Post_exact inp hv f hf hfd D hD z hz b).2

end WUP.ADAPTGradients

