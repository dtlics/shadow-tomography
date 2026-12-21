import WUP.GeneralTomography.StructuralRetainedResources
import WUP.GeneralTomography.StructuralRetainedLCUCost

noncomputable section
namespace WUP.GeneralTomography
open WUP.Foundations WUP.WeakMeasurement WUP.BlockEncoding
set_option maxHeartbeats 2000000

lemma h3Flag_bounds {M P N q : ℕ} {L : ℝ} (hL : 1 ≤ L) (hM : 1 ≤ M)
    (hq : (q:ℝ) ≤ 4*L) (hlog : (Nat.clog 2 M:ℝ) ≤ 4*L)
    (hP : (P:ℝ) ≤ 2^49*(M + 50*L)) (hN : (N:ℝ) ≤ 2^49 * (50*L)) :
    (retainedFlagCost M P N q : ℝ) ≤ 2^200 * M * L^3 ∧
    (retainedCounterAnc M P N q : ℝ) ≤ 2^70 * (M + L) := by
  have hMR : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hJ : (⌈L⌉₊:ℝ) ≤ 2*L := by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ L)]
  have hc : Nat.clog 2 (M+P+1) ≤ 56 + (Nat.clog 2 M + ⌈L⌉₊) := by
    apply (Nat.clog_le_iff_le_pow one_lt_two).mpr
    rw [pow_add]
    have hm := Nat.le_pow_clog one_lt_two M
    have hj : ⌈L⌉₊ ≤ 2^⌈L⌉₊ := Nat.lt_two_pow_self.le
    have hmp : M + P + 1 ≤ 2^55 * (M + ⌈L⌉₊) := by
      have hh : (M:ℝ) + P + 1 ≤ 2^55 * (M + (⌈L⌉₊:ℝ)) := by
        linarith [Nat.le_ceil L]
      exact_mod_cast hh
    have h1 : M ≤ 2^(Nat.clog 2 M + ⌈L⌉₊) := hm.trans (Nat.pow_le_pow_right (by decide) (by omega))
    have h2 : ⌈L⌉₊ ≤ 2^(Nat.clog 2 M + ⌈L⌉₊) := hj.trans (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  have hc' := Nat.cast_le (α:=ℝ) |>.mpr hc
  push_cast at hc'
  constructor
  · have h1 : (M:ℝ) + P + 1 ≤ 2^56 * M * L := by
      nlinarith [mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg M)]
    have h2 : (N:ℝ) + q + Nat.clog 2 (M+P+1) + 1 ≤ 2^56 * L := by linarith
    unfold retainedFlagCost
    push_cast
    calc
      _ ≤ 100000 * (2^56 * M * L) * (2^56 * L)^2 := by gcongr
      _ ≤ _ := by nlinarith only [show (0:ℝ) ≤ M * L^3 by positivity]
  · unfold retainedCounterAnc retainedDecAnc retainedFlagWork
    push_cast
    linarith

lemma h3Factor_lower {M : ℕ} {L : ℝ} (hM : 1 ≤ M) (hL : 1 ≤ L) :
    1 ≤ (M:ℝ) * L^3 ∧ L ≤ (M:ℝ) * L^3 := by
  have hMR : (1:ℝ) ≤ M := by exact_mod_cast hM
  have h := (le_self_pow₀ hL (by decide : (3:ℕ) ≠ 0)).trans (le_mul_of_one_le_left (by positivity) hMR)
  exact ⟨hL.trans h,h⟩

lemma h3CountFactor_le (fsk : FiniteSynthSpec) {n M K S : ℕ} {L : ℝ}
    (hK : 1 ≤ K) (hS : 1 ≤ S) (hL : 1 ≤ L) :
    (M:ℝ) * L^3 * (ctrlCTGateMaxLen fsk (h3Prec L) : ℝ) ≤
      15 * h3GBase fsk n M K S L := by
  let F := max 1 fsk.constC * (2:ℝ)^(100*fsk.polyDeg)
  have hF : 1 ≤ F := one_le_mul_of_one_le_of_one_le (le_max_left _ _) (one_le_pow₀ (by norm_num))
  have hc : (ctrlCTGateMaxLen fsk (h3Prec L):ℝ) ≤ 15 * (F * L^fsk.polyDeg) := by
    unfold ctrlCTGateMaxLen ctrlLocalGateCount
    rw [Nat.cast_max, Nat.cast_max]
    have h1 := one_le_mul_of_one_le_of_one_le hF (one_le_pow₀ (n:=fsk.polyDeg) hL)
    refine max_le ?_ ((max_le (h3GateCount_le fsk (by decide : 2 ≤ 10) hL)
      (h3GateCount_le fsk (by decide : 3 ≤ 10) hL)).trans ?_)
    · push_cast
      linarith
    · change F * L^fsk.polyDeg ≤ _
      linarith
  have hSR : (1:ℝ) ≤ S := by exact_mod_cast hS
  have hKR : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hsq : 1 ≤ Real.sqrt K := by simpa using Real.sqrt_le_sqrt hKR
  have hYM : (M:ℝ) ≤ (K:ℝ)*n + Real.sqrt K * M * S := by
    nlinarith [mul_le_mul_of_nonneg_right hsq (by positivity : (0:ℝ) ≤ M),
      mul_le_mul_of_nonneg_left hSR (by positivity : 0 ≤ Real.sqrt K * M)]
  refine (mul_le_mul_of_nonneg_left hc (by positivity : (0:ℝ) ≤ M * L^3)).trans ?_
  calc _ = 15 * (F * M * L^(fsk.polyDeg+3)) := by rw [pow_add]; ring
       _ ≤ _ := by
         change _ ≤ 15 * (F * ((K:ℝ)*n + Real.sqrt K * M * S) * L^(fsk.polyDeg+40))
         gcongr; omega

set_option exponentiation.threshold 1024

lemma h3Leakage {L : ℝ} {M : ℕ} (hL : 1 ≤ L) (hlog : (Nat.clog 2 M:ℝ) ≤ 4*L) :
    2^220 * M * L^3 * (2:ℝ)^(-(h3Prec L:ℝ)) ≤ 2^(-(h3Prec L:ℝ)/2) := by
  have hM : (M:ℝ) ≤ 2^(Nat.clog 2 M) := by exact_mod_cast Nat.le_pow_clog one_lt_two M
  have hJ : (⌈L⌉₊:ℝ) ≤ 2*L := by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ L)]
  have hL' : L ≤ (2:ℝ)^⌈L⌉₊ := (Nat.le_ceil L).trans (by exact_mod_cast (Nat.lt_two_pow_self (n:=⌈L⌉₊)).le)
  calc _ ≤ 2^220 * (2:ℝ)^(Nat.clog 2 M) * (2^⌈L⌉₊)^3 * (2:ℝ)^(-(h3Prec L:ℝ)) := by gcongr
       _ ≤ _ := by
         rw [← pow_mul, ← pow_add, ← pow_add, ← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0:ℝ)<2)]
         apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
         unfold h3Prec
         push_cast
         linarith [Nat.le_ceil L]

lemma h3Encoding_bounds (fsk : FiniteSynthSpec) {n M K S P N q aA aD GA GD : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (hK : 1 ≤ K) (hS : 1 ≤ S) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hq : (q:ℝ) ≤ 4 * paperLog (M/ε))
    (hP : (P:ℝ) ≤ 2^49*(M + 50*paperLog (M/ε))) (hN : (N:ℝ) ≤ 2^49 * (50*paperLog (M/ε)))
    (haA : (aA:ℝ) ≤ 2^160 * (S + M + paperLog (M/ε)))
    (haD : (aD:ℝ) ≤ 2^160 * (S + M + paperLog (M/ε)))
    (hGA : (GA:ℝ) ≤ 2^285 * h3GBase fsk n M K S (h3GateLog n M S ε))
    (hGD : (GD:ℝ) ≤ 2^285 * h3GBase fsk n M K S (h3GateLog n M S ε)) :
    let L := h3GateLog n M S ε
    let p := h3Prec L
    let aZ := retainedCounterAnc M P N q
    let GZ := retainedCounterCost fsk p M P N q
    let δZ := retainedCounterErr p M P N q
    let a := ((1+(aA+((1+aZ)+(1+aZ)+1)))+(1+aD)+1)+q
    let G := retainedLCUCost fsk p (GA + retainedLCUCost fsk p GZ GZ) GD + q + q
    let δ := retainedLCUErr p (0 + retainedLCUErr p δZ δZ) 0
    (a:ℝ) ≤ 2^170 * (S + M + paperLog (M/ε)) ∧
    (G:ℝ) ≤ 2^300 * h3GBase fsk n M K S L ∧
    0 ≤ δ ∧ δ ≤ (2:ℝ)^(-(p:ℝ)/2) := by
  intro L p aZ GZ δZ a G δ
  let J := paperLog (M/ε)
  have hJ : 1 ≤ J := paperLog_ge_one _
  have hL : 1 ≤ L := paperLog_ge_one _
  have hJL : J ≤ L := paperLog_Meps_le_L_gate hM hS hε
  have hlog : (Nat.clog 2 M:ℝ) ≤ 4*J := by
    have hM' : (0:ℝ) < M := Nat.cast_pos.mpr hM
    have h1 : paperLog (M:ℝ) ≤ J :=
      WUP.Foundations.paperLog_mono hM' ((le_div_iff₀ hε).mpr (by nlinarith))
    linarith [clog_two_le_two_mul_paperLog M]
  obtain ⟨hf,haZ⟩ := h3Flag_bounds hJ hM hq hlog hP hN
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold a aZ
    push_cast at haZ ⊢
    linarith only [haZ, hJ, hq, haA, haD, Nat.cast_nonneg (α:=ℝ) M, Nat.cast_nonneg (α:=ℝ) S]
  · let C := (ctrlCTGateMaxLen fsk p : ℝ)
    have hc : (ctrlLocalGateCount fsk p:ℝ) ≤ C := Nat.cast_le.mpr (le_max_right _ _)
    have hc0 : 0 ≤ C := (Nat.cast_nonneg _).trans hc
    have hfc := mul_le_mul_of_nonneg_right hf hc0
    have hNc := mul_le_mul_of_nonneg_right hN hc0
    have hNc' := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg N)
    have hb := h3CountFactor_le (n:=n) (M:=M) fsk hK hS hL
    have hj := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hJL 3) (Nat.cast_nonneg M)) hc0
    have hj' := mul_le_mul_of_nonneg_right (h3Factor_lower hM hJ).2 hc0
    have hc' := mul_le_mul_of_nonneg_right hJ hc0
    have hl := (h3GBase_bounds (n:=n) fsk hM hK hS hL).2.2.1
    unfold G GZ retainedCounterCost retainedLCUCost retainedDecCost
    unfold C at hc hfc hNc hNc' hj hj' hc'
    push_cast at hb hc hfc hNc hNc' hj hj' hc' ⊢
    linarith only [hb,hfc,hNc,hNc',hj,hj',hc',hc,hl,hJL,hq,hGA,hGD,hL]
  · unfold δ δZ retainedCounterErr retainedLCUErr retainedDecErr
    positivity
  · have hd : 0 ≤ (2:ℝ)^(-(p:ℝ)) := by positivity
    have hleak := h3Leakage (M:=M) hL (by linarith)
    have hfd := mul_le_mul_of_nonneg_right hf hd
    have hNd := mul_le_mul_of_nonneg_right hN hd
    have hj := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hJL 3) (Nat.cast_nonneg M)) hd
    have hj' := mul_le_mul_of_nonneg_right (h3Factor_lower hM hJ).2 hd
    have hd' := mul_le_mul_of_nonneg_right hJ hd
    unfold δ δZ retainedCounterErr retainedLCUErr retainedDecErr
    linarith only [hleak,hfd,hNd,hj,hj',hd',hd]

end WUP.GeneralTomography
