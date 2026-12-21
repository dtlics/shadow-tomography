import WUP.GeneralTomography.StructuralRetainedH3
import WUP.ADAPTGradients.StructuralSweepCost


open scoped BigOperators Matrix ComplexOrder Kronecker RealInnerProductSpace
open WUP.Foundations WUP.WeakMeasurement WUP.BlockEncoding
open scoped Matrix.Norms.L2Operator
open WUP.Foundations.CostedBatchProtocol

namespace WUP.GeneralTomography
noncomputable section

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

/- The effective gate budget uses one shared SELECT. The label register,
the counters and the sampler workspace keep their actual widths. -/

lemma sweepEncoding_bounds (fsk : FiniteSynthSpec) {n M K S P N q aA aD GA GD : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (hK : 1 ≤ K) (hS : 1 ≤ S) (hMS : M ≤ S) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hq : (q:ℝ) ≤ 4 * paperLog (M/ε))
    (hP : (P:ℝ) ≤ 2^49*(M + 50*paperLog (M/ε))) (hN : (N:ℝ) ≤ 2^49 * (50*paperLog (M/ε)))
    (haA : (aA:ℝ) ≤ 2^160 * (S + M + paperLog (M/ε)))
    (haD : (aD:ℝ) ≤ 2^160 * (S + M + paperLog (M/ε)))
    (hGA : (GA:ℝ) ≤ 2^285 * h3GBase fsk n 1 K S (h3GateLog n M S ε))
    (hGD : (GD:ℝ) ≤ 2^285 * h3GBase fsk n 1 K S (h3GateLog n M S ε)) :
    let L := h3GateLog n M S ε
    let p := h3Prec L
    let aZ := retainedCounterAnc M P N q
    let GZ := retainedCounterCost fsk p M P N q
    let δZ := retainedCounterErr p M P N q
    let a := ((1+(aA+((1+aZ)+(1+aZ)+1)))+(1+aD)+1)+q
    let G := retainedLCUCost fsk p (GA + retainedLCUCost fsk p GZ GZ) GD + q + q
    let δ := retainedLCUErr p (0 + retainedLCUErr p δZ δZ) 0
    (a:ℝ) ≤ 2^170 * (S + M + paperLog (M/ε)) ∧
    (G:ℝ) ≤ 2^300 * h3GBase fsk n 1 K S L ∧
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
    have hb : (M:ℝ) * L^3 * (ctrlCTGateMaxLen fsk (h3Prec L) : ℝ) ≤
        15 * h3GBase fsk n 1 K S L := by
      calc _ ≤ (S:ℝ) * L^3 * (ctrlCTGateMaxLen fsk (h3Prec L) : ℝ) := by gcongr
           _ ≤ _ := by simpa [h3GBase] using h3CountFactor_le (n:=n) (M:=S) fsk hK le_rfl hL
    have hj := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hJL 3) (Nat.cast_nonneg M)) hc0
    have hj' := mul_le_mul_of_nonneg_right (h3Factor_lower hM hJ).2 hc0
    have hc' := mul_le_mul_of_nonneg_right hJ hc0
    have hl := (h3GBase_bounds (n:=n) fsk le_rfl hK hS hL).2.2.1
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

lemma sweepGates_le (fsk : FiniteSynthSpec) {n M K S T a G : ℕ} {ε Lξ : ℝ}
    (hM : 1 ≤ M) (hK : 1 ≤ K) (hS : 1 ≤ S) (hMS : M ≤ S) (hε : 0 < ε)
    (hLξ : 1 ≤ Lξ) (hle : Lξ ≤ 50 * paperLog (M/ε)) (hT : (T:ℝ) ≤ 5 * Lξ)
    (ha : (a:ℝ) ≤ 2^170 * (S + M + paperLog (M/ε)))
    (hG : (G:ℝ) ≤ 2^300 * h3GBase fsk n 1 K S (h3GateLog n M S ε)) :
    (T:ℝ) * retainedSimGates fsk (h3Prec (h3GateLog n M S ε))
      (h3Seg M Lξ) (h3Taylor Lξ) a G ≤ sweepStageWork fsk n M K S ε / 4 := by
  let L := h3GateLog n M S ε
  let B := h3GBase fsk n 1 K S L
  have hL : 1 ≤ L := paperLog_ge_one _
  have hLL : paperLog (M/ε) ≤ L := paperLog_Meps_le_L_gate hM hS hε
  have hle' : Lξ ≤ 50 * L := by linarith
  have ht : (T:ℝ) ≤ 2^8 * L := by linarith
  have hr : (h3Seg M Lξ : ℝ) ≤ 2^66 * M * L := by
    unfold h3Seg
    push_cast
    have hj : (⌈Lξ⌉₊:ℝ) ≤ 64*L := by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ Lξ)]
    nlinarith only [mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg M)]
  have hm := h3Taylor_le hL hLξ hle'
  have hm1 : 1 ≤ h3Taylor Lξ := by
    have h := Nat.ceil_pos.mpr (by linarith : 0 < Lξ)
    unfold h3Taylor
    omega
  obtain ⟨_, hSB, hLB, hGB⟩ := h3GBase_bounds (n:=n) fsk le_rfl hK hS hL
  have hMB : (M:ℝ) ≤ B := (Nat.cast_le.mpr hMS).trans hSB
  have hB : 1 ≤ B := hL.trans hLB
  have hsum : (G:ℝ) + a + h3Taylor Lξ + fsk.gateCount 2 (h3Prec L) ≤ 2^301 * B := by
    linarith only [hMB, hSB, hLB, hGB, hG, ha, hLL, hB, hm]
  have hg := Nat.cast_le (α:=ℝ) |>.mpr (retainedSimGates_le fsk (h3Prec L) (h3Seg M Lξ) _ a G hm1)
  push_cast at hg
  refine (mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg T)).trans ?_
  calc
    _ ≤ (2^8 * L) * (65536 * (2^66 * M * L) * (2^16 * L) * (2^301 * B)) := by
      gcongr
    _ = 2^407 * M * B * L^3 := by ring
    _ ≤ 2^498 * M * B * L^10 := by gcongr <;> norm_num
    _ = _ := by
      unfold B h3GBase L h3GateLog sweepStageWork
      rw [pow_add, pow_add]
      rw [Nat.cast_one,mul_one]
      ring

lemma sweepCompactOverhead_le (fsk : FiniteSynthSpec) {n M K S T B h A : ℕ} {ε L : ℝ}
    (hn : 1 ≤ n) (hM : 1 ≤ M) (hK : 1 ≤ K) (hS : 1 ≤ S)
    (hL : 1 ≤ L) (hle : L ≤ paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε)))
    (hT : (T : ℝ) ≤ 250 * L) (hh : (h : ℝ) ≤ 2^20 * L)
    (hB : (B : ℝ) ≤ 2^25 * L)
    (hA : (A : ℝ) ≤ 2^180 * ((S : ℝ) + M + L)) :
    2^120 * ((M : ℝ) + L) * L^5 +
      (((T + 1) * (A + B*h*(K*n)) : ℕ) : ℝ) ≤ sweepStageWork fsk n M K S ε / 2 := by
  let U := (K : ℝ) * n + Real.sqrt (K : ℝ) * S
  have hm : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hk : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hs : (1 : ℝ) ≤ S := by exact_mod_cast hS
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hrt : 1 ≤ Real.sqrt (K : ℝ) := by simpa using Real.sqrt_le_sqrt hk
  have hkn : (K : ℝ) * n ≤ U := le_add_of_nonneg_right (by positivity)
  have hU : 1 ≤ U := (one_le_mul_of_one_le_of_one_le hk hn').trans hkn
  have hsu : (S : ℝ) ≤ U :=
    (le_mul_of_one_le_left (by positivity) hrt).trans
      (le_add_of_nonneg_left (by positivity))
  let V := (M : ℝ) * U
  have hmu : (M : ℝ) ≤ V := le_mul_of_one_le_right (by positivity) hU
  have huv : U ≤ V := le_mul_of_one_le_left (by linarith) hm
  have hv : 1 ≤ V := hU.trans huv
  have hl : L ≤ V * L := le_mul_of_one_le_left (by linarith) hv
  have hv' : V ≤ V * L := le_mul_of_one_le_right (by linarith) hL
  have hms : (S : ℝ) + M + L ≤ 3 * (V*L) := by linarith
  have hml : (M : ℝ) + L ≤ 2 * (V*L) := by linarith
  have hK' := hkn.trans huv
  have hT' : (T : ℝ) + 1 ≤ 251 * L := by linarith
  have h2 : (A : ℝ) ≤ 2^180 * (3 * (V*L)) := hA.trans (by gcongr)
  have h3 : 1 ≤ max 1 fsk.constC := le_max_left _ _
  have h4 : (1 : ℝ) ≤ 2 ^ (100 * fsk.polyDeg) := one_le_pow₀ (by norm_num)
  have h5 : L ^ 6 ≤ paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε)) ^ (fsk.polyDeg+50) :=
    (pow_le_pow_left₀ (by linarith) hle 6).trans (pow_le_pow_right₀ (hL.trans hle) (by omega))
  push_cast
  calc _ ≤ 2^120 * (2 * (V*L)) * L^5 +
        (251 * L) * (2^180 * (3 * (V*L)) + (2^25 * L)*(2^20 * L)*V) := by gcongr
       _ ≤ 2^500 * V * L^6 / 2 := by
         have ht (k : ℕ) (h : k ≤ 6) : V * L^k ≤ V * L^6 :=
           mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL h) (by linarith)
         linarith only [ht 2 (by decide), ht 3 (by decide), show 0 ≤ V * L^6 by positivity]
       _ ≤ _ := by
         unfold sweepStageWork
         rw [mul_assoc _ (M : ℝ) U]
         gcongr
         exact (le_mul_of_one_le_right (by positivity) h3).trans
           (le_mul_of_one_le_right (by positivity) h4)


end
end WUP.GeneralTomography

