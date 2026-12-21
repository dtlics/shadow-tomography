import WUP.GeneralTomography.StructuralRetainedAssembly
import WUP.GeneralTomography.StructuralRetainedCost

noncomputable section
namespace WUP.GeneralTomography
open WUP.Foundations WUP.WeakMeasurement WUP.BlockEncoding
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 1024

lemma h3StageLogArg_half_le {M : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (j : Fin (peelingLevels ε)) :
    let l := peelingLevels ε - 1 - j.val
    let ξ := stageTVBudget M 1 ε j / 2
    paperLog (max 2 ((M : ℝ) * (peelingX M l : ℝ) / ξ)) ≤
      50 * paperLog ((M : ℝ) / ε) := by
  dsimp only
  rw [div_div_eq_mul_div]
  simpa only [pow_one, Nat.cast_ofNat] using
    stageLogArg_le_paperLog_Meps hM hε0 hε1 hMeps2 (k_q:=1) le_rfl (by omega) j

def h3Seg (M : ℕ) (Lξ : ℝ) := 2^60 * M * ⌈Lξ⌉₊
def h3Taylor (Lξ : ℝ) := 1024 * ⌈Lξ⌉₊
def h3Prec (L : ℝ) := 2^40 * ⌈L⌉₊

lemma h3Seg_pos {M : ℕ} {Lξ : ℝ} (hM : 1 ≤ M) (hL : 1 ≤ Lξ) : 1 ≤ h3Seg M Lξ := by
  have hh : 0 < ⌈Lξ⌉₊ := Nat.ceil_pos.mpr (by linarith)
  unfold h3Seg
  exact Nat.succ_le_of_lt (by positivity)

lemma h3Prec_pos {L : ℝ} (hL : 1 ≤ L) : 1 ≤ h3Prec L := by
  have hh : 0 < ⌈L⌉₊ := Nat.ceil_pos.mpr (by linarith)
  unfold h3Prec
  exact Nat.succ_le_of_lt (by positivity)

lemma h3Seg_ge (M : ℕ) {LX Lξ : ℝ} (hL : LX ≤ Lξ) :
    (2:ℝ)^60 * M * LX ≤ (h3Seg M Lξ : ℝ) := by
  unfold h3Seg
  push_cast
  norm_num; gcongr; exact hL.trans (Nat.le_ceil _)


lemma h3SimBudget {M T X : ℕ} {ξ Lξ L δ : ℝ}
    (hM : 1 ≤ M) (hX : 1 ≤ X) (hξ : 0 < ξ) (hξ1 : ξ ≤ 1)
    (hT : 1 ≤ T) (hTle : (T:ℝ) ≤ 5 * Lξ)
    (hdef : Lξ = paperLog (max 2 ((M:ℝ)*X/ξ)))
    (hL : 1 ≤ L) (hle : Lξ ≤ 50 * L)
    (hδ : 0 ≤ δ) (hd : δ ≤ (2:ℝ)^(-(h3Prec L:ℝ)/2)) :
    retainedSimErr (h3Prec L) (h3Seg M Lξ) (h3Taylor Lξ) δ ≤ ξ / 6 / T := by
  let J := ⌈Lξ⌉₊
  let B := (2:ℝ)^J
  let m := h3Taylor Lξ
  let p := h3Prec L
  let r := h3Seg M Lξ
  have hJ : Lξ ≤ (J:ℝ) := Nat.le_ceil _
  have hL1 : 1 ≤ Lξ := hdef.symm ▸ paperLog_ge_one _
  have hJ1 : 1 ≤ J := Nat.ceil_pos.mpr (by linarith)
  have hB : 2 ≤ B := le_self_pow₀ (by norm_num) (by omega)
  have hB1 : 1 ≤ B := by linarith
  have hB0 : 0 < B := by linarith
  have hJB : (J:ℝ) ≤ B := by
    unfold B
    exact_mod_cast (Nat.lt_two_pow_self (n:=J)).le
  have harg : (M:ℝ)*X/ξ ≤ B := by
    refine (le_max_right 2 _).trans ?_
    unfold B
    rw [← Real.rpow_natCast, ← Real.logb_le_iff_le_rpow one_lt_two (by positivity)]
    exact (logb_two_le_paperLog _).trans (hdef ▸ hJ)
  have hMR : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hXR : (1:ℝ) ≤ X := by exact_mod_cast hX
  have hMB : (M:ℝ) ≤ B := by
    refine le_trans ((le_div_iff₀ hξ).mpr ?_) harg
    gcongr
    linarith
  have hξB : 1 ≤ B * ξ := (one_le_mul_of_one_le_of_one_le hMR hXR).trans
    ((div_le_iff₀ hξ).mp harg)
  have hp : 1024 * (J:ℝ) ≤ (p:ℝ) / 2 := by
    dsimp [p, h3Prec]
    push_cast
    have hj : (J:ℝ) < Lξ + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith [Nat.le_ceil L]
  have hm : (2:ℝ)^m = B^1024 := by
    unfold m h3Taylor B J
    rw [mul_comm, pow_mul]
  have hd' : (2:ℝ)^(-(p:ℝ)/2) ≤ (B^1024)⁻¹ := by
    rw [← hm, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    change -(p:ℝ)/2 ≤ -((1024 * J : ℕ):ℝ)
    push_cast
    linarith
  have hp' : (2:ℝ)^(-(p:ℝ)) ≤ (B^1024)⁻¹ :=
    le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) p])) hd'
  have hs : Real.sqrt (16 * (2:ℝ)^(-(m:ℤ))) = 4 / B^512 := by
    rw [zpow_neg, zpow_natCast, hm, show (16:ℝ) * (B^1024)⁻¹ = (4 / B^512)^2 by
      rw [div_pow, ← pow_mul B 512 2]; norm_num [div_eq_mul_inv]]
    exact Real.sqrt_sq (by positivity)
  have hr : (r:ℝ) ≤ 2^60 * B * B := by
    change ((2^60 * M * J : ℕ):ℝ) ≤ _
    push_cast
    gcongr; norm_num
  have ht : (T:ℝ) ≤ 5 * B := by linarith
  have hm' : (m:ℝ) ≤ 1024 * B := by
    change ((1024 * J : ℕ):ℝ) ≤ _
    push_cast
    gcongr
  have he : (2:ℝ)^h7QLen m ≤ 2052 * B := by
    have he' : (2:ℝ)^h7QLen m ≤ 2 * ((m:ℝ) + 2) := by exact_mod_cast h7QLen_pow_le m
    linarith
  have ht0 : (0:ℝ) < T := Nat.cast_pos.mpr hT
  have hi : (B^1024)⁻¹ ≤ (B^512)⁻¹ :=
    by rw [← one_div, ← one_div]; exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hB1 (by omega))
  have hδ' := (hd.trans hd').trans hi
  have hp'' := hp'.trans hi
  rw [le_div_iff₀ ht0, le_div_iff₀ (by norm_num : (0:ℝ)<6)]
  change (3 * (r:ℝ) * ((m:ℝ) * δ + 2 * ((2:ℝ)^h7QLen m * (2:ℝ)^(-(p:ℝ)))) +
    (r:ℝ) * Real.sqrt (16 * (2:ℝ)^(-(m:ℤ)))) * T * 6 ≤ ξ
  rw [hs]
  calc
    _ ≤ (3 * (2^60 * B * B) * (1024 * B * (B^512)⁻¹ +
        2 * (2052 * B * (B^512)⁻¹)) + (2^60 * B * B) * (4 / B^512)) * (5 * B) * 6 := by
          gcongr
    _ ≤ (2^80 * B^4) / B^512 := by
          simp only [div_eq_mul_inv]
          nlinarith only [show 0 ≤ B^4 * (B^512)⁻¹ by positivity,
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB1 (by decide : 3 ≤ 4))
              (by positivity : 0 ≤ (B^512)⁻¹)]
    _ ≤ 1 / B := by
          rw [div_le_div_iff₀ (by positivity) hB0, one_mul]
          calc _ ≤ B^80 * B^4 * B := by gcongr
               _ = B^85 := by ring
               _ ≤ _ := pow_le_pow_right₀ hB1 (by decide)
    _ ≤ ξ := (div_le_iff₀ hB0).mpr (by rwa [mul_comm])


def h3GateLog (n M S : ℕ) (ε : ℝ) :=
  paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε))

def h3GBase (fsk : FiniteSynthSpec) (n M K S : ℕ) (L : ℝ) :=
  max 1 fsk.constC * (2:ℝ)^(100*fsk.polyDeg) *
    ((K:ℝ)*n + Real.sqrt K * M * S) * L^(fsk.polyDeg+40)

lemma h3Taylor_le {Lξ L : ℝ} (hL : 1 ≤ L) (hLξ : 1 ≤ Lξ) (hle : Lξ ≤ 50*L) :
    (h3Taylor Lξ : ℝ) ≤ 2^16 * L := by
  unfold h3Taylor
  push_cast
  linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ Lξ)]

lemma h3Width_le {M S P a : ℕ} {Lξ L : ℝ}
    (hL : 1 ≤ L) (hLξ : 1 ≤ Lξ) (hle : Lξ ≤ 50*L)
    (hP : (P:ℝ) ≤ 2^49 * (M + Lξ))
    (ha : (a:ℝ) ≤ 2^170 * (S + M + L)) :
    ((h7AncCount (h3Taylor Lξ) a + 2 * (M + P) : ℕ) : ℝ) ≤ 2^180 * (S + M + L) := by
  have hclog (n : ℕ) : Nat.clog 2 n ≤ n :=
    (Nat.clog_le_iff_le_pow one_lt_two).mpr (Nat.le_of_lt Nat.lt_two_pow_self)
  have hw : h7AncCount (h3Taylor Lξ) a ≤ 12 * h3Taylor Lξ + 4 * a + 35 := by
    rw [h7AncCount_formula]
    have hq := hclog (h3Taylor Lξ + 2)
    have hc := hclog (h3Taylor Lξ + 1)
    unfold h7QLen counterBits
    omega
  have hw' := Nat.cast_le (α:=ℝ) |>.mpr hw
  push_cast at hw' ⊢
  linarith [h3Taylor_le hL hLξ hle, Nat.cast_nonneg (α:=ℝ) M, Nat.cast_nonneg (α:=ℝ) S]

lemma h3GateCount_le (fsk : FiniteSynthSpec) {q : ℕ} (hq : q ≤ 10) {L : ℝ} (hL : 1 ≤ L) :
    (fsk.gateCount q (h3Prec L):ℝ) ≤
      max 1 fsk.constC * (2:ℝ)^(100*fsk.polyDeg) * L^fsk.polyDeg := by
  have hp : (h3Prec L:ℝ) ≤ 2^41 * L := by
    unfold h3Prec
    push_cast
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ L)]
  refine (fsk.gateCount_poly q _ (h3Prec_pos hL)).trans ?_
  calc
    _ ≤ max 1 fsk.constC * ((2:ℝ)^10)^fsk.polyDeg * (2^41 * L)^fsk.polyDeg := by
      have h := fsk.constC_pos
      gcongr
      · exact le_max_right _ _
      · norm_num
    _ = max 1 fsk.constC * (2:ℝ)^((10+41)*fsk.polyDeg) * L^fsk.polyDeg := by
      rw [add_mul, pow_add, mul_pow, pow_mul, pow_mul]
      ring
    _ ≤ _ := by
      have : 0 ≤ L := by linarith
      gcongr <;> norm_num

lemma h3GBase_bounds (fsk : FiniteSynthSpec) {n M K S : ℕ} {L : ℝ}
    (hM : 1 ≤ M) (hK : 1 ≤ K) (hS : 1 ≤ S) (hL : 1 ≤ L) :
    let B := h3GBase fsk n M K S L
    (M:ℝ) ≤ B ∧ (S:ℝ) ≤ B ∧ L ≤ B ∧ (fsk.gateCount 2 (h3Prec L):ℝ) ≤ B := by
  intro B
  let F := max 1 fsk.constC * (2:ℝ)^(100*fsk.polyDeg)
  let Y := (K:ℝ)*n + Real.sqrt K * M * S
  have hF : 1 ≤ F := one_le_mul_of_one_le_of_one_le (le_max_left _ _) (one_le_pow₀ (by norm_num))
  have hMR : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hSR : (1:ℝ) ≤ S := by exact_mod_cast hS
  have hKR : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hsq : 1 ≤ Real.sqrt K := by simpa using Real.sqrt_le_sqrt hKR
  have hYM : (M:ℝ) ≤ Y := by
    unfold Y
    nlinarith [mul_le_mul_of_nonneg_right hsq (by positivity : (0:ℝ) ≤ M),
      mul_le_mul_of_nonneg_left hSR (by positivity : 0 ≤ Real.sqrt K * M)]
  have hYS : (S:ℝ) ≤ Y := by
    unfold Y
    nlinarith [one_le_mul_of_one_le_of_one_le hsq hMR,
      mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le hsq hMR) (by positivity : (0:ℝ) ≤ S)]
  have hY := hMR.trans hYM
  have hLp : 1 ≤ L^(fsk.polyDeg+40) := one_le_pow₀ hL
  have hYB : Y ≤ B := by
    change Y ≤ F * Y * L^(fsk.polyDeg+40)
    exact (le_mul_of_one_le_left (by linarith) hF).trans (le_mul_of_one_le_right (by positivity) hLp)
  refine ⟨hYM.trans hYB, hYS.trans hYB, ?_, (h3GateCount_le fsk (by decide : 2 ≤ 10) hL).trans ?_⟩
  · exact (le_self_pow₀ hL (by omega : fsk.polyDeg+40 ≠ 0)).trans
      (le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le hF hY))
  · change F * L^fsk.polyDeg ≤ F * Y * L^(fsk.polyDeg+40)
    gcongr
    · exact le_mul_of_one_le_right (by linarith) hY
    · omega

lemma h3Gates_le (fsk : FiniteSynthSpec) {n M K S T a G : ℕ} {ε Lξ : ℝ}
    (hM : 1 ≤ M) (hK : 1 ≤ K) (hS : 1 ≤ S) (hε : 0 < ε)
    (hLξ : 1 ≤ Lξ) (hle : Lξ ≤ 50 * paperLog (M/ε)) (hT : (T:ℝ) ≤ 5 * Lξ)
    (ha : (a:ℝ) ≤ 2^170 * (S + M + paperLog (M/ε)))
    (hG : (G:ℝ) ≤ 2^300 * h3GBase fsk n M K S (h3GateLog n M S ε)) :
    (T:ℝ) * retainedSimGates fsk (h3Prec (h3GateLog n M S ε))
      (h3Seg M Lξ) (h3Taylor Lξ) a G ≤ h3StageWork fsk n M K S ε / 4 := by
  let L := h3GateLog n M S ε
  let B := h3GBase fsk n M K S L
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
  obtain ⟨hMB, hSB, hLB, hGB⟩ := h3GBase_bounds (n:=n) fsk hM hK hS hL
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
      unfold B h3GBase L h3GateLog h3StageWork
      rw [pow_add, pow_add]
      ring

end WUP.GeneralTomography
