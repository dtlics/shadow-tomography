import WUP.GeneralTomography.StructuralRetainedOverhead
noncomputable section
namespace WUP.GeneralTomography
open WUP.Foundations WUP.WeakMeasurement WUP.BlockEncoding

set_option maxHeartbeats 1600000
set_option exponentiation.threshold 1024

/-- Reading a compact seed and generating the circuit dispatch table. -/
def h3CompactDispatch (T p W : ℕ) : ℕ :=
  T * (sramAluCost W + p * (1 + 2 * sramAluCost W) + sramAluCost W + sramMemOpCost T W) +
  (T + 1) * (32 * (sramAluCost W + sramMulCost W + sramMemOpCost T W))

lemma h3CompactPost_le {M P N T p w : ℕ} {L Lξ : ℝ}
    (hM : 1 ≤ M) (hL : 1 ≤ L) (hξ : Lξ ≤ 50 * L)
    (hclog : (Nat.clog 2 M : ℝ) ≤ 2 * L)
    (hP : (P : ℝ) ≤ (2 : ℝ) ^ 49 * ((M : ℝ) + Lξ))
    (hN : N < 2 ^ w) (hw : (w : ℝ) ≤ 2200 * Lξ * Lξ)
    (hξ0 : 0 ≤ Lξ)
    (hT : (T : ℝ) ≤ 5 * Lξ) (hp : (p : ℝ) ≤ 200 * Lξ) :
    let W := h3Word M w Lξ
    ((T*p + h3CompactDispatch T p W + h3Post M P W : ℕ) : ℝ) ≤
      2 ^ 120 * ((M : ℝ) + L) * L ^ 5 := by
  intro W
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hL0 : 0 ≤ L := by linarith
  have hW1 : 1 ≤ W := by unfold W h3Word; omega
  have hW : (W : ℝ) ≤ 2^24 * L^2 := by
    have h1 := Nat.ceil_lt_add_one hξ0
    have h2 : (w : ℝ) ≤ 2200 * (50 * L) * (50 * L) := hw.trans (by gcongr)
    unfold W h3Word
    push_cast
    nlinarith
  have hc : Nat.clog 2 T ≤ T := (Nat.clog_le_iff_le_pow (by norm_num)).mpr Nat.lt_two_pow_self.le
  have hs : sramMemOpCost T W ≤ T + 1 + W := by
    unfold sramMemOpCost sramAddrWidth sramWordWidth
    omega
  have ht : (T : ℝ) + 1 ≤ 251 * L := by linarith
  have hsq : L ≤ L^2 := by nlinarith
  have hsq' : 1 ≤ L^2 := hL.trans hsq
  have hfour : L^2 ≤ L^4 := pow_le_pow_right₀ hL (by decide)
  have hm : (sramMemOpCost T W : ℝ) ≤ 2^25 * L^2 := by
    have ha := (Nat.cast_le (α := ℝ)).mpr hs
    push_cast at ha
    linarith
  have hu : (sramAluCost W : ℝ) ≤ 2^26 * L^2 := by
    unfold sramAluCost sramWordWidth
    rw [max_eq_right hW1]
    push_cast
    linarith
  have hv : (sramMulCost W : ℝ) ≤ 2^52 * L^4 := by
    unfold sramMulCost sramWordWidth
    rw [max_eq_right hW1]
    push_cast
    calc
      _ ≤ 16 * (2^24 * L^2)^2 := by gcongr
      _ = _ := by ring
  have hp' : (p : ℝ) ≤ 10000 * L^2 := by linarith
  have ha : 1 + 2 * (sramAluCost W : ℝ) ≤ 2^28 * L^2 := by linarith
  have hx := mul_le_mul hp' ha (by positivity) (by positivity)
  have ht' : (T : ℝ) ≤ 251 * L := by linarith
  have hf : (sramAluCost W : ℝ) + p * (1 + 2 * (sramAluCost W : ℝ)) +
      sramAluCost W + sramMemOpCost T W ≤ 2^44 * L^4 := by linarith
  have hg : 32 * ((sramAluCost W : ℝ) + sramMulCost W + sramMemOpCost T W) ≤
      2^58 * L^4 := by linarith
  have hd : (h3CompactDispatch T p W : ℝ) ≤ 2^68 * L^5 := by
    unfold h3CompactDispatch
    push_cast
    calc
      _ ≤ 251 * L * (2^44 * L^4) + 251 * L * (2^58 * L^4) := by gcongr
      _ ≤ _ := by linarith [show 0 ≤ L^5 by positivity]
  have hold := h3Post_le hM hL hξ hclog hP hN hw hξ0 hT hp
  change ((T*p + h3Dispatch M P T p W + h3Post M P W : ℕ) : ℝ) ≤ _ at hold
  have hA : 1 ≤ (M : ℝ) + L := by linarith
  have h5 : L^5 ≤ ((M : ℝ)+L) * L^5 := le_mul_of_one_le_left (by positivity) hA
  have h4 : 2^100 * ((M : ℝ)+L) * L^4 ≤ 2^100 * ((M : ℝ)+L) * L^5 := by
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by decide)) (by positivity)
  rw [Nat.cast_add, Nat.cast_add] at hold ⊢
  linarith [(Nat.cast_nonneg (h3Dispatch M P T p W) : (0:ℝ) ≤ _), show 0 ≤ L^5 by positivity]

lemma h3CompactOverhead_le (fsk : FiniteSynthSpec) {n M K S T B h A : ℕ} {ε L : ℝ}
    (hn : 1 ≤ n) (hM : 1 ≤ M) (hK : 1 ≤ K) (hS : 1 ≤ S)
    (hL : 1 ≤ L) (hle : L ≤ paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε)))
    (hT : (T : ℝ) ≤ 250 * L) (hh : (h : ℝ) ≤ 2^20 * L)
    (hB : (B : ℝ) ≤ 2^25 * L)
    (hA : (A : ℝ) ≤ 2^180 * ((S : ℝ) + M + L)) :
    2^120 * ((M : ℝ) + L) * L^5 +
      (((T + 1) * (A + B*h*(K*n)) : ℕ) : ℝ) ≤ h3StageWork fsk n M K S ε / 2 := by
  let U := (K : ℝ) * n + Real.sqrt (K : ℝ) * M * S
  have hm : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hk : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hs : (1 : ℝ) ≤ S := by exact_mod_cast hS
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hrt : 1 ≤ Real.sqrt (K : ℝ) := by simpa using Real.sqrt_le_sqrt hk
  have hkn : (K : ℝ) * n ≤ U := le_add_of_nonneg_right (by positivity)
  have hU : 1 ≤ U := (one_le_mul_of_one_le_of_one_le hk hn').trans hkn
  have hsu : (S : ℝ) ≤ U :=
    (le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le hrt hm)).trans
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
         unfold h3StageWork
         rw [mul_assoc _ (M : ℝ) U]
         gcongr
         exact (le_mul_of_one_le_right (by positivity) h3).trans
           (le_mul_of_one_le_right (by positivity) h4)

end WUP.GeneralTomography
end
