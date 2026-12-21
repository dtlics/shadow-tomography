import WUP.GeneralTomography.StructuralRetainedSimInput
import WUP.GeneralTomography.SharpRetainedH3

/-! Exact integer operands for active two-bank pulses. -/
namespace WUP.GeneralTomography
open WUP.Foundations WUP.WeakMeasurement
set_option maxHeartbeats 900000

/-- Ceiling of the square root for positive cutoffs. -/
def retainedQ (N : ℕ) : ℕ := Nat.sqrt (N-1) + 1

lemma retainedQ_pos (N : ℕ) : 0 < retainedQ N := Nat.succ_pos _

lemma retainedQ_sq (N : ℕ) : N ≤ retainedQ N ^ 2 := by
  have h := Nat.lt_succ_sqrt (N-1)
  simp only [Nat.succ_eq_add_one] at h
  unfold retainedQ
  rw [sq]
  omega

lemma retainedQ_le {N : ℕ} (hN : 1 ≤ N) : retainedQ N ≤ N := by
  unfold retainedQ
  have h := Nat.sqrt_le_self (N-1)
  omega

lemma retainedQ_upper {N : ℕ} {L : ℝ} (hN : (N:ℝ) ≤ 2^49 * L) (hL : 1 ≤ L) :
    64 * (retainedQ N : ℝ) ≤ 2^32 * L := by
  have hsq : ((Nat.sqrt (N-1) : ℕ) : ℝ)^2 ≤ (N:ℝ) := by
    exact_mod_cast (show (Nat.sqrt (N-1))^2 ≤ N by
      rw [sq]; exact (Nat.sqrt_le _).trans (Nat.sub_le _ _))
  unfold retainedQ
  push_cast
  nlinarith [sq_nonneg (L-1), mul_nonneg (show 0 ≤ (Nat.sqrt (N-1) : ℝ) by positivity)
    (sub_nonneg.mpr hL)]

def h3OperandBits (T p N q B h : ℕ) : ℕ :=
  12 * (sharpRamWordBits T p N + q + Nat.clog 2 B + Nat.clog 2 h + p + 2)

def h3Linear (X Y Q B h : ℕ) : ℕ :=
  256 * X * Q * Y * 2^(Nat.clog 2 B) * 2^(Nat.clog 2 h) * (2*h)

def h3Quadratic (X B h : ℕ) : ℕ :=
  X^2 * 2^(Nat.clog 2 B) * (2^(Nat.clog 2 h))^2

def h3Common (Y B h : ℕ) : ℕ := Y^2 * B * (2*h)^2

def h3DurationNum (m q X Y Q B h : ℕ) : ℕ :=
  (2*m+1)^2 * 2^q * (h3Linear X Y Q B h + h3Quadratic X B h)

def h3DurationDen (p Y B h : ℕ) : ℕ :=
  (2^(p+1))^2 * h3Common Y B h


noncomputable section

def h3CoeffA (B h : ℕ) : ℝ :=
  (B:ℝ)/2^(Nat.clog 2 B) * (2*(h:ℝ)/2^(Nat.clog 2 h))

def h3CoeffD (B h : ℕ) : ℝ :=
  (B:ℝ)/2^(Nat.clog 2 B) * (2*(h:ℝ)/2^(Nat.clog 2 h))^2

def h3ExactAlpha (q Q B h : ℕ) (β : ℝ) : ℝ :=
  (2^q : ℝ) * (4*β*(64*(Q:ℝ))/h3CoeffA B h + β^2/h3CoeffD B h)

variable {T p N q B h X Y Q : ℕ}

lemma h3Coeff_lower (hB : 1 ≤ B) (hh : 1 ≤ h) :
    1/2 ≤ h3CoeffA B h ∧ 1/2 ≤ h3CoeffD B h := by
  have hc : 1/2 ≤ (B:ℝ)/2^(Nat.clog 2 B) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity), one_mul, mul_comm]
    exact_mod_cast pow_clog_two_le_two_mul hB
  have hd : 1 ≤ 2*(h:ℝ)/2^(Nat.clog 2 h) := by
    rw [le_div_iff₀ (by positivity), one_mul]
    exact_mod_cast pow_clog_two_le_two_mul hh
  exact ⟨hc.trans (le_mul_of_one_le_right (by positivity) hd),
    hc.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hd (n := 2)))⟩

lemma h3Operands_eq (X Q : ℕ) (hY : 0 < Y) (hB : 0 < B) (hh : 0 < h) :
    (h3Linear X Y Q B h : ℝ) / h3Common Y B h =
      4*((X:ℝ)/Y)*(64*(Q:ℝ))/h3CoeffA B h ∧
    (h3Quadratic X B h : ℝ) / h3Common Y B h =
      ((X:ℝ)/Y)^2/h3CoeffD B h := by
  unfold h3Linear h3Quadratic h3Common h3CoeffA h3CoeffD
  push_cast
  constructor <;> field_simp
  ring


lemma h3Duration_eq (q X Q : ℕ) (hY : 0 < Y) (hB : 0 < B) (hh : 0 < h)
    (m : Fin (2^p)) :
    (gridMid p m)^2 * h3ExactAlpha q Q B h ((X:ℝ)/Y) =
      (h3DurationNum m.val q X Y Q B h : ℝ)/h3DurationDen p Y B h := by
  obtain ⟨hu,hv⟩ := h3Operands_eq X Q hY hB hh
  unfold h3ExactAlpha h3DurationNum h3DurationDen gridMid
  rw [← hu, ← hv, ← add_div]
  push_cast
  rw [div_pow, ← mul_div_assoc, div_mul_div_comm]; ring

lemma h3Choice_eq (X Q : ℕ) (hY : 0 < Y) (hB : 0 < B) (hh : 0 < h) :
    let u := 4*((X:ℝ)/Y)*(64*(Q:ℝ))/h3CoeffA B h
    let v := ((X:ℝ)/Y)^2/h3CoeffD B h
    (h3Linear X Y Q B h : ℝ)/((h3Linear X Y Q B h + h3Quadratic X B h : ℕ):ℝ) =
      u / (u + v) := by
  obtain ⟨hu,hv⟩ := h3Operands_eq X Q hY hB hh
  have hne : (h3Common Y B h : ℝ) ≠ 0 := by unfold h3Common; positivity
  dsimp only
  rw [← hu, ← hv, ← add_div, div_div_div_cancel_right₀ hne, Nat.cast_add]

lemma h3ExactAlpha_upper {q M N : ℕ} {Lξ β cA cD : ℝ}
    (hq : 2^q ≤ 2*M) (hN : (N:ℝ) ≤ 2^49 * Lξ)
    (hL : 1 ≤ Lξ) (hβ : 0 < β) (hβ' : β ≤ 32768)
    (hcA : 1/2 ≤ cA) (hcD : 1/2 ≤ cD) :
    2 * ((2^q : ℝ)*(4*β*(64*(retainedQ N:ℝ))/cA+β^2/cD)) ≤ (h3Seg M Lξ:ℝ) := by
  have hs := retainedQ_upper hN hL
  have hcA' : 0 < cA := by linarith
  have hcD' : 0 < cD := by linarith
  have hq' : (2:ℝ)^q ≤ 2*M := by exact_mod_cast hq
  have hsum : 4*β*(64*(retainedQ N:ℝ))/cA+β^2/cD ≤ 2^58 * Lξ := by
    calc _ ≤ 4*32768*(2^32*Lξ)/(1/2) + 32768^2/(1/2) := by gcongr
         _ ≤ _ := by linarith
  refine le_trans ?_ (h3Seg_ge M (le_refl Lξ))
  calc _ ≤ 2 * (2*M * (2^58 * Lξ)) := by gcongr
       _ = _ := by ring



lemma h3OperandBits_bounds {w : ℕ} (hw : h3OperandBits T p N q B h ≤ w) (hN : 0 < N) :
    (retainedQ N)^2 < 2^w ∧ 4 < 2^w := by
  have hQ := (retainedQ_le hN).trans ((show N ≤ N+1 by omega).trans (Nat.le_pow_clog one_lt_two _))
  constructor
  · refine lt_of_le_of_lt (Nat.pow_le_pow_left hQ 2) ?_
    rw [← pow_mul]
    apply Nat.pow_lt_pow_right (by decide : 1 < 2)
    unfold h3OperandBits sharpRamWordBits at hw
    omega
  · change 2^2 < 2^w
    apply Nat.pow_lt_pow_right (by decide : 1 < 2)
    unfold h3OperandBits at hw
    omega

lemma h3Operands_bound {w : ℕ} (hw : h3OperandBits T p N q B h ≤ w) (hN : 0 < N)
    (m : Fin (2^p)) (hX : X < 2^(12*T+2*T*(p+1)+1)) (hY : Y < 2^(12*T+2*T*(p+1)+1)) :
    h3Linear X Y (retainedQ N) B h + h3Quadratic X B h < 2^w ∧
    h3DurationNum m.val q X Y (retainedQ N) B h < 2^w ∧ h3DurationDen p Y B h < 2^w := by
  let W := sharpRamWordBits T p N + q + Nat.clog 2 B + Nat.clog 2 h + p + 2
  let R := 2^W
  have hpow {k : ℕ} (hk : k ≤ W) : (2:ℕ)^k ≤ R := Nat.pow_le_pow_right (by decide) hk
  have h2 : 2 ≤ R := by simpa using hpow (k:=1) (by unfold W; omega)
  have h256 : 256 ≤ R := hpow (k:=8) (by unfold W sharpRamWordBits; omega)
  have hq := hpow (k:=q) (by unfold W; omega)
  have hb := hpow (k:=Nat.clog 2 B) (by unfold W; omega)
  have hB := (Nat.le_pow_clog one_lt_two B).trans hb
  have hh := hpow (k:=Nat.clog 2 h) (by unfold W; omega)
  have hh' : 2*h ≤ R := by
    have he := hpow (k:=Nat.clog 2 h+1) (by unfold W; omega)
    rw [pow_succ] at he
    have := Nat.le_pow_clog one_lt_two h
    omega

  have hp := hpow (k:=p+1) (by unfold W; omega)
  have hm : 2*m.val + 1 ≤ R := by rw [pow_succ] at hp; omega
  have hQ := (retainedQ_le hN).trans ((show N ≤ N+1 by omega).trans
    ((Nat.le_pow_clog one_lt_two _).trans (hpow (by unfold W sharpRamWordBits; omega))))
  have hx := hX.le.trans (hpow (by unfold W sharpRamWordBits; omega))
  have hy := hY.le.trans (hpow (by unfold W sharpRamWordBits; omega))
  have hu : h3Linear X Y (retainedQ N) B h ≤ R^7 := by
    unfold h3Linear
    calc _ ≤ R * R * R * R * R * R * R := by gcongr
         _ = _ := by ring
  have hv : h3Quadratic X B h ≤ R^7 := by
    unfold h3Quadratic
    calc _ ≤ R^2 * R * R^2 := by gcongr
         _ = R^5 := by ring
         _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
  have huv : h3Linear X Y (retainedQ N) B h + h3Quadratic X B h ≤ R^8 := by
    rw [show R^8 = R^7 * R from pow_succ _ _]
    nlinarith
  have hcap {k : ℕ} (hk : k < 12) : R^k < 2^w := by
    apply lt_of_lt_of_le (Nat.pow_lt_pow_right (by omega : 1 < R) hk)
    unfold R
    rw [← pow_mul, Nat.mul_comm W]
    exact Nat.pow_le_pow_right (by decide) hw
  refine ⟨huv.trans_lt (hcap (by decide)), ?_, ?_⟩
  · unfold h3DurationNum
    calc _ ≤ R^2 * R * R^8 := by gcongr
         _ = R^11 := by ring
         _ < _ := hcap (by decide)
  · unfold h3DurationDen h3Common
    calc _ ≤ R^2 * (R^2 * R * R^2) := by gcongr
         _ = R^7 := by ring
         _ < _ := hcap (by decide)



