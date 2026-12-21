import WUP.GeneralTomography.StructuralRetainedH3
import WUP.GeneralTomography.StructuralRetainedDuration

/-! Uniform size estimates for the bit-generation phase of H.3. -/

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


def h3Size (M n S : ℕ) (ε : ℝ) : ℕ :=
  ⌈max 2 ((M : ℝ) * ((n+1:ℕ):ℝ) * S / ε)⌉₊

def h3WordBound (R : ℕ) : ℕ := 2^80 * R^2

def h3DataBound (R : ℕ) : ℕ :=
  2^181 * (R+R+R) + (2^25 * R)*(2^20 * R)*(R^29 * R)

def h3BlockBound (fsk : FiniteSynthSpec) (R : ℕ) : ℕ :=
  2^300 * max 1 ⌈fsk.constC⌉₊ * 2^(100*fsk.polyDeg) *
    (R^29 * R + R^29 * R * R) * R^(fsk.polyDeg+40)

def h3PulseBound (fsk : FiniteSynthSpec) (R : ℕ) : ℕ :=
  2*h3WordBound R + h3DataBound R + h3BlockBound fsk R

structure H3PublicBound (M n S : ℕ) (ε : ℝ) (R : ℕ) : Prop where
  hR : 2 ≤ R
  hM : M ≤ R
  hn : n ≤ R
  hS : S ≤ R
  hL : h3GateLog n M S ε ≤ R
  hJ : paperLog ((M:ℝ)/ε) ≤ R
  hMe : (M:ℝ)/ε ≤ R

lemma h3PublicBound {n M S : ℕ} {ε : ℝ} (hM : 1 ≤ M) (hS : 1 ≤ S)
    (hε : 0 < ε) (hε1 : ε ≤ 1) : H3PublicBound M n S ε (h3Size M n S ε) := by
  let R := h3Size M n S ε
  let X := max 2 ((M : ℝ)*((n+1:ℕ):ℝ)*S/ε)
  have hr : X ≤ (R:ℝ) := Nat.le_ceil X
  have hx : 2 ≤ X := le_max_left _ _
  have hmnS : M*(n+1)*S ≤ R := by
    have h : ((M*(n+1)*S : ℕ) : ℝ) ≤ R := by
      rw [Nat.cast_mul, Nat.cast_mul]
      exact (le_div_self (by positivity) hε hε1).trans ((le_max_right _ _).trans hr)
    exact Nat.cast_le.mp h
  have hm : M ≤ M*(n+1) := Nat.le_mul_of_pos_right _ (by omega)
  have ht : M*(n+1) ≤ M*(n+1)*S := Nat.le_mul_of_pos_right _ hS
  have hs : S ≤ M*(n+1)*S := Nat.le_mul_of_pos_left _ (by omega)
  have hn : n+1 ≤ M*(n+1) := Nat.le_mul_of_pos_left _ hM
  have hl : h3GateLog n M S ε ≤ R := (paperLog_le_self_of_ge_one (by linarith : 1 ≤ X)).trans hr
  refine ⟨by exact_mod_cast hx.trans hr, by omega, by omega, by omega, hl,
    (paperLog_Meps_le_L_gate hM hS hε).trans hl, ?_⟩
  refine le_trans ?_ ((le_max_right _ _).trans hr)
  apply div_le_div_of_nonneg_right _ hε.le
  exact_mod_cast hm.trans ht

lemma H3PublicBound.block {M n S R K G : ℕ} {ε : ℝ} {fsk : FiniteSynthSpec}
    (pub : H3PublicBound M n S ε R) (hK : 1 ≤ K) (hK' : K ≤ R^29)
    (hG : (G:ℝ) ≤ 2^300*h3GBase fsk n M K S (h3GateLog n M S ε)) :
    G ≤ h3BlockBound fsk R := by
  have hk : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hs : Real.sqrt (K:ℝ) ≤ (R:ℝ)^29 := by
    refine le_trans ?_ (show (K:ℝ) ≤ (R:ℝ)^29 by exact_mod_cast hK')
    calc _ ≤ Real.sqrt ((K:ℝ)^2) := Real.sqrt_le_sqrt (by nlinarith)
         _ = _ := Real.sqrt_sq (by positivity)
  have hc : fsk.constC ≤ (⌈fsk.constC⌉₊:ℝ) := Nat.le_ceil _
  have hl : 1 ≤ h3GateLog n M S ε := paperLog_ge_one _
  have hx := pub.hL
  have hn := pub.hn
  have hm := pub.hM
  have hS := pub.hS
  apply Nat.cast_le (α:=ℝ) |>.mp
  refine hG.trans ?_
  unfold h3BlockBound h3GBase
  push_cast
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc]
  gcongr
  · norm_num
  · exact_mod_cast hK'

def h3CountWidth (B h n K M P : ℕ) := B*h*(K*n) + ((M+P)+(M+P))

structure H3PulseBounds (T p r m a d G w L V : ℕ) : Prop where
  ht : T ≤ V
  hp : p ≤ V
  hr : r ≤ V
  hm : m ≤ V
  ha : a ≤ V
  hd : d ≤ V
  hg : G ≤ V
  hw : w ≤ V
  hL : L ≤ V

lemma h3DenBits {den w r : ℕ} (hden : den < 2^w) :
    Nat.clog 2 (den*r) ≤ w + r := by
  apply (Nat.clog_le_iff_le_pow (by norm_num)).mpr
  rw [pow_add]
  exact Nat.mul_le_mul hden.le (Nat.lt_two_pow_self.le)

lemma h3OperandBits_le {R M n S T p N B h w : ℕ} {ε Lξ : ℝ}
    (pub : H3PublicBound M n S ε R)
    (hle : Lξ ≤ 50 * paperLog (M/ε)) (hξ : 1 ≤ Lξ)
    (hw : (sharpRamWordBits T p N:ℝ) ≤ 2200*Lξ*Lξ)
    (hq : w = Nat.clog 2 M)
    (hB : (Nat.clog 2 B:ℝ) ≤ 40*Lξ)
    (hh : (Nat.clog 2 h:ℝ) ≤ 30*Lξ)
    (hp : (p:ℝ) ≤ 200*Lξ) :
    h3OperandBits T p N w B h ≤ h3WordBound R := by
  have hR : (2:ℝ) ≤ R := by exact_mod_cast pub.hR
  have hL : Lξ ≤ 50 * R := hle.trans (by gcongr; exact pub.hJ)
  have hw' : (sharpRamWordBits T p N:ℝ) ≤ 2200*(50*R)*(50*R) := hw.trans (by gcongr)
  have hq' : (w:ℝ) ≤ R := by
    rw [hq]
    exact Nat.cast_le.mpr (((Nat.clog_le_iff_le_pow (by norm_num)).mpr
      (show M ≤ 2^M from Nat.lt_two_pow_self.le)).trans pub.hM)
  apply (Nat.cast_le (α:=ℝ)).mp
  unfold h3OperandBits h3WordBound
  push_cast
  nlinarith

lemma h3PulseBounds {R M n S T K B h P a G : ℕ} {ε Lξ : ℝ} {fsk : FiniteSynthSpec}
    (pub : H3PublicBound M n S ε R)
    (hle : Lξ ≤ 50 * paperLog (M/ε)) (hT : (T:ℝ) ≤ 5*Lξ)
    (hB : (B:ℝ) ≤ 2^25*paperLog (M/ε))
    (hh : (h:ℝ) ≤ 2^20*paperLog (M/ε))
    (hK : 1 ≤ K) (hK' : (K:ℝ) ≤ ((M:ℝ)/ε)^29)
    (ha : ((h7AncCount (h3Taylor Lξ) a + 2*(M+P) : ℕ) : ℝ) ≤
      2^180 * ((S:ℝ) + M + paperLog (M/ε)))
    (hG : (G:ℝ) ≤ 2^300*h3GBase fsk n M K S (h3GateLog n M S ε))
    (hε : 0 < ε) :
    let w := h3WordBound R
    let r := h3Seg M Lξ
    H3PulseBounds T (h3Prec (h3GateLog n M S ε)) r (h3Taylor Lξ) a
      (h3CountWidth B h n K M P) G w (w+r) (h3PulseBound fsk R) := by
  intro w r
  have hR : 2 ≤ R := pub.hR
  have hr2 : R ≤ R^2 := by nlinarith
  have hM := pub.hM
  have hn := pub.hn
  have hS := pub.hS
  have hJ := pub.hJ
  have hi : Lξ ≤ 50*(R:ℝ) := hle.trans (by gcongr)
  have hi' : ⌈Lξ⌉₊ ≤ 50*R := Nat.ceil_le.mpr (by exact_mod_cast hi)
  have ht : T ≤ 250*R := by
    have h : (T:ℝ) ≤ 250*R := by linarith
    exact_mod_cast h
  have hp : ⌈h3GateLog n M S ε⌉₊ ≤ R := Nat.ceil_le.mpr pub.hL
  have hr : r ≤ w := by
    unfold r h3Seg w h3WordBound
    calc _ ≤ 2^60 * R * (50*R) := by gcongr
         _ ≤ _ := by nlinarith [sq_nonneg R]
  have hb : B ≤ 2^25*R := by
    have h : (B:ℝ) ≤ 2^25*R := hB.trans (by gcongr)
    exact_mod_cast h
  have hu : h ≤ 2^20*R := by
    have hz : (h:ℝ) ≤ 2^20*R := hh.trans (by gcongr)
    exact_mod_cast hz
  have hk : K ≤ R^29 := by
    have hz : (K:ℝ) ≤ (R:ℝ)^29 := hK'.trans (by gcongr; exact pub.hMe)
    exact_mod_cast hz
  have hD : B*h*(K*n) ≤ (2^25 * R)*(2^20 * R)*(R^29 * R) := by gcongr
  have hw : h7AncCount (h3Taylor Lξ) a + 2*(M+P) ≤ 2^181 * (R+R+R) := by
    have hv : ((h7AncCount (h3Taylor Lξ) a + 2*(M+P) : ℕ) : ℝ) ≤
        2^181 * ((R:ℝ) + R + R) := ha.trans (by have := paperLog_ge_one ((M:ℝ)/ε); gcongr <;> norm_num)
    exact_mod_cast hv
  have hg := pub.block hK hk hG
  rw [h7AncCount_formula] at hw
  unfold h3PulseBound h3DataBound
  dsimp only [w, h3WordBound, h3Prec, h3CountWidth, h3Taylor] at *
  constructor <;> omega

lemma H3PublicBound.levels {M n S R : ℕ} {ε : ℝ}
    (pub : H3PublicBound M n S ε R) (hM : 1 ≤ M)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hMeps : 2 ≤ (M:ℝ)/ε) :
    peelingLevels ε ≤ 4 * R ∧
      ∀ j : Fin (peelingLevels ε), peelingStages M 1 (peelingLevels ε - 1 - j.val) ≤ 18 * R := by
  constructor
  · have h : (peelingLevels ε : ℝ) ≤ 4 * R :=
      (peelingLevels_le_four_paperLog hM hε hε1 hMeps).trans (by gcongr; exact pub.hJ)
    exact_mod_cast h
  · intro j
    have h : (peelingAExp M (peelingLevels ε - 1 - j.val) : ℝ) ≤ 18 * R :=
      (peelingAExp_le_18_paperLog_Meps hM hε hε1 hMeps j).trans (by gcongr; exact pub.hJ)
    simpa [peelingStages] using (show peelingAExp M (peelingLevels ε - 1 - j.val) ≤ 18 * R by exact_mod_cast h)

def h3OnlineCap (fsk : FiniteSynthSpec) (R : ℕ) : ℕ :=
  2^540 * max 1 ⌈fsk.constC⌉₊ * 2^(100*fsk.polyDeg) *
    (R^2 * R * R + R * R * R^2) * R^(fsk.polyDeg+54)

lemma H3PublicBound.online {M n S R : ℕ} {ε : ℝ}
    (pub : H3PublicBound M n S ε R) (hM : 1 ≤ M)
    (hε : 0 < ε) (fsk : FiniteSynthSpec) :
    h3RunWork fsk n M S ε ≤ h3OnlineCap fsk R := by
  have hm : (M:ℝ) ≤ R := Nat.cast_le.mpr pub.hM
  have hn : (n:ℝ) ≤ R := Nat.cast_le.mpr pub.hn
  have hs : (S:ℝ) ≤ R := Nat.cast_le.mpr pub.hS
  have h : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hi : ε⁻¹ ≤ R := by
    rw [← one_div]
    exact (div_le_div_of_nonneg_right h hε.le).trans pub.hMe
  have hc : fsk.constC ≤ (⌈fsk.constC⌉₊:ℝ) := Nat.le_ceil _
  have hl : 1 ≤ h3GateLog n M S ε := paperLog_ge_one _
  have hx := pub.hL
  unfold h3GateLog at hx hl
  unfold h3RunWork h3OnlineCap
  rw [div_eq_mul_inv, div_eq_mul_inv _ (ε^2), ← inv_pow]
  push_cast at hx hl ⊢
  gcongr; norm_num

end
end WUP.GeneralTomography

