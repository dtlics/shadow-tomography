import WUP.GeneralTomography.StructuralFiniteSamplerSpec
import WUP.PauliTomography.UniformNatBound
import WUP.PauliTomography.UniformNatCompiler

open WUP.Foundations WUP.PauliTomography
namespace WUP.GeneralTomography
set_option maxHeartbeats 2000000

namespace AccRAM

/-- Consecutive rows are the previous sign vectors followed by the current one. -/
def input {M j : ℕ} (hist : Fin j → PeelingSigns M) (σ : PeelingSigns M) (mem : ℕ → ℕ) : Prop :=
  (∀ t : Fin j, ∀ i : Fin M, mem (t.val*M+i.val) = (hist t i).toNat) ∧
  (∀ i : Fin M, mem (j*M+i.val) = (σ i).toNat)

/-- Weighted count of one of the two signs. The difference of the two
counts divided by 4^j is the exact midpoint. -/
def mid (M i : ℕ) (pos : Bool) : ℕ → NatExpr
  | 0 => .const 0
  | j+1 => .add (.mul (.const 4) (mid M i pos j))
      (.mux (.load (j*M+i)) (.const (if pos then 0 else 3^j)) (.const (if pos then 3^j else 0)))

lemma mid_eq {M j : ℕ} (hist : Fin j → PeelingSigns M) (mem : ℕ → ℕ)
    (hm : ∀ t : Fin j, ∀ i : Fin M, mem (t.val*M+i.val) = (hist t i).toNat) (i : Fin M) :
    peelingMidAt j hist i =
      (((mid M i.val true j).eval mem : ℝ) - ((mid M i.val false j).eval mem : ℝ)) / (4:ℝ)^j := by
  induction j with
  | zero => simp [peelingMidAt,mid,NatExpr.eval]
  | succ j ih =>
    rw [peelingMidAt]
    unfold peelingNextMid
    rw [ih (fun t => hist t.castSucc) (fun t r => hm t.castSucc r)]
    have ht : mem (j*M+i.val) = (hist (Fin.last j) i).toNat := hm (Fin.last j) i
    simp only [mid,NatExpr.eval,ht,signsToReal,peelingWidth,div_pow,pow_succ]
    cases hist (Fin.last j) i <;> simp <;> field_simp <;> ring

/-- lhs corresponds to z - midpoint after a common positive scaling,
using nonnegative integer parts u and v for the phase (u-v)/d. -/
def side (M i j L d u : ℕ) (pos : Bool) : NatExpr :=
  .mul (.const (2*(L+1))) (.add (.mul (.const (4^j)) (.const u))
    (.mul (.const d) (mid M i pos j)))

def expr (M i j L k u v d : ℕ) : NatExpr :=
  let a := side M i j L d u false
  let b := side M i j L d v true
  let t : NatExpr := .mul (.const k) (.mul (.const (3^j)) (.const d))
  .mux (.load (j*M+i)) (.le (.add (.add b t) (.const 1)) a) (.le (.add (.add a t) (.const 1)) b)

private lemma cmp (a b t : ℕ) :
    b + t + 1 ≤ a ↔ (t : ℝ) < (a : ℝ) - b := by
  rw [lt_sub_iff_add_lt, add_comm (t:ℝ), ← Nat.cast_add, Nat.cast_lt]
  rfl

theorem expr_spec {M j D : ℕ} (hist : Fin j → PeelingSigns M) (σ : PeelingSigns M)
    (mem : ℕ → ℕ) (h : input hist σ mem) (k_q l k : ℕ) (i : Fin M)
    (z : Fin D → ℝ) (y : Fin D) (u v d : ℕ) (hd : 0 < d)
    (hz : z y = ((u : ℝ) - v) / d) :
    (expr M i.val j (peelingStages M k_q l) k u v d).eval mem =
      stageAccTable z (peelingMidAt j hist) (peelingDelta M k_q j l) k σ i y := by
  simp only [expr, NatExpr.eval, h.2 i, stageAccTable, signsToReal, hz,mid_eq hist mem h.1 i]
  cases σ i <;> simp only [Bool.toNat_false,Bool.toNat_true,not_true_eq_false,ne_eq,
    one_ne_zero,Bool.false_eq_true,ite_true,ite_false,not_false_eq_true] <;>
    refine if_congr ((cmp _ _ _).trans ?_) rfl rfl <;>
    simp only [side,NatExpr.eval,peelingDelta,peelingWidth,div_pow] <;>
    push_cast <;> field_simp <;> constructor <;> intro hh <;> linarith only [hh]


lemma mid_size (M i j : ℕ) (pos : Bool) : (mid M i pos j).size = 1 + 7*j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [mid,NatExpr.size,ih]; omega

lemma expr_size (M i j L k u v d : ℕ) :
    (expr M i j L k u v d).size ≤ 64*(j+1) := by
  simp only [expr,side,NatExpr.size,mid_size]; omega

lemma mid_span {M : ℕ} (i : Fin M) (pos : Bool) (j : ℕ) :
    (mid M i.val pos j).span ≤ j*M := by
  induction j with
  | zero => simp [mid,NatExpr.span]
  | succ j ih =>
    simp only [mid,NatExpr.span,Nat.succ_mul]
    omega

lemma expr_span {M : ℕ} (i : Fin M) (j L k u v d : ℕ) :
    (expr M i.val j L k u v d).span ≤ (j+1)*M := by
  simp only [expr,side,NatExpr.span,Nat.succ_mul]
  have ha := mid_span i true j
  have hb := mid_span i false j
  omega

lemma mid_lit (M i j : ℕ) (pos : Bool) :
    (mid M i pos j).literal ≤ 4^(j+1) := by
  induction j with
  | zero => simp [mid,NatExpr.literal]
  | succ j ih =>
    have ha : 3^j ≤ (4:ℕ)^(j+1) :=
      (Nat.pow_le_pow_left (by decide : 3 ≤ 4) j).trans (Nat.pow_le_pow_right (by decide) (by omega))
    have hb : 1 ≤ (4:ℕ)^(j+1) := Nat.one_le_pow _ _ (by decide)
    cases pos <;> simp only [mid,NatExpr.literal,Bool.false_eq_true,ite_true,ite_false] <;>
      rw [pow_succ 4 (j+1)] <;> omega

lemma expr_lit {M i j L k u v d b : ℕ} (hj : 2*j+4 ≤ b)
    (hL : 2*(L+1) < 2^b) (hk : k < 2^b) (hu : u < 2^b) (hv : v < 2^b) (hd : d < 2^b) :
    (expr M i j L k u v d).literal < 2^b := by
  have hp : 4^(j+1) < (2:ℕ)^b := by
    rw [show (4:ℕ) = 2^2 by decide,← pow_mul]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have h3 : 3^j < (2:ℕ)^b :=
    (Nat.pow_le_pow_left (by decide : 3 ≤ 4) j).trans_lt
      ((Nat.pow_le_pow_right (by decide : 0 < 4) (by omega : j ≤ j+1)).trans_lt hp)
  have h4 : 4^j < (2:ℕ)^b := (Nat.pow_le_pow_right (by decide : 0 < 4) (by omega : j ≤ j+1)).trans_lt hp
  have ht := (mid_lit M i j true).trans_lt hp
  have hf := (mid_lit M i j false).trans_lt hp
  have h1 : 1 < (2:ℕ)^b := Nat.one_lt_pow (by omega) (by decide)
  simp only [expr,side,NatExpr.literal,max_lt_iff]
  repeat' first | assumption | constructor | omega

end AccRAM

def finiteAccCost (j B W : ℕ) := (64*(j+1)+1)*NatExpr.unitCost B W

def finiteAccWidth (M j b : ℕ) := b*(64*(j+1)) + ((j+1)*M+1)
def finiteAccWork (M D j b : ℕ) := M*D*finiteAccCost j ((j+1)*M+1) (finiteAccWidth M j b)

namespace AccRAM

theorem run {M j D : ℕ} (hist : Fin j → PeelingSigns M) (σ : PeelingSigns M)
    (k_q l k : ℕ) (i : Fin M) (z : Fin D → ℝ) (y : Fin D) (u v d b : ℕ) (hd : 0 < d)
    (hz : z y = ((u : ℝ) - v) / d)
    (hj : 2*j+4 ≤ b) (hL : 2*(peelingStages M k_q l+1) < 2^b) (hk : k < 2^b)
    (hu : u < 2^b) (hv : v < 2^b) (hd' : d < 2^b) :
    let B := (j+1)*M+1
    let W := finiteAccWidth M j b
    let R := 64*(j+1)
    let prog := (expr M i.val j (peelingStages M k_q l) k u v d).store R B W ((j+1)*M)
    sramMaxCoins prog = 0 ∧ sramWorstBitOps prog ≤ finiteAccCost j B W ∧
    ∀ (st : SRamState (R+1) B W) (cs : ℕ → Bool),
      input hist σ (fun t => (st.readMemNat t).val) →
      ∀ t, t < B → ((sramFinalState prog cs st).readMemNat t).val =
        if t = (j+1)*M then stageAccTable z (peelingMidAt j hist) (peelingDelta M k_q j l) k σ i y
        else (st.readMemNat t).val := by
  intro B W R prog
  let e := expr M i.val j (peelingStages M k_q l) k u v d
  have hsize : e.size ≤ R := expr_size _ _ _ _ _ _ _ _
  have hspan : e.span ≤ (j+1)*M := expr_span i _ _ _ _ _ _
  obtain ⟨hc,hcost⟩ := e.store_cost R B W ((j+1)*M)
  refine ⟨hc,hcost.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right hsize 1)),?_⟩
  intro st cs hin t ht
  let mem := fun t => (st.readMemNat t).val
  have hsmall : ∀ x < e.span, mem x < 2^b := by
    intro x hx
    have hM : 0 < M := Nat.zero_lt_of_lt i.isLt
    have hh : x/M < j+1 := (Nat.div_lt_iff_lt_mul hM).mpr (hx.trans_le hspan)
    let r : Fin M := ⟨x%M,Nat.mod_lt x hM⟩
    have he : x = x/M*M+r.val := by
      dsimp only [r]; rw [Nat.mul_comm,Nat.div_add_mod]
    have hb : 1 < 2^b := Nat.one_lt_pow (by omega) (by decide)
    rw [he]
    by_cases hh' : x/M < j
    · have h : mem (x/M*M+r.val) = _ := hin.1 ⟨x/M,hh'⟩ r
      rw [h]
      cases hist ⟨x/M,hh'⟩ r <;> simp; omega
    · rw [show x/M = j by omega]
      have h : mem (j*M+r.val) = _ := hin.2 r
      rw [h]
      cases σ r <;> simp; omega
  have hp : e.peak mem < 2^W :=
    (NatExpr.peak_lt e (by omega : 0 < b) (expr_lit hj hL hk hu hv hd') hsmall).trans_le
      (Nat.pow_le_pow_right (by decide) ((Nat.mul_le_mul_left b hsize).trans (Nat.le_add_right _ _)))
  have hB : B < 2^W := lt_of_le_of_lt (Nat.le_add_left _ _) Nat.lt_two_pow_self
  have hs := e.store_spec mem cs st (fun _ _ => rfl) ((j+1)*M) hsize
    (Nat.le.step hspan) (Nat.lt_succ_self _) hp hB t ht
  have he : e.eval mem = _ := expr_spec hist σ mem hin k_q l k i z y u v d hd hz
  rw [he] at hs
  exact hs

end AccRAM

lemma finiteAccWork_le {M D j R : ℕ} (hr : 1000 ≤ R) (hm : M ≤ R) (hd : D ≤ R)
    (hj : j+1 ≤ R) : finiteAccWork M D j (R^2) ≤ R^16 := by
  let B := (j+1)*M+1
  let W := finiteAccWidth M j (R^2)
  have hR : 1 ≤ R := by omega
  have hR3 : 1 ≤ R^3 := Nat.one_le_pow _ _ hR
  have hR6 : R^3 ≤ R^6 := Nat.pow_le_pow_right hR (by decide)
  have hb : B ≤ 2*R^3 := by
    have := Nat.mul_le_mul hj hm
    have h2 := Nat.pow_le_pow_right hR (by decide : 2 ≤ 3)
    unfold B; nlinarith
  have hw : W ≤ 66*R^3 := by
    change R^2 * (64*(j+1)) + B ≤ _
    have h := Nat.mul_le_mul_left (R^2) (Nat.mul_le_mul_left 64 hj)
    nlinarith
  have hw' : sramWordWidth W ≤ 66*R^3 := max_le (by omega) hw
  have hb' : sramAddrWidth B ≤ 2*R^3 :=
    max_le (by omega) (((Nat.clog_le_iff_le_pow one_lt_two).mpr
      (Nat.le_of_lt Nat.lt_two_pow_self)).trans hb)
  have hu : NatExpr.unitCost B W ≤ 100000*R^6 := by
    unfold NatExpr.unitCost sramAluCost sramMulCost sramMemOpCost
    nlinarith only [hb',hw',hR6,hR3,Nat.pow_le_pow_left hw' 2]
  have hc : 64*(j+1)+1 ≤ 65*R := by omega
  change M*D*((64*(j+1)+1)*NatExpr.unitCost B W) ≤ _
  calc _ ≤ R*R*(65*R*(100000*R^6)) := Nat.mul_le_mul (Nat.mul_le_mul hm hd) (Nat.mul_le_mul hc hu)
       _ = R^9*6500000 := by ring
       _ ≤ R^9*R^7 := Nat.mul_le_mul_left _ (le_trans (by decide : 6500000 ≤ 1000^7) (Nat.pow_le_pow_left hr _))
       _ = _ := by rw [← pow_add]

namespace AccRAM

end AccRAM
end WUP.GeneralTomography
