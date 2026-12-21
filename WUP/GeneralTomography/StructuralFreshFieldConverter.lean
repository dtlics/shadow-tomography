import WUP.GeneralTomography.StructuralFreshConverter
import WUP.GeneralTomography.StructuralFreshPredict
import WUP.GeneralTomography.StructuralFreshPredictAbort

/-! Field generation and prefix abort decisions by bounded RAM programs. -/
noncomputable section
namespace WUP.GeneralTomography.FreshPredict
open WUP.PauliTomography WUP.Foundations WUP.InfoGain WUP.FeedbackInfo
set_option maxHeartbeats 2000000

variable {r g M B : ℕ} {d : Type} [Fintype d] [DecidableEq d]
variable (S : StateIndepFeedbackSpec d r g M B 1)
set_option maxRecDepth 4096

def wordBits (r g B kX aStar b : ℕ) :=
  300+r+g*rotStep r 1+stride r B+kX+aStar+g+b

def fieldNodes (r g B : ℕ) := 4*fieldSize r g B + 10


def executeWord (D w K : ℕ) (e : NatExpr) (mem : ℕ → ℕ) : ℕ :=
  let W := RatExpr.width (D+1) w K
  let A := e.store K (D+1) W D
  let st := sramInitState (K+1) (D+1) W (fun i => sramWrap W (mem i.val))
  ((sramFinalState A (fun _ => false) st).readMemNat D).val

theorem Output.execute {D w K n : ℕ} {e : NatExpr} {mem : ℕ → ℕ}
    (h : Output mem D w K e n) (hw : 0 < w) (hm : ∀ i < D, mem i < 2^w) :
    executeWord D w K e mem = n := by
  let W := RatExpr.width (D+1) w K
  let st := sramInitState (K+1) (D+1) W (fun i => sramWrap W (mem i.val))
  have hk : 1 ≤ K := e.size_pos.trans_le h.size
  have hW : w ≤ W := by
    have := Nat.le_mul_of_pos_right w hk
    unfold W RatExpr.width
    omega
  have hs (i : ℕ) (hi : i < D) : (st.readMemNat i).val = mem i := by
    simp only [st, SRamState.readMemNat, dite_eq_left (Nat.succ_pos D), sramInitState,
      Nat.mod_eq_of_lt (hi.trans (Nat.lt_succ_self _))]
    exact sramWrap_val_of_lt ((hm i hi).trans_le (Nat.pow_le_pow_right (by decide) hW))
  exact ((h.run hw hm).2.2 (fun _ => false) st hs D (Nat.lt_succ_self _)).trans (ite_eq_left rfl)

def runField (a : ℕ → ℕ) (w b : ℕ) (k : Fin (g*rotStep r 1+1))
    (h : DepPrefix S.StepOut k.val) : (Fin M → Bool) × (Fin M → ℕ) :=
  let eval := fun x => executeWord (cells r g M B) w (fieldNodes r g B) x (tape S h)
  (fun i => decide (eval (sign (fieldExpr S a k i)) = 1),
   fun i => eval (mag (fieldExpr S a k i) b))

private lemma sign_spec {n : ℕ} {v : ℝ} (he : n = if v < 0 then 1 else 0) :
    decide (n = 1) = decide (v < 0) := by
  subst n
  by_cases hv : v < 0 <;> simp [hv]

theorem runField_spec (a : ℕ → ℕ) {w b : ℕ} (hg : 1 ≤ g) (hgr : g ≤ r) (hB : 1 ≤ B)
    (hN : ∀ j i, S.N_cnt j i = 1) (hd : ∀ j i, S.d_mult j i = 1)
    (hu : ∀ j, S.u j = (1/2:ℝ) ^ a j.val)
    (hw : 256+r+g*rotStep r 1+stride r B < 2^w) (ha : ∀ j, a j < w)
    (hc : ∀ j i, 2*S.M_cell j i < 2^w) (hb : b < w) (k : Fin (g*rotStep r 1+1))
    (h : DepPrefix S.StepOut k.val) :
    (runField S a w b k h).1 = (fun i => decide (field S k h i < 0)) ∧
    (runField S a w b k h).2 = (fun i => ⌊|field S k h i| * 2 ^ b⌋₊) := by
  have hp : 0 < w := by omega
  have hm : ∀ z < cells r g M B, tape S h z < 2^w :=
    fun z _ => tape_lt S h hp (fun j _ i => by have := hc j i; omega) z
  have hv := field_valid S a hg hgr hB hN hd hu hw ha hc k h _ (tape_input S h)
  constructor
  · funext i
    obtain ⟨q,hq,e⟩ := hv i
    exact sign_spec ((sign_output hq hp e).execute hp hm)
  · funext i
    obtain ⟨q,hq,e⟩ := hv i
    exact (mag_output hq hb e).execute hp hm

def runAbort (w : ℕ) (C L : ℝ) {t : ℕ} (h : DepPrefix S.StepOut t) : Bool :=
  decide (executeWord (cells r g M B) (2*(w*avgSize r B)+1) (abortSize r g M B)
    (abortExpr S w C L t) (tape S h) = 1)


theorem runAbort_spec {w t : ℕ} (hr : 1 ≤ r) (hB : 1 ≤ B)
    (hN : ∀ j i, S.N_cnt j i = 1) (hd : ∀ j i, S.d_mult j i = 1)
    (hw : 256+r+g*rotStep r 1+stride r B < 2^w) (hc : ∀ j i, 2*S.M_cell j i < 2^w)
    (ht : t ≤ g*rotStep r 1+1) (h : DepPrefix S.StepOut t)
    (C L : ℝ) (hp : 0 ≤ C*L/B) :
    runAbort S w C L h = freshAborted S C L t ht h := by
  have hw0 : 0 < w := by
    by_contra! hh
    rw [show w = 0 by omega, pow_zero] at hw
    omega
  have hm : ∀ z < cells r g M B, tape S h z < 2^w :=
    fun z _ => tape_lt S h hw0 (fun j _ i => by have := hc j i; omega) z
  have hs := abort_output S hr hB hN hd hw hc ht h _ (tape_input S h) hm C L hp
  have hW : w ≤ 2*(w*avgSize r B)+1 := by
    have := Nat.le_mul_of_pos_right w (show 0 < avgSize r B by unfold avgSize; omega)
    omega
  unfold runAbort
  rw [hs.execute (by omega) (fun z hz => (hm z hz).trans_le (Nat.pow_le_pow_right (by decide) hW))]
  cases freshAborted S C L t ht h <;> rfl

end WUP.GeneralTomography.FreshPredict

namespace WUP.GeneralTomography
open WUP.Foundations WUP.InfoGain WUP.FeedbackInfo WUP.BlockEncoding FreshPredict
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

def fieldConverter {n M K q X : ℕ} (hq : 2 ≤ q) (hX : 2 ≤ X)
    (tests : Fin M → QuantumTest (Fin K → QubitVec n)) : FieldConverter q X tests := by
  let η := 1/(64*(q:ℝ))
  let fp := freshParams X η 1 true
  let a := freshStepExp X η 1 true
  let S := freshFeedbackSpec tests X η 1
  let w := wordBits fp.r fp.g fp.B fp.kX fp.aStar
  refine ⟨fun b => runField S a (w b) b, ?_⟩
  intro b k h
  obtain ⟨hN,hg,hgr,_,hB,_⟩ := freshParams_peeling_bounds hq hX
  have ha (j : ℕ) : a j ≤ fp.aStar + fp.g := by
    change (if j = 0 then fp.aStar + fp.g else fp.aStar + (fp.g - 1 - (j-1)/fp.s)) ≤ _
    split
    · exact le_rfl
    · exact Nat.add_le_add le_rfl ((Nat.sub_le _ _).trans (Nat.sub_le _ _))
  refine runField_spec S a hg hgr hB ?_ ?_ (fun _ => rfl) ?_ ?_ ?_ ?_ k h
  · intro j i
    change (if j = 0 then fp.N else fp.N) = 1
    split <;> exact hN
  · intro j i
    change (if j.val = 0 then (1:ℝ) else 1) = 1
    split <;> rfl
  · apply lt_of_le_of_lt _ (Nat.lt_two_pow_self (n := w b))
    change 256+fp.r+fp.g*rotStep fp.r 1+stride fp.r fp.B ≤ w b
    unfold w wordBits
    omega
  · intro j
    unfold w wordBits
    have := ha j
    omega
  · intro j i
    change 2 * 2^(fp.kX + 1 + a j) < (2:ℕ)^(w b)
    rw [← pow_succ']
    apply Nat.pow_lt_pow_right (by decide)
    unfold w wordBits
    have := ha j
    omega
  · unfold w wordBits
    omega

end WUP.GeneralTomography


