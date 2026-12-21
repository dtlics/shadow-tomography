import WUP.GeneralTomography.StructuralFreshPredictRead
import WUP.GeneralTomography.StructuralFreshCutoff

/-! One prefix-wide unsigned threshold test, including exact ties. -/
noncomputable section
namespace WUP.GeneralTomography.FreshPredict
open WUP.PauliTomography WUP.Foundations WUP.InfoGain WUP.FeedbackInfo
set_option maxHeartbeats 2000000

variable {r g M B : ℕ} {d : Type} [Fintype d] [DecidableEq d]
variable (S : StateIndepFeedbackSpec d r g M B 1)

def total (K n : ℕ) := (K+1)*n + 1

lemma addAll_output {m D w K : ℕ} {mem : ℕ → ℕ}
    {f : Fin m → NatExpr} {v : Fin m → ℕ} (h : ∀ i, Output mem D w K (f i) (v i)) :
    Output mem D w (total K m) (addAll f) (∑ i, v i) := by
  induction m with
  | zero =>
    constructor <;> simp [addAll,NatExpr.eval,NatExpr.size,NatExpr.span,NatExpr.literal,total]
  | succ m ih =>
    have hx := ih (f := fun i => f i.castSucc) (v := fun i => v i.castSucc) (fun i => h _)
    have hy := h (Fin.last m)
    rw [addAll, Fin.sum_univ_castSucc]
    refine ⟨congrArg₂ Nat.add hx.value hy.value, max_le hx.span hy.span, max_lt hx.lit hy.lit, ?_⟩
    have hs := hx.size
    have ht := hy.size
    unfold total at hs ⊢
    rw [NatExpr.size, Nat.mul_succ]
    omega

def abortExpr (w : ℕ) (C L : ℝ) (t : ℕ) : NatExpr :=
  .le (.const 1) (addAll fun j : Fin t => addAll fun i : Fin M =>
    cutoff w (avgSize r B) (avg S j.val i) (C * L / B))

def abortSize (r g M B : ℕ) :=
  2 + total (total (6*avgSize r B+20) M) (g*rotStep r 1+1)

lemma aborted_iff (C L : ℝ) :
    ∀ (t : ℕ) (ht : t ≤ g*rotStep r 1+1) (h : DepPrefix S.StepOut t),
      freshAborted S C L t ht h = false ↔
      ∀ (j : Fin t) (i : Fin M),
        (2*S.u ⟨j.val,j.isLt.trans_le ht⟩ * S.yPastOfPrefix ht h j i)^2 ≤ C*L/B
  | 0, _, _ => by simp [freshAborted]
  | t+1, ht, (h,y) => by
    refine ⟨freshAborted_false_bound S C L _ ht _, fun hle => ?_⟩
    rw [freshAborted, Bool.or_eq_false_iff]
    constructor
    · apply (aborted_iff C L t (Nat.le_of_succ_le ht) h).mpr
      intro j i
      have e := hle j.castSucc i
      simpa only [StateIndepFeedbackSpec.yPastOfPrefix, Fin.val_castSucc, depGet,
        j.isLt.ne, ↓reduceDIte] using e
    · have e : ¬ ∃ i : Fin M, C*L/B < (2*S.u ⟨t,ht⟩ * S.stepReadout ⟨t,ht⟩ y i)^2 := by
        rintro ⟨i,hi⟩
        apply hi.not_ge
        simpa [StateIndepFeedbackSpec.yPastOfPrefix,depGet] using hle (Fin.last t) i
      simpa [freshStepExceeds] using e

theorem abort_output {w t : ℕ} (hr : 1 ≤ r) (hB : 1 ≤ B)
    (hN : ∀ j i, S.N_cnt j i = 1) (hd : ∀ j i, S.d_mult j i = 1)
    (hw : 256+r+g*rotStep r 1+stride r B < 2^w) (hc : ∀ j i, 2*S.M_cell j i < 2^w)
    (ht : t ≤ g*rotStep r 1+1) (h : DepPrefix S.StepOut t)
    (mem : ℕ → ℕ) (hm : Input S h mem) (hb : ∀ i < cells r g M B, mem i < 2^w)
    (C L : ℝ) (hp : 0 ≤ C*L/B) :
    Output mem (cells r g M B) (2*(w*avgSize r B)+1) (abortSize r g M B)
      (abortExpr S w C L t) (freshAborted S C L t ht h).toNat := by
  have hw0 : 0 < w := by
    by_contra! hh
    rw [show w = 0 by omega, pow_zero] at hw
    omega
  let flag := fun (j : Fin t) (i : Fin M) =>
    if C*L/B < (2*S.u ⟨j.val,j.isLt.trans_le ht⟩ * S.yPastOfPrefix ht h j i)^2 then 1 else (0:ℕ)
  have hh (j : Fin t) (i : Fin M) :
      Output mem (cells r g M B) (2*(w*avgSize r B)+1) (6*avgSize r B+20)
        (cutoff w (avgSize r B) (avg S j.val i) (C*L/B)) (flag j i) := by
    obtain ⟨z,hz,he⟩ := avg_valid S hr hB hN hd hw hc ht h mem hm j i
    exact cutoff_output hz hw0 hb he hp rfl

  have hs := addAll_output fun j => addAll_output (hh j)
  have hzero : (∑ j, ∑ i, flag j i) = 0 ↔ freshAborted S C L t ht h = false := by
    rw [aborted_iff]
    simp [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _), flag]
  unfold abortExpr
  refine ⟨?_, max_le (Nat.zero_le _) hs.span,
    max_lt (Nat.one_lt_pow (Nat.succ_ne_zero _) (by decide)) hs.lit, ?_⟩
  · rw [NatExpr.eval, NatExpr.eval, hs.value]
    cases e : freshAborted S C L t ht h <;> simp [e] at hzero ⊢ <;> exact hzero
  · have hs' := hs.size
    rw [NatExpr.size,NatExpr.size]
    have he := Nat.mul_le_mul_left (total (6*avgSize r B+20) M + 1) ht
    unfold abortSize
    unfold total at hs' he ⊢
    omega

end WUP.GeneralTomography.FreshPredict

