import WUP.GeneralTomography.StructuralFreshPredictBase

/-! Integer numerators for cell-centered probe readings. -/
noncomputable section
namespace WUP.GeneralTomography.FreshPredict
open WUP.PauliTomography WUP.Foundations WUP.InfoGain WUP.FeedbackInfo
set_option maxHeartbeats 2000000

variable {r g M B : ℕ} {d : Type} [Fintype d] [DecidableEq d]
variable (S : StateIndepFeedbackSpec d r g M B 1)

def addAll : {m : ℕ} → (Fin m → NatExpr) → NatExpr
  | 0, _ => .const 0
  | m+1, f => .add (addAll fun i : Fin m => f i.castSucc) (f (Fin.last m))

lemma addAll_eval {m : ℕ} (f : Fin m → NatExpr) (mem : ℕ → ℕ) :
    (addAll f).eval mem = ∑ i, (f i).eval mem := by
  induction m with
  | zero => simp [addAll, NatExpr.eval]
  | succ m ih => rw [addAll, NatExpr.eval, ih, Fin.sum_univ_castSucc]

lemma addAll_le {m D L : ℕ} (f : Fin m → NatExpr)
    (h : ∀ i, (f i).size ≤ 9 ∧ (f i).span ≤ D ∧ (f i).literal ≤ L) :
    (addAll f).size ≤ 10*m+1 ∧ (addAll f).span ≤ D ∧ (addAll f).literal ≤ L := by
  induction m with
  | zero => simp [addAll,NatExpr.size,NatExpr.span,NatExpr.literal]
  | succ m ih =>
    obtain ⟨ha,hb,hc⟩ := ih _ (fun i => h i.castSucc)
    obtain ⟨hd,he,hf⟩ := h (Fin.last m)
    simp only [addAll, NatExpr.size, NatExpr.span, NatExpr.literal]
    exact ⟨by omega, max_le hb he, max_le hc hf⟩

def obs (j : ℕ) (i : Fin M) (l : Fin (S.B_nat j)) : NatExpr :=
  let z := loc r M B j l.val i.val
  .add (.mul (.load z) (.const (2 * S.M_cell j i)))
    (.add (.mul (.const 2) (.load (z+1))) (.const 1))

def delta (j : ℕ) (i : Fin M) : IntExpr :=
  ⟨addAll (obs S j i), .mul (.const (S.B_nat j)) (.mul (.const 2) (.const (S.M_cell j i)))⟩

def avg (j : ℕ) (i : Fin M) : RatExpr :=
  ⟨delta S j i, .mul (.const (S.B_nat j)) (.const (S.M_cell j i))⟩

def avgSize (r B : ℕ) := 10 * stride r B + 10

lemma coord_eq (j : ℕ) (i : Fin M) : S.shotCoord j (coord S j i) = i := by
  simp [StateIndepFeedbackSpec.shotCoord, coord]

lemma selected (hN : ∀ j i, S.N_cnt j i = 1) (j : ℕ) (i : Fin M) :
    Finset.univ.filter (fun q : Fin (S.S_shot j) => S.shotCoord j q = i) = {coord S j i} := by
  ext q
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
  constructor
  · intro h
    subst i
    apply (S.shotEquiv j).symm.injective
    rw [coord, Equiv.symm_apply_apply]
    generalize he : (S.shotEquiv j).symm q = z
    unfold StateIndepFeedbackSpec.shotCoord
    rw [he]
    rcases z with ⟨i,l⟩
    have hl := hN j i
    have hz : l = ⟨0,S.hN_cnt j i⟩ := Fin.ext (by simp; omega)
    subst l
    rfl
  · rintro rfl
    exact coord_eq S j i

lemma batch_pos (hB : 1 ≤ B) (hr : 1 ≤ r) (j : ℕ) : 0 < S.B_nat j := by
  simp only [StateIndepFeedbackSpec.B_nat, rotStep_one_eq]
  split <;> positivity

lemma cell_eq (j : ℕ) (i : Fin M) : S.M_shot j (coord S j i) = S.M_cell j i := by
  simp [StateIndepFeedbackSpec.M_shot, coord_eq]

theorem avg_valid {w t : ℕ} (hr : 1 ≤ r) (hB : 1 ≤ B)
    (hN : ∀ j i, S.N_cnt j i = 1) (hd : ∀ j i, S.d_mult j i = 1)
    (hw : 256+r+g*rotStep r 1+stride r B < 2^w) (hc : ∀ j i, 2*S.M_cell j i < 2^w)
    (ht : t ≤ g*rotStep r 1+1) (h : DepPrefix S.StepOut t)
    (mem : ℕ → ℕ) (hm : Input S h mem) (j : Fin t) (i : Fin M) :
    ∃ z : RatPair, RatExpr.Valid mem (cells r g M B) w (avgSize r B) (avg S j.val i) z ∧
      z.toReal = 2*S.u ⟨j.val,j.isLt.trans_le ht⟩ * S.yPastOfPrefix ht h j i := by
  let k : Fin (g*rotStep r 1+1) := ⟨j.val,j.isLt.trans_le ht⟩
  have hb := batch_pos S hB hr j.val
  have hp := S.hM_cell j.val i
  have hB' := batch_le S j.val
  have hC := hc j.val i
  refine ⟨⟨(delta S j.val i).eval mem, S.B_nat j.val * S.M_cell j.val i, Nat.mul_pos hb hp⟩, ?_, ?_⟩
  · have hol := addAll_le (D := cells r g M B) (L := 2^w-1) (obs S j.val i) (by
      intro l
      have hlo := loc_lt S k l i
      change loc r M B j.val l.val i.val + 1 < _ at hlo
      simp only [obs, NatExpr.size, NatExpr.span, NatExpr.literal, max_le_iff]
      omega)
    refine ⟨⟨rfl,rfl⟩, ?_, ?_, ?_⟩ <;>
      simp only [avg, delta, RatExpr.span, RatExpr.literal, RatExpr.size,
        IntExpr.span, IntExpr.literal, IntExpr.size, NatExpr.span, NatExpr.literal,
        NatExpr.size, avgSize, max_le_iff,max_lt_iff] <;> omega
  · have hu := S.hu_pos k
    have hb' : (0:ℝ) < S.B_nat j.val := by exact_mod_cast hb
    have hp' : (0:ℝ) < S.M_cell j.val i := by exact_mod_cast hp
    have hnum : ((delta S j.val i).eval mem : ℝ) =
        ∑ l : Fin (S.B_nat j.val),
          ((obs S j.val i l).eval mem - (2:ℝ) * S.M_cell j.val i) := by
      simp [delta,IntExpr.eval,NatExpr.eval,addAll_eval,Finset.sum_sub_distrib]
    simp only [RatPair.toReal, hnum, Nat.cast_mul, StateIndepFeedbackSpec.yPastOfPrefix,
      StateIndepFeedbackSpec.stepReadout, hd, hN, Nat.cast_one, Real.sqrt_one, div_one,
      one_mul, selected S hN, Finset.sum_singleton]
    change _ = 2*S.u k * (1 / (2*S.u k * (S.B_nat j.val:ℝ)) * _)
    rw [← mul_assoc, div_eq_inv_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    obtain ⟨hs,hy⟩ := hm j l i
    simp only [obs, NatExpr.eval, hs, hy, cellMidpoint, cell_eq, Nat.cast_add, Nat.cast_mul,
      Nat.cast_one, Nat.cast_ofNat, signVal]
    cases (depGet j.val j.isLt h l (coord S j.val i)).1 <;>
      norm_num <;> field_simp <;> ring

end WUP.GeneralTomography.FreshPredict

