import WUP.GeneralTomography.StructuralFreshPredictRead
import WUP.GeneralTomography.StructuralFreshPath
import WUP.GeneralTomography.StructuralFreshCutoff

/-! Field prediction from the history tape via exact rational expressions. -/
noncomputable section
namespace WUP.GeneralTomography.FreshPredict
open WUP.PauliTomography WUP.Foundations WUP.InfoGain WUP.FeedbackInfo
set_option maxHeartbeats 2000000

variable {r g M B : ℕ} {d : Type} [Fintype d] [DecidableEq d]
variable (S : StateIndepFeedbackSpec d r g M B 1)

def restore (a : ℕ → ℕ) (j : ℕ) (i : Fin M) :=
  ((avg S j i).mul (RatExpr.ofNat (.const (2 ^ a j)))).mul (RatExpr.dyadic 1)

def pred (a : ℕ → ℕ) (k : Fin (g*rotStep r 1+1)) (i : Fin M) :=
  RatExpr.sumFin fun j : Fin k.val => (coeff r g k.val j.val).mul (restore S a j.val i)

def fieldExpr (a : ℕ → ℕ) (k : Fin (g*rotStep r 1+1)) (i : Fin M) :=
  if k.val = 0 then RatExpr.ofNat (.const 0) else
  ((RatExpr.ofNat (.const 32)).mul (RatExpr.dyadic (a k.val))).mul
    ((pred S a k i).sub (RatExpr.dyadic 2))

def termSizeBound (r g B : ℕ) :=
  2 * (coeffSize g + (2*(2*(avgSize r B+3)+7+3)+7)) + 7

def fieldSize (r g B : ℕ) :=
  2 * (19 + (3*(RatExpr.sumSize (g*rotStep r 1+1) (termSizeBound r g B) + 3)+7)) + 7

private lemma dyadic_val (a : ℕ) : (RatPair.ofPow2Neg a).toReal = (1/2:ℝ)^a := by
  simp [RatPair.toReal, RatPair.ofPow2Neg]

private lemma size_mono {m n : ℕ} (h : m ≤ n) (s : ℕ) :
    RatExpr.sumSize m s ≤ RatExpr.sumSize n s := by
  unfold RatExpr.sumSize
  gcongr

theorem field_valid (a : ℕ → ℕ) {w : ℕ} (hg : 1 ≤ g) (hgr : g ≤ r) (hB : 1 ≤ B)
    (hN : ∀ j i, S.N_cnt j i = 1) (hd : ∀ j i, S.d_mult j i = 1)
    (hu : ∀ j, S.u j = (1/2:ℝ) ^ a j.val)
    (hw : 256+r+g*rotStep r 1+stride r B < 2^w) (ha : ∀ j, a j < w)
    (hc : ∀ j i, 2*S.M_cell j i < 2^w) (k : Fin (g*rotStep r 1+1))
    (h : DepPrefix S.StepOut k.val) (mem : ℕ → ℕ) (hm : Input S h mem) (i : Fin M) :
    ∃ z : RatPair, RatExpr.Valid mem (cells r g M B) w (fieldSize r g B) (fieldExpr S a k i) z ∧
      z.toReal = field S k h i := by
  have hw2 : 2 < w := by
    by_contra! hh
    have h2 : 2^w ≤ (2:ℕ)^2 := Nat.pow_le_pow_right (by decide) hh
    omega
  by_cases hk : k.val = 0
  · simp only [fieldExpr, field, hk, ↓reduceIte]
    exact ⟨_, (RatExpr.valid_nat 0 (by omega) (by positivity)).mono
      (by unfold fieldSize; omega), by simp [RatPair.toReal_ofNat]⟩
  let y := S.yPastOfPrefix (Nat.le_of_lt k.isLt) h
  have ht (j : Fin k.val) :
      ∃ q : RatPair, RatExpr.Valid mem (cells r g M B) w (termSizeBound r g B)
        ((coeff r g k.val j.val).mul (restore S a j.val i)) q ∧
      q.toReal = pathCoeff (rotp r g 1) k ⟨j.val,j.isLt.trans k.isLt⟩ * y j i := by
    obtain ⟨p,hp,ep⟩ := coeff_valid (D := cells r g M B) (w := w) hg hgr (by omega)
      mem k ⟨j.val,j.isLt.trans k.isLt⟩ (by omega)
    obtain ⟨q,hq,eq⟩ := avg_valid S (hg.trans hgr) hB hN hd hw hc
      (Nat.le_of_lt k.isLt) h mem hm j i
    have hpow : 2 ^ a j.val < (2:ℕ)^w := Nat.pow_lt_pow_right (by decide) (ha j.val)
    refine ⟨_, hp.mul ((hq.mul (RatExpr.valid_nat _ (by omega) hpow)).mul
      (RatExpr.valid_dyadic 1 (by omega))), ?_⟩
    rw [RatPair.toReal_mul, ep, RatPair.toReal_mul, RatPair.toReal_mul, eq, hu,
      RatPair.toReal_ofNat, dyadic_val]
    push_cast
    dsimp only [y]
    rw [div_pow, one_pow]
    field_simp
  choose q hv he using ht
  have hp := (RatExpr.valid_sum (by omega : 0 < w) hv).mono
    (size_mono (Nat.le_of_lt k.isLt) _)
  simp only [fieldExpr, field, hk, ↓reduceIte]
  refine ⟨_, ((RatExpr.valid_nat 32 (by omega) (by omega)).mul
    (RatExpr.valid_dyadic _ (ha k.val))).mul
    (hp.add (RatExpr.valid_dyadic 2 hw2).neg), ?_⟩
  rw [RatPair.toReal_mul, RatPair.toReal_mul, RatPair.toReal_ofNat, dyadic_val,
    RatPair.toReal_add, RatPair.toReal_neg, dyadic_val, RatPair.toReal_sumFin, hu]
  have hs : ∑ j, (q j).toReal = pathPred (rotp r g 1)
      (fun j i => if hj : j.val < k.val then y ⟨j.val,hj⟩ i else 0) k i := by
    unfold pathPred
    refine Finset.sum_bij (fun j _ => ⟨j.val,j.isLt.trans k.isLt⟩)
      (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,j.isLt⟩)
      (fun j _ l _ e => Fin.ext (by injection e))
      (fun j hj => ⟨⟨j.val,(Finset.mem_filter.mp hj).2⟩,Finset.mem_univ _,Fin.ext rfl⟩) ?_
    intro j _
    simpa only [j.isLt, ↓reduceDIte] using he j
  rw [hs]
  dsimp only [y]
  ring

end WUP.GeneralTomography.FreshPredict

