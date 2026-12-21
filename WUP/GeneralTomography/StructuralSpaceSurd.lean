import WUP.GeneralTomography.StructuralSpaceAffine
import WUP.PauliTomography.StructuralMain1AndE4Core

namespace WUP.GeneralTomography.FeedbackWords
open WUP.Foundations WUP.PauliTomography

/-- Finite public data for a rational multiple of an inverse square root plus a rational. -/
structure Surd where
  a : RatPair
  b : RatPair
  n : ℕ

noncomputable def Surd.real (x : Surd) := x.a.toReal / Real.sqrt x.n + x.b.toReal

/-- Compare by splitting signs before squaring, including ties. -/
def Surd.test (x : Surd) (z : ℤ) : Bool :=
  let d := (RatPair.ofInt z).sub x.b
  let l := d.sq.mul (RatPair.ofNat x.n)
  let r := x.a.sq
  if (RatPair.ofNat 0).leCheck d then
    (RatPair.ofNat 0).leCheck x.a && l.leCheck r
  else (RatPair.ofNat 0).leCheck x.a || r.leCheck l

private lemma sign_test (u v : ℝ) :
    u ≤ v ↔ (if 0 ≤ u then 0 ≤ v ∧ u ^ 2 ≤ v ^ 2 else 0 ≤ v ∨ v ^ 2 ≤ u ^ 2) := by
  split <;> constructor
  · intro h; exact ⟨by linarith, by nlinarith⟩
  · rintro ⟨_,_⟩; nlinarith
  · intro h; by_cases hv : 0 ≤ v
    · exact Or.inl hv
    · right; nlinarith
  · rintro (h|h) <;> nlinarith

lemma Surd.test_spec (x : Surd) (hn : 0 < x.n) (z : ℤ) :
    x.test z = true ↔ (z:ℝ) ≤ x.real := by
  have hs : 0 < Real.sqrt (x.n:ℝ) := by positivity
  simp only [Surd.test, RatPair.leCheck_eq_decide, RatPair.toReal_ofNat,
    RatPair.toReal_sub, RatPair.toReal_ofInt, RatPair.toReal_mul, RatPair.toReal_sq,
    Nat.cast_zero, decide_eq_true_eq]
  rw [Surd.real, ← sub_le_iff_le_add, le_div_iff₀ hs, sign_test (_ * Real.sqrt (x.n:ℝ)) _,  mul_pow, Real.sq_sqrt (by positivity)]
  simp [mul_nonneg_iff_of_pos_right hs, apply_ite]
  split <;> intro h <;> exfalso <;> linarith

/-- Binary search with exactly one comparison per level. -/
def Surd.bisect (x : Surd) : ℕ → ℤ → ℤ
  | 0, lo => lo
  | k+1, lo =>
    let m := lo + 2^k
    x.bisect k (if x.test m then m else lo)

lemma Surd.bisect_spec (x : Surd) (hn : 0 < x.n) (k : ℕ) (lo : ℤ)
    (hl : lo ≤ x.real) (hu : x.real < lo + 2^k) : x.bisect k lo = ⌊x.real⌋ := by
  induction k generalizing lo with
  | zero =>
    rw [bisect]
    exact (Int.floor_eq_iff.mpr ⟨hl,by simpa using hu⟩).symm
  | succ k ih =>
    rw [bisect]
    simp only [x.test_spec hn, Int.cast_add, Int.cast_pow, Int.cast_ofNat]
    rw [pow_succ] at hu
    split
    · apply ih <;> push_cast <;> linarith
    · apply ih <;> linarith

def Surd.floorAt (x : Surd) (w : ℕ) := x.bisect (w+1) (-(2^w))

lemma Surd.floorAt_spec (x : Surd) (hn : 0 < x.n) (w : ℕ) (hb : |x.real| < 2^w) :
    x.floorAt w = ⌊x.real⌋ := by
  obtain ⟨hl,hu⟩ := abs_lt.mp hb
  apply x.bisect_spec hn
  · push_cast; exact hl.le
  · push_cast; rw [pow_succ]; linarith





lemma public_div (x y : RatPair) :
    (x.divSafe y).toReal = x.toReal / y.toReal := by
  by_cases h : y.num = 0
  · simp [RatPair.divSafe, h, RatPair.toReal, RatPair.ofNat]
  · exact RatPair.toReal_divSafe _ _ h

def publicExp (g s k : ℕ) := if k = 0 then g else g - 1 - (k-1)/s

def publicRow (p r ek ej k B N C : ℕ) (path : RatPair) (l : Fin 3) : Surd :=
  let gainNum := (RatPair.ofNat (32 * 2^ej)).mul path
  let a := gainNum.divSafe (RatPair.ofNat ((2^ek)^2 * B))
  let bias := (RatPair.ofNat 16).divSafe (RatPair.ofNat (32768*r*(2^ek)^2*k))
  let two := RatPair.ofNat 2
  let f := ((RatPair.ofNat (B*N)).divSafe (RatPair.ofNat C)).sub (RatPair.ofNat (2*B*N))
  let scale := RatPair.ofNat (2^p)
  let z := ![a.mul f, two.mul a, (two.mul a).divSafe (RatPair.ofNat C)] l
  ⟨z.mul scale, (if l = 0 then bias.neg else RatPair.ofNat 0).mul scale, 32768*r*N⟩

noncomputable def publicU (r e : ℕ) : ℝ :=
  (2:ℝ)^(-(e:ℤ)) * (1 / Real.sqrt (32768*(r:ℝ)))

set_option maxHeartbeats 1800000 in
lemma publicRow_spec (p r ek ej k B N C : ℕ) (path : RatPair) (l : Fin 3)
    (hr : 1 ≤ r) (hb : 1 ≤ B) (hn : 1 ≤ N) (hc : 1 ≤ C) (hk : 1 ≤ k) :
    (publicRow p r ek ej k B N C path l).real =
      row (64*(publicU r ek)^2 * path.toReal *
        (1 / (2*publicU r ej*(B:ℝ))) * (1/Real.sqrt (N:ℝ)))
        B N C (16*(publicU r ek)^2/k) l * 2^p := by
  have hs : 0 < Real.sqrt (32768*(r:ℝ)) := by positivity
  have he : (Real.sqrt (32768*(r:ℝ)))^2 = 32768*r := Real.sq_sqrt (by positivity)
  have hu : 16*(publicU r ek)^2/k = 16/(32768*(r:ℝ)*(2^ek)^2*k) := by
    rw [publicU, zpow_neg, zpow_natCast, mul_pow, div_pow, he]
    field_simp
  rw [hu]
  fin_cases l <;>
    simp [publicRow, Surd.real, row, publicU, RatPair.toReal_ofNat, public_div,
      RatPair.toReal_mul, RatPair.toReal_neg, RatPair.toReal_sub, Real.sqrt_mul (show
      (0:ℝ) ≤ 32768 * r by positivity), zpow_neg, zpow_natCast] <;>
    field_simp <;> ring




def publicLamSurd (r e n p : ℕ) : Surd :=
  ⟨((RatPair.ofNat (2*2^p)).divSafe (RatPair.ofNat (2^e))).neg,
    RatPair.ofNat 0, 32768*r*n⟩

def publicLam (r e n p : ℕ) : ℕ :=
  (- (publicLamSurd r e n p).floorAt (p+2)).toNat

lemma publicLam_spec (r e n p : ℕ) (hr : 1 ≤ r) (hn : 1 ≤ n) (hu : publicU r e ≤ 1) :
    publicLam r e n p = ⌈(2*publicU r e/Real.sqrt n)*2^p⌉₊ := by
  have he : (publicLamSurd r e n p).real = -((2*publicU r e/Real.sqrt n)*2^p) := by
    simp [publicLamSurd, Surd.real, RatPair.toReal_neg, public_div, RatPair.toReal_ofNat,
      publicU, zpow_neg, zpow_natCast, Real.sqrt_mul (show (0:ℝ) ≤ 32768*r by positivity)]
    ring
  have hb : |(publicLamSurd r e n p).real| < 2^(p+2) := by
    have hu' : 0 ≤ publicU r e := by unfold publicU; positivity
    have hs : (1:ℝ) ≤ Real.sqrt n := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
    rw [he, abs_neg, abs_of_nonneg (by positivity), pow_add, mul_comm ((2:ℝ)^p)]
    apply mul_lt_mul_of_pos_right _ (by positivity)
    exact lt_of_le_of_lt (div_le_self (by positivity) hs) (by linarith)
  rw [publicLam, Surd.floorAt_spec _ (by dsimp [publicLamSurd]; positivity) _ hb,
    he, Int.floor_neg, neg_neg]
  apply le_antisymm
  · rw [Int.toNat_le, Int.ceil_le]
    push_cast
    exact Nat.le_ceil _
  · apply Nat.ceil_le.mpr
    refine (Int.le_ceil _).trans ?_
    exact_mod_cast Int.self_le_toNat _

end WUP.GeneralTomography.FeedbackWords
