import WUP.ADAPTGradients.StructuralPathRegisters

namespace WUP.ADAPTGradients
open WUP.Foundations
namespace PathReg

def width (p : ℕ) := (p+2)+(p+2)+1

/-- Routing a sign-magnitude register on its sign bit. -/
def part (z : ℤ) (neg : Bool) : BitComp ℕ :=
  (bEq (decide (z < 0)) neg).map fun keep => if keep then z.natAbs else 0

lemma castAbs (z : ℤ) : (z.natAbs:ℝ) = |(z:ℝ)| := by
  calc
    _ = ((z.natAbs:ℤ):ℝ) := by rw [Int.cast_natCast]
    _ = _ := by rw [Int.natCast_natAbs, Int.cast_abs]

lemma part_val (z : ℤ) (neg : Bool) :
    ((part z neg).val : ℝ) = max 0 (if neg then -(z:ℝ) else z) := by
  by_cases h : z < 0
  · have h' : (z:ℝ) < 0 := by exact_mod_cast h
    cases neg <;> simp [part, bEq_val, h, max_eq_left h'.le, max_eq_right (neg_nonneg.mpr h'.le),
      abs_of_neg h']
  · have h' : 0 ≤ (z:ℝ) := by exact_mod_cast le_of_not_gt h
    cases neg <;> simp [part, bEq_val, h, max_eq_right h', max_eq_left (neg_nonpos.mpr h'),
      abs_of_nonneg h']

def mag (z : ℤ) := BitComp.pure z.natAbs
def scale (p : ℕ) := BitComp.pure (2^p : ℕ)

lemma mag_val (z : ℤ) : ((mag z).val : ℝ) = |(z:ℝ)| := by
  exact castAbs z

lemma scale_val (p : ℕ) : ((scale p).val : ℝ) = 2^p := by simp [scale]

lemma mag_fit {p : ℕ} {z : ℤ} (h : |z| ≤ 2^(p+2)) : Fits (p+2) (mag z) := by
  change z.natAbs ≤ 2^(p+2)
  rw [← Int.natCast_natAbs] at h
  exact_mod_cast h

lemma part_fit {p : ℕ} {z : ℤ} (h : |z| ≤ 2^(p+2)) (neg : Bool) :
    Fits (p+2) (part z neg) := by
  have h' := mag_fit h
  simp only [Fits, part, BitComp.map_val]
  split
  · exact h'
  · exact Nat.zero_le _

lemma scale_fit (p : ℕ) : Fits (p+2) (scale p) :=
  Fits.mono (show Fits p (scale p) from le_rfl) (by omega)

def normReg (p : ℕ) (c s t : ℤ) :=
  plus (width p) (prod ((p+2)+(p+2)) (mag c) (scale p))
    (prod ((p+2)+(p+2)) (mag t) (mag s))

def denom (p : ℕ) (t : ℤ) (d : Fin 4) :=
  prod ((p+2)+(p+2)) (scale p) (if d.val < 2 then scale p else mag t)

def mass (p : ℕ) (c s t : ℤ) (d : Fin 4) :=
  if d.val < 2 then prod ((p+2)+(p+2)) (part c (decide (d = 1))) (scale p)
  else prod ((p+2)+(p+2)) (mag t) (part s (decide (d = 3)))

def rowCost (p : ℕ) := 2*charge ((p+2)+(p+2)) + charge (width p) + 5

lemma norm_steps (p : ℕ) (c s t : ℤ) : (normReg p c s t).steps ≤ rowCost p := by
  refine le_trans (plus_steps _ _ _) ?_
  refine le_trans (Nat.add_le_add (Nat.add_le_add (prod_steps _ _ _) (prod_steps _ _ _)) (le_refl _)) ?_
  simp [rowCost,mag,scale]
  omega

lemma denom_steps (p : ℕ) (t : ℤ) (d : Fin 4) : (denom p t d).steps ≤ rowCost p := by
  unfold denom
  split <;> refine le_trans (prod_steps _ _ _) ?_ <;> simp [mag,scale,rowCost] <;> omega

lemma mass_steps (p : ℕ) (c s t : ℤ) (d : Fin 4) : (mass p c s t d).steps ≤ rowCost p := by
  unfold mass
  split <;> refine le_trans (prod_steps _ _ _) ?_ <;> simp [mag,scale,part,bEq_steps,rowCost] <;> omega

variable {n M : ℕ} {Q : Fin M → PauliString n} {θ : Fin M → ℝ} {h : ℝ}
    {r : Fin M → ℝ} {δ_a : ℝ} (ap : FinitePathApprox Q θ h r δ_a)
    (hr_lo : ∀ i : Fin M, 1 ≤ r i) (hr_hi : ∀ i : Fin M, r i ≤ Real.exp 1)
    (p : ℕ) (c s t : Fin M → ℤ)
    (hc : ∀ i, ap.c_hat i = (c i : ℝ)/2^p)
    (hs : ∀ i, ap.s_hat i = (s i : ℝ)/2^p)
    (ht : ∀ i, ap.r_hat i = (t i : ℝ)/2^p)
    (hcBound : ∀ i, |c i| ≤ 2^(p+2))
    (hsBound : ∀ i, |s i| ≤ 2^(p+2))
    (htBound : ∀ i, |t i| ≤ 2^(p+2))

include hr_lo hr_hi hc hs ht hcBound hsBound htBound
set_option maxHeartbeats 900000 in
lemma row_spec (i : Fin M) (d : Fin 4) :
    Fits (width p) (normReg p (c i) (s i) (t i)) ∧
    Fits (width p) (mass p (c i) (s i) (t i) d) ∧
    Fits (width p) (denom p (t i) d) ∧
    ((normReg p (c i) (s i) (t i)).val : ℝ) = finitePathPHat ap i * (2^p * 2^p) ∧
    ((mass p (c i) (s i) (t i) d).val : ℝ) = finitePathWeights4 ap i d * (2^p * 2^p) ∧
    ((denom p (t i) d).val : ℝ) =
      (if d.val < 2 then 1 else ap.r_hat i) * (2^p * 2^p) := by
  have C := mag_fit (hcBound i)
  have S := mag_fit (hsBound i)
  have T := mag_fit (htBound i)
  have D := scale_fit p
  have htpos : 0 < ap.r_hat i := by linarith [(finitePathApprox_bounds ap hr_lo hr_hi i).2.1]
  have ht' : (t i:ℝ) = ap.r_hat i * 2^p := (eq_div_iff (by positivity)).mp (ht i) |>.symm
  have hc' : (c i:ℝ) = ap.c_hat i * 2^p := (eq_div_iff (by positivity)).mp (hc i) |>.symm
  have hs' : (s i:ℝ) = ap.s_hat i * 2^p := (eq_div_iff (by positivity)).mp (hs i) |>.symm
  have hv {x y : BitComp ℕ} (hx : Fits (p+2) x) (hy : Fits (p+2) y) :=
    prod_val (hx.mono (Nat.le_add_right (p+2) (p+2))) (hy.mono (Nat.le_add_right (p+2) (p+2)))
  refine ⟨(C.prod' D).plus' (T.prod' S), ?_, ?_, ?_, ?_, ?_⟩
  · unfold mass
    split
    · exact ((part_fit (hcBound i) _).prod' D).mono (Nat.le_succ _)
    · exact (T.prod' (part_fit (hsBound i) _)).mono (Nat.le_succ _)
  · unfold denom
    split
    · exact (D.prod' D).mono (Nat.le_succ _)
    · exact (D.prod' T).mono (Nat.le_succ _)
  · rw [normReg, width, plus_val (C.prod' D) (T.prod' S), hv C D, hv T S,
      Nat.cast_add, Nat.cast_mul, Nat.cast_mul, mag_val, mag_val, mag_val, scale_val,
      hc', ht', hs', finitePathPHat]
    simp only [abs_mul, abs_of_pos htpos, abs_of_pos (by positivity : 0 < (2:ℝ)^p)]
    ring
  · have hp : (0:ℝ) ≤ 2^p := by positivity
    have ha (x : ℝ) : max 0 (x * 2^p) * 2^p = max 0 x * (2^p * 2^p) := by
      rw [← mul_assoc, max_mul_of_nonneg 0 x hp, zero_mul]
    have hb (x : ℝ) : ap.r_hat i * 2^p * max 0 (x * 2^p) =
        max 0 (ap.r_hat i * x) * (2^p * 2^p) := by
      rw [mul_max_of_nonneg _ _ (by positivity), mul_zero,
        show ap.r_hat i * 2^p * (x * 2^p) = ap.r_hat i * x * (2^p * 2^p) by ring,
        max_mul_of_nonneg _ _ (by positivity), zero_mul]
    fin_cases d
    · rw [mass, ite_eq_left (by decide), hv (part_fit (hcBound i) _) D, Nat.cast_mul,
        part_val, scale_val, hc']
      exact ha _
    · rw [mass, ite_eq_left (by decide), hv (part_fit (hcBound i) _) D, Nat.cast_mul,
        part_val, scale_val, hc', ite_eq_left (by decide), ← neg_mul]
      exact ha _
    · rw [mass, ite_eq_right (by decide), hv T (part_fit (hsBound i) _), Nat.cast_mul,
        part_val, mag_val, ht', hs', abs_of_pos (by positivity)]
      exact hb _
    · rw [mass, ite_eq_right (by decide), hv T (part_fit (hsBound i) _), Nat.cast_mul,
        part_val, mag_val, ht', hs', abs_of_pos (by positivity), ite_eq_left (by decide), ← neg_mul]
      have g := hb (-ap.s_hat i)
      rw [mul_neg] at g
      exact g
  · unfold denom
    split
    · rw [hv D D, Nat.cast_mul, scale_val, one_mul]
    · rw [hv D T, Nat.cast_mul, scale_val, mag_val, ht', abs_of_pos (by positivity)]
      ring

end PathReg
end WUP.ADAPTGradients
