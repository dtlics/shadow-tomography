import WUP.GeneralTomography.CompiledSubroutines

namespace WUP.GeneralTomography
open WUP.Foundations WUP.BlockEncoding Matrix

/-- Nearest integer to 2^b / √2, using integer arithmetic only. -/
def retainedHalfRoot (b : ℕ) : ℕ :=
  (Nat.sqrt (2 * (2^b)^2) + 1) / 2

theorem retainedHalfRoot_spec (b : ℕ) :
    roundNearestReal b (Real.sqrt 2 / 2) = retainedHalfRoot b ∧
    roundNearestReal b (-(Real.sqrt 2 / 2)) = -(retainedHalfRoot b : ℤ) := by
  let m := Nat.sqrt (2 * (2^b)^2)
  let r := retainedHalfRoot b
  let x := Real.sqrt 2 * 2^b
  have hm : (m : ℝ)^2 ≤ 2 * ((2:ℝ)^b)^2 := by
    exact_mod_cast (show m^2 ≤ 2 * ((2:ℕ)^b)^2 by rw [sq]; exact Nat.sqrt_le _)
  have hm' : 2 * ((2:ℝ)^b)^2 < ((m:ℝ)+1)^2 := by
    exact_mod_cast (show 2 * ((2:ℕ)^b)^2 < (m+1)^2 by rw [sq (m+1)]; exact Nat.lt_succ_sqrt _)
  have hx : x^2 = 2 * ((2:ℝ)^b)^2 := by
    unfold x
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have xpos : 0 ≤ x := by unfold x; positivity
  have lo : (m:ℝ) ≤ x := by nlinarith
  have hi : x < (m:ℝ)+1 := by nlinarith
  have hr : r = (m+1)/2 := rfl
  have lr : 2*(r:ℝ) ≤ (m:ℝ)+1 := by exact_mod_cast (show 2*r ≤ m+1 by omega)
  have ur : (m:ℝ) ≤ 2*(r:ℝ) := by exact_mod_cast (show m ≤ 2*r by omega)
  have strict : 2*(r:ℝ)-1 < x := by
    apply lt_of_le_of_ne (by linarith)
    intro he
    rw [← he] at hx
    have he' : (2*(r:ℤ)-1)^2 = 2*((2:ℤ)^b)^2 := by exact_mod_cast hx
    have : 2*(2*(r:ℤ)^2-2*r)+1 = 2*((2:ℤ)^b)^2 := by rw [← he']; ring
    omega
  change roundNearestReal b _ = (r:ℤ) ∧ roundNearestReal b _ = -(r:ℤ)
  unfold roundNearestReal
  dsimp only [x] at strict hi
  constructor <;> rw [Int.floor_eq_iff] <;> push_cast <;> constructor <;> linarith

def retainedHadamardEntry (b : ℕ) (x y : QubitVec 1) : ℤ × ℤ :=
  (if x 0 = 1 ∧ y 0 = 1 then -(retainedHalfRoot b : ℤ) else (retainedHalfRoot b : ℤ), 0)

def retainedPhaseEntry (dag : Bool) (b : ℕ) (x y : QubitVec 1) : ℤ × ℤ :=
  if x 0 = y 0 then
    if x 0 = 0 then (2^b, 0)
    else (retainedHalfRoot b, if dag then -(retainedHalfRoot b : ℤ) else (retainedHalfRoot b : ℤ))
  else (0,0)

private lemma roundZero (b : ℕ) : roundNearestReal b 0 = 0 := by
  rw [roundNearestReal, Int.floor_eq_iff]
  norm_num

private lemma roundOne (b : ℕ) : roundNearestReal b 1 = 2^b := by
  rw [roundNearestReal, Int.floor_eq_iff]
  push_cast
  constructor <;> linarith

theorem retainedHadamardEntry_eq (b : ℕ) :
    roundNearestMat b (mat1OfQubit hadamard1Mat) = retainedHadamardEntry b := by
  have hr : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
    have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    field_simp
    nlinarith
  funext x y
  have hb : ∀ z : Qubit, z = 0 ∨ z = 1 := by intro z; fin_cases z <;> simp
  rcases hb (x 0) with hx|hx <;> rcases hb (y 0) with hy|hy <;>
    simp [roundNearestMat, roundNearestComplex, mat1OfQubit, hadamard1Mat,
      retainedHadamardEntry, hx, hy, ← Complex.ofReal_inv, hr, roundZero,
      (retainedHalfRoot_spec b).1, (retainedHalfRoot_spec b).2]

theorem retainedPhaseEntry_eq (b : ℕ) :
    roundNearestMat b (mat1OfQubit tGate1Mat) = retainedPhaseEntry false b ∧
    roundNearestMat b (mat1OfQubit tDagGate1Mat) = retainedPhaseEntry true b := by
  have h1 : Complex.I * Real.pi / 4 = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have h2 : -Complex.I * Real.pi / 4 = ((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have hb : ∀ z : Qubit, z = 0 ∨ z = 1 := by intro z; fin_cases z <;> simp
  constructor <;> funext x y <;>
    rcases hb (x 0) with hx|hx <;> rcases hb (y 0) with hy|hy <;>
    simp only [roundNearestMat, roundNearestComplex, mat1OfQubit, tGate1Mat, tDagGate1Mat,
      retainedPhaseEntry, hx, hy, Matrix.diagonal_apply, h1, h2] <;>
    simp [-Complex.ofReal_div, -Complex.ofReal_neg, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_pi_div_four,
      Real.sin_pi_div_four, roundZero, roundOne, (retainedHalfRoot_spec b).1, (retainedHalfRoot_spec b).2]

end WUP.GeneralTomography

