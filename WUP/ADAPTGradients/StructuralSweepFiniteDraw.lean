import WUP.ADAPTGradients.StructuralTrialRaw
import WUP.ADAPTGradients.StructuralSweepAmplify

/-! Finite signed Hamiltonian inputs.  A zero or a change of sign is allowed:
the branch error is charged against absolute coefficient error. -/

namespace WUP.ADAPTGradients.SweepFinite
open BigOperators Matrix WUP.Foundations WUP.GeneralTomography
open scoped ComplexOrder Kronecker RealInnerProductSpace Matrix.Norms.L2Operator

set_option maxHeartbeats 1300000
variable {n T : ℕ}

/-- Build the binary-search table entirely over rational inputs. -/
def table (q : Fin T → ℚ) (bits : ℕ) (k : Fin (T+1)) : BitWord (bits+1) :=
  natToWord (bits+1) (if k = Fin.last T then 2^bits else
    Int.toNat ⌊(∑ j : Fin T, if j.val < k.val then |q j| / (∑ i, |q i|) else 0) * (2 : ℚ)^bits⌋)

def sample (hT : 0 < T) (q : Fin T → ℚ) (bits : ℕ) (coin : BitWord bits) : Fin T :=
  (ctrlCumSampleBin T bits hT (table q bits) coin).val

noncomputable section
def draw (hT : 0 < T) (q : Fin T → ℚ) (bits : ℕ) : ProbDistribution (Fin T) :=
  probMap (sample hT q bits) (unifBitWordDist bits)

def joint (hT : 0 < T) (q : Fin T → ℚ) (bits : ℕ) : ProbDistribution (Bool × Fin T) :=
  probBind (ProbDistribution.uniform (α := Bool)) (fun _ => draw hT q bits)

lemma draw_eq (hT : 0 < T) (q : Fin T → ℚ) (bits : ℕ)
    (hq : 0 < ∑ i, |(q i : ℝ)|) :
    draw hT q bits = roundCumProbDist (revShiftDist (fun i => (q i : ℝ)) hq) bits := by
  have ht : table q bits = roundCumIntTable (revShiftDist (fun i => (q i : ℝ)) hq) bits := by
    funext k
    have he : cumProb (revShiftDist (fun i => (q i : ℝ)) hq) k * (2 : ℝ)^bits =
        (((∑ j : Fin T, if j.val < k.val then |q j| / (∑ i, |q i|) else 0) * (2 : ℚ)^bits : ℚ) : ℝ) := by
      unfold cumProb
      push_cast
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      split <;> push_cast <;> rfl
    unfold table roundCumIntTable
    have floor (x : ℚ) : ⌊(x : ℝ)⌋ = ⌊x⌋ := by
      apply Int.floor_eq_iff.mpr
      constructor
      · exact_mod_cast Int.floor_le x
      · exact_mod_cast Int.lt_floor_add_one x
    rw [he, floor]
  unfold draw sample
  rw [ht]
  exact ctrlCumSampleBin_probMap_eq_roundCumProbDist hT _ bits

private lemma weighted_sign (a b x y : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (he : coeffSign a = coeffSign b → x = y) :
    |(|a| * x) - (|b| * y)| ≤ |a-b| := by
  by_cases h : coeffSign a = coeffSign b
  · rw [he h, ← sub_mul, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hy).trans (abs_abs_sub_abs_le_abs_sub a b)
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_abs, abs_abs]
  refine (add_le_add (mul_le_of_le_one_right (abs_nonneg _) hx)
    (mul_le_of_le_one_right (abs_nonneg _) hy)).trans ?_
  unfold coeffSign at h
  split_ifs at h with ha hb hb
  · exact False.elim (h rfl)
  · rw [abs_of_nonneg ha, abs_of_neg (lt_of_not_ge hb), abs_of_nonneg (by linarith : 0 ≤ a-b)]
    linarith
  · rw [abs_of_neg (lt_of_not_ge ha), abs_of_nonneg hb, abs_of_nonpos (by linarith : a-b ≤ 0)]
    linarith
  · exact False.elim (h rfl)

lemma mass_error (c : Fin T → ℝ) (hc : 0 < ∑ i, |c i|) (q : Fin T → ℚ) :
    |(∑ i, |(q i : ℝ)|) - 1| ≤ ∑ i, |(q i : ℝ) - c i / (∑ j, |c j|)| := by
  have ht : ∑ i, |c i / (∑ j, |c j|)| = 1 := by
    simp_rw [abs_div, abs_of_pos hc]
    rw [← Finset.sum_div, div_self hc.ne']
  rw [← ht, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ =>
    abs_abs_sub_abs_le_abs_sub _ _)

lemma draw_error (hT : 0 < T) (c : Fin T → ℝ) (hc : 0 < ∑ i, |c i|) (q : Fin T → ℚ)
    {η : ℝ} (he : 0 < η) (he1 : η ≤ 1)
    (hclose : ∑ i, |(q i : ℝ) - c i / (∑ j, |c j|)| ≤ η/8)
    (x y : Fin T → ℝ) (hx : ∀ i, |x i| ≤ 1) (hy : ∀ i, |y i| ≤ 1)
    (hsame : ∀ i, coeffSign (q i : ℝ) = coeffSign (c i) → x i = y i) :
    |probExpect (draw hT q (Trial.termPrecision T (η/2))) x -
      probExpect (revShiftDist c hc) y| ≤ η/2 := by
  let s := ∑ i, |(q i : ℝ)|
  have hm : |s-1| ≤ η/8 := (mass_error c hc q).trans hclose
  have hs : 0 < s := by linarith [(abs_le.mp hm).1]
  let p := revShiftDist (fun i => (q i : ℝ)) hs
  let d := draw hT q (Trial.termPrecision T (η/2))
  have hd : ∑ i, |(d i : ℝ) - (p i : ℝ)| ≤ η/4 := by
    have ht := Trial.termPrecision_spec hT (show 0 < η/2 by positivity) p
    unfold tvDist at ht
    unfold d
    rw [draw_eq hT q _ hs]
    change ∑ i, |(roundCumProbDist p _ i : ℝ) - (p i : ℝ)| ≤ η/4
    linarith
  have hp : ∑ i, |(p i : ℝ) - (|(q i : ℝ)|)| ≤ η/8 := by
    have hf : ∀ i, |(p i : ℝ) - (|(q i : ℝ)|)| = (p i : ℝ) * |s-1| := by
      intro i
      have heq : (p i : ℝ) * s = |(q i : ℝ)| := div_mul_cancel₀ _ hs.ne'
      rw [← heq, ← mul_one_sub, abs_mul, abs_of_nonneg (prob_nonneg p i), abs_sub_comm]
    simp_rw [hf]
    rw [← Finset.sum_mul, p.normalized, one_mul]
    exact hm
  have hi : ∀ i, |(d i : ℝ) * x i - (revShiftDist c hc i : ℝ) * y i| ≤
      |(d i : ℝ) - (p i : ℝ)| + |(p i : ℝ) - (|(q i : ℝ)|)| +
      |(q i : ℝ) - c i / (∑ j, |c j|)| := by
    intro i
    refine (abs_sub_le _ (|(q i : ℝ)| * x i) _).trans (add_le_add ?_ ?_)
    · rw [← sub_mul, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hx i)).trans (abs_sub_le _ _ _)
    · have eq : (revShiftDist c hc i : ℝ) = |c i / (∑ j, |c j|)| := by
        rw [abs_div, abs_of_pos hc]; rfl
      rw [eq]
      apply weighted_sign _ _ _ _ (hx i) (hy i)
      simpa only [coeffSign, le_div_iff₀ hc, zero_mul] using hsame i
  unfold probExpect
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hi i).trans ?_)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  linarith only [hd,hp,hclose]

end
end WUP.ADAPTGradients.SweepFinite