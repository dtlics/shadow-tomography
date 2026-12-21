import WUP.GeneralTomography.StructuralMain2Core

/-! Resource conversion for rebuilding finite H.3 samplers at every repetition. -/
noncomputable section
namespace WUP.FermionicPool.RetainedRow
open WUP.Foundations WUP.GeneralTomography
set_option maxHeartbeats 1000000

def generationSize (n M : ℕ) (η : ℝ) : ℕ :=
  ⌈max 2 ((M : ℝ) * ((n+1+1:ℕ):ℝ) * ((n+1:ℕ):ℝ) / η)⌉₊

def generationBudget (A d : ℕ) : Polynomial ℝ :=
  11 * (30 * Polynomial.X) * (Polynomial.C (A : ℝ) * (1152 * Polynomial.X^7 + 2)^d)

lemma generationBudget_le {n M A d fee : ℕ} {X L δ : ℝ}
    (hM : 1 ≤ M) (hd : 0 < δ/2) (hd' : δ/2 ≤ 1)
    (hL : 1 ≤ L) (hLX : L ≤ X) (hn : (n:ℝ) ≤ X) (hm : (M:ℝ) ≤ 32*X^4)
    (hu : paperLog ((M:ℝ)/(δ/2)) ≤ 30 * X)
    (hf : fee ≤ A * (generationSize n M (min (1 / (4 * L)) (1/2)) + 1)^d) :
    ((2*structuralAmpIndex M (δ/2)+1 : ℕ):ℝ) * fee ≤ (generationBudget A d).eval X := by
  have hx := hL.trans hLX
  have hp := zero_lt_one.trans_le hx
  have hn1 : ((n + 1 : ℕ) : ℝ) ≤ 3 * X := by push_cast; linarith
  have hn2 : ((n + 1 + 1 : ℕ) : ℝ) ≤ 3 * X := by push_cast; linarith
  have ht : ((generationSize n M (min (1 / (4 * L)) (1/2)) : ℕ):ℝ) + 1 ≤ 1152 * X^7 + 2 := by
    unfold generationSize
    rw [min_eq_left (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2)
      (by linarith : 2 ≤ 4 * L)), div_eq_mul_inv, one_div, inv_inv]
    let t := (M : ℝ) * ((n + 1 + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * (4 * L)
    have h2 : max 2 t ≤ 1152 * X ^ 7 := by
      refine max_le (by linarith only [one_le_pow₀ hx (n := 7)]) ?_
      unfold t
      calc
        _ ≤ (32 * X ^ 4) * (3 * X) * (3 * X) * (4 * X) := by gcongr
        _ = _ := by ring
    have hceil := Nat.ceil_lt_add_one (show 0 ≤ max 2 t from le_max_of_le_left (by norm_num))
    linarith only [hceil,h2]
  have hr : ((2*structuralAmpIndex M (δ/2)+1 : ℕ):ℝ) ≤ 11 * (30 * X) := by
    have hzero : probEvent (ProbDistribution.constant (0 : Fin 1))
        (fun _ => ∃ i : Fin M, (1 : ℝ) < |(0 : ℝ) - 0|) = 0 := by
      unfold probEvent
      refine Finset.sum_eq_zero fun x hx => ?_
      rcases (Finset.mem_filter.mp hx).2 with ⟨_, hi⟩
      norm_num at hi
    have hr := (median_amp_runs_of_inv_sq (ε := 1) hM hd hd' (ProbDistribution.constant (0 : Fin 1))
      (fun _ _ => 0) (fun _ => 0) (by rw [hzero]; positivity)).2
    have hpos := zero_le_one.trans (paperLog_ge_one ((M:ℝ)/(δ/2)))
    exact (hr.trans (div_le_self (by positivity) (paperLog_ge_one _))).trans
      (mul_le_mul_of_nonneg_left hu (by norm_num))
  have hh := (Nat.cast_le (α:=ℝ)).mpr hf
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one] at hh
  simp only [generationBudget, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_pow]
  exact mul_le_mul hr (hh.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) ht d) (by positivity))) (by positivity) (by positivity)

end WUP.FermionicPool.RetainedRow

