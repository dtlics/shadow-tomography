import WUP.ADAPTGradients.StructuralTrialRaw
import WUP.ADAPTGradients.StructuralL1Post
import WUP.ADAPTGradients.StructuralL1Calibration

/-! Differential decoding on the two integer median tables and finite
    approximation-oracle postprocessing of every tied derivative. -/
namespace WUP.ADAPTGradients.Trial
noncomputable section
open BigOperators Matrix WUP.Foundations WUP.PauliTomography

set_option maxHeartbeats 1600000

variable {n T M B w N W : ℕ}

def precision (u : GradApproxOracleInput M B w) :=
  1 / (2 * max 1 (u.beta * u.upperLam / u.eps))

lemma precision_spec (u : GradApproxOracleInput M B w) (hv : u.Valid) :
    0 < precision u ∧ precision u < 1 ∧ u.beta * (u.lam * precision u) ≤ u.eps / 2 := by
  let m := max 1 (u.beta * u.upperLam / u.eps)
  have hm : 1 ≤ m := le_max_left _ _
  have hp : 0 < m := by linarith
  have he := hv.eps_pos
  have h1 : u.beta * u.upperLam ≤ m * u.eps := (div_le_iff₀ he).mp (le_max_right _ _)
  have h2 := mul_le_mul_of_nonneg_left (approx_upperLam_bounds u hv).1 hv.beta_pos.le
  change 0 < 1 / (2*m) ∧ 1 / (2*m) < 1 ∧ u.beta * (u.lam * (1 / (2*m))) ≤ u.eps / 2
  refine ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith), ?_⟩
  field_simp
  linarith

def difference (M depth den : ℕ) (s t : SRamState 8 N W) (i : Fin M) : ℤ :=
  ((min (s.readMemNat (depth+i.val)).val (2*den) : ℕ) : ℤ) -
  ((min (t.readMemNat (depth+i.val)).val (2*den) : ℕ) : ℤ)

lemma difference_bound (M depth den : ℕ) (s t : SRamState 8 N W) (i : Fin M) :
    (difference M depth den s t i).natAbs ≤ 2*den := by
  unfold difference
  omega

lemma difference_val (M depth den : ℕ) (s t : SRamState 8 N W) (i : Fin M) :
    (difference M depth den s t i : ℝ) / ((2*den : ℕ) : ℝ) =
    (readPauliEstimate M depth den s i - readPauliEstimate M depth den t i) / 2 := by
  unfold difference readPauliEstimate
  push_cast
  rw [← sub_div, div_div, mul_comm (den:ℝ)]
  ring

def combine (u : GradApproxOracleInput M B w) (depth den : ℕ) (s t : SRamState 8 N W) :=
  l1Post u (l1Finite u).lam_w (2*den) (difference M depth den s t)

theorem combine_spec (hM : 1 ≤ M) (u : GradApproxOracleInput M B w) (hv : u.Valid)
    (ht : u.T = 1) (h0 : ℝ) (c : Fin T → ℝ) (P : Fin T → PauliString n)
    (hl : u.lam = ∑ i, |c i|) (hlam : 0 < ∑ i, |c i|)
    (Q : Fin M → PauliString n)
    (ρ : MState (QubitVec n)) (depth den : ℕ) (hd : 0 < den)
    (s t : SRamState 8 N W)
    (hs : ∀ i, |readPauliEstimate M depth den s i -
      (revShiftRho c P hlam ρ true).exp_val (pauliHerm (Q i))| ≤ precision u)
    (hm : ∀ i, |readPauliEstimate M depth den t i -
      (revShiftRho c P hlam ρ false).exp_val (pauliHerm (Q i))| ≤ precision u) :
    let H : HermitianMat (QubitVec n) ℂ := h0 • 1 + ∑ i, c i • pauliHerm (P i)
    ∀ b, |combine u depth den s t b - ∑ i, u.betaMat b i * gradDir H ρ (pauliHerm (Q i))| ≤ u.eps := by
  intro H b
  let z := difference M depth den s t
  let x := fun i => (z i : ℝ) / ((2*den : ℕ) : ℝ)
  have hx : ∀ i, |x i| ≤ 1 := by
    intro i
    unfold x
    rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < ((2*den : ℕ):ℝ))]
    rw [div_le_one (by positivity), ← Int.cast_abs]
    exact_mod_cast (show |z i| ≤ ((2*den : ℕ) : ℤ) by
      have h : (z i).natAbs ≤ 2 * den := difference_bound _ _ _ _ _ _
      rw [← Int.natCast_natAbs]
      exact_mod_cast h)
  have hc : ∀ i, max (-1 : ℝ) (min 1 (x i)) = x i := fun i => by
    rw [min_eq_right (abs_le.mp (hx i)).2, max_eq_right (abs_le.mp (hx i)).1]
  have hf := l1Finite_valid u hv
  have hp := l1Post_spec u hv (l1Finite u).lam_w hf.lam_num_pos.le hf.lam_den_pos (2*den)
    (by omega) z (difference_bound _ _ _ _ _) b
  have hfval : ratWordToReal (l1Finite u).lam_w = u.upperLam := (l1Finite_fields u hv).1
  rw [hfval, ht, one_mul] at hp
  change |combine u depth den s t b - ∑ i, u.betaHat b i *
    (u.upperLam * max (-1 : ℝ) (min 1 (x i)))| ≤ u.eps / 8 at hp
  simp_rw [hc] at hp
  obtain ⟨hlow,hup,_,_⟩ := approx_upperLam_bounds u hv
  have hu := hv.lam_pos.trans_le hlow
  have he := hv.eps_pos
  have hb := hv.beta_pos
  have hM' : 0 < (M:ℝ) := Nat.cast_pos.mpr hM
  have hbnd : |∑ i, u.betaHat b i * (u.upperLam * x i) -
      ∑ i, u.betaMat b i * (u.upperLam * x i)| ≤ u.eps / 32 := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin M, u.eps / (32 * (M:ℝ)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← sub_mul, abs_mul, abs_mul, abs_of_pos hu]
        have h := (approx_betaHat_err_le hM u hv b i).1
        rw [ht,mul_one] at h
        refine (mul_le_mul h (mul_le_of_le_one_right hu.le (hx i)) (by positivity) (by positivity)).trans ?_
        exact le_of_eq (by field_simp)
      _ = _ := by simp; field_simp
  have hτ : u.beta * u.tau = u.eps / 2 := by
    unfold GradApproxOracleInput.tau
    rw [ht]
    field_simp
  have hsingle (i : Fin M) :
      |u.upperLam * x i - gradDir H ρ (pauliHerm (Q i))| ≤ u.tau / 256 + u.lam * precision u := by
    let a := (revShiftRho c P hlam ρ true).exp_val (pauliHerm (Q i))
    let b' := (revShiftRho c P hlam ρ false).exp_val (pauliHerm (Q i))
    have hdir := (direct_reverse_shift_identity h0 c P hlam ρ).2.2 (pauliHerm (Q i))
    change 1 / 2 * (a - b') = gradDir H ρ (pauliHerm (Q i)) / (∑ j, |c j|) at hdir
    rw [← hl, eq_div_iff hv.lam_pos.ne'] at hdir
    have hh : |x i - (a-b')/2| ≤ precision u := by
      rw [show x i = _ from difference_val M depth den s t i]
      have h₁ : |readPauliEstimate M depth den s i - a| ≤ precision u := hs i
      have h₂ : |readPauliEstimate M depth den t i - b'| ≤ precision u := hm i
      rw [abs_le] at h₁ h₂ ⊢
      constructor <;> linarith
    have hlam_err : |u.upperLam - u.lam| ≤ u.tau / 256 := by
      rw [abs_of_nonneg (sub_nonneg.mpr hlow)]
      linarith
    rw [← hdir, show u.upperLam * x i - 1 / 2 * (a-b') * u.lam =
      (u.upperLam-u.lam) * x i + u.lam * (x i - (a-b')/2) by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hx i)).trans hlam_err
    · rw [abs_mul, abs_of_pos hv.lam_pos]
      exact mul_le_mul_of_nonneg_left hh hv.lam_pos.le
  have hdiff : |∑ i, u.betaMat b i * (u.upperLam * x i) -
      ∑ i, u.betaMat b i * gradDir H ρ (pauliHerm (Q i))| ≤ u.eps / 512 + u.eps / 2 := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ i, |u.betaMat b i| * (u.tau / 256 + u.lam * precision u) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← mul_sub, abs_mul]
        exact mul_le_mul_of_nonneg_left (hsingle i) (abs_nonneg _)
      _ = (∑ i, |u.betaMat b i|) * _ := (Finset.sum_mul _ _ _).symm
      _ ≤ u.beta * (u.tau / 256 + u.lam * precision u) :=
        mul_le_mul_of_nonneg_right (hv.beta_row b)
          (by have := hv.tau_pos; have := hv.lam_pos; have := (precision_spec u hv).1; positivity)
      _ ≤ _ := by linarith [(precision_spec u hv).2.2]
  exact (abs_sub_le _ _ _).trans ((add_le_add hp ((abs_sub_le _ _ _).trans
    (add_le_add hbnd hdiff))).trans (by linarith))

end
end WUP.ADAPTGradients.Trial
