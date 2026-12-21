import WUP.ADAPTGradients.StructuralSweepFiniteDraw

namespace WUP.ADAPTGradients.SweepFinite
open BigOperators Matrix WUP.Foundations WUP.GeneralTomography
open scoped ComplexOrder Kronecker RealInnerProductSpace Matrix.Norms.L2Operator

set_option maxHeartbeats 1500000
variable {n T m B : ℕ}

/-- The actual tied-row estimator, over rationals, on the collected sign histories. -/
def estimate {J k : ℕ} (w : Fin B → Fin m → ℚ)
    (runs : Fin (2*k+1) → Fin J → PeelingSigns m) (b : Fin B) : ℚ :=
  ∑ i, w b i * ((intWordToInt ((ctrlPeelingMedian m J k runs).val i) : ℚ) / 2^(2*J))

lemma estimate_eq {J k : ℕ} (w : Fin B → Fin m → ℚ)
    (runs : Fin (2*k+1) → Fin J → PeelingSigns m) (b : Fin B) :
    (estimate w runs b : ℝ) =
      ∑ i, (w b i : ℝ) * realMedian (fun r => peelingMidAt J (runs r) i) := by
  unfold estimate
  push_cast
  simp_rw [ctrlPeelingMedian_eq_realMedian]

noncomputable section

/-- The comparison selecting the shift direction can be performed on the rational data. -/
def signData (q : Fin T → ℚ) : Fin T → ℝ :=
  fun i => if 0 ≤ q i then 1 else -1

lemma signData_iso (q : Fin T → ℚ) (P : Fin T → PauliString n) (bl : Bool × Fin T) :
    revShiftFlagIso (signData q) P bl = revShiftFlagIso (fun i => (q i : ℝ)) P bl := by
  have h : coeffSign (signData q bl.2) = coeffSign (q bl.2 : ℝ) := by
    unfold signData coeffSign
    by_cases ht : 0 ≤ q bl.2 <;> simp [ht]
  simp only [revShiftFlagIso, revShiftUnit, h]

theorem word (q : Fin T → ℚ) (P : Fin T → PauliString n) (bl : Bool × Fin T) :
    let w := WUP.FermionicPool.revShiftFlagWord (signData q) P bl
    w.length ≤ 8*n+5 ∧
    ∃ φ : ℝ, ∀ (v : QubitVec (n+1)) (y : QubitVec n),
      Complex.exp (Complex.I * (φ : ℂ)) * evalCliffordTWord w v (Fin.cons 0 y) =
        revShiftFlagIso (fun i => (q i : ℝ)) P bl v y := by
  intro w
  rw [← signData_iso]
  exact ⟨WUP.FermionicPool.revShiftFlagWord_length_le _ _ _,
    WUP.FermionicPool.revShiftFlagWord_realizes_iso _ _ _⟩

private def branch (c : Fin T → ℝ) (P : Fin T → PauliString n)
    (ρ : MState (QubitVec n)) (bl : Bool × Fin T) :=
  isoMixtureState (ProbDistribution.constant bl) (revShiftFlagIso c P)
    (revShiftFlagIso_isometry c P) ρ

private lemma branch_eq (c d : Fin T → ℝ) (P : Fin T → PauliString n)
    (ρ : MState (QubitVec n)) (bl : Bool × Fin T)
    (h : coeffSign (c bl.2) = coeffSign (d bl.2)) :
    branch c P ρ bl = branch d P ρ bl := by
  apply MState.ext_m
  change isoMixtureMat (ProbDistribution.constant bl) (revShiftFlagIso c P) ρ =
    isoMixtureMat (ProbDistribution.constant bl) (revShiftFlagIso d P) ρ
  unfold isoMixtureMat
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : bl = a
  · subst a
    simp only [revShiftFlagIso, revShiftUnit, h]
  · simp [ProbDistribution.constant, ha]

private lemma branch_mean (c : Fin T → ℝ) (P : Fin T → PauliString n)
    (ρ : MState (QubitVec n)) (A : HermitianMat (QubitVec (n+1)) ℂ) (p : ProbDistribution (Fin T)) :
    (isoMixtureState (probBind (ProbDistribution.uniform (α := Bool)) (fun _ => p))
      (revShiftFlagIso c P) (revShiftFlagIso_isometry c P) ρ).exp_val A =
      probExpect (ProbDistribution.uniform (α := Bool))
        (fun b => probExpect p (fun i => (branch c P ρ (b,i)).exp_val A)) := by
  rw [WUP.FermionicPool.isoMixtureState_eq_mixMState, mixMState_exp_val]
  exact probExpect_bind (ProbDistribution.uniform (α := Bool)) (fun _ => p)
    (fun bl => (branch c P ρ bl).exp_val A)

lemma shift_error (hT : 0 < T) (c : Fin T → ℝ) (hc : 0 < ∑ i, |c i|) (q : Fin T → ℚ)
    {η : ℝ} (he : 0 < η) (he1 : η ≤ 1)
    (hclose : ∑ i, |(q i : ℝ) - c i / (∑ j, |c j|)| ≤ η/8)
    (P : Fin T → PauliString n) (ρ : MState (QubitVec n))
    (A : HermitianMat (QubitVec (n+1)) ℂ) (ha : ‖A.mat‖ ≤ 1) :
    |(isoMixtureState (joint hT q (Trial.termPrecision T (η/2)))
      (revShiftFlagIso (fun i => (q i : ℝ)) P)
      (revShiftFlagIso_isometry (fun i => (q i : ℝ)) P) ρ).exp_val A -
      (liftFlagState (revShiftFlagState c P hc ρ)).exp_val A| ≤ η/2 := by
  rw [liftFlagState_revShiftFlagState_eq_isoMixture]
  unfold joint revShiftJointDist
  rw [branch_mean, branch_mean, ← probExpect_sub]
  let u := ProbDistribution.uniform (α := Bool)
  have h (b : Bool) :
      |probExpect (draw hT q (Trial.termPrecision T (η/2)))
          (fun i => (branch (fun j => (q j : ℝ)) P ρ (b,i)).exp_val A) -
        probExpect (revShiftDist c hc) (fun i => (branch c P ρ (b,i)).exp_val A)| ≤ η/2 :=
    draw_error hT c hc q he he1 hclose _ _
      (fun _ => (exp_val_abs_le_opNorm _ A).trans ha)
      (fun _ => (exp_val_abs_le_opNorm _ A).trans ha)
      (fun i hi => by rw [branch_eq _ c P ρ (b,i) hi])
  apply abs_le.mpr
  exact ⟨(probExpect_const u (-(η/2))).symm.le.trans (probExpect_mono u fun b => (abs_le.mp (h b)).1),
    (probExpect_mono u fun b => (abs_le.mp (h b)).2).trans (probExpect_const u (η/2)).le⟩

lemma row_error (w : Fin m → ℚ) (r x z g : Fin m → ℝ)
    {η β lam ε : ℝ} (he : 0 < η) (he1 : η ≤ 1) (hb : 0 < β) (hl : 0 < lam)
    (hε : 0 < ε) (hη : η ≤ 1 / (2 * β * (lam / ε)))
    (hr : ∑ i, |r i| ≤ β) (hw : ∑ i, |(w i : ℝ) - r i * lam| ≤ ε/8)
    (hx : ∀ i, |x i - z i| ≤ η)
    (hz : ∀ i, |z i| ≤ 1) (hg : ∀ i, |z i - g i / lam| ≤ η/2) :
    |(∑ i, (w i : ℝ) * x i) - (∑ i, r i * g i)| ≤ ε := by
  have hi : ∀ i, |(w i : ℝ) * x i - r i * g i| ≤
      |(w i : ℝ) - r i * lam| * 2 + |r i| * (lam * (η + η/2)) := by
    intro i
    refine (abs_sub_le _ (r i * lam * x i) _).trans (add_le_add ?_ ?_)
    · rw [← sub_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (by linarith [abs_sub_abs_le_abs_sub (x i) (z i), hx i, hz i])
        (abs_nonneg _)
    · rw [show r i * lam * x i - r i * g i = r i * (lam * (x i - g i / lam)) by
        field_simp, abs_mul, abs_mul, abs_of_pos hl]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        ((abs_sub_le _ (z i) _).trans (add_le_add (hx i) (hg i))) hl.le) (abs_nonneg _)
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hi i).trans ?_)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_right hw (by norm_num))
    (mul_le_mul_of_nonneg_right hr (by positivity))).trans ?_
  have hh : η * (2 * β * lam) ≤ ε := by
    rw [← mul_div_assoc, one_div_div] at hη
    exact (le_div_iff₀ (by positivity)).mp hη
  linarith only [hh]

end
end WUP.ADAPTGradients.SweepFinite