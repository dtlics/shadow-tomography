import WUP.GeneralTomography.StructuralSpaceAffine
import WUP.GeneralTomography.ExactPilotAndSpace

namespace WUP.GeneralTomography.FeedbackWords
open WUP.Foundations WUP.WeakMeasurement WUP.BlockEncoding
open scoped Matrix.Norms.L2Operator

set_option maxHeartbeats 1400000
noncomputable section

/-- One polynomial simultaneously bounds the public coefficient bit count and
the online Boolean operation count for one invocation. -/
theorem work_bound (v prec : ℕ) (hv : 1 ≤ v) :
    work v prec + v*v*3*(width v+(frac v prec+guard v)+1) ≤
      1000000 * (v^3 + prec + 1)^5 := by
  let z := v^3 + prec + 1
  have h1 : 1 ≤ z := by unfold z; omega
  have hvz : v ≤ z := by
    have h : v ≤ v^3 := by simpa using Nat.pow_le_pow_right hv (by decide : 1 ≤ 3)
    unfold z
    omega
  have hw : width v ≤ z := (width_le v).trans (by unfold z; omega)
  have hp : prec ≤ z := by unfold z; omega
  have hsum : width v+(frac v prec+guard v)+1+v*3+1 ≤ 30*z := by
    unfold frac guard
    omega
  have hsum' : width v+(frac v prec+guard v)+1 ≤ 30*z := by omega
  unfold work
  calc
    _ ≤ z*(z*(z*(z*(11*z)+10*z))) + 32*z*(z*3)*(30*z)^2 + z*z*3*(30*z) := by gcongr
    _ = 11*z^5 + 86410*z^4 + 90*z^3 := by ring
    _ ≤ 11*z^5 + 86410*z^5 + 90*z^5 := by gcongr <;> norm_num
    _ ≤ _ := by change _ ≤ 1000000 * z^5; omega

lemma weight_ham_error {M k : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    {wa w : Fin M → ℝ} {δ : ℝ} (hw : ∀ i, |wa i - w i| ≤ δ)
    (lam : ℝ) (b : Fin M → Fin (4*k)) (g : QubitVec M)
    (Q : Fin M → HermitianMat d ℂ) (hQ : ∀ i, ‖(Q i).mat‖ ≤ 1) :
    ‖(hashedSlotShiftedHam wa lam b g Q).mat - (hashedSlotShiftedHam w lam b g Q).mat‖ ≤
      (M:ℝ)*(δ/2) := by
  let v := fun i => wa i - w i
  let Z : Fin M → HermitianMat d ℂ := fun _ => 0
  have he : (hashedSlotShiftedHam wa lam b g Q).mat - (hashedSlotShiftedHam w lam b g Q).mat =
      (hashedSlotShiftedHam v 0 b g Q).mat - (hashedSlotShiftedHam v 0 b g Z).mat := by
    change (∑ i : Fin M, _) - (∑ i : Fin M, _) = (∑ i : Fin M, _) - (∑ i : Fin M, _)
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hz : (Z i).mat = 0 := rfl
    ext x y
    simp only [v, hz, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
      Matrix.zero_apply, smul_eq_mul, Complex.ofReal_div, Complex.ofReal_sub, zero_mul, Complex.ofReal_zero]
    split_ifs <;> ring
  rw [he]
  have hz (i) : (Z i).mat = 0 := rfl
  refine (hashedSlotShiftedHam_sub_norm_le v 0 b g Q Z
    (fun i => by rw [hz i, sub_zero]; exact hQ i)).trans ?_
  rw [mul_one]
  calc
    _ ≤ ∑ _i : Fin M, δ/2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_zero, add_zero]
      exact div_le_div_of_nonneg_right (hw i) (by norm_num)
    _ = _ := by simp

private lemma clean_sub {W X Y : Type} [Fintype W] [DecidableEq W] [Zero W]
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (A B : Matrix X X ℂ) (χ : EuclideanSpace ℂ (X × Y)) (hχ : ‖χ‖ = 1) :
    ‖embedClean (w:=W) (Matrix.toEuclideanCLM (𝕜:=ℂ) (liftRef A) χ) -
      embedClean (w:=W) (Matrix.toEuclideanCLM (𝕜:=ℂ) (liftRef B) χ)‖ ≤ ‖A-B‖ := by
  have he (x y : EuclideanSpace ℂ (X × Y)) :
      embedClean (w:=W) x - embedClean (w:=W) y = embedClean (w:=W) (x-y) := by
    ext ⟨u,z⟩
    simp [embedClean]
    split_ifs <;> simp
  have hl : liftRef (ref:=Y) A - liftRef (ref:=Y) B = liftRef (ref:=Y) (A-B) := by
    ext ⟨i,j⟩ ⟨k,l⟩
    simp [liftRef]
    split_ifs <;> simp
  rw [he, embedClean_norm, ← sub_apply, ← map_sub, hl]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [Matrix.l2_opNorm_toEuclideanCLM, hχ, mul_one]
  exact liftRef_opNorm_le _

theorem seqReset_with_rounded_weights {M k L : ℕ} {W d : Type}
    [Fintype W] [DecidableEq W] [Zero W] [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ)
    (wa w : Fin M → ℝ) {δ : ℝ} (hw : ∀ i, |wa i - w i| ≤ δ) (lam c_glob : ℝ) (hk : 1 ≤ k) (p_coin : ℕ)
    (QEQ_ideal QEQ_approx : Fin M → HermitianMat d ℂ)
    (hH_ideal : ∀ (b : Fin M → Fin (4 * k)) (g : QubitVec M),
      hashedSlotHam F R lam b g = hashedSlotShiftedHam w lam b g QEQ_ideal + c_glob • 1)
    {ε_QEQ ξ_slot : ℝ}
    (hQ : ∀ i, ‖(QEQ_approx i).mat‖ ≤ 1)
    (hQEQ_err : ∀ i, ‖(QEQ_approx i).mat - (QEQ_ideal i).mat‖ ≤ ε_QEQ)
    (V_slot : (Fin M → Fin (4 * k)) → QubitVec M →
      Matrix (W × (QubitVec (4 * k) × d)) (W × (QubitVec (4 * k) × d)) ℂ)
    (hV_slot : ∀ b g, V_slot b g ∈ Matrix.unitaryGroup (W × (QubitVec (4 * k) × d)) ℂ)
    (hsim_approx : ∀ (b : Fin M → Fin (4 * k)) (g : QubitVec M)
      {ref : Type} [Fintype ref] [DecidableEq ref]
      (χ : EuclideanSpace ℂ ((QubitVec (4 * k) × d) × ref)), ‖χ‖ = 1 →
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (liftWorkRef (ref := ref) (V_slot b g)) (embedClean χ) -
        embedClean (Matrix.toEuclideanCLM (𝕜 := ℂ)
          (liftRef (ref := ref) (unitaryEvol (hashedSlotShiftedHam wa lam b g QEQ_approx) 1)) χ)‖ ≤ ξ_slot)
    (ω : MState d) :
    tvDist (seqResetMultiSlotDist (L := L) hk p_coin V_slot hV_slot ω)
           ((multiSlotPOVM F R lam hk L).measure ω) ≤
      (L : ℝ) * (ξ_slot + (M:ℝ)*(δ/2) + (∑ i : Fin M, (|w i| + |lam|) / 2) * ε_QEQ) +
        2 * (M : ℝ) * (L : ℝ) * (2 : ℝ) ^ (-(p_coin : ℝ)) := by
  refine seqResetMultiSlotDist_approx_tvDist_le F R w lam c_glob hk p_coin
    QEQ_ideal QEQ_approx hH_ideal hQEQ_err V_slot hV_slot ?_ ω
  intro b g ref _ _ χ hχ
  have hd := duhamel_unitary_bound (hashedSlotShiftedHam wa lam b g QEQ_approx)
    (hashedSlotShiftedHam w lam b g QEQ_approx) 1
  rw [abs_of_pos zero_lt_one, one_mul] at hd
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (hsim_approx b g χ hχ) ((clean_sub _ _ χ hχ).trans
      (hd.trans (weight_ham_error hw lam b g QEQ_approx hQ))))

end
end WUP.GeneralTomography.FeedbackWords


