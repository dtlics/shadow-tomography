import WUP.ADAPTGradients.StructuralPathSamples
import WUP.ADAPTGradients.StructuralL1Success

/-! Accuracy transfer from finite path targets to the original derivatives. -/
namespace WUP.ADAPTGradients.L1
noncomputable section
open BigOperators Matrix WUP.Foundations
open scoped ComplexOrder Kronecker RealInnerProductSpace Matrix.Norms.L2Operator

set_option maxHeartbeats 1100000

theorem pathTransfer {n M B w a R : ℕ} (hM : 1 ≤ M)
    (inp : GradApproxOracleInput M B w) (hv : inp.Valid)
    (H : HermitianMat (QubitVec n) ℂ) (ψ : Ket (QubitVec n))
    (U : Matrix (QubitVec a × QubitVec n) (QubitVec a × QubitVec n) ℂ)
    (hBE : IsBlockEncoding U (((inp.lam⁻¹ : ℝ) : ℂ) • H.mat) 1 0)
    (P : Fin M → PauliString n)
    (p : ProbDistribution (Fin R))
    (V : Fin R → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hU : ∀ i, V i ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (target : Fin B → ℝ)
    (hbias : ∀ b, |pathTiedTarget H (fun j => pauliHerm (P j)) inp.betaMat inp.T
      p V (MState.pure ψ) b - target b| ≤ inp.eps / 2) :
    Transfer inp P (residual H ψ) (fun r => ampSuffixState U hBE.1 p V hU r ψ) target := by
  let Δ := residual H ψ
  have hΔ : Δ ≤ inp.lam := (grover_residual_aa_identity H hv.lam_pos U hBE ψ).2.1.2.2.1
  have hΔ0 : 0 ≤ Δ := vecNorm_nonneg _
  obtain ⟨hΛ_lo,hΛ_hi,_,_⟩ := approx_upperLam_bounds inp hv
  have hτ := hv.tau_pos
  have hT := hv.T_pos
  let g := fun j i => gradDir H (MState.pure ψ) (unitaryConjHerm (V i) (pauliHerm (P j)))
  have hg : ∀ j i, |g j i| ≤ Δ := by
    intro j i
    apply gradDir_abs_le_Delta_of_norm_le_one
    apply l2_opNorm_unitary_le_one_core
    have hd : (V i)ᴴ ∈ Matrix.unitaryGroup (QubitVec n) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
      simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp (hU i)
    exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (hU i) (pauliMat_unitary (P j))) hd
  have hm : ∀ j, |probExpect p (g j)| ≤ Δ := by
    intro j
    apply abs_le.mpr
    constructor
    · exact (probExpect_const p (-Δ)).symm.le.trans
        (probExpect_mono p fun i => (abs_le.mp (hg j i)).1)
    · exact (probExpect_mono p fun i => (abs_le.mp (hg j i)).2).trans
        (probExpect_const p Δ).le
  have early : Δ ≤ inp.tau → ∀ b, |(0 : ℝ) - target b| ≤ inp.eps := by
    intro hs b
    refine (abs_sub_le _ _ _).trans ((add_le_add ?_ (hbias b)).trans
      (show inp.eps / 2 + inp.eps / 2 ≤ inp.eps by linarith))
    rw [zero_sub, abs_neg]
    unfold pathTiedTarget
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ j, |inp.betaMat b j| * (inp.T * inp.tau) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, abs_mul, abs_of_pos hT]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((hm j).trans hs) hT.le)
          (abs_nonneg _)
      _ = (∑ j, |inp.betaMat b j|) * (inp.T * inp.tau) := (Finset.sum_mul _ _ _).symm
      _ ≤ inp.beta * (inp.T * inp.tau) := mul_le_mul_of_nonneg_right (hv.beta_row b) (by positivity)
      _ = inp.eps / 2 := by
        unfold GradApproxOracleInput.tau
        field_simp [hv.beta_pos.ne', hT.ne']
  refine ⟨fun ha => early (hΔ.trans (hΛ_lo.trans ((div_le_one hτ).mp ha))), ?_, ?_⟩
  · intro u ha hs he
    have hcal := (calibration_ratio_deriv_bound hτ hv.lam_pos hΛ_lo (by linarith) ha
      hΔ0 hΔ he).1 hs
    exact early (hcal.1.trans hcal.2.le)
  · intro r y f raw out hpos hsin hf hup hfy hy hscale hraw hpost b
    have herr := path_stage2_signal_and_post hM inp hv H ψ U hBE (fun j => pauliHerm (P j))
      (fun j => pauli_bound (P j)) p V hU hpos hsin hf hup hfy hy hscale raw out hraw hpost b
    exact (abs_sub_le _ _ _).trans ((add_le_add herr (hbias b)).trans (by linarith [hv.eps_pos]))


open scoped Classical in
lemma pathSigmaSuccess {X : Type} [Fintype X] [DecidableEq X] {Y : X → Type}
    [∀ x, Fintype (Y x)] [∀ x, DecidableEq (Y x)]
    (p : ProbDistribution X) (k : ∀ x, ProbDistribution (Y x)) (good : X → Prop)
    (ok : (Σ x, Y x) → Prop) [DecidablePred good] [DecidablePred ok] {δ : ℝ} (hd : δ < 1 / 2)
    (hg : 1 - δ ≤ probEvent p good)
    (hs : ∀ x, good x → 1 - δ ≤ probEvent (k x) (fun y => ok ⟨x,y⟩)) :
    1 - 2 * δ ≤ probEvent (probBindSigma p k) ok := by
  have hδ : 0 ≤ 1 - δ := by linarith
  refine (show 1 - 2 * δ ≤ (1 - δ) * (1 - δ) by nlinarith [sq_nonneg δ]).trans
    ((mul_le_mul_of_nonneg_right hg hδ).trans ?_)
  unfold probEvent
  rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_sigma, Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases h : good x
  · rw [ite_eq_left h]
    refine (mul_le_mul_of_nonneg_left (hs x h) (prob_nonneg p x)).trans ?_
    unfold probEvent
    rw [Finset.sum_filter, Finset.mul_sum]
    refine le_of_eq (Finset.sum_congr rfl fun y _ => ?_)
    change (p x : ℝ) * (if ok ⟨x,y⟩ then (k x y : ℝ) else 0) =
      if ok ⟨x,y⟩ then (p x : ℝ) * (k x y : ℝ) else 0
    split <;> simp
  · rw [ite_eq_right h, zero_mul]
    exact Finset.sum_nonneg fun y _ => by split <;> first | exact prob_nonneg _ _ | exact le_rfl

end
end WUP.ADAPTGradients.L1
