import WUP.GeneralTomography.StructuralSynthesisWork
import WUP.Foundations.SKTraceBudget

noncomputable section
namespace WUP.GeneralTomography.SynthesisWork
open WUP.Foundations WUP.Foundations.SKTrace WUP.BlockEncoding
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

lemma control_eq (b : ℕ) (V : DyadicMat 1) :
    controlledFiniteEntryMat 1 1 b V = ctrl1DyadicMat b V := by
  apply Matrix.ext
  intro x y
  have he : x = y ↔ x 0 = y 0 ∧ x 1 = y 1 := by
    constructor
    · rintro rfl
      exact ⟨rfl,rfl⟩
    · intro h
      funext i
      fin_cases i
      · exact h.1
      · exact h.2
  simp only [controlledFiniteEntryMat, Matrix.of_apply, ctrl1DyadicMat, Fin.forall_fin_one,
    show ∀ j : Fin 1, Fin.natAdd 1 j = j.succ by intro j; fin_cases j; rfl, he, fpcOne, fpOne, Nat.cast_pow, Nat.cast_ofNat]
  change (if x 0 = y 0 then if x 0 = 1 then V (fun j => x j.succ) (fun j => y j.succ)
    else if x 1 = y 1 then ((2:ℤ)^b,0) else fpcZero else fpcZero) = _
  split_ifs <;> first | rfl | grind

def controlVolume (p : ℕ) := kControlled 1 1 * (finiteEntryBits 2 p + 1)
def rotationExtra (p : ℕ) := 8192 * (controlVolume p + 16)^3 + bitCap 2 p

structure RotationRun (p : ℕ) (V : DyadicMat 1) : Prop where
  constructed : (tControlledFiniteEntryMat 1 1 (finiteEntryBits 2 p) V).raw.val =
    ctrl1DyadicMat (finiteEntryBits 2 p) V
  execution : Executed (controlVolume p) (tControlledFiniteEntryMat 1 1 (finiteEntryBits 2 p) V)
  synth : Certified 2 p (ctrl1DyadicMat (finiteEntryBits 2 p) V)
  word : (tFiniteSynthComp 2 p (ctrl1DyadicMat (finiteEntryBits 2 p) V)).raw.val =
    unconditionalFiniteSynthSpec.synth 2 p (ctrl1DyadicMat (finiteEntryBits 2 p) V)
  work : (tControlledFiniteEntryMat 1 1 (finiteEntryBits 2 p) V).bitWork (controlVolume p) +
    tracedBits 2 p (ctrl1DyadicMat (finiteEntryBits 2 p) V) ≤ rotationExtra p

lemma rotationRun {p : ℕ} (hp : 1 ≤ p) (V : DyadicMat 1)
    {U : Matrix (QubitVec 1) (QubitVec 1) ℂ} (hu : U ∈ Matrix.unitaryGroup _ ℂ)
    (h : ∀ x y, ‖decodeDyadicMat (finiteEntryBits 2 p) V x y - U x y‖ ≤
      (2:ℝ)^(-(finiteEntryBits 2 p : ℝ))) : RotationRun p V := by
  rw [← decodeFiniteMat_eq_decodeDyadicMat] at h
  obtain ⟨hx,hy⟩ := tControlledFiniteEntryMat_bound (c := 1) (q := 1)
    (b := finiteEntryBits 2 p) (V := V) (MFit.of_unitary hu h)
  rw [control_eq] at hy
  have hs := certify (q := 2) hp hy
  exact ⟨control_eq _ _, Calc.execute hx, hs, congrArg SynthComp.val hs.exactRun,
    Nat.add_le_add (Calc.execute hx).bill hs.charged⟩

theorem phaseRun {p : ℕ} (hp : 1 ≤ p) (k : ℕ) :
    RotationRun p (invQFTPhaseEntryMat k (finiteEntryBits 2 p)) :=
  rotationRun hp _ (phase1MatQ_mem_unitary _) (invEntry_error k _)

theorem ratioRun {p u v : ℕ} (hp : 1 ≤ p) (h : 0 < u+v) :
    RotationRun p (rySqrtRatioEntryMat (finiteEntryBits 2 p) u v) := by
  refine rotationRun hp _ (mat1OfQubit_mem_unitary (realRot2_mem_unitary
    (c := Real.sqrt ((u:ℝ)/((u+v:ℕ):ℝ))) (s := Real.sqrt ((v:ℝ)/((u+v:ℕ):ℝ))) ?_))
    (ratio_error _ u v h)
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), ← add_div,
    ← Nat.cast_add, div_self (by positivity)]

theorem prepRuns {q p : ℕ} (w : QubitVec q → ℕ) (hp : 1 ≤ p)
    (k : Fin q) (j : Fin (2^k.val)) :
    RotationRun p (branchEntry w (finiteEntryBits 2 p) k.val k.isLt (natToQubitVec k.val j.val)) :=
  ratioRun hp (branchMasses_pos w _ _ _)

theorem rotationExtra_le : ∃ A d : ℕ, ∀ {p T old : ℕ}, 1 ≤ p → p ≤ old → old ≤ T →
    rotationExtra p ≤ old * (A * (T+1)^d) := by
  obtain ⟨A,d,h⟩ := bitCap_uniform 4
  let K := kControlled 1 1 * 49
  refine ⟨8192 * (K+16)^3 + A, 3+d, ?_⟩
  intro p T old hp ho hT
  have hv : controlVolume p ≤ K * (T+1)^1 := by
    unfold controlVolume K finiteEntryBits
    rw [pow_one, mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  refine le_trans ?_ (Nat.le_mul_of_pos_left _ (hp.trans ho))
  rw [add_mul]
  exact Nat.add_le_add ((bound_cubic hv).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))))
    ((h 2 p (by decide)).trans (Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_left (show p+1 ≤ T+1 by omega) _).trans
        (Nat.pow_le_pow_right (by omega) (by omega)))))

def prepExtra {q : ℕ} (p : ℕ) (_w : QubitVec q → ℕ) : ℕ :=
  ∑ k : Fin q, ∑ _ : Fin (2^k.val), rotationExtra p

lemma sum_scale {ι : Type} [Fintype ι] {f g : ι → ℕ} {T L : ℕ}
    (h : (∑ i, f i) ≤ T) (hg : ∀ i, f i ≤ T → g i ≤ f i * L) :
    (∑ i, g i) ≤ (∑ i, f i) * L := by
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi => hg i ((Finset.single_le_sum
    (f := f) (fun _ _ => Nat.zero_le _) hi).trans h)

lemma synth_ge {p : ℕ} (V : DyadicMat 2) (n : ℕ) :
    p ≤ n + skSramOverhead * finiteSynthSteps 2 p V :=
  (steps_ge_p (q := 2) (by decide) V).trans
    ((Nat.le_mul_of_pos_left _ (show 0 < skSramOverhead by decide)).trans (Nat.le_add_left _ _))

theorem prepExtra_le : ∃ A d : ℕ, ∀ {q p T : ℕ} (w : QubitVec q → ℕ),
    1 ≤ p → prepWork p w ≤ T → prepExtra p w ≤ prepWork p w * (A * (T+1)^d) := by
  obtain ⟨A,d,h⟩ := rotationExtra_le
  refine ⟨A,d,?_⟩
  intro q p T w hp hw
  unfold prepWork at hw ⊢
  unfold prepExtra
  exact sum_scale hw fun k hk => sum_scale hk fun j hj => h hp (synth_ge _ _) hj

end WUP.GeneralTomography.SynthesisWork

