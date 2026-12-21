import WUP.PauliTomography.StructuralMain1AndE4Core
import WUP.Foundations.StructuralSK

/-! Elementary bit accounting for the single-qubit synthesizer used by Pauli pulses.
The charge follows the four computations in `finiteSynthComp`. It includes
the fixed instruction overhead from `StructuralSK`. -/
namespace WUP.PauliTomography
open WUP.Foundations
open scoped Matrix.Norms.L2Operator
noncomputable section

def finiteSynthWork (p : ℕ) (U : FiniteEntryMat 1 (finiteEntryBits 1 p)) : ℕ :=
  skSramOverhead * finiteSynthSteps 1 p U

def finiteSynthBudgetC : ℕ :=
  ⌈(skSramOverhead : ℝ) * finiteConstC * ((2 : ℝ) ^ finitePolyDeg)⌉₊

def finiteSynthBudget (p : ℕ) : ℕ := finiteSynthBudgetC * p ^ finitePolyDeg

lemma finiteSynthBudget_mono {p p' : ℕ} (h : p ≤ p') :
    finiteSynthBudget p ≤ finiteSynthBudget p' :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

lemma finiteSynthBudget_poly (p : ℕ) :
    (finiteSynthBudget p : ℝ) = (finiteSynthBudgetC : ℝ) * (p : ℝ) ^ 10 := by
  simp only [finiteSynthBudget, finitePolyDeg, Nat.cast_mul, Nat.cast_pow]

theorem finiteSynthWork_le (p : ℕ) (U : FiniteEntryMat 1 (finiteEntryBits 1 p))
    (hp : 1 ≤ p) : finiteSynthWork p U ≤ finiteSynthBudget p := by
  refine (structuralSKBitOps_ge_mul_steps 1 p hp U).trans ?_
  have h := structuralSKBitOps_poly 1 p hp
  rw [pow_one] at h
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [finiteSynthBudget, Nat.cast_mul, Nat.cast_pow]
  exact h.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))

theorem finiteSynthWork_length_le (p : ℕ) (U : FiniteEntryMat 1 (finiteEntryBits 1 p))
    (hp : 1 ≤ p) :
    (uniformFiniteSynth1_of_finiteSK.synth p U).length ≤ finiteSynthWork p U :=
  (finiteSynth_uniform_spec 1 p hp U).2.2.2.1.trans
    (Nat.le_mul_of_pos_left _ (by decide : 0 < skSramOverhead))

/-- The cost and emitted gates come from the same stage-by-stage computation. -/
theorem finiteSynthWork_stages (p : ℕ) (U : FiniteEntryMat 1 (finiteEntryBits 1 p)) :
    let B := finiteWorkBits 1 p
    let a := fpRescaleMatC 1 (finiteEntryBits 1 p) B U
    let b := fpGivensDecompC (show 2 ≤ 2 ^ 1 by decide) B (finiteGivensCutBits 1 p) a.val
    let c := fpTwoLevelListToElemC 1 B (finiteBarencoCutBits 1 p) b.val
    let d := fpCompileElemWordC (finiteGatePrecBits 1 p) B c.val
    uniformFiniteSynth1_of_finiteSK.synth p U = d.val ∧
      finiteSynthWork p U = skSramOverhead * (a.steps + (b.steps + (c.steps + d.steps))) := by
  change finiteSynth 1 p U = _ ∧ _
  simp only [finiteSynthWork, finiteSynthSteps, finiteSynth, finiteSynthComp, dite_true,
    le_refl, SynthComp.bind_steps, SynthComp.bind_val, and_self]

def FiniteSynthOperands (p : ℕ) (U : FiniteEntryMat 1 (finiteEntryBits 1 p)) : Prop :=
  let B := finiteWorkBits 1 p
  let Bg := finiteGivensCutBits 1 p
  let M := (fpRescaleMatC 1 (finiteEntryBits 1 p) B U).val
  let L := (fpGivensDecompC (show 2 ≤ 2 ^ 1 by decide) B Bg M).val
  let W := (fpTwoLevelListToElemC 1 B (finiteBarencoCutBits 1 p) L).val
  ValidFPMat B M ∧
    ValidFPMat B (fpGivensOuterC B Bg (2 ^ 1) (le_refl _) M).val.2 ∧
    (∀ g ∈ L, ValidFPMat B g.V_hat) ∧
    (∀ g ∈ W, match g with
      | .single _ G => ValidFPMat B G
      | .cnot _ _ _ => True
      | .pauliX _ => True)

theorem finiteSynthOperands_valid (p : ℕ) (U : FiniteEntryMat 1 (finiteEntryBits 1 p))
    (hp : 1 ≤ p) (V : Matrix (Fin 1 → Qubit) (Fin 1 → Qubit) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin 1 → Qubit) ℂ)
    (ha : ∀ x y, ‖decodeFiniteMat 1 (finiteEntryBits 1 p) U x y - V x y‖ ≤
      (2 : ℝ) ^ (-(finiteEntryBits 1 p : ℝ))) : FiniteSynthOperands p U := by
  obtain ⟨hm,ho,hl,hw⟩ := finiteSynth_pipeline_valid_operands 1 p le_rfl hp U V hV ha
  refine ⟨hm,ho,hl,?_⟩
  intro g hg
  have h := hw g hg
  cases g <;> exact h

theorem rzFiniteSynthOperands_valid (p : ℕ) (hp : 1 ≤ p) (θ : RatPair) :
    FiniteSynthOperands p (rzFiniteEntryMat θ (finiteEntryBits 1 p)) := by
  refine finiteSynthOperands_valid p _ hp ((rzMat θ.toReal).submatrix q1Equiv q1Equiv) ?_
    (rzFiniteEntryMat_approx θ _)
  rw [Matrix.mem_unitaryGroup_iff]
  ext x y
  change ∑ k : QubitVec 1, rzMat θ.toReal (q1Equiv x) (q1Equiv k) *
    star (rzMat θ.toReal (q1Equiv y) (q1Equiv k)) = if x = y then 1 else 0
  rw [Equiv.sum_comp q1Equiv (fun b => rzMat θ.toReal (q1Equiv x) b * star (rzMat θ.toReal (q1Equiv y) b))]
  have h := congrFun₂ (Matrix.mem_unitaryGroup_iff.mp (rzMat_unitary θ.toReal))
    (q1Equiv x) (q1Equiv y)
  simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Matrix.one_apply, q1Equiv.injective.eq_iff] using h

end
end WUP.PauliTomography
