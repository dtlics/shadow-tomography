import WUP.GeneralTomography.StructuralSpaceShot
import WUP.GeneralTomography.StructuralSpaceH8Assembly
import WUP.GeneralTomography.StructuralSpaceRunCount
import WUP.GeneralTomography.StructuralSpaceEnvelope
import WUP.GeneralTomography.StructuralSpaceStage

noncomputable section
namespace WUP.GeneralTomography
open WUP.Foundations WUP.BlockEncoding WUP.WeakMeasurement
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096

/-- A single fresh run on a tree with resets. The work exponents depend only
on synthesis, and the bound on simultaneously live qubits includes the
pilot and the entire workspace for one slot. -/
theorem structural_space_single_of_shots (fsk : FiniteSynthSpec) (hshot : SpaceShotSpec fsk) :
    ∃ (C : ℝ) (d : ℕ), 1 ≤ C ∧ StructuralSpaceOneBounds C d := by
  obtain ⟨d,hstage⟩ := spaceStageOfShot fsk hshot
  let D := spaceDeg fsk * d
  let A := spaceBase fsk
  let C := max 1 (max spaceH8WidthCoeff (144 * A^D))
  have ha : 1 ≤ A := by have := spaceBase_big fsk; unfold A; linarith
  refine ⟨C,D+2,le_max_left _ _,?_⟩
  intro n M a S k_q ε hn hM haS hS hε0 hε1 hMeps2 hkq hkq_le O hO circs hzb J q P
  let r := fun j : Fin J => Classical.choice
    (compiled_peeling_level_sampler_fresh hM haS hS hε0 hε1 hMeps2 hkq hkq_le fsk circs O hO hzb j)
  have hlog : 0 < Real.logb 2 (q:ℝ) := by
    dsimp only [q]
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
    exact_mod_cast (show 0 < k_q by omega)
  have hw : 0 ≤ spaceWidthRate n M S q ε := by unfold spaceWidthRate; positivity
  have hcoeff : 0 ≤ spaceH8WidthCoeff :=
    mul_nonneg (by positivity) ((paperLog_ge_one _).trans' zero_le_one)
  have hcount := spaceRunCount n D hM hS hε0 hε1 hMeps2 hkq hkq_le ha
  have hwork := hcount.trans (mul_le_mul_of_nonneg_right
    (show 144 * A^D ≤ C from (le_max_right _ _).trans (le_max_right _ _))
    (show 0 ≤ P^(D+2) by positivity))
  obtain ⟨B,T,hB,hT,hfail⟩ := spaceRun_of_stages hn hM hS hε0 hε1 hMeps2 hkq hkq_le O hO
    (fun j => QubitVec (r j).base.w_anc) (fun j => 2^(r j).base.q_D)
    (fun j => (r j).base.V_real) (fun j => (r j).base.hV_u) (fun j => (r j).base.z)
    (fun j => (r j).base.hcouple) ((A*P)^D) (spaceH8WidthCoeff * spaceWidthRate n M S q ε)
    (C * P^(D+2)) (mul_nonneg hcoeff hw) hwork (fun B j hKB hist k σ => by
      obtain ⟨hR,hf,hMR,hqR,hXR,hiR,hnR,hKR,haR,hqMR,hIR,hξ1⟩ :=
        spaceEnvelope hM hS hε0 hε1 hMeps2 hkq hkq_le j (r j)
      unfold D
      rw [pow_mul]
      exact hstage hn hM hS hε0 hε1 hMeps2 hkq hkq_le hO j (r j)
        (peelingMidAt j.val hist) (peelingDelta M k_q j.val (J-1-j.val)) k.val σ
        ((A*P)^spaceDeg fsk) hKB hR hf hMR hqR hXR hiR hnR hKR haR hqMR hIR hξ1)
  exact ⟨B,T,hB,hT.mono le_rfl le_rfl (mul_le_mul_of_nonneg_right
    (show spaceH8WidthCoeff ≤ C from (le_max_left _ _).trans (le_max_right _ _)) hw) le_rfl,hfail⟩

theorem structural_space_single_run (fsk : FiniteSynthSpec) :
    ∃ (C : ℝ) (d : ℕ), 1 ≤ C ∧ StructuralSpaceOneBounds C d :=
  structural_space_single_of_shots fsk (structuralHashedShot fsk)

end WUP.GeneralTomography

