import WUP.ADAPTGradients.StructuralSweepSampler
import WUP.ADAPTGradients.StructuralSweepAmplify
import WUP.GeneralTomography.StructuralSweepStage

noncomputable section

namespace WUP.ADAPTGradients

open BigOperators Matrix WUP.Foundations WUP.GeneralTomography WUP.FermionicPool WUP.BlockEncoding
open scoped ComplexOrder Kronecker RealInnerProductSpace Matrix.Norms.L2Operator
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
set_option exponentiation.threshold 1024

/-- The physical peeling stages satisfy the shared cost and supply the median inputs. -/
theorem structuralSweep
    {R m n a_w T_H B_tied : ℕ} (hm : 2 ≤ m)
    (G_circ : Fin R → List (CliffordTGate (n + a_w)))
    (G_mat : Fin R → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hG_u : ∀ r : Fin R, G_mat r ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (hG_impl : ∀ r : Fin R, LayerImplementsUnitary (G_circ r) (G_mat r))
    (gap : Fin m → Fin R) (Q : Fin m → PauliString n)
    (h0 : ℝ) (c : Fin T_H → ℝ) (P_H : Fin T_H → PauliString n)
    (hlam : 0 < ∑ l : Fin T_H, |c l|)
    (β_mat : Fin B_tied → Fin m → ℝ) {β : ℝ} (hβ : 1 ≤ β)
    (hβ_row : ∀ b : Fin B_tied, ∑ l : Fin m, |β_mat b l| ≤ β)
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    let W : Fin R → Matrix (QubitVec n) (QubitVec n) ℂ := fun r => ((List.ofFn G_mat).take r.val).prod
    let S := (singleSweepFlagCircuitWord G_circ gap Q).length + a_w + m
    S ≤ 10 + 2 * (∑ r : Fin R, (G_circ r).length) + a_w + m +
      ∑ l : Fin m, (5 * pauliWeight (Q l) + 108 * Nat.clog 2 m + 12) ∧
    SweepGradientResult unconditionalFiniteSynthSpec S W gap Q h0 c P_H hlam β_mat β ε δ := by
  intro W S
  have hlen := singleSweepFlagCircuitWord_length_bounds G_circ gap Q
  refine ⟨by unfold S; omega, ?_⟩
  let fsk := unconditionalFiniteSynthSpec
  let η := min 1 (1 / (2 * β * ((∑ l : Fin T_H, |c l|) / ε)))
  have he : 0 < η := lt_min zero_lt_one (by positivity)
  have he1 : η ≤ 1 := min_le_left _ _
  have hm2 : 2 ≤ (m : ℝ) / η := by
    rw [le_div_iff₀ he]
    linarith [show (2 : ℝ) ≤ m by exact_mod_cast hm]
  have hm1 : 1 ≤ m := by omega
  have hms : m ≤ S := by unfold S; omega
  have hs : 1 ≤ S := hm1.trans hms
  -- The descriptor is an unused type index of FreshLevelSampler.
  -- All semantic obligations use the actual indexed sweep words.
  let C : Fin m → LocalGateCircuitDesc 0 (n+1) S := fun _ => ⟨[], Nat.zero_le _, Nat.zero_le _⟩
  let O := fun i : Fin m => sweepExtObs G_mat gap Q
    ⟨i.val, i.isLt.trans_le (Nat.le_pow_clog (by norm_num) m)⟩
  have hO : ∀ i, ‖(O i).mat‖ ≤ 1 := fun _ => sweepExtObs_norm_le G_mat hG_u gap Q _
  have hOeq : (fun i => liftFlagHerm (negYFlagOp
      (unitaryConjHerm (W (gap i)) (pauliHerm (Q i))))) = O := by
    funext i
    simp [O, sweepExtObs, i.isLt, W]
  choose s hp using fun j : Fin (peelingLevels η) =>
    compiled_sweep_sampler fsk hm he he1 G_circ G_mat hG_u hG_impl gap Q C j
  choose stages hstage hphys hwork using fun (j : Fin (peelingLevels η)) (hist : Fin j.val → PeelingSigns m)
      (k : Fin (peelingStages m 1 (peelingLevels η - 1 - j.val))) (σ : PeelingSigns m) =>
    sweepStage (Nat.succ_pos n) hm1 hs hms he he1 hm2 j (s j) (hp j) hist k.val σ
  apply sweepGradientResult_of_run fsk S hm W gap Q h0 c P_H hlam β_mat hβ hβ_row hε hδ0 hδ1
  dsimp only
  rw [hOeq]
  exact sweepProtocol_spec hm1 hs he he1 hm2 hO (fun j => (s j).toCoherentRealizedLevelSampler)
    stages (fun j hist k σ => ⟨hstage j hist k σ, hphys j hist k σ⟩) hwork

end WUP.ADAPTGradients
end
