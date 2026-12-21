import WUP.ADAPTGradients.StructuralSweepPhaseSampler
import WUP.ADAPTGradients.StructuralSweepAmplify
import WUP.GeneralTomography.StructuralSweepStage

noncomputable section

namespace WUP.ADAPTGradients

open BigOperators Matrix WUP.Foundations WUP.GeneralTomography WUP.FermionicPool WUP.BlockEncoding
open WUP.Foundations.CostedBatchProtocol
open scoped ComplexOrder Kronecker RealInnerProductSpace Matrix.Norms.L2Operator
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
set_option exponentiation.threshold 1024

/-- The physical peeling stages satisfy the shared cost and supply the median inputs. -/
theorem approximateSweep
    {R m n a_w : ℕ} (hm : 2 ≤ m)
    (G_circ : Fin R → List (CliffordTGate (n + a_w)))
    (G_mat : Fin R → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hG_u : ∀ r : Fin R, G_mat r ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (gap : Fin m → Fin R) (Q : Fin m → PauliString n)
    (U : Matrix (QubitVec (sweepTotalQubits m n a_w)) (QubitVec (sweepTotalQubits m n a_w)) ℂ)
    (hu : U ∈ Matrix.unitaryGroup _ ℂ)
    (hact : IdealSweepAction (a_w := a_w) G_mat gap Q U)
    (p : ℕ)
    (herrSw : ‖evalCliffordTWord (singleSweepFlagCircuitWord G_circ gap Q) - U‖ ≤ (2 : ℝ) ^ (-(p : ℝ)))
    (η : ℝ) (he : 0 < η) (he1 : η ≤ 1)
    (hp : 380 * paperLog (max 2 ((m : ℝ) * ((n + 2 : ℕ) : ℝ) *
      (((singleSweepFlagCircuitWord G_circ gap Q).length + 1 + a_w + m : ℕ) : ℝ) / η)) ≤ (p : ℝ)) :
    let W : Fin R → Matrix (QubitVec n) (QubitVec n) ℂ := fun r => ((List.ofFn G_mat).take r.val).prod
    let S := (singleSweepFlagCircuitWord G_circ gap Q).length + 1 + a_w + m
    (∀ l, ‖(liftFlagHerm (negYFlagOp (unitaryConjHerm (W (gap l)) (pauliHerm (Q l))))).mat‖ ≤ 1) ∧
    RetainedOneBounds unconditionalFiniteSynthSpec S (fun l => liftFlagHerm (negYFlagOp
      (unitaryConjHerm (W (gap l)) (pauliHerm (Q l))))) η
      (fun _ P => StructuralRetainedRun (ε := η) P ∧
        ∀ τ : P.Transcript, (transcriptWork τ : ℝ) ≤ sweepRunWork unconditionalFiniteSynthSpec (n+1) m S η ∧
          (transcriptGates τ : ℝ) ≤ sweepRunWork unconditionalFiniteSynthSpec (n+1) m S η) := by
  intro W S
  let fsk := unconditionalFiniteSynthSpec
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
    simp [O, sweepExtObs, W]
  choose s hsamp using fun j : Fin (peelingLevels η) =>
    phaseSweepSampler fsk hm he he1 G_circ G_mat hG_u gap Q U hu hact p hp herrSw C j
  choose stages hstage hphys hwork using fun (j : Fin (peelingLevels η)) (hist : Fin j.val → PeelingSigns m)
      (k : Fin (peelingStages m 1 (peelingLevels η - 1 - j.val))) (σ : PeelingSigns m) =>
    sweepStage (Nat.succ_pos n) hm1 hs hms he he1 hm2 j (s j) (hsamp j) hist k.val σ
  rw [hOeq]
  refine ⟨?_, ?_⟩
  · intro i
    have hi := hO i
    rw [← hOeq] at hi
    exact hi
  exact sweepProtocol_spec hm1 hs he he1 hm2 hO (fun j => (s j).toCoherentRealizedLevelSampler)
    stages (fun j hist k σ => ⟨hstage j hist k σ, hphys j hist k σ⟩) hwork

end WUP.ADAPTGradients
end
