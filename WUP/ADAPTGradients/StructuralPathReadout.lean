import WUP.ADAPTGradients.StructuralPathWord
import WUP.ADAPTGradients.StructuralPathInputs

/-! Cache one signed Pauli per draw. All subsequent coefficient queries are
a row test, one unsigned division and a conditional sign. -/
namespace WUP.ADAPTGradients.PathReadout
open WUP.Foundations
set_option maxHeartbeats 800000

variable {n M K : ℕ} (Q : Fin M → PauliString n) (draws : PathSamples M K)

noncomputable def outputs (idx : Fin (M*K)) :=
  let jq := (finProdFinEquiv : (Fin M × Fin K) ≃ Fin (M*K)).symm idx
  pathOutputBits Q jq.1 (draws jq.1 jq.2)

def coeff (cache : Fin (M*K) → Bool) (p : ℕ) (j : Fin M) (idx : Fin (M*K)) : ℤ :=
  let jq := (finProdFinEquiv : (Fin M × Fin K) ≃ Fin (M*K)).symm idx
  let z : ℤ := (3*2^p/K:ℕ)
  if jq.1 = j then if cache idx then z else -z else 0

noncomputable section
variable {Q} {θ r : Fin M → ℝ} {h η : ℝ} (ap : FinitePathApprox Q θ h r η)
    (lo : ∀ i, 1 ≤ r i) (hi : ∀ i, r i ≤ Real.exp 1) (b : ℕ)

theorem correct :
    (fun i => (outputs Q draws i).val.1) = pathSamplePaulis ap lo hi b draws ∧
    coeff (fun i => (outputs Q draws i).val.2) = pathRoundedCoeff ap lo hi b draws ∧
    (∑ i, (outputs Q draws i).steps) ≤ M*K*(M*(100*n+20)+2) := by
  refine ⟨?_,?_,?_⟩
  · funext i
    let jq := (finProdFinEquiv : (Fin M × Fin K) ≃ Fin (M*K)).symm i
    exact (pathOutputBits_spec ap lo hi b jq.1 (draws jq.1 jq.2)).1
  · funext p j i
    let jq := (finProdFinEquiv : (Fin M × Fin K) ≃ Fin (M*K)).symm i
    have hs : (if (outputs Q draws i).val.2 then (1:ℝ) else -1) =
        finitePathSign4 ap lo hi b jq.1 (draws jq.1 jq.2) :=
      (pathOutputBits_spec ap lo hi b jq.1 (draws jq.1 jq.2)).2.1
    have he : finitePathSign4 ap lo hi b jq.1 (draws jq.1 jq.2) = 1 ↔
        (outputs Q draws i).val.2 = true := by
      rw [← hs]
      cases (outputs Q draws i).val.2 <;> norm_num
    dsimp only [coeff,pathRoundedCoeff]
    dsimp only [jq] at he
    simp only [he]
  · calc
      _ ≤ ∑ _ : Fin (M*K), (M*(100*n+20)+2) := by
        refine Finset.sum_le_sum fun i _ => ?_
        let jq := (finProdFinEquiv : (Fin M × Fin K) ≃ Fin (M*K)).symm i
        exact (pathOutputBits_spec ap lo hi b jq.1 (draws jq.1 jq.2)).2.2
      _ = _ := by simp

end
end WUP.ADAPTGradients.PathReadout
