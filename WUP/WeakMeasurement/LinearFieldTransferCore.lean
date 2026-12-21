import WUP.WeakMeasurement.AnalyticRefinements

/-! The optional linear field uses the original stopping rule. Once frozen, we cap
the unused strengths so the same uniform Duhamel estimate applies on every seed. -/

noncomputable section
namespace WUP.WeakMeasurement

open BigOperators Matrix Set WUP.Foundations
open scoped Matrix.Norms.L2Operator

variable {d : Type} [Fintype d] [DecidableEq d]

def linearRun (B : ℕ) {M T N : ℕ} (P : Fin (M+1) → HermitianMat d ℂ)
    (b : ℝ) (u : Fin T → ℝ) :
    Matrix (KeepSpace B (M+1) T N d) (KeepSpace B (M+1) T N d) ℂ :=
  piecewiseUnitary (fun j => optionalLinearFieldPulse 4096 j (min (keepBetaRaw T u j.castSucc) b) P)
    (keepEffTime T b u)

lemma linearRun_unitary (B : ℕ) {M T N : ℕ} (P : Fin (M+1) → HermitianMat d ℂ)
    (b : ℝ) (u : Fin T → ℝ) :
    linearRun B (N := N) P b u ∈ Matrix.unitaryGroup (KeepSpace B (M+1) T N d) ℂ :=
  piecewiseUnitary_unitary _ _

/-- The targets use exact tests S. Only the pulses use their approximations P. -/
def linearCondRisk (B : ℕ) {M T N : ℕ} (S P : Fin (M+1) → HermitianMat d ℂ)
    (τ : MState d) (b : ℝ) (u : Fin T → ℝ) : ℝ :=
  let ρ_init : MState (KeepSpace B (M+1) T N d) :=
    (productMState τ B) ⊗ᴹ MState.pure (keepCounterKet0 T (M+1) N)
  let ρ_final : MState (KeepSpace B (M+1) T N d) :=
    mstateConj (linearRun B P b u) (linearRun_unitary B P b u) ρ_init
  let s : Fin (M+1) → ℝ := fun i => τ.exp_val (S i) - 0
  match keepCrossing T b u with
  | some j =>
      let β : ℝ := keepBetaRaw T u j.succ
      ∑ m : Fin (M+1) → Fin (N+1),
        ((keepCountPOVM (B := B) (d_reg := d) j).measure ρ_final m : ℝ) *
          ∑ i : Fin (M+1), (keepEstVal β m 0 i - s i) ^ 2
  | none => ∑ i : Fin (M+1), (0 - s i) ^ 2

end WUP.WeakMeasurement
