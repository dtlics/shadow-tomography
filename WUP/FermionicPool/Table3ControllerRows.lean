import WUP.FermionicPool.Table3ControllerPoly
import WUP.FermionicPool.Table3StructuralRows

/-! All Table 3 upper bounds, with the two fixed-batch rows using the
    adaptive controller guarantee. The retained row carries its D4 test. -/
namespace WUP.FermionicPool
open WUP.Foundations

theorem table3_controller_rows :
    ∃ work : Polynomial ℝ, ∀ {n : ℕ}, 2 ≤ n → ∀ {isOcc : Fin n → Bool},
      (Finset.univ : Finset (ExcitationCandidate n isOcc)).Nonempty →
      ∀ H : FermionicObjective n, 0 < H.lambdaH → ∀ {ε δ : ℝ},
      0 < ε → 1 ≤ H.lambdaH / ε → 0 < δ → δ < 1 →
      let L := H.lambdaH / ε
      let s := min (n : ℝ) L
      ControllerBounds 1 isOcc H ε δ
        ((32768 * 10 ^ 9) * (n : ℝ)^2 * L^2 * paperLog ((2 + s)/δ))
        (2 * 10 ^ 14 * (n : ℝ)^2 * L^2 * paperLog (1/δ)) ∧
      ControllerBounds 2 isOcc H ε δ
        ((32768 * (3 * 10 ^ 8)) * s^2 * L^2 * paperLog ((n:ℝ)/δ))
        (10^15 * s^2 * L^2 * paperLog ((n:ℝ)/(s*δ))) ∧
      RetainedRow.Result (row3Retained n) work isOcc H ε δ := by
  obtain ⟨work, hw⟩ := table3_row3_structural_compiled
  refine ⟨work, ?_⟩
  intro n hn isOcc hne H hlam ε δ hε hL hd hd'
  obtain ⟨h1,h2⟩ := table3_controllers_poly hn hne H hlam hε hL hd hd'
  exact ⟨h1,h2,hw hn hne H hlam hε hL hd hd'⟩

end WUP.FermionicPool
