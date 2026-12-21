import WUP.Foundations.StructuralResetModel

namespace WUP.Foundations
open BigOperators Matrix

/-- Sample a finite law by a fixed number of fair bits and run the corresponding subtree. -/
theorem ResetEffects.convex {A Y d : Type} [Fintype A] [DecidableEq A] [Fintype Y]
    [Fintype d] [DecidableEq d] {q c G Q D : ℕ} {e : d ≃ QubitVec q}
    (μ : ProbDistribution A) (hf : ∃ f : BitWord c → A, probMap f (ramUnifBitWordDist c) = μ)
    (P : A → Y → Matrix d d ℂ) (h : ∀ a, ResetEffects e (P a) G Q D) :
    ResetEffects e (fun y => ∑ a, (μ a : ℝ) • P a y) G Q (c + D) := by
  obtain ⟨f, rfl⟩ := hf
  refine ResetEffects.coin (fun b => P (f b)) (fun b => h _) ?_
  intro y
  simp only [probMap_apply, Finset.sum_smul]
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  change ((1 : ℝ) / 2 ^ c) • P (f b) y = _
  ext i j
  simp [Complex.real_smul]

end WUP.Foundations
