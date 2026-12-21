import WUP.Paper.I1Measure

noncomputable section
namespace WUP.LowerBounds.MeasurableAdaptiveProtocol
open MeasureTheory

/-- Select a measurable maximizing test from the candidates and zero. -/
theorem entropyTest_max {X : Type} [MeasurableSpace X] (f : X → ℝ) (hf : Measurable f)
    (s : Finset ℚ) :
    ∃ t : EntropyTest X, ∀ x,
      (0 ≤ f x * t.g (t.f x) + 1 - Real.exp (t.g (t.f x))) ∧
      (∀ r ∈ s, f x * (r : ℝ) + 1 - Real.exp r ≤
        f x * t.g (t.f x) + 1 - Real.exp (t.g (t.f x))) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨⟨1, fun _ => 0, measurable_const, fun _ => 0⟩, fun x => ?_⟩
    simp
  | @insert a s _ ih =>
    obtain ⟨t, ht⟩ := ih
    let score := fun x (v : ℝ) => f x * v + 1 - Real.exp v
    let p := fun x => score x (t.g (t.f x)) ≤ score x a
    have hg : Measurable (fun x => t.g (t.f x)) :=
      (measurable_of_countable t.g).comp t.hf
    have hp : MeasurableSet {x | p x} :=
      measurableSet_le (((hf.mul hg).add measurable_const).sub hg.exp)
        (((hf.mul measurable_const).add measurable_const).sub measurable_const)
    let u : X → Fin (t.m + 1) := fun x => if p x then 0 else (t.f x).succ
    have hu : Measurable u := Measurable.ite hp measurable_const
      ((measurable_of_countable Fin.succ).comp t.hf)
    let v : Fin (t.m + 1) → ℝ := Fin.cases (a : ℝ) t.g
    refine ⟨⟨_, u, hu, v⟩, fun x => ?_⟩
    change 0 ≤ score x (v (u x)) ∧ ∀ r ∈ insert a s, score x r ≤ score x (v (u x))
    have he : score x (v (u x)) = max (score x (t.g (t.f x))) (score x a) := by
      by_cases h : p x
      · rw [max_eq_right h]
        simp [u, v, h]
      · rw [max_eq_left (le_of_not_ge h)]
        simp [u, v, h]
    rw [he]
    refine ⟨le_trans (ht x).1 (le_max_left _ _), ?_⟩
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact le_max_right _ _
    · exact le_trans ((ht x).2 r hr) (le_max_left _ _)

end WUP.LowerBounds.MeasurableAdaptiveProtocol
