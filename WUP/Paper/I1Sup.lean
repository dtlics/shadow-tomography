import WUP.Paper.I1Finite

/-! Bounding an integral by finite subfamilies of a countably determined supremum. -/
noncomputable section
namespace WUP.LowerBounds.MeasurableAdaptiveProtocol
open MeasureTheory
open scoped ENNReal

theorem lintegral_iSup_bound {X J : Type} [MeasurableSpace X] (μ : Measure X)
    (f : J → X → ℝ≥0∞) (hm : ∀ j, Measurable (f j))
    (hs : ∃ s : Set J, s.Countable ∧ ∀ x, (⨆ j, f j x) = ⨆ j : s, f j x)
    {C : ℝ≥0∞} (hb : ∀ t : Finset J, (∫⁻ x, ⨆ j : t, f j x ∂μ) ≤ C) :
    Measurable (fun x => ⨆ j, f j x) ∧ (∫⁻ x, ⨆ j, f j x ∂μ) ≤ C := by
  classical
  obtain ⟨s, hs, heq⟩ := hs
  let : Countable s := hs.to_subtype
  constructor
  · simp_rw [heq]
    exact Measurable.iSup fun j : s => hm j
  cases isEmpty_or_nonempty s with
  | inl h =>
    simp_rw [heq]
    simp
  | inr h =>
    obtain ⟨e, he⟩ := exists_surjective_nat s
    let t (n : ℕ) : Finset J := (Finset.range n).image fun i => (e i).val
    let g (n : ℕ) (x : X) := ⨆ j : t n, f j x
    have hg : ∀ n, Measurable (g n) := fun n => Measurable.iSup fun j : t n => hm j
    have hmono : Monotone g := by
      intro n m hnm x
      refine iSup_le fun j => ?_
      have hj : j.val ∈ t m := Finset.image_mono (fun i => (e i).val) (Finset.range_mono hnm) j.property
      exact le_iSup (fun i : t m => f i x) ⟨j.val, hj⟩
    have hsup (x : X) : (⨆ j, f j x) = ⨆ n, g n x := by
      apply le_antisymm
      · rw [heq]
        refine iSup_le fun j => ?_
        obtain ⟨i, rfl⟩ := he j
        have hi : (e i).val ∈ t (i + 1) :=
          Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_self i))
        exact le_iSup_of_le (i + 1) (le_iSup (fun j : t (i + 1) => f j x) ⟨_, hi⟩)
      · exact iSup_le fun n => iSup_le fun j : t n => le_iSup (fun k => f k x) j.val
    simp_rw [hsup]
    rw [lintegral_iSup hg hmono]
    exact iSup_le fun n => hb (t n)

end WUP.LowerBounds.MeasurableAdaptiveProtocol
