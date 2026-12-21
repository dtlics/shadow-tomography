import WUP.LowerBounds.MeasurableTranscriptKL

noncomputable section
namespace WUP.LowerBounds.MeasurableAdaptiveProtocol

private lemma dense_representatives {A J : Type} [TopologicalSpace A]
    [SecondCountableTopology A] (g : J → A) :
    ∃ s : Set J, s.Countable ∧ ∀ U : Set A, IsClosed U →
      (∀ i : s, g i ∈ U) → ∀ j, g j ∈ U := by
  classical
  obtain ⟨D, hD, hdense⟩ := TopologicalSpace.exists_countable_dense (Set.range g)
  choose rep hrep using (show ∀ y : Set.range g, ∃ j, g j = y.val from fun y => y.property)
  refine ⟨rep '' D, hD.image rep, ?_⟩
  intro U hu hsub j
  have h : D ⊆ (Subtype.val : Set.range g → A) ⁻¹' U := by
    intro y hy
    change y.val ∈ U
    rw [← hrep y]
    exact hsub ⟨rep y, y, hy, rfl⟩
  exact closure_minimal h (hu.preimage continuous_subtype_val)
    (hdense (⟨g j, j, rfl⟩ : Set.range g))

/-- A countable family of representatives is enough for all pointwise suprema.
We take the dense set in finite-dimensional coordinates of the family itself. -/
lemma countable_subfamily_sup {X J : Type} (V : Submodule ℝ (X → ℝ)) [FiniteDimensional ℝ V]
    (f : J → X → ℝ) (hf : ∀ j, f j ∈ V) :
    ∃ s : Set J, s.Countable ∧ ∀ x, (⨆ j, ENNReal.ofReal (f j x)) =
      ⨆ j : s, ENNReal.ofReal (f j x) := by
  classical
  let e : V ≃ₗ[ℝ] (Fin (Module.finrank ℝ V) → ℝ) := (Module.finBasis ℝ V).equivFun
  let g : J → Fin (Module.finrank ℝ V) → ℝ := fun j => e ⟨f j, hf j⟩
  obtain ⟨s, hs, h⟩ := dense_representatives g
  refine ⟨s, hs, fun x => le_antisymm (iSup_le fun j => ?_)
    (iSup_le fun i => le_iSup (fun k => ENNReal.ofReal (f k x)) i.val)⟩
  let L : (Fin (Module.finrank ℝ V) → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v => (e.symm v).val x
      map_add' := by intros; rw [map_add]; rfl
      map_smul' := by intros; rw [map_smul]; rfl }
  have hL (i : J) : L (g i) = f i x := by
    change (e.symm (e ⟨f i, hf i⟩)).val x = _
    rw [e.symm_apply_apply]
  let b := ⨆ i : s, ENNReal.ofReal (f i x)
  rw [← hL j]
  refine h {v | ENNReal.ofReal (L v) ≤ b} ?_ ?_ j
  · exact isClosed_le (ENNReal.continuous_ofReal.comp
      L.continuous_of_finiteDimensional) continuous_const
  · intro i
    change ENNReal.ofReal (L (g i)) ≤ b
    rw [hL]
    exact le_iSup (fun k : s => ENNReal.ofReal (f k x)) i

end WUP.LowerBounds.MeasurableAdaptiveProtocol
