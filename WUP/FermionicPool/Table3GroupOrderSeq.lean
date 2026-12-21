import WUP.FermionicPool.Table3GroupOrder

/-! Reordering whole independent shots, as used for the adaptive singleton
families. Observation types need not carry a global Fintype structure.
A finite comparison set comes from the two actual transcript laws. -/
noncomputable section
namespace WUP.FermionicPool.GroupOrder
open WUP.Foundations AdaptiveBatchProtocol
open scoped Classical
variable {α β X : Type} {d : Type} [Fintype d] [DecidableEq d] {k B : ℕ}

private lemma finite_expect [DecidableEq X] [Fintype α] (p : ProbDistribution α) (g : α → X)
    (S : Finset X) (hs : ∀ a, g a ∈ S) (f : X → ℝ) :
    probExpect p (fun a => f (g a)) =
      ∑ x ∈ S, probExpect p (fun a => if g a = x then 1 else 0) * f x := by
  simp only [probExpect, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => by simp [hs a]

private lemma tuple_indicator (x y : Fin k → X) :
    (if x = y then (1 : ℝ) else 0) = ∏ j, if x j = y j then (1 : ℝ) else 0 := by
  by_cases h : x = y
  · simp [h]
  rw [ite_eq_right h]
  obtain ⟨j,hj⟩ : ∃ j, x j ≠ y j := not_forall.mp (fun ht => h (funext ht))
  exact (Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)).symm

theorem seq_perm (s : BatchSupply d B) (P : Fin k → AdaptiveBatchProtocol d X B)
    (π : Equiv.Perm (Fin k)) (f : (Fin k → X) → ℝ) :
    probExpect (transcriptLaw (protocolSeqFin (P ∘ π)) s)
        (fun t => f (transcriptOut t ∘ π.symm)) =
      probExpect (transcriptLaw (protocolSeqFin P) s)
        (fun t => f (transcriptOut t)) := by
  let a := fun t : (protocolSeqFin (P ∘ π)).Transcript => transcriptOut t ∘ π.symm
  let b := fun t : (protocolSeqFin P).Transcript => transcriptOut t
  let R := Finset.univ.image a ∪ Finset.univ.image b
  have ha : ∀ t, a t ∈ R := fun t =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ t))
  have hb : ∀ t, b t ∈ R := fun t =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ t))
  rw [finite_expect _ a R ha f, finite_expect _ b R hb f]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  have aux (t : (protocolSeqFin (P ∘ π)).Transcript) :
      (if a t = x then (1 : ℝ) else 0) =
        ∏ j, if transcriptOut t j = x (π j) then (1 : ℝ) else 0 := by
    rw [tuple_indicator,← Equiv.prod_comp π]
    simp only [a,Function.comp_apply,Equiv.symm_apply_apply]
  rw [funext aux, funext (fun t => tuple_indicator (b t) x)]
  rw [probExpect_seqFin_prod s (P ∘ π) (fun j z => if z = x (π j) then 1 else 0)]
  unfold b
  rw [probExpect_seqFin_prod s P (fun j z => if z = x j then 1 else 0)]
  exact Equiv.prod_comp π (fun j => probExpect (transcriptLaw (P j) s)
    (fun t => if transcriptOut t = x j then 1 else 0))

end WUP.FermionicPool.GroupOrder
end
