import WUP.FermionicPool.Table3ScoreSamples

/-! Order independence of the adaptive measurement groups in Table 3.
An abstract enumeration names the outcomes in the statistical proof. The
physical order can be any enumeration of the mask. The relabeling intertwines
the full joint POVMs and cancels in the signed readers, even on arbitrary
transcripts. Thus it is never run as a classical permutation algorithm. -/
noncomputable section
namespace WUP.FermionicPool.GroupOrder
open WUP.Foundations
open scoped RealInnerProductSpace
set_option maxHeartbeats 900000

variable {d : Type} [Fintype d] [DecidableEq d] {k n N : ℕ}

private lemma mappedProduct_perm {α : Type} (f : α → Matrix d d ℂ)
    (hc : ∀ x y, f x * f y = f y * f x)
    {l r : List α} (hp : l.Perm r) :
    matListProd (l.map f) = matListProd (r.map f) := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp only [List.map_cons, matListProd, ih]
  | swap x y l =>
    simp only [List.map_cons, matListProd, ← Matrix.mul_assoc]
    rw [hc y x]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem effect_perm (A : Fin k → HermitianMat d ℂ)
    (hc : ∀ r s, (A r).mat * (A s).mat = (A s).mat * (A r).mat)
    (π : Equiv.Perm (Fin k)) (σ : Fin k → Bool) :
    commutingInvolutionEffectMat (A ∘ π) (σ ∘ π) =
      commutingInvolutionEffectMat A σ := by
  have hp : ((List.finRange k).map π).Perm (List.finRange k) := by
    apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange k).map π.injective)
      (List.nodup_finRange k)).mpr
    intro x
    exact ⟨fun _ => List.mem_finRange x, fun _ =>
      List.mem_map.mpr ⟨π.symm x, List.mem_finRange _, π.apply_symm_apply _⟩⟩
  simpa only [List.map_map, Function.comp_def, commutingInvolutionEffectMat] using
    mappedProduct_perm (fun r => involutionProjMat (A r).mat (σ r))
      (fun r s => involutionProjMat_comm (hc r s) _ _) hp

variable (H : FermionicObjective n)
abbrev Outcome (k : ℕ) := Fin (Fintype.card (H.ι × (Fin k → Bool)))

/-- Compare the physical wire names to the mathematical schedule's wire names.
The direction of π is from a physical slot to a logical slot. -/
def relabel (π : Equiv.Perm (Fin k)) : Equiv.Perm (Outcome H k) :=
  let e := Fintype.equivFin (H.ι × (Fin k → Bool))
  e.symm.trans ((Equiv.prodCongr (Equiv.refl H.ι)
    (Equiv.arrowCongr π (Equiv.refl Bool))).trans e)

lemma decode_relabel (π : Equiv.Perm (Fin k)) (x : Outcome H k) :
    let e := (Fintype.equivFin (H.ι × (Fin k → Bool))).symm
    e (relabel H π x) = ((e x).1, (e x).2 ∘ π.symm) := by
  simp [relabel, Function.comp_def]
  rfl

lemma decode_relabel_symm (π : Equiv.Perm (Fin k)) (x : Outcome H k) :
    let e := (Fintype.equivFin (H.ι × (Fin k → Bool))).symm
    e ((relabel H π).symm x) = ((e x).1, (e x).2 ∘ π) := by
  simp [relabel, Function.comp_def]
  rfl

variable (i : Fin (2*n)) (hi : 0 < H.commonWeight i)
    (G : Fin k → Finset (Fin (2*n)))
    (hc : ∀ r s, majoranaWord n (G r) * majoranaWord n (G s) =
      majoranaWord n (G s) * majoranaWord n (G r))

theorem mats_perm (π : Equiv.Perm (Fin k)) (x : Outcome H k) :
    (shiftedGroupPOVM H i hi (G ∘ π) (fun r s => hc (π r) (π s))).mats
        ((relabel H π).symm x) = (shiftedGroupPOVM H i hi G hc).mats x := by
  ext u v
  simp only [shiftedGroupPOVM, randomizedSinglePOVM, decode_relabel_symm,
    commutingInvolutionPOVM]
  have he := effect_perm (fun r => majoranaWordHerm n (G r)) hc π
    (((Fintype.equivFin (H.ι × (Fin k → Bool))).symm x).2)
  let a := ((Fintype.equivFin (H.ι × (Fin k → Bool))).symm x).1
  let U := reversedShiftUnitary (majoranaWordHerm n (H.supp a)) (FermionicObjective.coeffSign (H.coeff a))
  exact congrArg (fun M => (H.indexTermDist i hi a : ℝ) •
    ((Matrix.conjTranspose U * M * U) (u 0) (v 0))) he

theorem law_perm (π : Equiv.Perm (Fin k)) (ρ : MState (Fin 1 → QubitVec n)) :
    probMap (relabel H π)
      ((shiftedGroupPOVM H i hi (G ∘ π) (fun r s => hc (π r) (π s))).measure ρ) =
      (shiftedGroupPOVM H i hi G hc).measure ρ := by
  ext x
  rw [probMap_apply]
  have hf : Finset.univ.filter (fun y => relabel H π y = x) = {(relabel H π).symm x} := by
    ext y
    simp [(relabel H π).eq_symm_apply]
  rw [hf, Finset.sum_singleton]
  change ⟪(shiftedGroupPOVM H i hi (G ∘ π) (fun r s => hc (π r) (π s))).mats
    ((relabel H π).symm x), ρ.M⟫ = ⟪(shiftedGroupPOVM H i hi G hc).mats x, ρ.M⟫
  rw [mats_perm]

theorem tv_perm (π : Equiv.Perm (Fin k)) (ρ : MState (Fin 1 → QubitVec n))
    (p : ProbDistribution (Outcome H k)) :
    tvDist (probMap (relabel H π) p) ((shiftedGroupPOVM H i hi G hc).measure ρ) ≤
      tvDist p ((shiftedGroupPOVM H i hi (G ∘ π) (fun r s => hc (π r) (π s))).measure ρ) := by
  rw [← law_perm H i hi G hc π ρ]
  exact WUP.GeneralTomography.tvDist_probMap_le _ _ _

variable {α : Type} [Fintype α]

theorem scoreDep_perm (K : α → ℕ) (L : ∀ a, Fin (K a) → Finset (Fin (2*n)))
    (π : ∀ a, Equiv.Perm (Fin (K a))) (r : ∀ a, Fin (K a))
    (out : ∀ a, Outcome H (K a)) (h : 2 * Fintype.card α ≤ N) :
    shiftScoreDep H i K L r (fun a => relabel H (π a) (out a)) h =
    shiftScoreDep H i K (fun a => L a ∘ π a) (fun a => (π a).symm (r a)) out h := by
  simp only [shiftScoreDep, decode_relabel, Function.comp_apply, Equiv.apply_symm_apply]

theorem score_perm (π : Equiv.Perm (Fin k)) (r : Fin k)
    (out : α → Outcome H k) (h : 2 * Fintype.card α ≤ N) :
    shiftScore H i G r (fun a => relabel H π (out a)) h =
    shiftScore H i (G ∘ π) (π.symm r) out h :=
  scoreDep_perm H i (fun _ => k) (fun _ => G) (fun _ => π) (fun _ => r) out h

end WUP.FermionicPool.GroupOrder
end
