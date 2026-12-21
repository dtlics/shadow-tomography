import WUP.FermionicPool.Table3ShotsBase

namespace WUP.FermionicPool
open WUP.Foundations

set_option maxHeartbeats 900000

noncomputable def matchingShift {n : ℕ} (H : FermionicObjective n) (ρ : MState (QubitVec n))
    (ab : H.ι × Bool) : MState (QubitVec n) :=
  let sgn : ℝ := if ab.2 then FermionicObjective.coeffSign (H.coeff ab.1)
    else -FermionicObjective.coeffSign (H.coeff ab.1)
  reversedShiftState (majoranaWordHerm n (H.supp ab.1)) sgn ρ

noncomputable def matchingLaw {n : ℕ} (H : FermionicObjective n) (hlam : 0 < H.lambdaH)
    (pBits : ℕ) (ρ : MState (QubitVec n)) :
    ProbDistribution (Fin (Fintype.card ((Equiv.Perm (Fin (2 * n)) × (H.ι × Bool)) × (Fin n → Bool)))) :=
  let pJoint := probBind (dyadicPermDist n pBits) fun _ =>
    probBind (dyadicRoundDist (objectiveTermDist H hlam) pBits) fun _ => fairBoolDist
  probMap (Fintype.equivFin _) (probBind pJoint fun cfg =>
    (matchingPOVM n cfg.1).measure (matchingShift H ρ cfg.2))

private lemma roundTerm_expect {α : Type} [Fintype α] [DecidableEq α] (p : ProbDistribution α)
    (pBits : ℕ) (f : α → ℝ) :
    probExpect (WUP.GeneralTomography.roundCumProbDist
      (ProbDistribution.congr (Fintype.equivFin α) p) pBits)
      (fun j => f ((Fintype.equivFin α).symm j)) = probExpect (dyadicRoundDist p pBits) f := by
  unfold probExpect
  simp_rw [dyadicRoundDist_fin_eq]
  exact Equiv.sum_comp (Fintype.equivFin α).symm (fun a => (dyadicRoundDist p pBits a : ℝ) * f a)

theorem matchingLaw_expect {n : ℕ} (H : FermionicObjective n) (hlam : 0 < H.lambdaH)
    (pBits : ℕ) (ρ : MState (QubitVec n))
    (g : Fin (Fintype.card ((Equiv.Perm (Fin (2 * n)) × (H.ι × Bool)) × (Fin n → Bool))) → ℝ) :
    let e := Fintype.equivFin H.ι
    let q := ProbDistribution.congr e (objectiveTermDist H hlam)
    probExpect (dyadicFisherYatesDist (2 * n) pBits) (fun tup =>
      probExpect (WUP.GeneralTomography.roundCumProbDist q pBits) fun j =>
        probExpect fairBoolDist fun b =>
          probExpect ((matchingPOVM n (fisherYatesEquiv (2 * n) tup)).measure
            (matchingShift H ρ (e.symm j, b))) fun y =>
              g (Fintype.equivFin _ ((fisherYatesEquiv (2 * n) tup, (e.symm j, b)), y))) =
      probExpect (matchingLaw H hlam pBits ρ) g := by
  simp only [matchingLaw, probExpect_map, probExpect_bind, dyadicPermDist]
  refine congrArg (probExpect (dyadicFisherYatesDist (2 * n) pBits)) (funext fun tup => ?_)
  exact roundTerm_expect (objectiveTermDist H hlam) pBits (fun a =>
    probExpect fairBoolDist fun b =>
      probExpect ((matchingPOVM n (fisherYatesEquiv (2 * n) tup)).measure
        (matchingShift H ρ (a, b))) fun y =>
          g (Fintype.equivFin _ ((fisherYatesEquiv (2 * n) tup, (a, b)), y)))

theorem matchingLaw_tv {n : ℕ} (H : FermionicObjective n) (hlam : 0 < H.lambdaH)
    (pBits : ℕ) (ρ : MState (QubitVec n)) :
    tvDist (matchingLaw H hlam pBits ρ) ((randomMatchingPOVM H hlam).measure (ρ ⊗ᴹ^ 1)) ≤
      ((Fintype.card H.ι : ℝ) + 4 * (n : ℝ) ^ 2) * (2 : ℝ) ^ (-(pBits : ℝ)) := by
  let pTermDyad := dyadicRoundDist (objectiveTermDist H hlam) pBits
  let pTermIdeal := objectiveTermDist H hlam
  let pJointDyad := probBind (dyadicPermDist n pBits) fun _ => probBind pTermDyad fun _ => fairBoolDist
  let pJointIdeal := probBind (uniformPermDist n) fun _ => probBind pTermIdeal fun _ => fairBoolDist
  let K := fun cfg : Equiv.Perm (Fin (2 * n)) × (H.ι × Bool) =>
    (matchingPOVM n cfg.1).measure (matchingShift H ρ cfg.2)
  let e := Fintype.equivFin ((Equiv.Perm (Fin (2 * n)) × (H.ι × Bool)) × (Fin n → Bool))
  have hIdeal : (randomMatchingPOVM H hlam).measure (ρ ⊗ᴹ^ 1) =
      probMap e (probBind pJointIdeal K) := by
    ext idx
    unfold randomMatchingPOVM
    rw [randomizedSinglePOVM_measure_eq, probMap_apply]
    have hfilt : Finset.univ.filter (fun x => e x = idx) = {e.symm idx} := by
      ext x; simp [e.eq_symm_apply]
    rw [hfilt, Finset.sum_singleton]; rfl
  rw [hIdeal]
  refine (tvDist_pushforward_le e (probBind pJointDyad K) (probBind pJointIdeal K)).trans
    ((tvDist_probBind_left pJointDyad pJointIdeal K).trans ?_)
  have hprod1 := tvDist_probProd2_le (dyadicPermDist n pBits) (uniformPermDist n)
    (probBind pTermDyad fun _ => fairBoolDist) (probBind pTermIdeal fun _ => fairBoolDist)
  have hprod2 := tvDist_probProd2_le pTermDyad pTermIdeal fairBoolDist fairBoolDist
  have hfair0 : tvDist fairBoolDist fairBoolDist = 0 := by unfold tvDist; simp
  have hp1 := dyadicPermDist_tvDist_le n pBits
  have hp2 := dyadicRoundDist_tvDist_le pTermIdeal pBits
  linarith [show (2 * (n : ℝ)) ^ 2 = 4 * (n : ℝ) ^ 2 by ring]

end WUP.FermionicPool
