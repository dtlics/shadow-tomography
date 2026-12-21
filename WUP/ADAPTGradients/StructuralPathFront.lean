import WUP.ADAPTGradients.StructuralPathSource
import WUP.ADAPTGradients.StructuralPathReadout
import WUP.ADAPTGradients.StructuralPathKernels
import WUP.ADAPTGradients.StructuralPathBudget

/-! The finite front end of the product derivative algorithm. One fixed bundle
of scalar programs, followed by independent draws and a cache of signed words. -/
namespace WUP.ADAPTGradients.PathSource
open WUP.Foundations L1
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

variable {M n w R K : ℕ} (t : TermsCore M) (Q : Fin M → PauliString n)
    {a : GradApproxOracleInput 0 0 w} {θ r : Fin M → ℝ}

def kernel (p : ℕ) (j : Fin M) (bc : (Fin (M-1-j.val) → Fin 4) × Bool) :=
  pathKernelJoint p p (fun i => t.word p i 0) (fun i => t.word p i 1)
    (fun i => t.word p i 2) Q j bc.1 bc.2

lemma kernel_eq (hv : a.Valid) (ht : Represents t θ r (a.T/(R:ℝ)))
    (lo : ∀ i, 1 ≤ r i) (hi : ∀ i, r i ≤ Real.exp 1)
    (hp : ∀ i, ∏ ℓ ∈ pauliPathSucc Q i, pauliPathP θ (a.T / (R:ℝ)) r ℓ ≤ r i)
    (j : Fin M) (bc : (Fin (M-1-j.val) → Fin 4) × Bool) :
    kernel t Q (precision w M R) j bc =
      (finitePathJointDist (tables t Q hv ht) lo hi hp (precision w M R) j bc : ℝ) := by
  let p := precision w M R
  refine pathKernelJoint_spec (tables t Q hv ht) lo hi hp p p
    (fun i => t.word p i 0) (fun i => t.word p i 1) (fun i => t.word p i 2)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_ ?_ ?_ j bc.1 bc.2
  · exact fun i => word_bound ((Real.abs_cos_le_one _).trans (by norm_num)) (ht.cosine p i)
  · exact fun i => word_bound ((Real.abs_sin_le_one _).trans (by norm_num)) (ht.sine p i)
  · intro i
    refine word_bound ?_ (ht.radius p i)
    rw [abs_of_pos (zero_lt_one.trans_le (lo i))]
    linarith [hi i,Real.exp_one_lt_d9]

def drawCharge (n M K p : ℕ) :=
  ∑ j : Fin M, K * pathKernelCost n (M - 1 - j.val) p p

def drawWork (p : ℕ) (draws : PathSamples M K) :=
  ∑ j : Fin M, ∑ i : Fin K,
    pathKernelWork p p (fun ℓ => t.word p ℓ 0) (fun ℓ => t.word p ℓ 1)
      (fun ℓ => t.word p ℓ 2) Q j (M-1-j.val) (by omega) (draws j i).1

lemma drawWork_le (hv : a.Valid) (ht : Represents t θ r (a.T/(R:ℝ)))
    (lo : ∀ i, 1 ≤ r i) (hi : ∀ i, r i ≤ Real.exp 1) (draws : PathSamples M K) :
    drawWork t Q (precision w M R) draws ≤ drawCharge n M K (precision w M R) := by
  let p := precision w M R
  refine Finset.sum_le_sum fun j _ => ?_
  have hc : K * pathKernelCost n (M-1-j.val) p p =
      ∑ _ : Fin K, pathKernelCost n (M-1-j.val) p p := by simp
  rw [hc]
  refine Finset.sum_le_sum fun i _ => ?_
  refine pathKernelWork_le (tables t Q hv ht) lo hi p p
    (fun ℓ => t.word p ℓ 0) (fun ℓ => t.word p ℓ 1) (fun ℓ => t.word p ℓ 2)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_ ?_ ?_ j _ (by omega) (draws j i).1
  · exact fun ℓ => word_bound ((Real.abs_cos_le_one _).trans (by norm_num)) (ht.cosine p ℓ)
  · exact fun ℓ => word_bound ((Real.abs_sin_le_one _).trans (by norm_num)) (ht.sine p ℓ)
  · intro ℓ
    refine word_bound ?_ (ht.radius p ℓ)
    rw [abs_of_pos (zero_lt_one.trans_le (lo ℓ))]
    linarith [hi ℓ,Real.exp_one_lt_d9]

def charge (p : ℕ) (selector : PathCount.Word) (draws : PathSamples M K) :=
  t.cost p + selector.cost + drawWork t Q p draws +
    ∑ i, (PathReadout.outputs Q draws i).steps

def ceiling (n w K p m : ℕ) :=
  t.inputBits + t.length * (p+1)^t.degree + 64*(128*(PathCount.limit w M m+2)^2) +
    drawCharge n M K p + M*K*(M*(100*n+20)+2)

lemma charge_le (hv : a.Valid) (ht : Represents t θ r (a.T/(R:ℝ)))
    (lo : ∀ i, 1 ≤ r i) (hi : ∀ i, r i ≤ Real.exp 1)
    (d : Med a) (draws : PathSamples M K) :
    charge t Q (precision w M R) (PathCount.select a M d) draws ≤
      ceiling t n w K (precision w M R) (sL1CalibBits (l1Finite a)) := by
  exact Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (t.cost_bound _) (PathCount.select_cost hv M d).1) (drawWork_le t Q hv ht lo hi draws))
    (PathReadout.correct draws (tables t Q hv ht) lo hi (precision w M R)).2.2

end
end WUP.ADAPTGradients.PathSource
