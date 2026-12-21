import WUP.GeneralTomography.StructuralFreshH5Bind
import WUP.GeneralTomography.SharpFreshH5

noncomputable section
namespace WUP.GeneralTomography
open BigOperators Matrix WUP.Foundations WUP.WeakMeasurement WUP.BlockEncoding
open scoped Matrix.Norms.L2Operator

lemma freshTree_measure_law {n B : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    (s : RealizedQuantumStep n B) (f : QubitVec (s.k * n + s.q_anc) → α) (ρ : MState (QubitVec n)) :
    (FreshTree.measure s (fun y => .halt (f y))).law ρ =
      probMap f (s.stepPOVM.measure (ρ ⊗ᴹ^ s.k)) := by
  suffices ∀ g : α → ℝ,
      probExpect ((FreshTree.measure s (fun y => .halt (f y))).law ρ) g =
      probExpect (probMap f (s.stepPOVM.measure (ρ ⊗ᴹ^ s.k))) g by
    ext a
    simpa [probExpect] using this (fun x => if x = a then 1 else 0)
  intro g
  rw [FreshTree.law, probExpect_map, probExpect_bind, probExpect_map]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [FreshTree.law]
  apply congrArg (fun x : ℝ => ((s.stepPOVM.measure (ρ ⊗ᴹ^ s.k) y : ℝ) * x))
  unfold probExpect
  rw [Finset.sum_eq_single (f y)]
  · simp [ProbDistribution.constant]
  · intro x _ hx
    simp [ProbDistribution.constant, Ne.symm hx]
  · simp

lemma freshTree_measure_rep {n B K M m : ℕ}
    (s : RealizedQuantumStep n B) (hk : s.k = K)
    (f : QubitVec (s.k * n + s.q_anc) → QubitVec M)
    (R : Fin M → HermitianMat (Fin K → QubitVec n) ℂ)
    (F : HermitianMat (Fin K → QubitVec n) ℂ) (u : ℝ)
    (ξ G Q : ℝ) (hG : (s.stepGateCount : ℝ) ≤ G) (hQ : (s.stepLiveQubits : ℝ) ≤ Q)
    (htv : ∀ ρ, tvDist (probMap f (s.stepPOVM.measure (ρ ⊗ᴹ^ s.k)))
      ((weakMeas1CopyPOVM F R u).measure (ρ ⊗ᴹ^ K)) ≤ ξ)
    (hm : m = M)
    (R' : Fin m → HermitianMat (Fin K → QubitVec n) ℂ)
    (hR : ∀ i, R' i = R (finCongr hm i)) :
    ∃ t : FreshTree n B (QubitVec m), t.BoundsR K G Q Q ∧
      ∀ ρ, tvDist (t.law ρ) ((weakMeas1CopyPOVM F R' (u / Real.sqrt (1 : ℕ))).measure (ρ ⊗ᴹ^ K)) ≤ ξ := by
  subst m
  have hReq : R' = R := funext hR
  subst R'
  refine ⟨.measure s (fun y => .halt (f y)), ⟨?_, Nat.cast_nonneg _, (Nat.cast_nonneg _).trans hG,
    (Nat.cast_nonneg _).trans hQ, (Nat.cast_nonneg _).trans hQ⟩, ?_⟩
  · rw [FreshTree.Bounds]
    exact ⟨by simp [hk], Nat.le_floor hG, Nat.le_floor hQ, Nat.le_floor hQ, fun _ => trivial⟩
  · intro ρ
    rw [freshTree_measure_law]
    simpa only [Nat.cast_one, Real.sqrt_one, div_one] using htv ρ

end WUP.GeneralTomography

