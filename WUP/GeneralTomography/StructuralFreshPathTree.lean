import WUP.GeneralTomography.StructuralFreshReport
/-! Fresh-shot repetition and adaptive feedback with pathwise resource bounds. -/
noncomputable section
namespace WUP.GeneralTomography
open BigOperators Matrix MeasureTheory Set WUP.Foundations WUP.WeakMeasurement WUP.BlockEncoding
open scoped ComplexOrder Kronecker HermitianMat RealInnerProductSpace Matrix.Norms.L2Operator

set_option maxHeartbeats 2000000
namespace FreshTree
variable {n B : ℕ} {C G Q D : ℝ}

def repeatTree {α : Type} (T : FreshTree n B α) : (m : ℕ) → FreshTree n B (Fin m → α)
  | 0 => .halt Fin.elim0
  | m+1 => (T.bind fun a => (repeatTree T m).map (Prod.mk a)).map
      (fun p => Fin.cons p.1 p.2)

/-- Realize the independent product by repeated calls on disjoint fresh copies. -/
theorem repeatTree_spec {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {T : FreshTree n B α} (h : T.BoundsR C G Q D) (m : ℕ) :
    let U := repeatTree T m
    U.BoundsR (m*C) (m*G) Q (m*D) ∧
      ∀ ρ, U.law ρ = probProdPi (fun _ : Fin m => T.law ρ) := by
  induction m with
  | zero =>
    rw [repeatTree]
    refine ⟨ ⟨by trivial, by simp, by simp, h.width, by simp⟩, ?_⟩
    intro ρ
    ext f
    have hf : f = Fin.elim0 := funext fun i => Fin.elim0 i
    subst hf
    simp [law, ProbDistribution.constant, probProdPi_apply]
  | succ m ih =>
    let U := repeatTree T m
    obtain ⟨hu, hlub⟩ := ih
    let e : α × (Fin m → α) → Fin (m+1) → α := fun p => Fin.cons p.1 p.2
    rw [repeatTree]
    dsimp only
    constructor
    · convert (h.bind (f := fun a => U.map (Prod.mk a)) (fun a => hu.map (Prod.mk a))).map e using 1 <;>
        push_cast <;> ring
    intro ρ
    rw [law_map, law_bind_pair, hlub]
    ext x
    rw [probMap_apply, probProdPi_apply, Fin.prod_univ_succ]
    have hf : Finset.univ.filter (fun p : α × (Fin m → α) => e p = x) =
        {(x 0, fun i : Fin m => x i.succ)} := by
      ext ⟨a,b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · intro hh
        exact ⟨by simpa [e] using congrFun hh 0, funext fun i => by simpa [e] using congrFun hh i.succ⟩
      · rintro ⟨rfl,rfl⟩
        funext i
        cases i using Fin.cases <;> simp [e]
    rw [hf, Finset.sum_singleton, probBind_apply, probProdPi_apply]

open WUP.FeedbackInfo

def pathTree {α : ℕ → Type} (step : ∀ j, DepPrefix α j → FreshTree n B (α j)) :
    (m : ℕ) → FreshTree n B (DepPrefix α m)
  | 0 => .halt ()
  | m+1 => (pathTree step m).bind fun a => (step m a).map (Prod.mk a)

theorem pathTree_spec {α : ℕ → Type} [∀ j, Fintype (α j)] [∀ j, DecidableEq (α j)]
    [∀ j, Nonempty (α j)] (m : ℕ) (count : ℕ → ℕ)
    (hC : 0 ≤ C) (hG : 0 ≤ G) (hQ : 0 ≤ Q) (hD : 0 ≤ D)
    (K : MState (QubitVec n) → ∀ j, DepPrefix α j → ProbDistribution (α j))
    (step : ∀ j, DepPrefix α j → FreshTree n B (α j))
    (hK : ∀ j, j < m → ∀ p : DepPrefix α j,
      let T := step j p
      T.BoundsR (count j*C) (count j*G) Q (count j*D) ∧
        ∀ ρ, T.law ρ = K ρ j p) :
    let N := ∑ j ∈ Finset.range m, count j
    let U := pathTree step m
    U.BoundsR (N*C) (N*G) Q (N*D) ∧
      ∀ ρ, U.law ρ = depPathLaw (K ρ) m := by
  induction m with
  | zero =>
    rw [pathTree]
    exact ⟨ ⟨by trivial, by positivity, by positivity, hQ, by positivity⟩, fun _ => rfl⟩
  | succ m ih =>
    have hne : ∀ j, Nonempty (DepPrefix α j) := by
      intro j
      induction j with
      | zero => exact ⟨()⟩
      | succ j hj => exact ⟨(Classical.choice hj, Classical.arbitrary _)⟩
    have := hne m
    let U := pathTree step m
    obtain ⟨hu, hlu⟩ := ih (fun j hj => hK j (Nat.lt_succ_of_lt hj))
    let F := step m
    have hF := hK m (Nat.lt_succ_self m)
    rw [pathTree]
    dsimp only
    constructor
    · rw [Finset.sum_range_succ, Nat.cast_add, add_mul, add_mul, add_mul]
      exact hu.bind (fun a => (hF a).1.map (Prod.mk a))
    intro ρ
    change ((U.bind (fun a => (F a).map (Prod.mk a))).law ρ) = probBind (depPathLaw (K ρ) m) (K ρ m)
    rw [law_bind_pair, hlu]
    exact congrArg (probBind _) (funext fun p => (hF p).2 ρ)

end FreshTree
end WUP.GeneralTomography
