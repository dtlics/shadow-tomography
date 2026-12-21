import WUP.FermionicPool.Table3BellCap
import WUP.FermionicPool.Table3GreedyMasks

noncomputable section
namespace WUP.FermionicPool
open WUP.Foundations BellRouting
set_option maxHeartbeats 1600000

variable {n k m : ℕ}
abbrev poolDomain (n : ℕ) (i : Fin (2*n)) :=
  singletonsAt n i ∪ (triplesAt n i).image (insert i)

/-- A mask labels a subset of its fixed input table. -/
def unpackMask {A : Type} [DecidableEq A] (F : Finset A) (f : ↥F → Bool) : Finset A :=
  F.filter fun x => if h : x ∈ F then f ⟨x,h⟩ = true else False

lemma unpackMask_eq {A : Type} [DecidableEq A] (F E : Finset A) (he : E ⊆ F) (f : ↥F → Bool)
    (hf : ∀ x, f x = true ↔ x.val ∈ E) : unpackMask F f = E := by
  ext x
  by_cases h : x ∈ F
  · simp [unpackMask,h,hf]
  · simp [unpackMask,h,show x ∉ E from fun hx => h (he hx)]

structure BellBranch (n T : ℕ) where
  sing : Finset (Finset (Fin (2*n)))
  trip : Finset (Finset (Fin (2*n)))
  groups : Fin T → Finset (Finset (Fin (2*n)))
  ok : Bool

def bellScreenPost (n D N : ℕ) :=
  2*(2*n)^3 * bellFilterSteps n D N + (halvingCost n N + bellCapSteps n N)

def bellScreen (hn : 1 ≤ n) (H : FermionicObjective n) (i : Fin (2*n))
    (L : Fin k → Finset (Fin (2*n))) (r : ↥(poolDomain n i) → Fin k)
    (out : Fin m → Outcome H k) (η : ℝ) (sc s T : ℕ) : BitComp (BellBranch n T) :=
  (BitComp.mapFin k fun j => bellFilter H i L j out η).bind fun b =>
    let sing := fun x : ↥(singletonsAt n i) => b (r ⟨x.val,Finset.mem_union_left _ x.property⟩)
    let trip := fun x : ↥(triplesAt n i) =>
      b (r ⟨insert i x.val,Finset.mem_union_right _ (Finset.mem_image_of_mem _ x.property)⟩)
    (halvingMasks hn i T trip).bind fun g =>
      (bellCap i sc s T sing trip g).map fun ok =>
        ⟨unpackMask _ sing, unpackMask _ trip, fun t => unpackMask _ (g t), ok⟩

lemma bellScreen_steps (hn : 1 ≤ n) (H : FermionicObjective n) (i : Fin (2*n))
    (L : Fin k → Finset (Fin (2*n))) (r : ↥(poolDomain n i) → Fin k)
    (out : Fin m → Outcome H k) (η : ℝ) (sc s T N : ℕ)
    (hk : k ≤ 2*(2*n)^3) (hm : m ≤ N) (ht : T ≤ N) :
    (bellScreen hn H i L r out η sc s T).steps ≤ bellScreenPost n (Fintype.card H.ι) N := by
  simp only [bellScreen, BitComp.bind_steps, BitComp.map_steps]
  exact Nat.add_le_add ((BitComp.mapFin_steps_le _ _ _ (fun j =>
    bellFilter_steps H i L j out η)).trans (Nat.mul_le_mul hk (bellFilterSteps_mono hm)))
      (Nat.add_le_add ((halvingMasks_steps _ _ _ _).trans (halvingCost_mono ht))
        ((bellCap_steps _ _ _ _ _ _ _).trans (bellCapSteps_mono ht)))

theorem bellScreen_spec (hn : 1 ≤ n) (H : FermionicObjective n) (i : Fin (2*n))
    (L : Fin k → Finset (Fin (2*n))) (r : ↥(poolDomain n i) → Fin k)
    (out : Fin m → Outcome H k) (η : ℝ) (sc s T : ℕ) (hm : 0 < m) :
    let est := fun x => if h : x ∈ poolDomain n i then
      (m : ℝ)⁻¹ * ∑ j, shiftedBellSample H i L (r ⟨x,h⟩) (out j) else 0
    let A := (singletonsAt n i).filter (fun x => η^2/2 < est x)
    let E := (triplesAt n i).filter (fun x => η^2/2 < est (insert i x))
    let G := fun t : Fin T => halvingGroup (pickHeavyExplicit hn (triplesAt n i) E) t.val
    let z := (bellScreen hn H i L r out η sc s T).val
    z.sing = A ∧ z.trip = E ∧ z.groups = G ∧
      (z.ok = true ↔ A.card ≤ sc ∧ ∀ e ∈ E, s ≤ (Finset.univ.filter (fun t => e ∈ G t)).card) := by
  intro est A E G z
  let b := (BitComp.mapFin k fun j => bellFilter H i L j out η).val
  let sing := fun x : ↥(singletonsAt n i) => b (r ⟨x.val,Finset.mem_union_left _ x.property⟩)
  let trip := fun x : ↥(triplesAt n i) =>
    b (r ⟨insert i x.val,Finset.mem_union_right _ (Finset.mem_image_of_mem _ x.property)⟩)
  have hfilter (x : ↥(poolDomain n i)) : b (r x) = true ↔ η^2/2 < est x.val := by
    unfold b est
    rw [BitComp.mapFin_val, bellFilter_spec _ _ _ _ _ _ hm, dite_eq_left x.property]
  have ha : ∀ x, sing x = true ↔ x.val ∈ A := by
    intro x
    simp only [A, Finset.mem_filter, x.property, true_and]
    exact hfilter ⟨x.val, Finset.mem_union_left _ x.property⟩
  have he : ∀ x, trip x = true ↔ x.val ∈ E := by
    intro x
    simp only [E, Finset.mem_filter, x.property, true_and]
    exact hfilter ⟨insert i x.val, Finset.mem_union_right _ (Finset.mem_image_of_mem _ x.property)⟩
  have hg := halvingMasks_spec hn i T trip E (Finset.filter_subset _ _) he
  exact ⟨unpackMask_eq _ A (Finset.filter_subset _ _) sing ha,
    unpackMask_eq _ E (Finset.filter_subset _ _) trip he,
    funext fun t => unpackMask_eq _ (G t)
      ((pickHeavyExplicit_subset hn (triplesAt n i) E
        (halvingWeights (pickHeavyExplicit hn (triplesAt n i) E) t.val)).trans (Finset.filter_subset _ _))
      _ (hg t),
    bellCap_spec i sc s T sing trip _ A E G (Finset.filter_subset _ _) (Finset.filter_subset _ _) ha he hg⟩
end WUP.FermionicPool
end
