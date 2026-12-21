import WUP.FermionicPool.UpperFullList

/-! Deterministic link selection. The input order of the greedy scan at a vertex
is fixed by the full set F. Inactive triples carry weight zero and are masked
off again after selection. -/
noncomputable section
namespace WUP.FermionicPool
open WUP.Foundations
open scoped ComplexOrder Kronecker RealInnerProductSpace

namespace GreedyScan

def winner {ι : Type} (score : ι → ℝ) (z : ι) : List ι → ι
  | [] => z
  | a :: l =>
    let b := winner score z l
    if score b < score a then a else b

lemma winner_ge {ι : Type} (score : ι → ℝ) (z : ι) (l : List ι) :
    ∀ i ∈ l, score i ≤ score (winner score z l) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    intro i hi
    rw [winner]
    rcases List.mem_cons.mp hi with rfl | h
    · split <;> linarith
    · have := ih i h
      split <;> linarith

variable {n : ℕ}
abbrev Edge (n : ℕ) := Finset (Fin (2*n))
def maskWeight (E : Finset (Edge n)) (w : Edge n → ℝ) (e : Edge n) :=
  if e ∈ E then w e else 0

def score (F : Finset (Edge n)) (w : Edge n → ℝ) (v : Fin (2*n)) : ℝ :=
  ∑ e ∈ greedyMatchingAt F w v, w e

def vertex (hn : 1 ≤ n) (F : Finset (Edge n)) (w : Edge n → ℝ) :=
  winner (score F w) (⟨0, by omega⟩ : Fin (2*n)) (List.finRange (2*n))

lemma vertex_score (hn : 1 ≤ n) (F : Finset (Edge n)) (w : Edge n → ℝ) :
    score F w (vertex hn F w) = maxGreedyMatchingWeight hn F w := by
  apply le_antisymm (sum_greedyMatchingAt_le_max hn F w _)
  exact Finset.sup'_le _ _ (fun i _ => winner_ge (score F w) _ _ i (List.mem_finRange i))

end GreedyScan
open GreedyScan

def pickHeavyExplicit {n : ℕ} (hn1 : 1 ≤ n) (F Strip : Finset (Edge n)) (w : Edge n → ℝ) :
    Finset (Edge n) :=
  let w' := maskWeight Strip w
  (greedyMatchingAt F w' (vertex hn1 F w')).filter (fun e => e ∈ Strip)

lemma pickHeavyExplicit_subset {n : ℕ} (hn1 : 1 ≤ n) (F Strip : Finset (Edge n)) (w : Edge n → ℝ) :
    pickHeavyExplicit hn1 F Strip w ⊆ Strip := by
  intro e he
  exact (Finset.mem_filter.mp he).2

lemma pickHeavyExplicit_weight_eq {n : ℕ} (hn1 : 1 ≤ n) (F Strip : Finset (Edge n)) (w : Edge n → ℝ) :
    ∑ e ∈ pickHeavyExplicit hn1 F Strip w, w e =
      maxGreedyMatchingWeight hn1 F (fun e => if e ∈ Strip then w e else 0) := by
  simp only [pickHeavyExplicit, Finset.sum_filter]
  exact vertex_score hn1 F (maskWeight Strip w)

lemma halvingGroup_pickHeavyExplicit_comm {n : ℕ} (hn1 : 1 ≤ n) (i : Fin (2 * n))
    (Strip : Finset (Finset (Fin (2 * n)))) (_hStrip : Strip ⊆ triplesAt n i) (step : ℕ) :
    let G := halvingGroup (pickHeavyExplicit hn1 (triplesAt n i) Strip) step
    let eG := (Fintype.equivFinOfCardEq (Fintype.card_coe G)).symm
    ∀ r s : Fin G.card,
      majoranaWord n (insert i (eG r).1) * majoranaWord n (insert i (eG s).1) =
        majoranaWord n (insert i (eG s).1) * majoranaWord n (insert i (eG r).1) := by
  intro G eG r s
  by_cases hrs : r = s
  · subst hrs; rfl
  · let e₁ := (eG r).1; let e₂ := (eG s).1
    have hne : e₁ ≠ e₂ := fun h => hrs (eG.injective (Subtype.ext h))
    let w := halvingWeights (pickHeavyExplicit hn1 (triplesAt n i) Strip) step

    let w' := maskWeight Strip w
    let vstar := vertex hn1 (triplesAt n i) w'
    have hm1 : e₁ ∈ greedyMatchingAt (triplesAt n i) w' vstar := (Finset.mem_filter.mp (eG r).2).1
    have hm2 : e₂ ∈ greedyMatchingAt (triplesAt n i) w' vstar := (Finset.mem_filter.mp (eG s).2).1
    have hsub1 := Finset.mem_filter.mp (greedyMatchingAt_subset (triplesAt n i) w' vstar hm1)
    have hsub2 := Finset.mem_filter.mp (greedyMatchingAt_subset (triplesAt n i) w' vstar hm2)
    have ht1 := triplesAt_mem_iff.mp hsub1.1
    have ht2 := triplesAt_mem_iff.mp hsub2.1
    have hdisj := greedyMatchingAt_disjoint (triplesAt n i) w' vstar e₁ hm1 e₂ hm2 hne
    have hinter1 : (e₁ ∩ e₂).card = 1 := by
      have heq : e₁ ∩ e₂ = {vstar} := by
        ext x; simp only [Finset.mem_inter, Finset.mem_singleton]
        constructor
        · rintro ⟨hx1, hx2⟩
          by_contra hxv
          exact Finset.disjoint_left.mp hdisj
            (Finset.mem_erase.mpr ⟨hxv, hx1⟩) (Finset.mem_erase.mpr ⟨hxv, hx2⟩)
        · rintro rfl; exact ⟨hsub1.2, hsub2.2⟩
      rw [heq, Finset.card_singleton]
    have hcomm := signedTripleHerm_comm_of_inter_eq_one (sgn := fun _ => 1)
      ht1.1 ht1.2 ht2.2 hinter1
    simpa [signedTripleHerm, e₁, e₂] using hcomm

end WUP.FermionicPool
