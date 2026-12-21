import WUP.FermionicPool.UpperCore

/-! Deterministic finite link coloring and vertex-matching partitions. -/
namespace WUP.FermionicPool

open BigOperators Finset Matrix WUP.Foundations
open scoped ComplexOrder Kronecker RealInnerProductSpace

namespace LinkTable

variable {n : ℕ}

abbrev Edge (n : ℕ) := Finset (Fin (2 * n))

def lookup : List (Edge n × ℕ) → Edge n → ℕ
  | [], _ => 0
  | (p, k) :: rest, q => if q = p then k else lookup rest q

def leastFree (Δ : ℕ) (used : Finset ℕ) : ℕ :=
  let A := Finset.range (2 * Δ) \ used
  if h : A.Nonempty then A.min' h else 0

theorem leastFree_spec {Δ : ℕ} {used : Finset ℕ} (h : used.card < 2 * Δ) :
    leastFree Δ used < 2 * Δ ∧ leastFree Δ used ∉ used := by
  have hex : (Finset.range (2 * Δ) \ used).Nonempty := by
    apply Finset.sdiff_nonempty.mpr
    intro hsub
    have hle := Finset.card_le_card hsub
    rw [Finset.card_range] at hle
    omega
  unfold leastFree
  dsimp only
  rw [dite_eq_left hex]
  have hm := Finset.mem_sdiff.mp (Finset.min'_mem _ hex)
  exact ⟨Finset.mem_range.mp hm.1, hm.2⟩

def greedy (Δ : ℕ) : List (Edge n) → List (Edge n × ℕ)
  | [] => []
  | p :: ps =>
    let rest := greedy Δ ps
    let adj := p.biUnion fun a => ps.toFinset.filter (fun q => a ∈ q)
    (p, leastFree Δ (adj.image (lookup rest))) :: rest

theorem greedy_spec (Δ : ℕ) (L : List (Edge n)) (hL : L.Nodup)
    (h2 : ∀ p ∈ L.toFinset, p.card = 2)
    (hdeg : ∀ w : Fin (2 * n), (L.toFinset.filter (fun p => w ∈ p)).card ≤ Δ) :
    let col := lookup (greedy Δ L);
      (∀ p ∈ L.toFinset, col p < 2 * Δ) ∧
      (∀ p₁ ∈ L.toFinset, ∀ p₂ ∈ L.toFinset, p₁ ≠ p₂ → col p₁ = col p₂ → Disjoint p₁ p₂) := by
  induction L with
  | nil => simp
  | cons p ps ih =>
      let E' := ps.toFinset
      have hpE : p ∉ E' := by simpa [E'] using (List.nodup_cons.mp hL).1
      rw [List.toFinset_cons] at h2 hdeg ⊢
      have h2' : ∀ q ∈ E', q.card = 2 := fun q hq => h2 q (Finset.mem_insert_of_mem hq)
      have hdeg' : ∀ w : Fin (2 * n), (E'.filter (fun q => w ∈ q)).card ≤ Δ := fun w =>
        (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert p E'))).trans (hdeg w)
      let c := lookup (greedy Δ ps)
      obtain ⟨hc_lt, hc_prop⟩ := ih (List.nodup_cons.mp hL).2 h2' hdeg'
      rcases Finset.card_eq_two.mp (h2 p (Finset.mem_insert_self p E')) with ⟨a, b, hab, rfl⟩
      have ha_deg : (E'.filter (fun q => a ∈ q)).card + 1 ≤ Δ := by
        have hinc : (insert ({a, b} : Finset (Fin (2 * n))) E').filter (fun q => a ∈ q) =
            insert {a, b} (E'.filter (fun q => a ∈ q)) := by
          rw [Finset.filter_insert]; simp
        have hnot : ({a, b} : Finset (Fin (2 * n))) ∉ E'.filter (fun q => a ∈ q) := fun h =>
          hpE (Finset.mem_filter.mp h).1
        have hcard := Finset.card_insert_of_notMem hnot
        have hle := hdeg a
        rw [hinc, hcard] at hle
        exact hle
      have hb_deg : (E'.filter (fun q => b ∈ q)).card + 1 ≤ Δ := by
        have hinc : (insert ({a, b} : Finset (Fin (2 * n))) E').filter (fun q => b ∈ q) =
            insert {a, b} (E'.filter (fun q => b ∈ q)) := by
          rw [Finset.filter_insert]; simp
        have hnot : ({a, b} : Finset (Fin (2 * n))) ∉ E'.filter (fun q => b ∈ q) := fun h =>
          hpE (Finset.mem_filter.mp h).1
        have hcard := Finset.card_insert_of_notMem hnot
        have hle := hdeg b
        rw [hinc, hcard] at hle
        exact hle
      let adj : Finset (Finset (Fin (2 * n))) :=
        E'.filter (fun q => a ∈ q) ∪ E'.filter (fun q => b ∈ q)
      let used : Finset ℕ := adj.image c
      have hused_lt : used.card < 2 * Δ := by
        have h1 : used.card ≤ adj.card := Finset.card_image_le
        have h2 : adj.card ≤ (E'.filter (fun q => a ∈ q)).card + (E'.filter (fun q => b ∈ q)).card :=
          Finset.card_union_le _ _
        omega
      let k := leastFree Δ used
      obtain ⟨hk_lt, hk_not⟩ := leastFree_spec hused_lt
      have heq : lookup (greedy Δ ({a,b} :: ps)) =
          (fun q => if q = {a,b} then k else c q) := by
        funext q
        simp [greedy, lookup, k, used, adj, c, E']
      rw [heq]
      constructor
      · intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq'
        · simpa only [↓reduceIte] using hk_lt
        · have hne : q ≠ {a, b} := fun h => hpE (h ▸ hq')
          simpa only [hne, ↓reduceIte] using hc_lt q hq'
      · intro q₁ h1 q₂ h2 hne hcol
        rcases Finset.mem_insert.mp h1 with rfl | h1'
        · rcases Finset.mem_insert.mp h2 with rfl | h2'
          · exact False.elim (hne rfl)
          · have hne2 : q₂ ≠ {a, b} := fun h => hpE (h ▸ h2')
            simp only [↓reduceIte, hne2] at hcol
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            have hmem_adj : q₂ ∈ adj := by
              rcases Finset.mem_insert.mp hx1 with rfl | hx1'
              · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h2', hx2⟩)
              · rw [Finset.mem_singleton.mp hx1'] at hx2
                exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h2', hx2⟩)
            exact hk_not (Finset.mem_image.mpr ⟨q₂, hmem_adj, hcol.symm⟩)
        · rcases Finset.mem_insert.mp h2 with rfl | h2'
          · have hne1 : q₁ ≠ {a, b} := fun h => hpE (h ▸ h1')
            simp only [hne1, ↓reduceIte] at hcol
            rw [Finset.disjoint_right]
            intro x hx2 hx1
            have hmem_adj : q₁ ∈ adj := by
              rcases Finset.mem_insert.mp hx2 with rfl | hx2'
              · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h1', hx1⟩)
              · rw [Finset.mem_singleton.mp hx2'] at hx1
                exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h1', hx1⟩)
            exact hk_not (Finset.mem_image.mpr ⟨q₁, hmem_adj, hcol⟩)
          · have hne1 : q₁ ≠ {a, b} := fun h => hpE (h ▸ h1')
            have hne2 : q₂ ≠ {a, b} := fun h => hpE (h ▸ h2')
            simp only [hne1, hne2, ↓reduceIte] at hcol
            exact hc_prop q₁ h1' q₂ h2' hne hcol

abbrev edgeOrder (n : ℕ) : LinearOrder (Edge n) :=
  LinearOrder.lift' (fun p => p.sort (· ≤ ·)) (by
    intro a b h
    simpa using congrArg List.toFinset h)

def sorted {α : Type} [LinearOrder α] (S : Finset α) : List α := S.sort (· ≤ ·)

def enumerate {α : Type} [LinearOrder α] (S : Finset α) : Fin S.card ≃ S :=
  (S.orderIsoOfFin rfl).toEquiv

def sortedEdges (E : Finset (Edge n)) : List (Edge n) := @sorted _ (edgeOrder n) E

theorem sorted_spec {α : Type} [LinearOrder α] (S : Finset α) :
    (sorted S).Nodup ∧ (∀ p, p ∈ sorted S ↔ p ∈ S) := by
  simp [sorted]

def color (E : Finset (Edge n)) (Δ : ℕ) := lookup (greedy Δ (sortedEdges E))

theorem color_spec (E : Finset (Edge n)) (Δ : ℕ)
    (h2 : ∀ p ∈ E, p.card = 2)
    (hdeg : ∀ w : Fin (2 * n), (E.filter (fun p => w ∈ p)).card ≤ Δ) :
    (∀ p ∈ E, color E Δ p < 2 * Δ) ∧
    (∀ p₁ ∈ E, ∀ p₂ ∈ E, p₁ ≠ p₂ → color E Δ p₁ = color E Δ p₂ → Disjoint p₁ p₂) := by
  have hs : (sortedEdges E).Nodup ∧ (sortedEdges E).toFinset = E := by
    have H := @sorted_spec _ (edgeOrder n) E
    refine ⟨H.1, ?_⟩
    ext p
    rw [List.mem_toFinset]
    exact H.2 p
  have ht := greedy_spec Δ (sortedEdges E) hs.1
  rw [hs.2] at ht
  exact ht h2 hdeg

def flatEnum (d : Fin (2*n) → ℕ) :
    Fin (∑ v, 2 * d v) ≃ (Σ v, Fin (2 * d v)) := by
  let Idx := Σ v, Fin (2 * d v)
  letI : LinearOrder Idx := LinearOrder.lift' (fun t => [t.1.val, t.2.val]) (by
    rintro ⟨i,j⟩ ⟨k,l⟩ h
    simp only [List.cons.injEq, and_true] at h
    have : i = k := Fin.ext h.1
    subst k
    exact congrArg (Sigma.mk i) (Fin.ext h.2))
  let U : Finset Idx := Finset.univ
  have h : (∑ v, 2 * d v) = U.card := by simp [U, Idx, Fintype.card_sigma]
  exact ((finCongr h).trans (enumerate U)).trans {
    toFun := Subtype.val
    invFun := fun i => ⟨i, Finset.mem_univ _⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

end LinkTable
end WUP.FermionicPool
