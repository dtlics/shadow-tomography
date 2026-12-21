import WUP.FermionicPool.UpperFullList

/-!
# Fermionic Excitation Pool Selection Upper Bounds (WUP.FermionicPool.UpperSelection)

Imports WUP.FermionicPool.UpperFullList (and UpperCore) and formalizes Appendix K.4
(app_selection.tex, eq:choose-bounds):
1. triples_partition_sqrt_nm (app_selection.tex:17–30)
2. median_elimination_tournament (eq:tournament)
3. pool_selection_single_ub (O(n^2 L^2 paperLog(1/δ)))
4. pool_selection_pairs_ub (O(s^2 L^2 paperLog(n/(sδ))), both h < 1 and h ≥ 1)
-/

noncomputable section

namespace WUP.FermionicPool

open BigOperators Finset Matrix WUP.Foundations
open scoped ComplexOrder Kronecker RealInnerProductSpace

/-! ## Section 5: Selection Upper Bounds (`app_selection.tex`, `eq:choose-bounds`) -/

section SelectionUB

/-! ### 5.1 Partitioning `m` Triples into `O(√(nm))` Vertex Matchings (`triples_partition_sqrt_nm`) -/

/-- Concatenate two `TriplePartition`s on disjoint triple sets `S₁, S₂`. -/
def TriplePartition.append {n : ℕ} {S₁ S₂ : Finset (Finset (Fin (2 * n)))}
    (hdisj : Disjoint S₁ S₂) (P₁ : TriplePartition n S₁) (P₂ : TriplePartition n S₂) :
    Σ' P : TriplePartition n (S₁ ∪ S₂), P.numGroups = P₁.numGroups + P₂.numGroups :=
  ⟨{
    numGroups := P₁.numGroups + P₂.numGroups
    group := fun g =>
      if h : g.val < P₁.numGroups then P₁.group ⟨g.val, h⟩
      else P₂.group ⟨g.val - P₁.numGroups, by omega⟩
    vertex := fun g =>
      if h : g.val < P₁.numGroups then P₁.vertex ⟨g.val, h⟩
      else P₂.vertex ⟨g.val - P₁.numGroups, by omega⟩
    group_sub := fun g => by
      split_ifs with h
      · exact (P₁.group_sub _).trans Finset.subset_union_left
      · exact (P₂.group_sub _).trans Finset.subset_union_right
    group_matching := fun g => by
      split_ifs with h
      · exact P₁.group_matching ⟨g.val, h⟩
      · exact P₂.group_matching ⟨g.val - P₁.numGroups, by omega⟩
    covers := fun e he => by
      rcases Finset.mem_union.mp he with h1 | h2
      · obtain ⟨g₁, hg₁, huniq₁⟩ := P₁.covers e h1
        refine ⟨⟨g₁.val, by omega⟩, ?_, ?_⟩
        · simp [g₁.isLt, hg₁]
        · intro g hg
          by_cases hlt : g.val < P₁.numGroups
          · simp only [hlt, ↓reduceDIte] at hg
            have heq := huniq₁ ⟨g.val, hlt⟩ hg
            exact Fin.ext (show g.val = g₁.val from congrArg Fin.val heq)
          · simp only [hlt, ↓reduceDIte] at hg
            exact False.elim (Finset.disjoint_left.mp hdisj h1 (P₂.group_sub _ hg))
      · obtain ⟨g₂, hg₂, huniq₂⟩ := P₂.covers e h2
        refine ⟨⟨P₁.numGroups + g₂.val, by omega⟩, ?_, ?_⟩
        · have hnot : ¬ (P₁.numGroups + g₂.val < P₁.numGroups) := by omega
          simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left]
          exact hg₂
        · intro g hg
          by_cases hlt : g.val < P₁.numGroups
          · simp only [hlt, ↓reduceDIte] at hg
            exact False.elim (Finset.disjoint_right.mp hdisj h2 (P₁.group_sub _ hg))
          · simp only [hlt, ↓reduceDIte] at hg
            have heq := huniq₂ ⟨g.val - P₁.numGroups, by omega⟩ hg
            apply Fin.ext
            have hval := congrArg Fin.val heq
            dsimp at hval ⊢
            omega
  }, rfl⟩

/-- Singleton partition: each triple in `S` forms its own 1-element commuting vertex matching. -/
def singletonTriplePartition {n : ℕ} (S : Finset (Finset (Fin (2 * n))))
    (h3 : ∀ e ∈ S, e.card = 3) :
    Σ' P : TriplePartition n S, P.numGroups = S.card := by
  classical
  let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  exact ⟨{
    numGroups := S.card
    group := fun g => {(eS g).1}
    vertex := fun g => (eS g).1.min' (Finset.card_pos.mp (by rw [h3 _ (eS g).2]; omega))
    group_sub := fun g => Finset.singleton_subset_iff.mpr (eS g).2
    group_matching := fun g e₁ h1 e₂ h2 => by
      have he1 : e₁ = (eS g).1 := Finset.mem_singleton.mp h1
      have he2 : e₂ = (eS g).1 := Finset.mem_singleton.mp h2
      subst he1; subst he2
      exact ⟨Finset.min'_mem _ _, Finset.min'_mem _ _, fun hne => False.elim (hne rfl)⟩
    covers := fun e he => by
      refine ⟨eS.symm ⟨e, he⟩, ?_, ?_⟩
      · simp
      · intro g hg
        apply eS.injective
        rw [Equiv.apply_symm_apply]
        exact Subtype.ext (Finset.mem_singleton.mp hg).symm
  }, rfl⟩

/-- **Partitioning `m` triples into `O(√(nm))` commuting vertex matchings (`app_selection.tex:17–30`):**
    Any set `S` of `m = S.card` distinct triples on `Fin (2 * n)` (`n ≥ 1`) partitions into at
    most `20 * √(n * m)` vertex matchings (`IsVertexMatching`). -/
theorem triples_partition_sqrt_nm {n : ℕ} (hn : 1 ≤ n)
    (S : Finset (Finset (Fin (2 * n)))) (h3 : ∀ e ∈ S, e.card = 3) :
    ∃ P : TriplePartition n S,
      (P.numGroups : ℝ) ≤ 20 * Real.sqrt ((n : ℝ) * (S.card : ℝ)) := by
  classical
  set m := S.card
  by_cases hlt : m < n
  · obtain ⟨P, hPnum⟩ := singletonTriplePartition S h3
    refine ⟨P, ?_⟩
    rw [hPnum]
    have hsq : (m : ℝ) ^ 2 ≤ (n : ℝ) * (m : ℝ) := by
      have hmn : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hlt.le
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    have hle : (m : ℝ) ≤ Real.sqrt ((n : ℝ) * (m : ℝ)) := by
      have := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (Nat.cast_nonneg (α := ℝ) m)] at this
    linarith [Real.sqrt_nonneg ((n : ℝ) * (m : ℝ))]
  · push Not at hlt
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hmn_ge1 : (1 : ℝ) ≤ (m : ℝ) / (n : ℝ) := by
      rw [one_le_div hn_pos]; exact_mod_cast hlt
    have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt ((m : ℝ) / (n : ℝ)) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hmn_ge1
    let t : ℕ := Nat.ceil (Real.sqrt ((m : ℝ) / (n : ℝ)))
    have ht_pos : 0 < t := Nat.ceil_pos.mpr (by linarith)
    have ht_ge : Real.sqrt ((m : ℝ) / (n : ℝ)) ≤ (t : ℝ) := Nat.le_ceil _
    have ht_le : (t : ℝ) ≤ 2 * Real.sqrt ((m : ℝ) / (n : ℝ)) := by
      have h := Nat.ceil_lt_add_one (Real.sqrt_nonneg ((m : ℝ) / (n : ℝ)))
      linarith
    -- Frequent pairs: unordered pairs contained in strictly more than `t` triples of `S`
    let Freq : Finset (Finset (Fin (2 * n))) :=
      (Finset.univ.powersetCard 2).filter (fun p => t < (S.filter (fun e => p ⊆ e)).card)
    have hFreq_card2 : ∀ p ∈ Freq, p.card = 2 := fun p hp =>
      (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hp).1).2
    -- Double-count `{(p, e) ∈ Freq × S | p ⊆ e}`: `t * Freq.card ≤ 3 * m`
    have hFreq_bound : t * Freq.card ≤ 3 * m := by
      have hlow : t * Freq.card ≤ ∑ p ∈ Freq, (S.filter (fun e => p ⊆ e)).card := by
        calc t * Freq.card = ∑ _p ∈ Freq, t := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ p ∈ Freq, (S.filter (fun e => p ⊆ e)).card :=
              Finset.sum_le_sum fun p hp => le_of_lt (Finset.mem_filter.mp hp).2
      have hswap : ∑ p ∈ Freq, (S.filter (fun e => p ⊆ e)).card =
          ∑ e ∈ S, (Freq.filter (fun p => p ⊆ e)).card := by
        simp_rw [Finset.card_filter]
        exact Finset.sum_comm
      have hup : ∑ e ∈ S, (Freq.filter (fun p => p ⊆ e)).card ≤ 3 * m := by
        calc ∑ e ∈ S, (Freq.filter (fun p => p ⊆ e)).card
            ≤ ∑ e ∈ S, (e.powersetCard 2).card := by
              refine Finset.sum_le_sum fun e _ => Finset.card_le_card fun p hp => ?_
              rcases Finset.mem_filter.mp hp with ⟨hpF, hpe⟩
              exact Finset.mem_powersetCard.mpr ⟨hpe, hFreq_card2 p hpF⟩
          _ = ∑ _e ∈ S, 3 := by
              refine Finset.sum_congr rfl fun e he => ?_
              rw [Finset.card_powersetCard, h3 e he]; decide
          _ = 3 * m := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      exact hlow.trans (hswap.le.trans hup)
    -- Split `S` into `S₁` (≤ 1 frequent pair) and `S₂` (≥ 2 frequent pairs)
    let S₁ := S.filter (fun e => (Freq.filter (fun p => p ⊆ e)).card ≤ 1)
    let S₂ := S.filter (fun e => 2 ≤ (Freq.filter (fun p => p ⊆ e)).card)
    have hS_disj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      have c1 := (Finset.mem_filter.mp h1).2
      have c2 := (Finset.mem_filter.mp h2).2
      omega
    have hS_union : S₁ ∪ S₂ = S := by
      ext e; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; by_cases hc : (Freq.filter (fun p => p ⊆ e)).card ≤ 1
        · exact Or.inl ⟨h, hc⟩
        · exact Or.inr ⟨h, by omega⟩
    -- Part 1: assign each `e ∈ S₁` to a vertex incident to NO frequent pair in `e`
    have hex1 : ∀ e : Finset (Fin (2 * n)), e ∈ S₁ →
        ∃ v ∈ e, ∀ p ∈ Freq, p ⊆ e → v ∉ p := by
      intro e he1
      have heS : e ∈ S := (Finset.mem_filter.mp he1).1
      have hc1 : (Freq.filter (fun p => p ⊆ e)).card ≤ 1 := (Finset.mem_filter.mp he1).2
      by_cases h0 : (Freq.filter (fun p => p ⊆ e)).card = 0
      · obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [h3 e heS]; omega : 0 < e.card)
        refine ⟨v, hv, fun p hpF hpe => ?_⟩
        have hmem : p ∈ Freq.filter (fun p => p ⊆ e) := Finset.mem_filter.mpr ⟨hpF, hpe⟩
        rw [Finset.card_eq_zero.mp h0] at hmem
        exact False.elim (Finset.notMem_empty p hmem)
      · have h1 : (Freq.filter (fun p => p ⊆ e)).card = 1 := by omega
        rcases Finset.card_eq_one.mp h1 with ⟨p₀, hp₀⟩
        have hp₀_mem : p₀ ∈ Freq.filter (fun p => p ⊆ e) := by rw [hp₀]; exact Finset.mem_singleton_self p₀
        have hp₀F : p₀ ∈ Freq := (Finset.mem_filter.mp hp₀_mem).1
        have hp₀e : p₀ ⊆ e := (Finset.mem_filter.mp hp₀_mem).2
        have hdiff_card : (e \ p₀).card = 1 := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hp₀e, h3 e heS, hFreq_card2 p₀ hp₀F]
        obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < (e \ p₀).card)
        rcases Finset.mem_sdiff.mp hv with ⟨hve, hvnp₀⟩
        refine ⟨v, hve, fun p hpF hpe => ?_⟩
        have hmem : p ∈ Freq.filter (fun p => p ⊆ e) := Finset.mem_filter.mpr ⟨hpF, hpe⟩
        rw [hp₀, Finset.mem_singleton] at hmem
        subst hmem; exact hvnp₀
    let assign₁ : Finset (Fin (2 * n)) → Fin (2 * n) := fun e =>
      if h : e ∈ S₁ then Classical.choose (hex1 e h) else ⟨0, by omega⟩
    have hassign₁_mem : ∀ e ∈ S₁, assign₁ e ∈ e := fun e he => by
      simp only [assign₁, he, ↓reduceDIte]; exact (Classical.choose_spec (hex1 e he)).1
    have hassign₁_nofreq : ∀ e ∈ S₁, ∀ p ∈ Freq, p ⊆ e → assign₁ e ∉ p := fun e he => by
      simp only [assign₁, he, ↓reduceDIte]; exact (Classical.choose_spec (hex1 e he)).2
    have hdeg₁ : ∀ v w : Fin (2 * n),
        (((S₁.filter (fun e => assign₁ e = v)).image (fun e => e.erase v)).filter (fun p => w ∈ p)).card ≤ t := by
      intro v w
      by_cases hvw : v = w
      · subst hvw
        have hemp : (((S₁.filter (fun e => assign₁ e = v)).image (fun e => e.erase v)).filter (fun p => v ∈ p)) = ∅ := by
          ext p; simp only [Finset.mem_filter, Finset.mem_image, Finset.notMem_empty, iff_false, not_and]
          rintro ⟨e, _, rfl⟩ hvp; exact Finset.notMem_erase v e hvp
        rw [hemp, Finset.card_empty]; exact Nat.zero_le t
      · let pairVW : Finset (Fin (2 * n)) := {v, w}
        have hcard_pair : pairVW.card = 2 := Finset.card_pair hvw
        have hsub_deg : (((S₁.filter (fun e => assign₁ e = v)).image (fun e => e.erase v)).filter (fun p => w ∈ p)).card ≤
            (S.filter (fun e => pairVW ⊆ e)).card := by
          refine Finset.card_le_card_of_injOn (fun p => insert v p) ?_ ?_
          · intro p hp
            rcases Finset.mem_filter.mp hp with ⟨hpImg, hwp⟩
            rcases Finset.mem_image.mp hpImg with ⟨e, heF, rfl⟩
            rcases Finset.mem_filter.mp heF with ⟨he1, hav⟩
            have hve : v ∈ e := hav ▸ hassign₁_mem e he1
            dsimp only
            rw [Finset.insert_erase hve]
            refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he1).1, ?_⟩
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hxw
            · exact hve
            · rw [Finset.mem_singleton.mp hxw]; exact (Finset.mem_erase.mp hwp).2
          · intro p₁ hp₁ p₂ hp₂ heq
            rcases Finset.mem_image.mp (Finset.mem_filter.mp hp₁).1 with ⟨e₁, _, rfl⟩
            rcases Finset.mem_image.mp (Finset.mem_filter.mp hp₂).1 with ⟨e₂, _, rfl⟩
            have h1 : (insert v (e₁.erase v)).erase v = e₁.erase v := Finset.erase_insert (Finset.notMem_erase v e₁)
            have h2 : (insert v (e₂.erase v)).erase v = e₂.erase v := Finset.erase_insert (Finset.notMem_erase v e₂)
            dsimp only at heq
            rw [← h1, ← h2, heq]
        by_cases hne : (((S₁.filter (fun e => assign₁ e = v)).image (fun e => e.erase v)).filter (fun p => w ∈ p)).Nonempty
        · obtain ⟨p₀, hp₀⟩ := hne
          rcases Finset.mem_filter.mp hp₀ with ⟨hp₀Img, hwp₀⟩
          rcases Finset.mem_image.mp hp₀Img with ⟨e₀, he₀F, rfl⟩
          rcases Finset.mem_filter.mp he₀F with ⟨he₀1, hav₀⟩
          have hve₀ : v ∈ e₀ := hav₀ ▸ hassign₁_mem e₀ he₀1
          have hpvw_sub : pairVW ⊆ e₀ := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hxw
            · exact hve₀
            · rw [Finset.mem_singleton.mp hxw]; exact (Finset.mem_erase.mp hwp₀).2
          have hpvw_notFreq : pairVW ∉ Freq := fun hF =>
            hassign₁_nofreq e₀ he₀1 pairVW hF hpvw_sub (hav₀.symm ▸ Finset.mem_insert_self v {w})
          have hle_t : (S.filter (fun e => pairVW ⊆ e)).card ≤ t := by
            by_contra hgt; push Not at hgt
            exact hpvw_notFreq (Finset.mem_filter.mpr
              ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard_pair⟩, hgt⟩)
          exact hsub_deg.trans hle_t
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le t
    obtain ⟨P₁, hP₁num⟩ := assignVertexPartition S₁ (fun e he => h3 e (Finset.mem_filter.mp he).1)
      assign₁ hassign₁_mem (fun _ => t) hdeg₁
    -- Part 2: assign each `e ∈ S₂` to a vertex incident to two frequent pairs in `e`
    have hex2 : ∀ e : Finset (Fin (2 * n)), e ∈ S₂ →
        ∃ v ∈ e, ∀ u ∈ e.erase v, ({v, u} : Finset (Fin (2 * n))) ∈ Freq := by
      intro e he2
      have heS : e ∈ S := (Finset.mem_filter.mp he2).1
      have hc2 : 2 ≤ (Freq.filter (fun p => p ⊆ e)).card := (Finset.mem_filter.mp he2).2
      obtain ⟨p₁, hp₁, p₂, hp₂, hpne⟩ := Finset.one_lt_card.mp (by omega : 1 < (Freq.filter (fun p => p ⊆ e)).card)
      have hp₁F : p₁ ∈ Freq := (Finset.mem_filter.mp hp₁).1
      have hp₁e : p₁ ⊆ e := (Finset.mem_filter.mp hp₁).2
      have hp₂F : p₂ ∈ Freq := (Finset.mem_filter.mp hp₂).1
      have hp₂e : p₂ ⊆ e := (Finset.mem_filter.mp hp₂).2
      have hu_card : (p₁ ∪ p₂).card ≤ 3 :=
        (Finset.card_le_card (Finset.union_subset hp₁e hp₂e)).trans (h3 e heS).le
      have hint_pos : 0 < (p₁ ∩ p₂).card := by
        have hci := Finset.card_union_add_card_inter p₁ p₂
        rw [hFreq_card2 p₁ hp₁F, hFreq_card2 p₂ hp₂F] at hci
        omega
      obtain ⟨v, hv⟩ := Finset.card_pos.mp hint_pos
      rcases Finset.mem_inter.mp hv with ⟨hvp₁, hvp₂⟩
      have hve : v ∈ e := hp₁e hvp₁
      have hc_er1 : (p₁.erase v).card = 1 := by rw [Finset.card_erase_of_mem hvp₁, hFreq_card2 p₁ hp₁F]
      have hc_er2 : (p₂.erase v).card = 1 := by rw [Finset.card_erase_of_mem hvp₂, hFreq_card2 p₂ hp₂F]
      rcases Finset.card_eq_one.mp hc_er1 with ⟨u₁, hu₁⟩
      rcases Finset.card_eq_one.mp hc_er2 with ⟨u₂, hu₂⟩
      have hp₁_eq : p₁ = {v, u₁} := by rw [← Finset.insert_erase hvp₁, hu₁]
      have hp₂_eq : p₂ = {v, u₂} := by rw [← Finset.insert_erase hvp₂, hu₂]
      have hu12 : u₁ ≠ u₂ := fun h => hpne (by rw [hp₁_eq, hp₂_eq, h])
      have hv_ne1 : u₁ ≠ v := fun h => by
        have := Finset.notMem_erase v p₁; rw [hu₁, ← h] at this; exact this (Finset.mem_singleton_self u₁)
      have hv_ne2 : u₂ ≠ v := fun h => by
        have := Finset.notMem_erase v p₂; rw [hu₂, ← h] at this; exact this (Finset.mem_singleton_self u₂)
      have hsub_er : ({u₁, u₂} : Finset (Fin (2 * n))) ⊆ e.erase v := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx2
        · exact Finset.mem_erase.mpr ⟨hv_ne1, hp₁e (by rw [hp₁_eq]; simp)⟩
        · rw [Finset.mem_singleton.mp hx2]
          exact Finset.mem_erase.mpr ⟨hv_ne2, hp₂e (by rw [hp₂_eq]; simp)⟩
      have heq_er : ({u₁, u₂} : Finset (Fin (2 * n))) = e.erase v :=
        Finset.eq_of_subset_of_card_le hsub_er (by
          rw [Finset.card_pair hu12, Finset.card_erase_of_mem hve, h3 e heS])
      refine ⟨v, hve, fun u hu => ?_⟩
      rw [← heq_er] at hu
      rcases Finset.mem_insert.mp hu with rfl | hu2
      · rw [← hp₁_eq]; exact hp₁F
      · rw [Finset.mem_singleton.mp hu2, ← hp₂_eq]; exact hp₂F
    let assign₂ : Finset (Fin (2 * n)) → Fin (2 * n) := fun e =>
      if h : e ∈ S₂ then Classical.choose (hex2 e h) else ⟨0, by omega⟩
    have hassign₂_mem : ∀ e ∈ S₂, assign₂ e ∈ e := fun e he => by
      simp only [assign₂, he, ↓reduceDIte]; exact (Classical.choose_spec (hex2 e he)).1
    have hassign₂_freq : ∀ e ∈ S₂, ∀ u ∈ e.erase (assign₂ e), ({assign₂ e, u} : Finset (Fin (2 * n))) ∈ Freq :=
      fun e he => by simp only [assign₂, he, ↓reduceDIte]; exact (Classical.choose_spec (hex2 e he)).2
    have hdeg₂ : ∀ v w : Fin (2 * n),
        (((S₂.filter (fun e => assign₂ e = v)).image (fun e => e.erase v)).filter (fun p => w ∈ p)).card ≤
          (Freq.filter (fun p => v ∈ p)).card := by
      intro v w
      let Lvw := (((S₂.filter (fun e => assign₂ e = v)).image (fun e => e.erase v)).filter (fun p => w ∈ p))
      refine Finset.card_le_card_of_injOn
        (fun p => if h : (p.erase w).Nonempty then {v, (p.erase w).min' h} else ∅) ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpImg, hwp⟩
        rcases Finset.mem_image.mp hpImg with ⟨e, heF, rfl⟩
        rcases Finset.mem_filter.mp heF with ⟨he2, hav⟩
        have hve : v ∈ e := hav ▸ hassign₂_mem e he2
        have hcard_er : ((e.erase v).erase w).card = 1 := by
          rw [Finset.card_erase_of_mem hwp, Finset.card_erase_of_mem hve, h3 e (Finset.mem_filter.mp he2).1]
        have hne : ((e.erase v).erase w).Nonempty := Finset.card_pos.mp (by omega)
        simp only [hne, ↓reduceDIte]
        set u := ((e.erase v).erase w).min' hne
        have hu_mem : u ∈ e.erase v := (Finset.mem_erase.mp (Finset.min'_mem _ hne)).2
        have hfreq_vu : ({v, u} : Finset (Fin (2 * n))) ∈ Freq := by
          rw [← hav]; exact hassign₂_freq e he2 u (hav.symm ▸ hu_mem)
        exact Finset.mem_filter.mpr ⟨hfreq_vu, Finset.mem_insert_self v {u}⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        rcases Finset.mem_filter.mp hp₁ with ⟨hp₁Img, hwp₁⟩
        rcases Finset.mem_filter.mp hp₂ with ⟨hp₂Img, hwp₂⟩
        rcases Finset.mem_image.mp hp₁Img with ⟨e₁, he₁F, rfl⟩
        rcases Finset.mem_image.mp hp₂Img with ⟨e₂, he₂F, rfl⟩
        have hv1 : v ∈ e₁ := (Finset.mem_filter.mp he₁F).2 ▸ hassign₂_mem e₁ (Finset.mem_filter.mp he₁F).1
        have hv2 : v ∈ e₂ := (Finset.mem_filter.mp he₂F).2 ▸ hassign₂_mem e₂ (Finset.mem_filter.mp he₂F).1
        have hc1 : ((e₁.erase v).erase w).card = 1 := by
          rw [Finset.card_erase_of_mem hwp₁, Finset.card_erase_of_mem hv1,
            h3 e₁ (Finset.mem_filter.mp (Finset.mem_filter.mp he₁F).1).1]
        have hc2 : ((e₂.erase v).erase w).card = 1 := by
          rw [Finset.card_erase_of_mem hwp₂, Finset.card_erase_of_mem hv2,
            h3 e₂ (Finset.mem_filter.mp (Finset.mem_filter.mp he₂F).1).1]
        rcases Finset.card_eq_one.mp hc1 with ⟨u₁, hu₁⟩
        rcases Finset.card_eq_one.mp hc2 with ⟨u₂, hu₂⟩
        have hne1 : ((e₁.erase v).erase w).Nonempty := by rw [hu₁]; simp
        have hne2 : ((e₂.erase v).erase w).Nonempty := by rw [hu₂]; simp
        simp only [hne1, hne2, ↓reduceDIte] at heq
        have hmin1 : ((e₁.erase v).erase w).min' hne1 = u₁ :=
          Finset.mem_singleton.mp (hu₁.subset (Finset.min'_mem _ hne1))
        have hmin2 : ((e₂.erase v).erase w).min' hne2 = u₂ :=
          Finset.mem_singleton.mp (hu₂.subset (Finset.min'_mem _ hne2))
        rw [hmin1, hmin2] at heq
        have huv1 : u₁ ≠ v := fun h => by
          have hm : u₁ ∈ (e₁.erase v).erase w := by rw [hu₁]; exact Finset.mem_singleton_self u₁
          exact (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1 h
        have huv2 : u₂ ≠ v := fun h => by
          have hm : u₂ ∈ (e₂.erase v).erase w := by rw [hu₂]; exact Finset.mem_singleton_self u₂
          exact (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1 h
        have hu12 : u₁ = u₂ := by
          have hmem : u₁ ∈ ({v, u₂} : Finset (Fin (2 * n))) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u₁)
          rcases Finset.mem_insert.mp hmem with h | h
          · exact False.elim (huv1 h)
          · exact Finset.mem_singleton.mp h
        rw [← Finset.insert_erase hwp₁, ← Finset.insert_erase hwp₂, hu₁, hu₂, hu12]
    obtain ⟨P₂, hP₂num⟩ := assignVertexPartition S₂ (fun e he => h3 e (Finset.mem_filter.mp he).1)
      assign₂ hassign₂_mem (fun v => (Freq.filter (fun p => v ∈ p)).card) hdeg₂
    obtain ⟨P, hPnum⟩ := TriplePartition.append hS_disj P₁ P₂
    -- Compute `P.numGroups = 4 * n * t + 4 * Freq.card ≤ 20 * √(n * m)`
    have hsum1 : P₁.numGroups = 4 * n * t := by
      rw [hP₁num, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
    have hsum2 : P₂.numGroups = 4 * Freq.card := by
      rw [hP₂num, ← Finset.mul_sum]
      have hdeg_sum : ∑ v : Fin (2 * n), (Freq.filter (fun p => v ∈ p)).card = 2 * Freq.card := by
        simp_rw [Finset.card_filter]
        rw [Finset.sum_comm]
        calc ∑ p ∈ Freq, ∑ v : Fin (2 * n), (if v ∈ p then 1 else 0)
            = ∑ p ∈ Freq, p.card := Finset.sum_congr rfl fun p _ => by
                rw [← Finset.card_filter]; simp
          _ = ∑ _p ∈ Freq, 2 := Finset.sum_congr rfl fun p hp => hFreq_card2 p hp
          _ = 2 * Freq.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      rw [hdeg_sum]; ring
    have hPnum_eq : P.numGroups = 4 * n * t + 4 * Freq.card := by rw [hPnum, hsum1, hsum2]
    refine ⟨hS_union ▸ P, ?_⟩
    have hcast_num : ∀ {A B : Finset (Finset (Fin (2 * n)))} (h : A = B) (Q : TriplePartition n A),
        (h ▸ Q : TriplePartition n B).numGroups = Q.numGroups := by
      intro A B h Q; subst h; rfl
    have hnum_eq : (hS_union ▸ P : TriplePartition n S).numGroups = 4 * n * t + 4 * Freq.card := by
      rw [hcast_num hS_union P, hPnum_eq]
    rw [hnum_eq]
    push_cast
    have hsqrt_eq1 : (n : ℝ) * Real.sqrt ((m : ℝ) / (n : ℝ)) = Real.sqrt ((n : ℝ) * (m : ℝ)) := by
      have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
      rw [Real.sqrt_div hm_pos.le, Real.sqrt_mul hn_pos.le]
      have hnsq : (n : ℝ) = Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) := (Real.mul_self_sqrt hn_pos.le).symm
      conv_lhs => arg 1; rw [hnsq]
      field_simp [hsq_pos.ne']
    have hsqrt_eq2 : (m : ℝ) / Real.sqrt ((m : ℝ) / (n : ℝ)) = Real.sqrt ((n : ℝ) * (m : ℝ)) := by
      have hsq_pos : 0 < Real.sqrt ((m : ℝ) / (n : ℝ)) := by linarith
      rw [div_eq_iff hsq_pos.ne']
      calc (m : ℝ) = Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) := (Real.mul_self_sqrt hm_pos.le).symm
        _ = (Real.sqrt (n : ℝ) * Real.sqrt (m : ℝ)) * (Real.sqrt (m : ℝ) / Real.sqrt (n : ℝ)) := by
            have hsqn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
            field_simp [hsqn.ne']
        _ = Real.sqrt ((n : ℝ) * (m : ℝ)) * Real.sqrt ((m : ℝ) / (n : ℝ)) := by
            rw [Real.sqrt_mul hn_pos.le (m : ℝ), Real.sqrt_div hm_pos.le]
    have hpart1 : 4 * (n : ℝ) * (t : ℝ) ≤ 8 * Real.sqrt ((n : ℝ) * (m : ℝ)) := by
      calc 4 * (n : ℝ) * (t : ℝ)
          ≤ 4 * (n : ℝ) * (2 * Real.sqrt ((m : ℝ) / (n : ℝ))) :=
            mul_le_mul_of_nonneg_left ht_le (by positivity)
        _ = 8 * ((n : ℝ) * Real.sqrt ((m : ℝ) / (n : ℝ))) := by ring
        _ = 8 * Real.sqrt ((n : ℝ) * (m : ℝ)) := by rw [hsqrt_eq1]
    have hpart2 : 4 * (Freq.card : ℝ) ≤ 12 * Real.sqrt ((n : ℝ) * (m : ℝ)) := by
      have hF_real : (t : ℝ) * (Freq.card : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast hFreq_bound
      have ht_rpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht_pos
      have hF_div : (Freq.card : ℝ) ≤ 3 * (m : ℝ) / (t : ℝ) := by rwa [le_div_iff₀' ht_rpos]
      calc 4 * (Freq.card : ℝ) ≤ 4 * (3 * (m : ℝ) / (t : ℝ)) :=
            mul_le_mul_of_nonneg_left hF_div (by norm_num)
        _ ≤ 4 * (3 * (m : ℝ) / Real.sqrt ((m : ℝ) / (n : ℝ))) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact div_le_div_of_nonneg_left (by positivity) (by linarith) ht_ge
        _ = 12 * ((m : ℝ) / Real.sqrt ((m : ℝ) / (n : ℝ))) := by ring
        _ = 12 * Real.sqrt ((n : ℝ) * (m : ℝ)) := by rw [hsqrt_eq2]
    linarith

/-! ### 5.2 Occupied-to-Virtual Fermionic Excitation Pool (`app_selection.tex:34–142`) -/

/-- Occupied-to-virtual single and double fermionic excitations (`F - F†`) for a reference
    occupation mask `isOcc : Fin n → Bool`. Each candidate's mode set uniquely determines its
    occupied holes and virtual particles (`app_selection.tex:130–131`). -/
inductive ExcitationCandidate (n : ℕ) (isOcc : Fin n → Bool) : Type
  | single (p q : Fin n) (hp : isOcc p = true) (hq : isOcc q = false)
  | double (p₁ p₂ q₁ q₂ : Fin n) (hp12 : p₁ < p₂) (hq12 : q₁ < q₂)
      (hp1 : isOcc p₁ = true) (hp2 : isOcc p₂ = true)
      (hq1 : isOcc q₁ = false) (hq2 : isOcc q₂ = false)
  deriving DecidableEq

/-- Concrete finite enumeration equivalence for `ExcitationCandidate n isOcc`. -/
def ExcitationCandidate.equivSubtype {n : ℕ} {isOcc : Fin n → Bool} :
    ExcitationCandidate n isOcc ≃
      {x : Fin n × Fin n // isOcc x.1 = true ∧ isOcc x.2 = false} ⊕
      {y : (Fin n × Fin n) × (Fin n × Fin n) //
        y.1.1 < y.1.2 ∧ y.2.1 < y.2.2 ∧
        isOcc y.1.1 = true ∧ isOcc y.1.2 = true ∧
        isOcc y.2.1 = false ∧ isOcc y.2.2 = false} where
  toFun
    | .single p q hp hq => Sum.inl ⟨(p, q), hp, hq⟩
    | .double p₁ p₂ q₁ q₂ hp12 hq12 hp1 hp2 hq1 hq2 =>
        Sum.inr ⟨((p₁, p₂), (q₁, q₂)), hp12, hq12, hp1, hp2, hq1, hq2⟩
  invFun
    | Sum.inl ⟨(p, q), hp, hq⟩ => .single p q hp hq
    | Sum.inr ⟨((p₁, p₂), (q₁, q₂)), hp12, hq12, hp1, hp2, hq1, hq2⟩ =>
        .double p₁ p₂ q₁ q₂ hp12 hq12 hp1 hp2 hq1 hq2
  left_inv c := by cases c <;> rfl
  right_inv s := by rcases s with ⟨⟨p, q⟩, _⟩ | ⟨⟨⟨p₁, p₂⟩, ⟨q₁, q₂⟩⟩, _⟩ <;> rfl

instance {n : ℕ} {isOcc : Fin n → Bool} : Fintype (ExcitationCandidate n isOcc) :=
  Fintype.ofEquiv _ ExcitationCandidate.equivSubtype.symm

namespace ExcitationCandidate

/-- Excitation rank `p ∈ {1, 2}` (1 for singles, 2 for doubles). -/
def rank {n : ℕ} {isOcc : Fin n → Bool} : ExcitationCandidate n isOcc → ℕ
  | .single _ _ _ _ => 1
  | .double _ _ _ _ _ _ _ _ _ _ => 2

lemma rank_ge_one {n : ℕ} {isOcc : Fin n → Bool} (c : ExcitationCandidate n isOcc) :
    1 ≤ c.rank := by cases c <;> simp [rank]

lemma rank_le_two {n : ℕ} {isOcc : Fin n → Bool} (c : ExcitationCandidate n isOcc) :
    c.rank ≤ 2 := by cases c <;> simp [rank]

/-- Ordered list of `2 * rank` distinct fermionic modes of the excitation. -/
def modesFun {n : ℕ} {isOcc : Fin n → Bool} : (c : ExcitationCandidate n isOcc) → Fin (2 * c.rank) → Fin n
  | .single p q _ _ => ![q, p]
  | .double p₁ p₂ q₁ q₂ _ _ _ _ _ _ => ![q₁, q₂, p₂, p₁]

/-- Creation/annihilation flags matching `a_q† a_p` (singles) and `a_{q₁}† a_{q₂}† a_{p₂} a_{p₁}` (doubles). -/
def isCreFun {n : ℕ} {isOcc : Fin n → Bool} : (c : ExcitationCandidate n isOcc) → Fin (2 * c.rank) → Bool
  | .single _ _ _ _ => ![true, false]
  | .double _ _ _ _ _ _ _ _ _ _ => ![true, true, false, false]

lemma modesFun_injective {n : ℕ} {isOcc : Fin n → Bool} (c : ExcitationCandidate n isOcc) :
    Function.Injective c.modesFun := by
  cases c with
  | single p q hp hq =>
      intro i j hij
      have hpq : p ≠ q := fun h => by rw [h, hq] at hp; exact Bool.false_ne_true hp
      fin_cases i <;> fin_cases j <;> simp [modesFun] at hij ⊢
      · exact False.elim (hpq hij.symm)
      · exact False.elim (hpq hij)
  | double p₁ p₂ q₁ q₂ hp12 hq12 hp1 hp2 hq1 hq2 =>
      intro i j hij
      have hne11 : p₁ ≠ q₁ := fun h => by rw [h, hq1] at hp1; exact Bool.false_ne_true hp1
      have hne12 : p₁ ≠ q₂ := fun h => by rw [h, hq2] at hp1; exact Bool.false_ne_true hp1
      have hne21 : p₂ ≠ q₁ := fun h => by rw [h, hq1] at hp2; exact Bool.false_ne_true hp2
      have hne22 : p₂ ≠ q₂ := fun h => by rw [h, hq2] at hp2; exact Bool.false_ne_true hp2
      have hpp : p₁ ≠ p₂ := ne_of_lt hp12
      have hqq : q₁ ≠ q₂ := ne_of_lt hq12
      fin_cases i <;> fin_cases j <;> simp [modesFun] at hij ⊢ <;>
        first | exact False.elim (hqq hij) | exact False.elim (hqq hij.symm)
              | exact False.elim (hpp hij) | exact False.elim (hpp hij.symm)
              | exact False.elim (hne11 hij) | exact False.elim (hne11 hij.symm)
              | exact False.elim (hne12 hij) | exact False.elim (hne12 hij.symm)
              | exact False.elim (hne21 hij) | exact False.elim (hne21 hij.symm)
              | exact False.elim (hne22 hij) | exact False.elim (hne22 hij.symm)

/-- Unordered set of modes touched by candidate `c`. -/
def modes {n : ℕ} {isOcc : Fin n → Bool} (c : ExcitationCandidate n isOcc) : Finset (Fin n) :=
  Finset.univ.image c.modesFun

lemma modes_single {n : ℕ} {isOcc : Fin n → Bool} (p q : Fin n)
    (hp : isOcc p = true) (hq : isOcc q = false) :
    (ExcitationCandidate.single p q hp hq).modes = {p, q} := by
  ext x
  simp only [modes, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    · right; rfl
    · left; rfl
  · rintro (rfl | rfl)
    · exact ⟨⟨1, by simp [rank]⟩, rfl⟩
    · exact ⟨⟨0, by simp [rank]⟩, rfl⟩

lemma modes_double {n : ℕ} {isOcc : Fin n → Bool} (p₁ p₂ q₁ q₂ : Fin n)
    (hp12 : p₁ < p₂) (hq12 : q₁ < q₂) (hp1 : isOcc p₁ = true) (hp2 : isOcc p₂ = true)
    (hq1 : isOcc q₁ = false) (hq2 : isOcc q₂ = false) :
    (ExcitationCandidate.double p₁ p₂ q₁ q₂ hp12 hq12 hp1 hp2 hq1 hq2).modes = {p₁, p₂, q₁, q₂} := by
  ext x
  simp only [modes, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    · right; right; left; rfl
    · right; right; right; rfl
    · right; left; rfl
    · left; rfl
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨⟨3, by simp [rank]⟩, rfl⟩
    · exact ⟨⟨2, by simp [rank]⟩, rfl⟩
    · exact ⟨⟨0, by simp [rank]⟩, rfl⟩
    · exact ⟨⟨1, by simp [rank]⟩, rfl⟩

/-- **Unique mode-set recovery (`app_selection.tex:130–131`):**
    The set of modes `c.modes` uniquely determines `c` (both holes and particles). -/
theorem modes_injective {n : ℕ} {isOcc : Fin n → Bool} :
    Function.Injective (ExcitationCandidate.modes (n := n) (isOcc := isOcc)) := by
  intro c₁ c₂ hEq
  have hOcc : c₁.modes.filter (fun k => isOcc k = true) = c₂.modes.filter (fun k => isOcc k = true) := by
    rw [hEq]
  have hVirt : c₁.modes.filter (fun k => isOcc k = false) = c₂.modes.filter (fun k => isOcc k = false) := by
    rw [hEq]
  cases c₁ with
  | single p₁ q₁ hp₁ hq₁ =>
      have ho1 : (ExcitationCandidate.single p₁ q₁ hp₁ hq₁).modes.filter (fun k => isOcc k = true) = {p₁} := by
        rw [modes_single]; ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hx⟩
          · rfl
          · rw [hq₁] at hx; exact False.elim (Bool.false_ne_true hx)
        · rintro rfl; exact ⟨Or.inl rfl, hp₁⟩
      have hv1 : (ExcitationCandidate.single p₁ q₁ hp₁ hq₁).modes.filter (fun k => isOcc k = false) = {q₁} := by
        rw [modes_single]; ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hx⟩
          · rw [hp₁] at hx; exact Bool.noConfusion hx
          · rfl
        · rintro rfl; exact ⟨Or.inr rfl, hq₁⟩
      cases c₂ with
      | single p₂ q₂ hp₂ hq₂ =>
          have ho2 : (ExcitationCandidate.single p₂ q₂ hp₂ hq₂).modes.filter (fun k => isOcc k = true) = {p₂} := by
            rw [modes_single]; ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, hx⟩
              · rfl
              · rw [hq₂] at hx; exact False.elim (Bool.false_ne_true hx)
            · rintro rfl; exact ⟨Or.inl rfl, hp₂⟩
          have hv2 : (ExcitationCandidate.single p₂ q₂ hp₂ hq₂).modes.filter (fun k => isOcc k = false) = {q₂} := by
            rw [modes_single]; ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, hx⟩
              · rw [hp₂] at hx; exact Bool.noConfusion hx
              · rfl
            · rintro rfl; exact ⟨Or.inr rfl, hq₂⟩
          rw [ho1, ho2, Finset.singleton_inj] at hOcc
          rw [hv1, hv2, Finset.singleton_inj] at hVirt
          subst hOcc; subst hVirt; rfl
      | double p₂ p₂' q₂ q₂' hp₂2 hq₂2 hp₂ hp₂' hq₂ hq₂' =>
          have hc1 : ((ExcitationCandidate.single p₁ q₁ hp₁ hq₁).modes.filter (fun k => isOcc k = true)).card = 1 := by
            rw [ho1, Finset.card_singleton]
          have ho2 : (ExcitationCandidate.double p₂ p₂' q₂ q₂' hp₂2 hq₂2 hp₂ hp₂' hq₂ hq₂').modes.filter
              (fun k => isOcc k = true) = {p₂, p₂'} := by
            rw [modes_double]; ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl | rfl, hx⟩
              · exact Or.inl rfl
              · exact Or.inr rfl
              · rw [hq₂] at hx; exact False.elim (Bool.false_ne_true hx)
              · rw [hq₂'] at hx; exact False.elim (Bool.false_ne_true hx)
            · rintro (rfl | rfl)
              · exact ⟨Or.inl rfl, hp₂⟩
              · exact ⟨Or.inr (Or.inl rfl), hp₂'⟩
          rw [hOcc, ho2, Finset.card_pair (ne_of_lt hp₂2)] at hc1; omega
  | double p₁ p₁' q₁ q₁' hp₁2 hq₁2 hp₁ hp₁' hq₁ hq₁' =>
      have ho1 : (ExcitationCandidate.double p₁ p₁' q₁ q₁' hp₁2 hq₁2 hp₁ hp₁' hq₁ hq₁').modes.filter
          (fun k => isOcc k = true) = {p₁, p₁'} := by
        rw [modes_double]; ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl | rfl, hx⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
          · rw [hq₁] at hx; exact False.elim (Bool.false_ne_true hx)
          · rw [hq₁'] at hx; exact False.elim (Bool.false_ne_true hx)
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, hp₁⟩
          · exact ⟨Or.inr (Or.inl rfl), hp₁'⟩
      have hv1 : (ExcitationCandidate.double p₁ p₁' q₁ q₁' hp₁2 hq₁2 hp₁ hp₁' hq₁ hq₁').modes.filter
          (fun k => isOcc k = false) = {q₁, q₁'} := by
        rw [modes_double]; ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl | rfl, hx⟩
          · rw [hp₁] at hx; exact Bool.noConfusion hx
          · rw [hp₁'] at hx; exact Bool.noConfusion hx
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hq₁⟩
          · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hq₁'⟩
      cases c₂ with
      | single p₂ q₂ hp₂ hq₂ =>
          have ho2 : (ExcitationCandidate.single p₂ q₂ hp₂ hq₂).modes.filter (fun k => isOcc k = true) = {p₂} := by
            rw [modes_single]; ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, hx⟩
              · rfl
              · rw [hq₂] at hx; exact False.elim (Bool.false_ne_true hx)
            · rintro rfl; exact ⟨Or.inl rfl, hp₂⟩
          have hc1 : ({p₁, p₁'} : Finset (Fin n)).card = 2 := Finset.card_pair (ne_of_lt hp₁2)
          rw [← ho1, hOcc, ho2, Finset.card_singleton] at hc1; omega
      | double p₂ p₂' q₂ q₂' hp₂2 hq₂2 hp₂ hp₂' hq₂ hq₂' =>
          have ho2 : (ExcitationCandidate.double p₂ p₂' q₂ q₂' hp₂2 hq₂2 hp₂ hp₂' hq₂ hq₂').modes.filter
              (fun k => isOcc k = true) = {p₂, p₂'} := by
            rw [modes_double]; ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl | rfl, hx⟩
              · exact Or.inl rfl
              · exact Or.inr rfl
              · rw [hq₂] at hx; exact False.elim (Bool.false_ne_true hx)
              · rw [hq₂'] at hx; exact False.elim (Bool.false_ne_true hx)
            · rintro (rfl | rfl)
              · exact ⟨Or.inl rfl, hp₂⟩
              · exact ⟨Or.inr (Or.inl rfl), hp₂'⟩
          have hv2 : (ExcitationCandidate.double p₂ p₂' q₂ q₂' hp₂2 hq₂2 hp₂ hp₂' hq₂ hq₂').modes.filter
              (fun k => isOcc k = false) = {q₂, q₂'} := by
            rw [modes_double]; ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl | rfl, hx⟩
              · rw [hp₂] at hx; exact Bool.noConfusion hx
              · rw [hp₂'] at hx; exact Bool.noConfusion hx
              · exact Or.inl rfl
              · exact Or.inr rfl
            · rintro (rfl | rfl)
              · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hq₂⟩
              · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hq₂'⟩
          rw [ho1, ho2] at hOcc
          rw [hv1, hv2] at hVirt
          have hpair_eq : ∀ {a b c d : Fin n}, a < b → c < d → ({a, b} : Finset (Fin n)) = {c, d} → a = c ∧ b = d := by
            intro a b c d hab hcd h
            have ha : a ∈ ({c, d} : Finset (Fin n)) := h ▸ Finset.mem_insert_self a {b}
            have hb : b ∈ ({c, d} : Finset (Fin n)) := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
            rcases Finset.mem_insert.mp ha with rfl | ha'
            · rcases Finset.mem_insert.mp hb with hba | hb'
              · exact False.elim ((ne_of_lt hab) hba.symm)
              · exact ⟨rfl, Finset.mem_singleton.mp hb'⟩
            · have had : a = d := Finset.mem_singleton.mp ha'
              rcases Finset.mem_insert.mp hb with rfl | hb'
              · exact False.elim (lt_asymm hab (had ▸ hcd))
              · exact False.elim ((ne_of_lt hab) (had.trans (Finset.mem_singleton.mp hb').symm))
          obtain ⟨hp_eq1, hp_eq2⟩ := hpair_eq hp₁2 hp₂2 hOcc
          obtain ⟨hq_eq1, hq_eq2⟩ := hpair_eq hq₁2 hq₂2 hVirt
          subst hp_eq1; subst hp_eq2; subst hq_eq1; subst hq_eq2; rfl

/-- Genuine anti-Hermitian fermionic excitation operator `F - F†`. -/
def op {n : ℕ} {isOcc : Fin n → Bool} (c : ExcitationCandidate n isOcc) :
    Matrix (QubitVec n) (QubitVec n) ℂ :=
  excitationOp n c.rank c.modesFun c.isCreFun - (excitationOp n c.rank c.modesFun c.isCreFun)ᴴ

/-- Genuine fermionic gradient `(d/dt)|_{t=0} Tr(H e^{t(F - F†)} ρ e^{-t(F - F†)})
    = Re Tr(ρ [H, F - F†])` (`app_pool.tex:11–18`). -/
def grad {n : ℕ} {isOcc : Fin n → Bool} (H : FermionicObjective n)
    (ρ : MState (QubitVec n)) (c : ExcitationCandidate n isOcc) : ℝ :=
  RCLike.re ((ρ.m * (H.mat.mat * c.op - c.op * H.mat.mat)).trace)

/-- Number of Majorana words in `c.op = F - F†`: `2` for singles, `8` for doubles. -/
def numWords {n : ℕ} {isOcc : Fin n → Bool} (c : ExcitationCandidate n isOcc) : ℕ :=
  2 ^ (2 * c.rank - 1)

lemma numWords_le_eight {n : ℕ} {isOcc : Fin n → Bool} (c : ExcitationCandidate n isOcc) :
    c.numWords ≤ 8 := by cases c <;> simp [numWords, rank]

private lemma expansion_ex {n : ℕ} {isOcc : Fin n → Bool} (c : ExcitationCandidate n isOcc) :
    ∃ (β : Fin c.numWords → ℝ) (supp : Fin c.numWords → Finset (Fin (2 * n))),
      c.op = (-(Complex.I / 2 : ℂ)) • ∑ j : Fin c.numWords, (β j : ℂ) • majoranaWord n (supp j) ∧
      (∀ j, |β j| = 2 / (c.numWords : ℝ)) ∧
      (∑ j : Fin c.numWords, |β j| = 2) ∧
      (∀ j, (supp j).card = 2 * c.rank) ∧
      (∀ j, (supp j).image (fun m : Fin (2 * n) => (⟨m.val / 2, by omega⟩ : Fin n)) = c.modes) ∧
      (∀ j₁ j₂, majoranaWord n (supp j₁) * majoranaWord n (supp j₂) =
        majoranaWord n (supp j₂) * majoranaWord n (supp j₁)) :=
  (excitation_pauli_expansion c.rank_ge_one c.modesFun c.modesFun_injective c.isCreFun).1

/-- Real Majorana expansion coefficients `β_j` (`∑ |β_j| = 2`). -/
def wordCoeff {n : ℕ} {isOcc : Fin n → Bool} (c : ExcitationCandidate n isOcc) : Fin c.numWords → ℝ :=
  Classical.choose c.expansion_ex

/-- Majorana word supports `T_j` in the expansion of `c.op = F - F†`. -/
def wordSupp {n : ℕ} {isOcc : Fin n → Bool} (c : ExcitationCandidate n isOcc) :
    Fin c.numWords → Finset (Fin (2 * n)) :=
  Classical.choose (Classical.choose_spec c.expansion_ex)

lemma wordExpansion_spec {n : ℕ} {isOcc : Fin n → Bool} (c : ExcitationCandidate n isOcc) :
    c.op = (-(Complex.I / 2 : ℂ)) • ∑ j : Fin c.numWords, (c.wordCoeff j : ℂ) • majoranaWord n (c.wordSupp j) ∧
    (∀ j, |c.wordCoeff j| = 2 / (c.numWords : ℝ)) ∧
    (∑ j : Fin c.numWords, |c.wordCoeff j| = 2) ∧
    (∀ j, (c.wordSupp j).card = 2 * c.rank) ∧
    (∀ j, (c.wordSupp j).image (fun m : Fin (2 * n) => (⟨m.val / 2, by omega⟩ : Fin n)) = c.modes) ∧
    (∀ j₁ j₂, majoranaWord n (c.wordSupp j₁) * majoranaWord n (c.wordSupp j₂) =
      majoranaWord n (c.wordSupp j₂) * majoranaWord n (c.wordSupp j₁)) :=
  Classical.choose_spec (Classical.choose_spec c.expansion_ex)

lemma wordSupp_card_two_or_four {n : ℕ} {isOcc : Fin n → Bool} (c : ExcitationCandidate n isOcc)
    (j : Fin c.numWords) :
    (c.wordSupp j).card = 2 ∨ (c.wordSupp j).card = 4 := by
  have hc := c.wordExpansion_spec.2.2.2.1 j
  cases c with
  | single _ _ _ _ => left; simpa [rank] using hc
  | double _ _ _ _ _ _ _ _ _ _ => right; simpa [rank] using hc

/-- Exact linear gradient expansion `c.grad H ρ = ∑ j, β_j g(Q_{T_j})`. -/
theorem grad_eq_sum_words {n : ℕ} {isOcc : Fin n → Bool}
    (H : FermionicObjective n) (ρ : MState (QubitVec n)) (c : ExcitationCandidate n isOcc) :
    c.grad H ρ = ∑ j : Fin c.numWords, c.wordCoeff j * gradVal H.mat ρ (majoranaWordHerm n (c.wordSupp j)) := by
  unfold grad gradVal
  rw [c.wordExpansion_spec.1, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub,
    Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.smul_sum,
    Matrix.mul_sum, Matrix.trace_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hinner : (-(Complex.I / 2 : ℂ)) •
      (H.mat.mat * ((c.wordCoeff j : ℂ) • majoranaWord n (c.wordSupp j)) -
        ((c.wordCoeff j : ℂ) • majoranaWord n (c.wordSupp j)) * H.mat.mat) =
      (c.wordCoeff j : ℂ) • ((Complex.I / 2 : ℂ) •
        (majoranaWord n (c.wordSupp j) * H.mat.mat - H.mat.mat * majoranaWord n (c.wordSupp j))) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, smul_smul, smul_smul,
      ← neg_sub (majoranaWord n (c.wordSupp j) * H.mat.mat) (H.mat.mat * majoranaWord n (c.wordSupp j)),
      smul_neg, ← neg_smul]
    congr 1; ring
  rw [hinner, Matrix.mul_smul, Matrix.trace_smul]
  simp only [smul_eq_mul, RCLike.re_to_complex, Complex.re_ofReal_mul, majoranaWordHerm_mat]
  rw [Matrix.mul_smul, Matrix.trace_smul]

/-- Set of Majorana words `T` appearing in `c`'s expansion (`|wordSet| ≤ 8`). -/
def wordSet {n : ℕ} {isOcc : Fin n → Bool} (c : ExcitationCandidate n isOcc) :
    Finset (Finset (Fin (2 * n))) :=
  Finset.univ.image c.wordSupp

lemma card_wordSet_le {n : ℕ} {isOcc : Fin n → Bool} (c : ExcitationCandidate n isOcc) :
    c.wordSet.card ≤ 8 :=
  (Finset.card_image_le).trans (by rw [Finset.card_univ, Fintype.card_fin]; exact c.numWords_le_eight)

/-- Set of all Majorana indices `i ∈ ⋃_j T_j` appearing in `c`'s expansion. -/
def majoranaIndices {n : ℕ} {isOcc : Fin n → Bool} (c : ExcitationCandidate n isOcc) :
    Finset (Fin (2 * n)) :=
  c.wordSet.biUnion id

lemma majoranaIndices_nonempty {n : ℕ} {isOcc : Fin n → Bool} (c : ExcitationCandidate n isOcc) :
    c.majoranaIndices.Nonempty := by
  have hj0 : 0 < c.numWords := by cases c <;> simp [numWords, rank]
  have hc_pos : 0 < (c.wordSupp ⟨0, hj0⟩).card := by
    rw [c.wordExpansion_spec.2.2.2.1]; have := c.rank_ge_one; omega
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hc_pos
  exact ⟨i, Finset.mem_biUnion.mpr ⟨c.wordSupp ⟨0, hj0⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _), hi⟩⟩

/-- Set of all `(i, T)` components belonging to candidate `c` (`|components| ≤ 32`). -/
def components {n : ℕ} {isOcc : Fin n → Bool} (c : ExcitationCandidate n isOcc) :
    Finset (Fin (2 * n) × Finset (Fin (2 * n))) :=
  c.wordSet.biUnion (fun T => T.image (fun i => (i, T)))

lemma card_components_le {n : ℕ} {isOcc : Fin n → Bool} (c : ExcitationCandidate n isOcc) :
    c.components.card ≤ 32 := by
  calc c.components.card
      ≤ ∑ T ∈ c.wordSet, (T.image (fun i => (i, T))).card := Finset.card_biUnion_le
    _ ≤ ∑ _T ∈ c.wordSet, 4 := by
        refine Finset.sum_le_sum fun T hT => ?_
        rcases Finset.mem_image.mp hT with ⟨j, _, rfl⟩
        calc ((c.wordSupp j).image (fun i => (i, c.wordSupp j))).card
            ≤ (c.wordSupp j).card := Finset.card_image_le
          _ = 2 * c.rank := c.wordExpansion_spec.2.2.2.1 j
          _ ≤ 4 := by have := c.rank_le_two; omega
    _ = c.wordSet.card * 4 := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 8 * 4 := Nat.mul_le_mul_right 4 c.card_wordSet_le

/-- Every component `(i, T)` uniquely determines the excitation candidate `c` (`app_selection.tex:130`). -/
theorem component_unique_candidate {n : ℕ} {isOcc : Fin n → Bool}
    {c₁ c₂ : ExcitationCandidate n isOcc} {i : Fin (2 * n)} {T : Finset (Fin (2 * n))}
    (h1 : (i, T) ∈ c₁.components) (h2 : (i, T) ∈ c₂.components) :
    c₁ = c₂ := by
  rcases Finset.mem_biUnion.mp h1 with ⟨T₁, hT₁, hpair1⟩
  rcases Finset.mem_image.mp hpair1 with ⟨_, _, hEq1⟩
  have hT1 : T = T₁ := (Prod.mk.inj hEq1).2.symm
  subst hT1
  rcases Finset.mem_biUnion.mp h2 with ⟨T₂, hT₂, hpair2⟩
  rcases Finset.mem_image.mp hpair2 with ⟨_, _, hEq2⟩
  have hT2 : T = T₂ := (Prod.mk.inj hEq2).2.symm
  subst hT2
  rcases Finset.mem_image.mp hT₁ with ⟨j₁, _, rfl⟩
  rcases Finset.mem_image.mp hT₂ with ⟨j₂, _, hEqT⟩
  apply modes_injective
  rw [← c₁.wordExpansion_spec.2.2.2.2.1 j₁, ← c₂.wordExpansion_spec.2.2.2.2.1 j₂, hEqT]

/-- Reconstructed gradient estimate for candidate `c` from per-component estimates `est i T ≈ z_{i,T}`. -/
def estGrad {n : ℕ} {isOcc : Fin n → Bool} (H : FermionicObjective n)
    (est : Fin (2 * n) → Finset (Fin (2 * n)) → ℝ) (c : ExcitationCandidate n isOcc) : ℝ :=
  ∑ j : Fin c.numWords, c.wordCoeff j * ∑ i ∈ c.wordSupp j, H.commonWeight i * est i (c.wordSupp j)

/-- Linear error propagation: if every component `(i, T) ∈ c.components` satisfies
    `u_i |est i T - z_{i, T}| ≤ τ / 8`, then `|estGrad H est c - c.grad H ρ| ≤ τ`. -/
lemma estGrad_error_le {n : ℕ} {isOcc : Fin n → Bool}
    (H : FermionicObjective n) (ρ : MState (QubitVec n))
    (est : Fin (2 * n) → Finset (Fin (2 * n)) → ℝ) (c : ExcitationCandidate n isOcc)
    {τ : ℝ} (hτ : 0 ≤ τ)
    (hcomp : ∀ p ∈ c.components,
      H.commonWeight p.1 * |est p.1 p.2 - H.componentZ ρ p.1 p.2| ≤ τ / 8) :
    |c.estGrad H est - c.grad H ρ| ≤ τ := by
  rw [estGrad, c.grad_eq_sum_words H ρ, ← Finset.sum_sub_distrib]
  have hterm : ∀ j : Fin c.numWords,
      |c.wordCoeff j * ∑ i ∈ c.wordSupp j, H.commonWeight i * est i (c.wordSupp j) -
       c.wordCoeff j * gradVal H.mat ρ (majoranaWordHerm n (c.wordSupp j))| ≤
        |c.wordCoeff j| * (τ / 2) := by
    intro j
    rw [← mul_sub, abs_mul, H.gradVal_eq_sum_commonIndex ρ (c.wordSupp j), ← Finset.sum_sub_distrib]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have hrew : ∑ i ∈ c.wordSupp j, (H.commonWeight i * est i (c.wordSupp j) -
          H.commonWeight i * H.componentZ ρ i (c.wordSupp j)) =
        ∑ i ∈ c.wordSupp j, H.commonWeight i * (est i (c.wordSupp j) - H.componentZ ρ i (c.wordSupp j)) :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [hrew]
    have hcard_le : ((c.wordSupp j).card : ℝ) ≤ 4 := by
      have : (c.wordSupp j).card ≤ 4 := by
        rw [c.wordExpansion_spec.2.2.2.1 j]; have := c.rank_le_two; omega
      exact_mod_cast this
    calc |∑ i ∈ c.wordSupp j, H.commonWeight i * (est i (c.wordSupp j) - H.componentZ ρ i (c.wordSupp j))|
        ≤ ∑ i ∈ c.wordSupp j, |H.commonWeight i * (est i (c.wordSupp j) - H.componentZ ρ i (c.wordSupp j))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ c.wordSupp j, (τ / 8) := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [abs_mul, abs_of_nonneg (H.commonWeight_nonneg i)]
          exact hcomp (i, c.wordSupp j)
            (Finset.mem_biUnion.mpr ⟨c.wordSupp j, Finset.mem_image_of_mem _ (Finset.mem_univ _),
              Finset.mem_image_of_mem _ hi⟩)
      _ = ((c.wordSupp j).card : ℝ) * (τ / 8) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 4 * (τ / 8) := mul_le_mul_of_nonneg_right hcard_le (by linarith)
      _ = τ / 2 := by ring
  calc |∑ j : Fin c.numWords, _|
      ≤ ∑ j : Fin c.numWords, |c.wordCoeff j * ∑ i ∈ c.wordSupp j, H.commonWeight i * est i (c.wordSupp j) -
          c.wordCoeff j * gradVal H.mat ρ (majoranaWordHerm n (c.wordSupp j))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin c.numWords, |c.wordCoeff j| * (τ / 2) := Finset.sum_le_sum fun j _ => hterm j
    _ = (∑ j : Fin c.numWords, |c.wordCoeff j|) * (τ / 2) := (Finset.sum_mul _ _ _).symm
    _ = 2 * (τ / 2) := by rw [c.wordExpansion_spec.2.2.1]
    _ = τ := by ring

private lemma card_touchS_le {n : ℕ} (isOcc : Fin n → Bool) (q₀ : Fin n) :
    (Finset.univ.filter (fun c : ExcitationCandidate n isOcc => q₀ ∈ c.modes ∧ c.rank = 1)).card ≤ n := by
  classical
  have hcard : (Finset.univ.filter (fun c : ExcitationCandidate n isOcc => q₀ ∈ c.modes ∧ c.rank = 1)).card ≤
      (Finset.univ : Finset (Fin n)).card := by
    refine Finset.card_le_card_of_injOn
      (fun c => match c with
        | .single p q _ _ => if p = q₀ then q else p
        | .double _ _ _ _ _ _ _ _ _ _ => q₀)
      (fun _ _ => Finset.mem_univ _) ?_
    intro c₁ h1 c₂ h2 heq
    cases c₁ with
    | double _ _ _ _ _ _ _ _ _ _ =>
      have hbad := (Finset.mem_filter.mp h1).2.2; simp [rank] at hbad
    | single p₁ q₁ hp₁ hq₁ =>
      cases c₂ with
      | double _ _ _ _ _ _ _ _ _ _ =>
        have hbad := (Finset.mem_filter.mp h2).2.2; simp [rank] at hbad
      | single p₂ q₂ hp₂ hq₂ =>
        have hm1 : q₀ ∈ ({p₁, q₁} : Finset (Fin n)) := by
          rw [← modes_single p₁ q₁ hp₁ hq₁]; exact (Finset.mem_filter.mp h1).2.1
        have hm2 : q₀ ∈ ({p₂, q₂} : Finset (Fin n)) := by
          rw [← modes_single p₂ q₂ hp₂ hq₂]; exact (Finset.mem_filter.mp h2).2.1
        dsimp only at heq
        apply modes_injective
        rw [modes_single, modes_single]
        rcases Finset.mem_insert.mp hm1 with h1p | h1q <;>
          rcases Finset.mem_insert.mp hm2 with h2p | h2q
        · have hp1' : p₁ = q₀ := h1p.symm; have hp2' : p₂ = q₀ := h2p.symm
          simp only [hp1', hp2', ↓reduceIte] at heq
          rw [hp1', hp2', heq]
        · have hp1' : p₁ = q₀ := h1p.symm; have hq2' : q₂ = q₀ := (Finset.mem_singleton.mp h2q).symm
          have hp2_ne : p₂ ≠ q₀ := fun h => by rw [h, ← hq2', hq₂] at hp₂; exact Bool.noConfusion hp₂
          simp only [hp1', hp2_ne, ↓reduceIte] at heq
          rw [hp1', hq2', heq, Finset.pair_comm]
        · have hq1' : q₁ = q₀ := (Finset.mem_singleton.mp h1q).symm; have hp2' : p₂ = q₀ := h2p.symm
          have hp1_ne : p₁ ≠ q₀ := fun h => by rw [h, ← hq1', hq₁] at hp₁; exact Bool.noConfusion hp₁
          simp only [hp1_ne, hp2', ↓reduceIte] at heq
          rw [hq1', hp2', heq, Finset.pair_comm]
        · have hq1' : q₁ = q₀ := (Finset.mem_singleton.mp h1q).symm; have hq2' : q₂ = q₀ := (Finset.mem_singleton.mp h2q).symm
          have hp1_ne : p₁ ≠ q₀ := fun h => by rw [h, ← hq1', hq₁] at hp₁; exact Bool.noConfusion hp₁
          have hp2_ne : p₂ ≠ q₀ := fun h => by rw [h, ← hq2', hq₂] at hp₂; exact Bool.noConfusion hp₂
          simp only [hp1_ne, hp2_ne, ↓reduceIte] at heq
          rw [hq1', hq2', heq]
  simpa using hcard

private lemma quad_set_eq_of_mem {α : Type*} [DecidableEq α] {q₀ a b c d : α}
    (hm : q₀ ∈ ({a, b, c, d} : Finset α)) :
    let t := if a = q₀ then (b, c, d) else if b = q₀ then (a, c, d) else if c = q₀ then (a, b, d) else (a, b, c)
    ({a, b, c, d} : Finset α) = {q₀, t.1, t.2.1, t.2.2} := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  split_ifs with ha hb hc
  · subst ha; rfl
  · subst hb
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp
  · subst hc
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp
  · rcases hm with rfl | rfl | rfl | rfl
    · exact False.elim (ha rfl)
    · exact False.elim (hb rfl)
    · exact False.elim (hc rfl)
    · ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp

private lemma card_touchD_le {n : ℕ} (isOcc : Fin n → Bool) (q₀ : Fin n) :
    (Finset.univ.filter (fun c : ExcitationCandidate n isOcc => q₀ ∈ c.modes ∧ c.rank = 2)).card ≤ n ^ 3 := by
  classical
  let proj : ExcitationCandidate n isOcc → Fin n × Fin n × Fin n := fun c =>
    match c with
    | .single _ _ _ _ => (q₀, q₀, q₀)
    | .double p₁ p₂ q₁ q₂ _ _ _ _ _ _ =>
        if p₁ = q₀ then (p₂, q₁, q₂)
        else if p₂ = q₀ then (p₁, q₁, q₂)
        else if q₁ = q₀ then (p₁, p₂, q₂)
        else (p₁, p₂, q₁)
  have hcard : (Finset.univ.filter (fun c : ExcitationCandidate n isOcc => q₀ ∈ c.modes ∧ c.rank = 2)).card ≤
      (Finset.univ : Finset (Fin n × Fin n × Fin n)).card := by
    refine Finset.card_le_card_of_injOn proj (fun _ _ => Finset.mem_univ _) ?_
    intro c₁ h1 c₂ h2 heq
    cases c₁ with
    | single _ _ _ _ =>
      have hbad := (Finset.mem_filter.mp h1).2.2; simp [rank] at hbad
    | double p₁ p₂ q₁ q₂ hp12 hq12 hp1 hp2 hq1 hq2 =>
      cases c₂ with
      | single _ _ _ _ =>
        have hbad := (Finset.mem_filter.mp h2).2.2; simp [rank] at hbad
      | double p₁' p₂' q₁' q₂' hp12' hq12' hp1' hp2' hq1' hq2' =>
        have hm1 : q₀ ∈ ({p₁, p₂, q₁, q₂} : Finset (Fin n)) := by
          rw [← modes_double p₁ p₂ q₁ q₂ hp12 hq12 hp1 hp2 hq1 hq2]; exact (Finset.mem_filter.mp h1).2.1
        have hm2 : q₀ ∈ ({p₁', p₂', q₁', q₂'} : Finset (Fin n)) := by
          rw [← modes_double p₁' p₂' q₁' q₂' hp12' hq12' hp1' hp2' hq1' hq2']; exact (Finset.mem_filter.mp h2).2.1
        have he1 := quad_set_eq_of_mem hm1
        have he2 := quad_set_eq_of_mem hm2
        dsimp only [proj] at heq
        apply modes_injective
        rw [modes_double, modes_double, he1, he2, heq]
  simpa [Fintype.card_prod, Fintype.card_fin, pow_succ, mul_assoc] using hcard

/-- At most `2 * n^3` candidates touch any fixed Majorana index `j` (`app_selection.tex:64`). -/
theorem card_candidates_touching_le {n : ℕ} (hn : 1 ≤ n) (isOcc : Fin n → Bool) (j : Fin (2 * n)) :
    (Finset.univ.filter (fun c : ExcitationCandidate n isOcc => j ∈ c.majoranaIndices)).card ≤ 2 * n ^ 3 := by
  classical
  let q₀ : Fin n := ⟨j.val / 2, by omega⟩
  have hq₀ : ∀ c : ExcitationCandidate n isOcc, j ∈ c.majoranaIndices → q₀ ∈ c.modes := by
    intro c hj
    rcases Finset.mem_biUnion.mp hj with ⟨T, hT, hjT⟩
    rcases Finset.mem_image.mp hT with ⟨k, _, rfl⟩
    rw [← c.wordExpansion_spec.2.2.2.2.1 k]
    exact Finset.mem_image.mpr ⟨j, hjT, rfl⟩
  let touch := Finset.univ.filter (fun c : ExcitationCandidate n isOcc => j ∈ c.majoranaIndices)
  let touchS := Finset.univ.filter (fun c : ExcitationCandidate n isOcc => q₀ ∈ c.modes ∧ c.rank = 1)
  let touchD := Finset.univ.filter (fun c : ExcitationCandidate n isOcc => q₀ ∈ c.modes ∧ c.rank = 2)
  have hsplit : touch.card ≤ touchS.card + touchD.card := by
    have hsub : touch ⊆ touchS ∪ touchD := by
      intro c hc
      have hmq : q₀ ∈ c.modes := hq₀ c (Finset.mem_filter.mp hc).2
      cases c with
      | single _ _ _ _ => exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmq, rfl⟩)
      | double _ _ _ _ _ _ _ _ _ _ => exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmq, rfl⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hS_le : touchS.card ≤ n := card_touchS_le isOcc q₀
  have hD_le : touchD.card ≤ n ^ 3 := card_touchD_le isOcc q₀
  have hn_le_n3 : n ≤ n ^ 3 := by
    calc n = n * 1 * 1 := by ring
      _ ≤ n * n * n := Nat.mul_le_mul (Nat.mul_le_mul_left n hn) hn
      _ = n ^ 3 := by ring
  change touch.card ≤ 2 * n ^ 3
  omega

end ExcitationCandidate

/-! ### 5.3 Median-Elimination Tournament (`median_elimination_tournament`, `eq:tournament`) -/

/-- General finite geometric sum bound: for `0 ≤ r < 1`, `∑_{k < m} r^k ≤ (1 - r)⁻¹`. -/
private lemma geom_sum_le_inv_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (m : ℕ) :
    ∑ k ∈ Finset.range m, r ^ k ≤ (1 - r)⁻¹ := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hid : (1 - r) * ∑ k ∈ Finset.range m, r ^ k = 1 - r ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
  rw [inv_eq_one_div, le_div_iff₀' h1r]
  have hrp : 0 ≤ r ^ m := pow_nonneg hr0 m
  linarith

/-- General weighted geometric sum bound: for `0 ≤ r < 1`, `∑_{k < m} k * r^k ≤ (1 - r)⁻²`. -/
private lemma weighted_geom_sum_le_inv_sub_sq {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (m : ℕ) :
    ∑ k ∈ Finset.range m, (k : ℝ) * r ^ k ≤ ((1 - r)⁻¹) ^ 2 := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hid : (1 - r) * (∑ k ∈ Finset.range m, (k : ℝ) * r ^ k) + (m : ℝ) * r ^ m =
      ∑ k ∈ Finset.range m, r ^ (k + 1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add]
      push_cast
      have h1 : (1 - r) * ((m : ℝ) * r ^ m) + ((m : ℝ) + 1) * r ^ (m + 1) =
          (m : ℝ) * r ^ m + r ^ (m + 1) := by rw [pow_succ]; ring
      linarith
  have hsum_le : ∑ k ∈ Finset.range m, r ^ (k + 1) ≤ (1 - r)⁻¹ := by
    have hpull : ∑ k ∈ Finset.range m, r ^ (k + 1) = r * ∑ k ∈ Finset.range m, r ^ k := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by rw [pow_succ]; ring
    rw [hpull]
    calc r * ∑ k ∈ Finset.range m, r ^ k
        ≤ 1 * (1 - r)⁻¹ := mul_le_mul hr1.le (geom_sum_le_inv_sub hr0 hr1 m)
            (Finset.sum_nonneg fun _ _ => pow_nonneg hr0 _) zero_le_one
      _ = (1 - r)⁻¹ := one_mul _
  have hmul_le : (1 - r) * (∑ k ∈ Finset.range m, (k : ℝ) * r ^ k) ≤ (1 - r)⁻¹ := by
    have hnn : 0 ≤ (m : ℝ) * r ^ m := mul_nonneg (Nat.cast_nonneg m) (pow_nonneg hr0 m)
    linarith
  have hdiv := (mul_le_mul_of_nonneg_left hmul_le (inv_nonneg.mpr h1r.le))
  rw [← mul_assoc, inv_mul_cancel₀ h1r.ne', one_mul, ← sq] at hdiv
  exact hdiv

/-- Finite Markov inequality for indicator counts over a finite set `S`. -/
private lemma markov_card_filter_le {α β : Type*} [Fintype α] [DecidableEq β]
    (d : ProbDistribution α) (S : Finset β) (bad : β → α → Prop) [∀ c, DecidablePred (bad c)]
    {q thr : ℝ} (hthr : 0 < thr)
    (hbad : ∀ c ∈ S, probEvent d (fun x => bad c x) ≤ q) :
    probEvent d (fun x => thr ≤ ((S.filter (fun c => bad c x)).card : ℝ)) ≤
      (S.card : ℝ) * q / thr := by
  rw [le_div_iff₀ hthr]
  have h1 : probEvent d (fun x => thr ≤ ((S.filter (fun c => bad c x)).card : ℝ)) * thr ≤
      probExpect d (fun x => ((S.filter (fun c => bad c x)).card : ℝ)) := by
    rw [probEvent_eq_expect, mul_comm, ← probExpect_smul]
    refine probExpect_mono d fun x => ?_
    split_ifs with h
    · simpa using h
    · simp [Nat.cast_nonneg]
  have h2 : probExpect d (fun x => ((S.filter (fun c => bad c x)).card : ℝ)) =
      ∑ c ∈ S, probEvent d (fun x => bad c x) := by
    unfold probExpect
    have hcard : ∀ x : α, ((S.filter (fun c => bad c x)).card : ℝ) =
        ∑ c ∈ S, if bad c x then (1 : ℝ) else 0 := by
      intro x; rw [Finset.card_filter]; push_cast; rfl
    simp_rw [hcard, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [probEvent_eq_expect]; rfl
  have h3 : ∑ c ∈ S, probEvent d (fun x => bad c x) ≤ (S.card : ℝ) * q := by
    calc ∑ c ∈ S, probEvent d (fun x => bad c x)
        ≤ ∑ _c ∈ S, q := Finset.sum_le_sum hbad
      _ = (S.card : ℝ) * q := by rw [Finset.sum_const, nsmul_eq_mul]
  linarith

/-- Keep the top `k` elements of `S` ranked by decreasing `score`. -/
def keepTopK {α : Type*} [DecidableEq α] (S : Finset α) (score : α → ℝ) (k : ℕ) : Finset α :=
  ((S.toList.mergeSort (fun x y => decide (score y ≤ score x))).take k).toFinset

lemma keepTopK_subset {α : Type*} [DecidableEq α] (S : Finset α) (score : α → ℝ) (k : ℕ) :
    keepTopK S score k ⊆ S := by
  intro x hx
  unfold keepTopK at hx
  have h1 := List.mem_of_mem_take (List.mem_toFinset.mp hx)
  exact Finset.mem_toList.mp ((List.mergeSort_perm S.toList _).mem_iff.mp h1)

lemma keepTopK_card {α : Type*} [DecidableEq α] (S : Finset α) (score : α → ℝ) {k : ℕ}
    (hk : k ≤ S.card) :
    (keepTopK S score k).card = k := by
  unfold keepTopK
  let L := S.toList.mergeSort (fun x y => decide (score y ≤ score x))
  have hperm : L.Perm S.toList := List.mergeSort_perm _ _
  have hnd : L.Nodup := (hperm.nodup_iff).mpr (Finset.nodup_toList S)
  have hlen : L.length = S.card := by rw [hperm.length_eq, Finset.length_toList]
  rw [List.toFinset_card_of_nodup (hnd.take), List.length_take, hlen, min_eq_left hk]

lemma keepTopK_ge {α : Type*} [DecidableEq α] (S : Finset α) (score : α → ℝ) (k : ℕ)
    {x y : α} (hx : x ∈ keepTopK S score k) (hy : y ∈ S) (hynot : y ∉ keepTopK S score k) :
    score y ≤ score x := by
  let L := S.toList.mergeSort (fun a b => decide (score b ≤ score a))
  have hpair : L.Pairwise (fun a b => score b ≤ score a) := by
    have hp := List.pairwise_mergeSort (le := fun a b => decide (score b ≤ score a))
      (fun a b c hab hbc => by simp only [decide_eq_true_eq] at hab hbc ⊢; exact hbc.trans hab)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total (score b) (score a))
      S.toList
    simpa [L] using hp
  have hx_take : x ∈ L.take k := List.mem_toFinset.mp hx
  have hy_mem : y ∈ L := (List.mergeSort_perm S.toList _).mem_iff.mpr (Finset.mem_toList.mpr hy)
  obtain ⟨ia, hia, hxa⟩ := List.getElem_of_mem hx_take
  rw [List.length_take] at hia
  have hia_k : ia < k := lt_of_lt_of_le hia (Nat.min_le_left _ _)
  have hia_L : ia < L.length := lt_of_lt_of_le hia (Nat.min_le_right _ _)
  rw [List.getElem_take] at hxa
  obtain ⟨ib, hib, hyb⟩ := List.getElem_of_mem hy_mem
  have hk_le_ib : k ≤ ib := by
    by_contra hlt; push Not at hlt
    apply hynot
    unfold keepTopK
    rw [List.mem_toFinset]
    have hlt_min : ib < (L.take k).length := by rw [List.length_take]; omega
    rw [← hyb]
    have heq : L[ib]'hib = (L.take k)[ib]'hlt_min := by rw [List.getElem_take]
    rw [heq]
    exact List.getElem_mem hlt_min
  have hlt_ab : ia < ib := lt_of_lt_of_le hia_k hk_le_ib
  have hrel := List.pairwise_iff_getElem.mp hpair ia ib hia_L hib hlt_ab
  rwa [hxa, hyb] at hrel

/-- Deterministic retention lemma (`app_selection.tex:55–57, 82–85`):
    if `c* ∈ S` is estimated to error `≤ τ` and fewer than `k` elements of `S` exceed error `τ`,
    then `keepTopK S (fun c => |est c|) k` contains some `c'` with `|val c*| ≤ |val c'| + 2 * τ`. -/
lemma keepTopK_approx_max {α : Type*} [DecidableEq α] (S : Finset α)
    (est val : α → ℝ) {k : ℕ} (hk : k ≤ S.card)
    {cstar : α} (hcstar : cstar ∈ S) {τ : ℝ} (hτ0 : 0 ≤ τ)
    (hstar_ok : |est cstar - val cstar| ≤ τ)
    (hbad_lt : (S.filter (fun c => τ < |est c - val c|)).card < k) :
    ∃ c' ∈ keepTopK S (fun c => |est c|) k, |val cstar| ≤ |val c'| + 2 * τ := by
  by_cases hmem : cstar ∈ keepTopK S (fun c => |est c|) k
  · exact ⟨cstar, hmem, by linarith⟩
  · -- Since `(keepTopK ...).card = k > (S.filter bad).card`, some `c' ∈ keepTopK` is accurate!
    have hnot_sub : ¬ (keepTopK S (fun c => |est c|) k ⊆ S.filter (fun c => τ < |est c - val c|)) := by
      intro hsub
      have := Finset.card_le_card hsub
      rw [keepTopK_card S (fun c => |est c|) hk] at this
      omega
    rw [Finset.not_subset] at hnot_sub
    rcases hnot_sub with ⟨c', hc'K, hc'NotBad⟩
    have hc'S : c' ∈ S := keepTopK_subset S (fun c => |est c|) k hc'K
    have hc'_ok : |est c' - val c'| ≤ τ := by
      by_contra hlt; push Not at hlt
      exact hc'NotBad (Finset.mem_filter.mpr ⟨hc'S, hlt⟩)
    have hge : |est cstar| ≤ |est c'| := keepTopK_ge S (fun c => |est c|) k hc'K hcstar hmem
    have htri1 := abs_sub_abs_le_abs_sub (val cstar) (est cstar)
    rw [abs_sub_comm] at htri1
    have htri2 := abs_sub_abs_le_abs_sub (est c') (val c')
    refine ⟨c', hc'K, ?_⟩
    linarith only [hstar_ok, hc'_ok, hge, htri1, htri2]

/-- Measure an arbitrary finite subset `S` of supports at fixed index `i` using `shots` single copies each. -/
def measureSubSingletonsProtocol {n : ℕ} (H : FermionicObjective n)
    (i : Fin (2 * n)) (hi : 0 < H.commonWeight i)
    (S : Finset (Finset (Fin (2 * n)))) (shots : ℕ) :
    AdaptiveBatchProtocol (QubitVec n) (Finset (Fin (2 * n)) → ℝ) 1 :=
  let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let Pone : Fin S.card → AdaptiveBatchProtocol (QubitVec n) ℝ 1 := fun idx =>
    let T := (eS idx).1
    let G1 : Fin 1 → Finset (Fin (2 * n)) := fun _ => T
    protocolMap
      (fun outcomes => (shots : ℝ)⁻¹ * ∑ t : Fin shots, shiftedGroupSample H i G1 0 (outcomes t))
      (protocolSeqSteps (B := 1) 1 le_rfl (T := shots)
        (fun _ => Fintype.card (H.ι × (Fin 1 → Bool)))
        (fun _ => card_shiftedGroup_pos H i hi)
        (fun _ => shiftedGroupPOVM H i hi G1 (fun _ _ => rfl)))
  protocolMap
    (fun v T => if hT : T ∈ S then v (eS.symm ⟨T, hT⟩) else 0)
    (protocolSeqFin Pone)

lemma measureSubSingletonsProtocol_copies_le {n : ℕ} (H : FermionicObjective n)
    (i : Fin (2 * n)) (hi : 0 < H.commonWeight i)
    (S : Finset (Finset (Fin (2 * n)))) (shots : ℕ)
    (t : AdaptiveBatchProtocol.Transcript (measureSubSingletonsProtocol H i hi S shots)) :
    AdaptiveBatchProtocol.transcriptCopies t ≤ S.card * shots := by
  unfold measureSubSingletonsProtocol at t ⊢
  dsimp only at t ⊢
  have h1 := transcriptCopies_map_le _ _
    (transcriptCopies_seqFin_le _ (fun _ => shots) fun _ =>
      transcriptCopies_map_le _ _ (fun ts => by
        simpa using transcriptCopies_seqSteps_le (B := 1) 1 le_rfl (T := shots) _ _ _ ts)) t
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
  exact h1

lemma measureSubSingletonsProtocol_fail_one {n : ℕ} (H : FermionicObjective n)
    (i : Fin (2 * n)) (hi : 0 < H.commonWeight i)
    (S : Finset (Finset (Fin (2 * n)))) {shots : ℕ} (hshots : 0 < shots)
    (ρ : MState (QubitVec n)) {T : Finset (Fin (2 * n))} (hTS : T ∈ S)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    probEvent (AdaptiveBatchProtocol.transcriptLaw (measureSubSingletonsProtocol H i hi S shots)
        (AdaptiveBatchProtocol.iidSupply ρ))
      (fun t => τ < |(AdaptiveBatchProtocol.transcriptOut t) T - H.componentZ ρ i T|) ≤
      2 * Real.exp (-(shots : ℝ) * τ ^ 2 / 2) := by
  unfold measureSubSingletonsProtocol
  dsimp only
  let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  rw [probEvent_protocolMap (E := fun est : Finset (Fin (2 * n)) → ℝ => τ < |est T - H.componentZ ρ i T|)]
  simp only [hTS, ↓reduceDIte]
  rw [probEvent_seqFin_coord (E := fun x : ℝ => τ < |x - H.componentZ ρ i T|),
    probEvent_protocolMap (E := fun x : ℝ => τ < |x - H.componentZ ρ i T|)]
  set T' := ((Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm (eS.symm ⟨T, hTS⟩)).1
  have hT' : T' = T := congrArg Subtype.val (Equiv.apply_symm_apply eS ⟨T, hTS⟩)
  rw [probEvent_protocolSeqSteps (E := fun outs : Fin shots → Fin (Fintype.card (H.ι × (Fin 1 → Bool))) =>
      τ < |(shots : ℝ)⁻¹ * ∑ t : Fin shots, shiftedGroupSample H i (fun _ : Fin 1 => T') 0 (outs t) -
        H.componentZ ρ i T|)]
  refine (probEvent_mono
      (probProdPi (fun _ : Fin shots =>
        (shiftedGroupPOVM H i hi (fun _ : Fin 1 => T') (fun _ _ => rfl)).measure (ρ ⊗ᴹ^ 1)))
      (F := fun outs => τ ≤ |(shots : ℝ)⁻¹ * ∑ t : Fin shots,
        shiftedGroupSample H i (fun _ : Fin 1 => T') 0 (outs t) - H.componentZ ρ i T|)
      (fun _ h => h.le)).trans ?_
  have hh := hoeffding_subset_avg
    (fun _ : Fin shots => (shiftedGroupPOVM H i hi (fun _ : Fin 1 => T') (fun _ _ => rfl)).measure (ρ ⊗ᴹ^ 1))
    (fun _ y => shiftedGroupSample H i (fun _ : Fin 1 => T') 0 y)
    Finset.univ (by simpa using hshots)
    (fun _ _ y => shiftedGroupSample_bounds H i (fun _ : Fin 1 => T') 0 y)
    (μ := H.componentZ ρ i T)
    (fun _ _ => by rw [shiftedGroupPOVM_expect, hT'])
    (τ := τ) hτ
  rw [Finset.card_univ, Fintype.card_fin] at hh
  exact hh

/-- Single-index component estimation protocol for a candidate subset `C`, using
    `triples_partition_sqrt_nm` on the quartic triples and `measureSubSingletonsProtocol`
    on the quadratic singletons. -/
private noncomputable def tournIndexProtocol {n : ℕ} (hn1 : 1 ≤ n) {isOcc : Fin n → Bool}
    (H : FermionicObjective n) (I : Finset (Fin (2 * n)))
    (C : Finset (ExcitationCandidate n isOcc)) (ε a p_comp : ℝ)
    (i : Fin (2 * n)) :
    AdaptiveBatchProtocol (QubitVec n) (Finset (Fin (2 * n)) → ℝ) 1 :=
  if hact : i ∈ I ∧ 0 < H.commonWeight i ∧ a * ε / (8 * H.commonWeight i) < 1 ∧
      0 < a ∧ 0 < ε ∧ 0 < p_comp ∧ p_comp < 1 then
    let ηi := a * ε / (8 * H.commonWeight i)
    let shots : ℕ := Nat.ceil (2 * ηi ^ (-2 : ℤ) * Real.log (2 / p_comp))
    have hshots_pos : 0 < shots := by
      dsimp only [shots, ηi]
      have hη0 : 0 < a * ε / (8 * H.commonWeight i) := div_pos (mul_pos hact.2.2.2.1 hact.2.2.2.2.1)
        (mul_pos (by norm_num) hact.2.1)
      have hlog : 0 < Real.log (2 / p_comp) := Real.log_pos (by
        rw [one_lt_div hact.2.2.2.2.2.1]; linarith [hact.2.2.2.2.2.2])
      exact Nat.ceil_pos.mpr (mul_pos (mul_pos zero_lt_two (zpow_pos hη0 _)) hlog)
    let Sing : Finset (Finset (Fin (2 * n))) :=
      (C.biUnion ExcitationCandidate.wordSet).filter (fun T => T.card = 2 ∧ i ∈ T)
    let Trip : Finset (Finset (Fin (2 * n))) :=
      ((C.biUnion ExcitationCandidate.wordSet).filter (fun T => T.card = 4 ∧ i ∈ T)).image (·.erase i)
    have hTrip_sub : Trip ⊆ triplesAt n i := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨T, hT, rfl⟩
      rcases Finset.mem_filter.mp hT with ⟨_, hT4, hiT⟩
      rw [triplesAt_mem_iff]
      exact ⟨by rw [Finset.card_erase_of_mem hiT, hT4], Finset.notMem_erase i T⟩
    let Ppart : TriplePartition n Trip :=
      Classical.choose (triples_partition_sqrt_nm hn1 Trip (fun e he => (triplesAt_mem_iff.mp (hTrip_sub he)).1))
    protocolBind (measureSubSingletonsProtocol H i hact.2.1 Sing shots) fun estSing =>
      protocolMap
        (fun estTrip T =>
          if T ∈ Sing then estSing T
          else if T.erase i ∈ Trip ∧ T = insert i (T.erase i) then estTrip (T.erase i)
          else 0)
        (measurePartitionProtocol H i hact.2.1 hTrip_sub Ppart shots hshots_pos)
  else
    .halt (fun _ => 0)

private lemma tournIndexProtocol_copies_le {n : ℕ} (hn1 : 1 ≤ n) {isOcc : Fin n → Bool}
    (H : FermionicObjective n) (I : Finset (Fin (2 * n)))
    (C : Finset (ExcitationCandidate n isOcc)) {ε a p_comp : ℝ}
    (hε : 0 < ε) (ha : 0 < a) (hp0 : 0 < p_comp) (hp1 : p_comp < 1) (i : Fin (2 * n))
    (t : AdaptiveBatchProtocol.Transcript (tournIndexProtocol hn1 H I C ε a p_comp i)) :
    (AdaptiveBatchProtocol.transcriptCopies t : ℝ) ≤
      if i ∈ I then
        13000 * Real.sqrt ((n : ℝ) * (C.card : ℝ)) * a ^ (-2 : ℤ) * (Real.log (2 / p_comp) + 1) *
          (H.commonWeight i / ε) ^ 2
      else 0 := by
  classical
  unfold tournIndexProtocol at t ⊢
  by_cases hact : i ∈ I ∧ 0 < H.commonWeight i ∧ a * ε / (8 * H.commonWeight i) < 1 ∧
      0 < a ∧ 0 < ε ∧ 0 < p_comp ∧ p_comp < 1
  · simp only [hact.1, ↓reduceIte]
    let Sing := (C.biUnion ExcitationCandidate.wordSet).filter (fun T => T.card = 2 ∧ i ∈ T)
    let Trip := ((C.biUnion ExcitationCandidate.wordSet).filter (fun T => T.card = 4 ∧ i ∈ T)).image (·.erase i)
    let Ppart := Classical.choose (triples_partition_sqrt_nm hn1 Trip (fun e he => by
      rcases Finset.mem_image.mp he with ⟨T, hT, rfl⟩
      rcases Finset.mem_filter.mp hT with ⟨_, hT4, hiT⟩
      rw [Finset.card_erase_of_mem hiT, hT4]))
    let ηi := a * ε / (8 * H.commonWeight i)
    let shots := Nat.ceil (2 * ηi ^ (-2 : ℤ) * Real.log (2 / p_comp))
    have ht_nat : AdaptiveBatchProtocol.transcriptCopies t ≤ Sing.card * shots + Ppart.numGroups * shots := by
      refine transcriptCopies_dite_le _ _ (fun h t' => ?_) (fun h _ => False.elim (h hact)) t
      exact transcriptCopies_bind_le' _ _
        (measureSubSingletonsProtocol_copies_le H i h.2.1 _ _)
        (fun _ => transcriptCopies_map_le _ _ (measurePartitionProtocol_copies_le H i h.2.1 _ _ _ _)) t'
    have hbi_card : (C.biUnion ExcitationCandidate.wordSet).card ≤ 8 * C.card := by
      calc (C.biUnion ExcitationCandidate.wordSet).card
          ≤ ∑ c ∈ C, c.wordSet.card := Finset.card_biUnion_le
        _ ≤ ∑ _c ∈ C, 8 := Finset.sum_le_sum fun c _ => c.card_wordSet_le
        _ = 8 * C.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hSing_le1 : Sing.card ≤ 8 * C.card :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans hbi_card
    have hSing_le2 : Sing.card ≤ 2 * n := by
      have hsub : Sing ⊆ singletonsAt n i := by
        intro T hT
        rcases Finset.mem_filter.mp hT with ⟨_, hT2, hiT⟩
        have hc1 : (T.erase i).card = 1 := by rw [Finset.card_erase_of_mem hiT, hT2]
        rcases Finset.card_eq_one.mp hc1 with ⟨j, hj⟩
        have hji : j ≠ i := fun h => by
          have := Finset.notMem_erase i T; rw [hj, ← h] at this; exact this (Finset.mem_singleton_self j)
        refine Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩, ?_⟩
        rw [← Finset.insert_erase hiT, hj]
      exact (Finset.card_le_card hsub).trans (card_singletonsAt_le n i)
    have hSing_sqrt : (Sing.card : ℝ) ≤ 4 * Real.sqrt ((n : ℝ) * (C.card : ℝ)) := by
      have hsq : (Sing.card : ℝ) ^ 2 ≤ 16 * ((n : ℝ) * (C.card : ℝ)) := by
        have h1 : (Sing.card : ℝ) ≤ 8 * (C.card : ℝ) := by exact_mod_cast hSing_le1
        have h2 : (Sing.card : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hSing_le2
        nlinarith [Nat.cast_nonneg (α := ℝ) Sing.card]
      have hle := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (Nat.cast_nonneg _), Real.sqrt_mul (by norm_num)] at hle
      have h16 : Real.sqrt 16 = 4 := by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rwa [h16] at hle
    have hTrip_le : Trip.card ≤ 8 * C.card :=
      (Finset.card_image_le).trans ((Finset.card_le_card (Finset.filter_subset _ _)).trans hbi_card)
    have hPpart_le : (Ppart.numGroups : ℝ) ≤ 60 * Real.sqrt ((n : ℝ) * (C.card : ℝ)) := by
      have hsp := Classical.choose_spec (triples_partition_sqrt_nm hn1 Trip (fun e he => by
        rcases Finset.mem_image.mp he with ⟨T, hT, rfl⟩
        rcases Finset.mem_filter.mp hT with ⟨_, hT4, hiT⟩
        rw [Finset.card_erase_of_mem hiT, hT4]))
      have hsub : (n : ℝ) * (Trip.card : ℝ) ≤ 9 * ((n : ℝ) * (C.card : ℝ)) := by
        have htr : (Trip.card : ℝ) ≤ 8 * (C.card : ℝ) := by exact_mod_cast hTrip_le
        nlinarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) C.card]
      calc (Ppart.numGroups : ℝ)
          ≤ 20 * Real.sqrt ((n : ℝ) * (Trip.card : ℝ)) := hsp
        _ ≤ 20 * Real.sqrt (9 * ((n : ℝ) * (C.card : ℝ))) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsub) (by norm_num)
        _ = 60 * Real.sqrt ((n : ℝ) * (C.card : ℝ)) := by
            rw [Real.sqrt_mul (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; ring
    have hη_eq : ηi ^ (-2 : ℤ) = 64 * a ^ (-2 : ℤ) * (H.commonWeight i / ε) ^ 2 := by
      dsimp only [ηi]
      rw [_root_.zpow_neg, zpow_ofNat, _root_.zpow_neg, zpow_ofNat]
      have hui := hact.2.1.ne'
      field_simp [ha.ne', hε.ne', hui]; ring
    have hη_ge1 : (1 : ℝ) ≤ ηi ^ (-2 : ℤ) := by
      have hη0 : 0 < ηi := div_pos (mul_pos ha hε) (mul_pos (by norm_num) hact.2.1)
      rw [_root_.zpow_neg, zpow_ofNat, ← one_div, one_le_div (pow_pos hη0 2)]
      exact pow_le_one₀ hη0.le hact.2.2.1.le
    have hshots_le : (shots : ℝ) ≤ 192 * a ^ (-2 : ℤ) * (Real.log (2 / p_comp) + 1) * (H.commonWeight i / ε) ^ 2 := by
      have hlog_nn : 0 ≤ Real.log (2 / p_comp) := Real.log_nonneg (by rw [one_le_div hp0]; linarith)
      have hlt := Nat.ceil_lt_add_one (show 0 ≤ 2 * ηi ^ (-2 : ℤ) * Real.log (2 / p_comp) by
        exact mul_nonneg (mul_nonneg zero_le_two (by linarith)) hlog_nn)
      have h1 : (shots : ℝ) ≤ ηi ^ (-2 : ℤ) * (2 * Real.log (2 / p_comp) + 1) := by linarith
      rw [hη_eq] at h1
      have hnn : 0 ≤ a ^ (-2 : ℤ) * (H.commonWeight i / ε) ^ 2 :=
        mul_nonneg (zpow_nonneg ha.le _) (sq_nonneg _)
      calc (shots : ℝ)
          ≤ 64 * a ^ (-2 : ℤ) * (H.commonWeight i / ε) ^ 2 * (2 * Real.log (2 / p_comp) + 1) := h1
        _ ≤ 64 * a ^ (-2 : ℤ) * (H.commonWeight i / ε) ^ 2 * (3 * (Real.log (2 / p_comp) + 1)) := by
            have : 2 * Real.log (2 / p_comp) + 1 ≤ 3 * (Real.log (2 / p_comp) + 1) := by linarith
            exact mul_le_mul_of_nonneg_left this (by linarith)
        _ = 192 * a ^ (-2 : ℤ) * (Real.log (2 / p_comp) + 1) * (H.commonWeight i / ε) ^ 2 := by ring
    have hcast : (AdaptiveBatchProtocol.transcriptCopies t : ℝ) ≤
        ((Sing.card : ℝ) + (Ppart.numGroups : ℝ)) * (shots : ℝ) := by
      have hnat : (AdaptiveBatchProtocol.transcriptCopies t : ℝ) ≤
          ((Sing.card * shots + Ppart.numGroups * shots : ℕ) : ℝ) := by exact_mod_cast ht_nat
      push_cast at hnat; linarith
    refine hcast.trans ?_
    calc ((Sing.card : ℝ) + (Ppart.numGroups : ℝ)) * (shots : ℝ)
        ≤ (64 * Real.sqrt ((n : ℝ) * (C.card : ℝ))) *
            (192 * a ^ (-2 : ℤ) * (Real.log (2 / p_comp) + 1) * (H.commonWeight i / ε) ^ 2) := by
          apply mul_le_mul (by linarith) hshots_le (Nat.cast_nonneg _)
            (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
      _ = 12288 * (Real.sqrt ((n : ℝ) * (C.card : ℝ)) * a ^ (-2 : ℤ) *
            (Real.log (2 / p_comp) + 1) * (H.commonWeight i / ε) ^ 2) := by ring
      _ ≤ 13000 * Real.sqrt ((n : ℝ) * (C.card : ℝ)) * a ^ (-2 : ℤ) * (Real.log (2 / p_comp) + 1) *
            (H.commonWeight i / ε) ^ 2 := by
          have hlog_nn : 0 ≤ Real.log (2 / p_comp) + 1 := by
            have := Real.log_nonneg (show 1 ≤ 2 / p_comp by rw [one_le_div hp0]; linarith)
            linarith
          have hnn : 0 ≤ Real.sqrt ((n : ℝ) * (C.card : ℝ)) * a ^ (-2 : ℤ) *
              (Real.log (2 / p_comp) + 1) * (H.commonWeight i / ε) ^ 2 :=
            mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (zpow_nonneg ha.le _)) hlog_nn) (sq_nonneg _)
          linarith [show 13000 * Real.sqrt ((n : ℝ) * (C.card : ℝ)) * a ^ (-2 : ℤ) *
              (Real.log (2 / p_comp) + 1) * (H.commonWeight i / ε) ^ 2 =
              13000 * (Real.sqrt ((n : ℝ) * (C.card : ℝ)) * a ^ (-2 : ℤ) *
                (Real.log (2 / p_comp) + 1) * (H.commonWeight i / ε) ^ 2) by ring]
  · have ht0 : AdaptiveBatchProtocol.transcriptCopies t = 0 := by
      have hle := transcriptCopies_dite_le (p := i ∈ I ∧ 0 < H.commonWeight i ∧ a * ε / (8 * H.commonWeight i) < 1 ∧
        0 < a ∧ 0 < ε ∧ 0 < p_comp ∧ p_comp < 1) _ _ (N := 0)
        (fun h _ => False.elim (hact h)) (fun _ _ => le_rfl) t
      omega
    rw [ht0, Nat.cast_zero]
    split_ifs
    · have hlog_nn : 0 ≤ Real.log (2 / p_comp) + 1 := by
        have := Real.log_nonneg (show 1 ≤ 2 / p_comp by rw [one_le_div hp0]; linarith)
        linarith
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
        (zpow_nonneg ha.le _)) hlog_nn) (sq_nonneg _)
    · exact le_rfl

private lemma tournIndexProtocol_comp_fail_le {n : ℕ} (hn1 : 1 ≤ n) {isOcc : Fin n → Bool}
    (H : FermionicObjective n) (I : Finset (Fin (2 * n)))
    (C : Finset (ExcitationCandidate n isOcc)) {ε a p_comp : ℝ}
    (hε : 0 < ε) (ha : 0 < a) (hp0 : 0 < p_comp) (hp1 : p_comp < 1)
    (ρ : MState (QubitVec n))
    {c : ExcitationCandidate n isOcc} (hcC : c ∈ C)
    {i : Fin (2 * n)} {T : Finset (Fin (2 * n))} (hiI : i ∈ I) (hcomp : (i, T) ∈ c.components) :
    probEvent (AdaptiveBatchProtocol.transcriptLaw (tournIndexProtocol hn1 H I C ε a p_comp i)
        (AdaptiveBatchProtocol.iidSupply ρ))
      (fun t => a * ε / 8 < H.commonWeight i * |(AdaptiveBatchProtocol.transcriptOut t) T - H.componentZ ρ i T|) ≤
      p_comp := by
  classical
  -- Recover `T ∈ c.wordSet`, `i ∈ T`, and `T.card = 2 ∨ T.card = 4`
  rcases Finset.mem_biUnion.mp hcomp with ⟨T', hT'w, hpair⟩
  rcases Finset.mem_image.mp hpair with ⟨i', hi'T', hEq⟩
  have hi_eq : i = i' := (Prod.mk.inj hEq).1.symm
  have hT_eq : T = T' := (Prod.mk.inj hEq).2.symm
  subst hi_eq; subst hT_eq
  rcases Finset.mem_image.mp hT'w with ⟨j₀, _, rfl⟩
  have hTw : c.wordSupp j₀ ∈ C.biUnion ExcitationCandidate.wordSet :=
    Finset.mem_biUnion.mpr ⟨c, hcC, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hTcard := c.wordSupp_card_two_or_four j₀
  unfold tournIndexProtocol
  by_cases hact : i ∈ I ∧ 0 < H.commonWeight i ∧ a * ε / (8 * H.commonWeight i) < 1 ∧
      0 < a ∧ 0 < ε ∧ 0 < p_comp ∧ p_comp < 1
  · rw [probEvent_dite_pos hact (E := fun est : Finset (Fin (2 * n)) → ℝ =>
        a * ε / 8 < H.commonWeight i * |est (c.wordSupp j₀) - H.componentZ ρ i (c.wordSupp j₀)|)]
    set ηi := a * ε / (8 * H.commonWeight i)
    set shots := Nat.ceil (2 * ηi ^ (-2 : ℤ) * Real.log (2 / p_comp))
    have hη0 : 0 < ηi := div_pos (mul_pos ha hε) (mul_pos (by norm_num) hact.2.1)
    have hη_mul : H.commonWeight i * ηi = a * ε / 8 := by dsimp [ηi]; field_simp [hact.2.1.ne']
    have hshots_pos : 0 < shots := Nat.ceil_pos.mpr (mul_pos (mul_pos zero_lt_two (zpow_pos hη0 _))
      (Real.log_pos (by rw [one_lt_div hp0]; linarith)))
    have hexp_le : 2 * Real.exp (-(shots : ℝ) * ηi ^ 2 / 2) ≤ p_comp := by
      have hge : 2 * ηi ^ (-2 : ℤ) * Real.log (2 / p_comp) ≤ (shots : ℝ) := Nat.le_ceil _
      have harg : -(shots : ℝ) * ηi ^ 2 / 2 ≤ -Real.log (2 / p_comp) := by
        have hmul := mul_le_mul_of_nonneg_right hge (div_nonneg (sq_nonneg ηi) zero_le_two)
        have hsimp : 2 * ηi ^ (-2 : ℤ) * Real.log (2 / p_comp) * (ηi ^ 2 / 2) = Real.log (2 / p_comp) := by
          rw [_root_.zpow_neg, zpow_ofNat]; field_simp [hη0.ne']
        linarith only [hmul, hsimp]
      calc 2 * Real.exp (-(shots : ℝ) * ηi ^ 2 / 2)
          ≤ 2 * Real.exp (-Real.log (2 / p_comp)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) zero_le_two
        _ = 2 * (2 / p_comp)⁻¹ := by rw [Real.exp_neg, Real.exp_log (div_pos zero_lt_two hp0)]
        _ = p_comp := by field_simp [hp0.ne']
    set Sing := (C.biUnion ExcitationCandidate.wordSet).filter (fun T => T.card = 2 ∧ i ∈ T)
    set Trip := ((C.biUnion ExcitationCandidate.wordSet).filter (fun T => T.card = 4 ∧ i ∈ T)).image (·.erase i)
    have hiff : ∀ x : ℝ, (a * ε / 8 < H.commonWeight i * |x - H.componentZ ρ i (c.wordSupp j₀)|) ↔
        ηi < |x - H.componentZ ρ i (c.wordSupp j₀)| := by
      intro x; rw [← hη_mul, mul_lt_mul_iff_right₀ hact.2.1]
    rcases hTcard with h2 | h4
    · have hmemS : c.wordSupp j₀ ∈ Sing := Finset.mem_filter.mpr ⟨hTw, h2, hi'T'⟩
      rw [probEvent_protocolBind (E := fun est : Finset (Fin (2 * n)) → ℝ =>
          a * ε / 8 < H.commonWeight i * |est (c.wordSupp j₀) - H.componentZ ρ i (c.wordSupp j₀)|)]
      conv_lhs =>
        arg 2; ext t₁
        rw [probEvent_protocolMap (E := fun est : Finset (Fin (2 * n)) → ℝ =>
          a * ε / 8 < H.commonWeight i * |est (c.wordSupp j₀) - H.componentZ ρ i (c.wordSupp j₀)|)]
        simp only [hmemS, ↓reduceIte]
        rw [probEvent_eq_expect, probExpect_const]
      rw [← probEvent_eq_expect]
      have hev : probEvent (AdaptiveBatchProtocol.transcriptLaw
            (measureSubSingletonsProtocol H i hact.2.1 Sing shots) (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t₁ => a * ε / 8 < H.commonWeight i * |(AdaptiveBatchProtocol.transcriptOut t₁) (c.wordSupp j₀) -
            H.componentZ ρ i (c.wordSupp j₀)|) =
          probEvent (AdaptiveBatchProtocol.transcriptLaw
            (measureSubSingletonsProtocol H i hact.2.1 Sing shots) (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t₁ => ηi < |(AdaptiveBatchProtocol.transcriptOut t₁) (c.wordSupp j₀) -
            H.componentZ ρ i (c.wordSupp j₀)|) := by
        congr 1; funext t₁; exact propext (hiff _)
      rw [hev]
      exact (measureSubSingletonsProtocol_fail_one H i hact.2.1 Sing hshots_pos ρ hmemS hη0.le).trans hexp_le
    · have hnotS : c.wordSupp j₀ ∉ Sing := fun h => by
        have := (Finset.mem_filter.mp h).2.1; omega
      have hmemTrip : (c.wordSupp j₀).erase i ∈ Trip :=
        Finset.mem_image.mpr ⟨c.wordSupp j₀, Finset.mem_filter.mpr ⟨hTw, h4, hi'T'⟩, rfl⟩
      have hcond : (c.wordSupp j₀).erase i ∈ Trip ∧ c.wordSupp j₀ = insert i ((c.wordSupp j₀).erase i) :=
        ⟨hmemTrip, (Finset.insert_erase hi'T').symm⟩
      rw [probEvent_protocolBind (E := fun est : Finset (Fin (2 * n)) → ℝ =>
          a * ε / 8 < H.commonWeight i * |est (c.wordSupp j₀) - H.componentZ ρ i (c.wordSupp j₀)|)]
      refine (probExpect_mono _ fun t₁ => ?_).trans (le_of_eq (probExpect_const _ p_comp))
      rw [probEvent_protocolMap (E := fun est : Finset (Fin (2 * n)) → ℝ =>
          a * ε / 8 < H.commonWeight i * |est (c.wordSupp j₀) - H.componentZ ρ i (c.wordSupp j₀)|)]
      set e := (c.wordSupp j₀).erase i
      have hins_e : insert i e = c.wordSupp j₀ := Finset.insert_erase hi'T'
      have hTrip_sub : Trip ⊆ triplesAt n i := by
        intro e' he'
        rcases Finset.mem_image.mp he' with ⟨T, hT, rfl⟩
        rcases Finset.mem_filter.mp hT with ⟨_, hT4, hiT⟩
        rw [triplesAt_mem_iff]
        exact ⟨by rw [Finset.card_erase_of_mem hiT, hT4], Finset.notMem_erase i T⟩
      let Ppart : TriplePartition n Trip :=
        Classical.choose (triples_partition_sqrt_nm hn1 Trip (fun e' he' => (triplesAt_mem_iff.mp (hTrip_sub he')).1))
      refine (probEvent_mono (AdaptiveBatchProtocol.transcriptLaw
          (measurePartitionProtocol H i hact.2.1 hTrip_sub Ppart shots hshots_pos) (AdaptiveBatchProtocol.iidSupply ρ))
        (F := fun t₂ => ∀ e' ∈ ({e} : Finset _), ηi ≤ |(AdaptiveBatchProtocol.transcriptOut t₂) e' -
          H.componentZ ρ i (insert i e')|)
        (fun t₂ ht₂ e' he' => by
          rw [ite_eq_right hnotS, ite_eq_left hcond] at ht₂
          rw [Finset.mem_singleton.mp he', hins_e]
          exact ((hiff _).mp ht₂).le)).trans ?_
      have hj := measurePartitionProtocol_joint_dev_le H i hact.2.1 hTrip_sub Ppart shots hshots_pos ρ {e}
        (Finset.singleton_subset_iff.mpr hmemTrip)
        (fun e₁ h1 e₂ h2 hne => False.elim (hne ((Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm)))
        (τ := ηi) hη0.le
      simp only [Finset.card_singleton, pow_one] at hj
      exact hj.trans hexp_le
  · rw [probEvent_dite_neg hact (E := fun est : Finset (Fin (2 * n)) → ℝ =>
        a * ε / 8 < H.commonWeight i * |est (c.wordSupp j₀) - H.componentZ ρ i (c.wordSupp j₀)|),
      probEvent_halt (E := fun est : Finset (Fin (2 * n)) → ℝ =>
        a * ε / 8 < H.commonWeight i * |est (c.wordSupp j₀) - H.componentZ ρ i (c.wordSupp j₀)|)]
    have hnot : ¬ (a * ε / 8 < H.commonWeight i * |(0 : ℝ) - H.componentZ ρ i (c.wordSupp j₀)|) := by
      rw [zero_sub, abs_neg]
      by_cases hui : 0 < H.commonWeight i
      · have hge1 : 1 ≤ a * ε / (8 * H.commonWeight i) := by
          by_contra hlt; push Not at hlt
          exact hact ⟨hiI, hui, hlt, ha, hε, hp0, hp1⟩
        have hz1 : |H.componentZ ρ i (c.wordSupp j₀)| ≤ 1 := by
          have h1 := H.componentZ_anticomm_sum_sq_le_one ρ i {c.wordSupp j₀}
            (fun _ h1 _ h2 hne => False.elim (hne ((Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm)))
          simp only [Finset.sum_singleton] at h1
          have hsq : |H.componentZ ρ i (c.wordSupp j₀)| ^ 2 ≤ 1 ^ 2 := by rw [sq_abs]; linarith
          nlinarith [abs_nonneg (H.componentZ ρ i (c.wordSupp j₀))]
        have hmul := mul_le_mul_of_nonneg_left hz1 hui.le
        have hmul2 : H.commonWeight i ≤ a * ε / 8 := by
          have := mul_le_mul_of_nonneg_left hge1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hui.le)
          have hs : 8 * H.commonWeight i * (a * ε / (8 * H.commonWeight i)) = a * ε := by
            field_simp [hui.ne']
          linarith
        linarith
      · have hu0 : H.commonWeight i = 0 := le_antisymm (not_lt.mp hui) (H.commonWeight_nonneg i)
        rw [hu0, zero_mul]; linarith [mul_pos ha hε]
    simp only [hnot, ↓reduceIte]
    exact hp0.le

/-- One halving round of the median-elimination tournament (`app_selection.tex:44–57`). -/
private noncomputable def tournRoundProtocol {n : ℕ} (hn1 : 1 ≤ n) {isOcc : Fin n → Bool}
    (H : FermionicObjective n) (I : Finset (Fin (2 * n)))
    (C : Finset (ExcitationCandidate n isOcc)) (ε a p_comp : ℝ) :
    AdaptiveBatchProtocol (QubitVec n) (Finset (ExcitationCandidate n isOcc)) 1 :=
  if C.card ≤ 1 then .halt C
  else
    protocolMap
      (fun est => keepTopK C (fun c => |c.estGrad H est|) ((C.card + 1) / 2))
      (protocolSeqFin (tournIndexProtocol hn1 H I C ε a p_comp))

private lemma transcriptCopies_map_real_le {d : Type} [Fintype d] [DecidableEq d]
    {Out₁ Out₂ : Type} {B : ℕ} (f : Out₁ → Out₂) (P : AdaptiveBatchProtocol d Out₁ B) {R : ℝ}
    (hP : ∀ t : AdaptiveBatchProtocol.Transcript P, (AdaptiveBatchProtocol.transcriptCopies t : ℝ) ≤ R) :
    ∀ t : AdaptiveBatchProtocol.Transcript (protocolMap f P),
      (AdaptiveBatchProtocol.transcriptCopies t : ℝ) ≤ R := by
  induction P generalizing R with
  | halt _ => intro t; exact hP t
  | step k hk m hm Λ next ih =>
      rintro ⟨y, t'⟩
      have hsub : ∀ x, (AdaptiveBatchProtocol.transcriptCopies (P := next y) x : ℝ) ≤ R - (k : ℝ) := by
        intro x
        have h := hP ⟨y, x⟩
        change ((k + AdaptiveBatchProtocol.transcriptCopies x : ℕ) : ℝ) ≤ R at h
        push_cast at h; linarith
      have hr := ih y hsub t'
      change ((k + AdaptiveBatchProtocol.transcriptCopies (P := protocolMap f (next y)) t' : ℕ) : ℝ) ≤ R
      push_cast; linarith

private lemma transcriptCopies_bind_real_le {d : Type} [Fintype d] [DecidableEq d]
    {Out₁ Out₂ : Type} {B : ℕ} (P : AdaptiveBatchProtocol d Out₁ B)
    (Q : Out₁ → AdaptiveBatchProtocol d Out₂ B) {R₁ R₂ : ℝ}
    (hP : ∀ t : AdaptiveBatchProtocol.Transcript P, (AdaptiveBatchProtocol.transcriptCopies t : ℝ) ≤ R₁)
    (hQ : ∀ x (t : AdaptiveBatchProtocol.Transcript (Q x)), (AdaptiveBatchProtocol.transcriptCopies t : ℝ) ≤ R₂) :
    ∀ t : AdaptiveBatchProtocol.Transcript (protocolBind P Q),
      (AdaptiveBatchProtocol.transcriptCopies t : ℝ) ≤ R₁ + R₂ := by
  induction P generalizing R₁ with
  | halt out =>
      intro t
      have h0 : (0 : ℝ) ≤ R₁ := by
        have := hP PUnit.unit; simpa [AdaptiveBatchProtocol.transcriptCopies] using this
      have hq := hQ out t
      change (AdaptiveBatchProtocol.transcriptCopies (P := Q out) t : ℝ) ≤ R₁ + R₂
      linarith [h0, hq]
  | step k hk m hm Λ next ih =>
      rintro ⟨y, t'⟩
      have hsub : ∀ x, (AdaptiveBatchProtocol.transcriptCopies (P := next y) x : ℝ) ≤ R₁ - (k : ℝ) := by
        intro x
        have h := hP ⟨y, x⟩
        change ((k + AdaptiveBatchProtocol.transcriptCopies x : ℕ) : ℝ) ≤ R₁ at h
        push_cast at h; linarith
      have hr := ih y hsub t'
      change ((k + AdaptiveBatchProtocol.transcriptCopies (P := protocolBind (next y) Q) t' : ℕ) : ℝ) ≤ R₁ + R₂
      push_cast; linarith

private lemma transcriptCopies_seqFin_real_le {d : Type} [Fintype d] [DecidableEq d]
    {Out : Type} {B : ℕ} :
    ∀ {r : ℕ} (P : Fin r → AdaptiveBatchProtocol d Out B) (f : Fin r → ℝ),
      (∀ j (t : AdaptiveBatchProtocol.Transcript (P j)), (AdaptiveBatchProtocol.transcriptCopies t : ℝ) ≤ f j) →
      ∀ t : AdaptiveBatchProtocol.Transcript (protocolSeqFin P),
        (AdaptiveBatchProtocol.transcriptCopies t : ℝ) ≤ ∑ j : Fin r, f j
  | 0, _, _, _, t => by
      change (AdaptiveBatchProtocol.transcriptCopies (P := .halt Fin.elim0) t : ℝ) ≤ _
      simp [AdaptiveBatchProtocol.transcriptCopies]
  | r + 1, P, f, hf, t => by
      change AdaptiveBatchProtocol.Transcript
        (protocolBind (P 0) fun x₀ => protocolMap (Fin.cons (α := fun _ => Out) x₀)
          (protocolSeqFin fun j => P j.succ)) at t
      change (AdaptiveBatchProtocol.transcriptCopies
        (P := protocolBind (P 0) fun x₀ => protocolMap (Fin.cons (α := fun _ => Out) x₀)
          (protocolSeqFin fun j => P j.succ)) t : ℝ) ≤ _
      rw [Fin.sum_univ_succ]
      exact transcriptCopies_bind_real_le (P 0)
        (fun x₀ => protocolMap (Fin.cons (α := fun _ => Out) x₀) (protocolSeqFin (fun j => P j.succ)))
        (R₁ := f 0) (R₂ := ∑ j : Fin r, f j.succ)
        (hf 0)
        (fun x₀ => transcriptCopies_map_real_le (Fin.cons (α := fun _ => Out) x₀)
          (protocolSeqFin (fun j => P j.succ)) (R := ∑ j : Fin r, f j.succ)
          (transcriptCopies_seqFin_real_le (fun j => P j.succ) (fun j => f j.succ) (fun j => hf j.succ))) t

private lemma transcriptCopies_ite_le {d : Type} [Fintype d] [DecidableEq d]
    {Out : Type} {B : ℕ} {p : Prop} [Decidable p]
    (P₁ P₂ : AdaptiveBatchProtocol d Out B) {N : ℕ}
    (h₁ : p → ∀ t : AdaptiveBatchProtocol.Transcript P₁, AdaptiveBatchProtocol.transcriptCopies t ≤ N)
    (h₂ : ¬ p → ∀ t : AdaptiveBatchProtocol.Transcript P₂, AdaptiveBatchProtocol.transcriptCopies t ≤ N) :
    ∀ t : AdaptiveBatchProtocol.Transcript (if p then P₁ else P₂),
      AdaptiveBatchProtocol.transcriptCopies t ≤ N := by
  intro t
  by_cases hp : p
  · have he : (if p then P₁ else P₂) = P₁ := ite_eq_left hp
    have htr : ∀ (Q : AdaptiveBatchProtocol d Out B) (h : Q = P₁)
        (tq : AdaptiveBatchProtocol.Transcript Q), AdaptiveBatchProtocol.transcriptCopies tq ≤ N := by
      intro Q h tq; subst h; exact h₁ hp tq
    exact htr _ he t
  · have he : (if p then P₁ else P₂) = P₂ := ite_eq_right hp
    have htr : ∀ (Q : AdaptiveBatchProtocol d Out B) (h : Q = P₂)
        (tq : AdaptiveBatchProtocol.Transcript Q), AdaptiveBatchProtocol.transcriptCopies tq ≤ N := by
      intro Q h tq; subst h; exact h₂ hp tq
    exact htr _ he t

private lemma transcriptCopies_ite_real_le {d : Type} [Fintype d] [DecidableEq d]
    {Out : Type} {B : ℕ} {p : Prop} [Decidable p]
    (P₁ P₂ : AdaptiveBatchProtocol d Out B) {R : ℝ}
    (h₁ : p → ∀ t : AdaptiveBatchProtocol.Transcript P₁, (AdaptiveBatchProtocol.transcriptCopies t : ℝ) ≤ R)
    (h₂ : ¬ p → ∀ t : AdaptiveBatchProtocol.Transcript P₂, (AdaptiveBatchProtocol.transcriptCopies t : ℝ) ≤ R) :
    ∀ t : AdaptiveBatchProtocol.Transcript (if p then P₁ else P₂),
      (AdaptiveBatchProtocol.transcriptCopies t : ℝ) ≤ R := by
  intro t
  by_cases hp : p
  · have he : (if p then P₁ else P₂) = P₁ := ite_eq_left hp
    have htr : ∀ (Q : AdaptiveBatchProtocol d Out B) (h : Q = P₁)
        (tq : AdaptiveBatchProtocol.Transcript Q), (AdaptiveBatchProtocol.transcriptCopies tq : ℝ) ≤ R := by
      intro Q h tq; subst h; exact h₁ hp tq
    exact htr _ he t
  · have he : (if p then P₁ else P₂) = P₂ := ite_eq_right hp
    have htr : ∀ (Q : AdaptiveBatchProtocol d Out B) (h : Q = P₂)
        (tq : AdaptiveBatchProtocol.Transcript Q), (AdaptiveBatchProtocol.transcriptCopies tq : ℝ) ≤ R := by
      intro Q h tq; subst h; exact h₂ hp tq
    exact htr _ he t

private lemma tournRoundProtocol_copies_le {n : ℕ} (hn1 : 1 ≤ n) {isOcc : Fin n → Bool}
    (H : FermionicObjective n) (I : Finset (Fin (2 * n)))
    (C : Finset (ExcitationCandidate n isOcc)) {ε a p_comp : ℝ}
    (hε : 0 < ε) (ha : 0 < a) (hp0 : 0 < p_comp) (hp1 : p_comp < 1)
    (t : AdaptiveBatchProtocol.Transcript (tournRoundProtocol hn1 H I C ε a p_comp)) :
    (AdaptiveBatchProtocol.transcriptCopies t : ℝ) ≤
      13000 * Real.sqrt ((n : ℝ) * (C.card : ℝ)) * a ^ (-2 : ℤ) * (Real.log (2 / p_comp) + 1) *
        ∑ i ∈ I, (H.commonWeight i / ε) ^ 2 := by
  unfold tournRoundProtocol at t ⊢
  refine transcriptCopies_ite_real_le _ _ ?_ ?_ t
  · intro _ _
    have hlog_nn : 0 ≤ Real.log (2 / p_comp) + 1 := by
      have := Real.log_nonneg (show 1 ≤ 2 / p_comp by rw [one_le_div hp0]; linarith)
      linarith
    simpa [AdaptiveBatchProtocol.transcriptCopies] using
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg ((n : ℝ) * (C.card : ℝ))))
        (zpow_nonneg ha.le (-2 : ℤ))) hlog_nn) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · intro _ t'
    have h1 := transcriptCopies_map_real_le _ _
      (transcriptCopies_seqFin_real_le (tournIndexProtocol hn1 H I C ε a p_comp)
        (fun i => if i ∈ I then
          13000 * Real.sqrt ((n : ℝ) * (C.card : ℝ)) * a ^ (-2 : ℤ) * (Real.log (2 / p_comp) + 1) *
            (H.commonWeight i / ε) ^ 2 else 0)
        (fun i => tournIndexProtocol_copies_le hn1 H I C hε ha hp0 hp1 i)) t'
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.mul_sum] at h1
    exact h1

/-- Deterministic size and subset invariants of a single tournament round. -/
private lemma tournRoundProtocol_out_spec {n : ℕ} (hn1 : 1 ≤ n) {isOcc : Fin n → Bool}
    (H : FermionicObjective n) (I : Finset (Fin (2 * n)))
    (C : Finset (ExcitationCandidate n isOcc)) (ε a p_comp : ℝ)
    (t : AdaptiveBatchProtocol.Transcript (tournRoundProtocol hn1 H I C ε a p_comp)) :
    AdaptiveBatchProtocol.transcriptOut t ⊆ C ∧
      (AdaptiveBatchProtocol.transcriptOut t).card =
        if C.card ≤ 1 then C.card else (C.card + 1) / 2 := by
  unfold tournRoundProtocol at t ⊢
  by_cases h1 : C.card ≤ 1
  · have hdef : (if C.card ≤ 1 then AdaptiveBatchProtocol.halt (B := 1) C else
        protocolMap (fun est => keepTopK C (fun c => |c.estGrad H est|) ((C.card + 1) / 2))
          (protocolSeqFin (tournIndexProtocol hn1 H I C ε a p_comp))) = .halt C := ite_eq_left h1
    have hout : ∀ (P : AdaptiveBatchProtocol (QubitVec n) (Finset (ExcitationCandidate n isOcc)) 1)
        (h : P = .halt C) (tx : AdaptiveBatchProtocol.Transcript P),
        AdaptiveBatchProtocol.transcriptOut tx = C := by
      intro P h tx; subst h; rfl
    rw [hout _ hdef t, ite_eq_left h1]
    exact ⟨Finset.Subset.refl C, rfl⟩
  · have hdef : (if C.card ≤ 1 then AdaptiveBatchProtocol.halt (B := 1) C else
        protocolMap (fun est => keepTopK C (fun c => |c.estGrad H est|) ((C.card + 1) / 2))
          (protocolSeqFin (tournIndexProtocol hn1 H I C ε a p_comp))) =
        protocolMap (fun est => keepTopK C (fun c => |c.estGrad H est|) ((C.card + 1) / 2))
          (protocolSeqFin (tournIndexProtocol hn1 H I C ε a p_comp)) := ite_eq_right h1
    have hout : ∀ (P : AdaptiveBatchProtocol (QubitVec n) (Finset (ExcitationCandidate n isOcc)) 1)
        (h : P = protocolMap (fun est => keepTopK C (fun c => |c.estGrad H est|) ((C.card + 1) / 2))
          (protocolSeqFin (tournIndexProtocol hn1 H I C ε a p_comp)))
        (tx : AdaptiveBatchProtocol.Transcript P),
        AdaptiveBatchProtocol.transcriptOut tx ⊆ C ∧
          (AdaptiveBatchProtocol.transcriptOut tx).card = (C.card + 1) / 2 := by
      intro P h tx; subst h
      have hmap : ∃ est, AdaptiveBatchProtocol.transcriptOut tx =
          keepTopK C (fun c => |c.estGrad H est|) ((C.card + 1) / 2) := by
        have htr : ∀ {Out₁ Out₂ : Type} (f : Out₁ → Out₂) (Q : AdaptiveBatchProtocol (QubitVec n) Out₁ 1)
            (tq : AdaptiveBatchProtocol.Transcript (protocolMap f Q)),
            ∃ o, AdaptiveBatchProtocol.transcriptOut tq = f o := by
          intro Out₁ Out₂ f Q
          induction Q with
          | halt o => intro _; exact ⟨o, rfl⟩
          | step _ _ _ _ _ next ih => rintro ⟨y, tq'⟩; exact ih y tq'
        exact htr _ _ tx
      rcases hmap with ⟨est, heq⟩
      rw [heq]
      exact ⟨keepTopK_subset _ _ _, keepTopK_card _ _ (by omega)⟩
    have ⟨hsub, hcard⟩ := hout _ hdef t
    refine ⟨hsub, ?_⟩
    rw [hcard, ite_eq_right h1]

/-- Single-round tournament failure bound (`app_selection.tex:51–58`):
    for any nonempty `C` whose candidates lie in `I` and any `c* ∈ C`, with failure probability
    at most `96 * p_comp`, `C_next` contains some `c'` with `|c*.grad H ρ| ≤ |c'.grad H ρ| + 2 * a * ε`. -/
private lemma tournRoundProtocol_fail_le {n : ℕ} (hn1 : 1 ≤ n) {isOcc : Fin n → Bool}
    (H : FermionicObjective n) (I : Finset (Fin (2 * n)))
    (C : Finset (ExcitationCandidate n isOcc))
    (hCI : ∀ c ∈ C, c.majoranaIndices ⊆ I)
    {ε a p_comp : ℝ} (hε : 0 < ε) (ha : 0 < a) (hp0 : 0 < p_comp) (hp1 : p_comp < 1)
    (ρ : MState (QubitVec n)) {cstar : ExcitationCandidate n isOcc} (hcstar : cstar ∈ C) :
    probEvent (AdaptiveBatchProtocol.transcriptLaw (tournRoundProtocol hn1 H I C ε a p_comp)
        (AdaptiveBatchProtocol.iidSupply ρ))
      (fun t => ¬ ∃ c' ∈ AdaptiveBatchProtocol.transcriptOut t,
        |cstar.grad H ρ| ≤ |c'.grad H ρ| + 2 * a * ε) ≤ 96 * p_comp := by
  classical
  unfold tournRoundProtocol
  by_cases h1 : C.card ≤ 1
  · rw [probEvent_ite_pos h1 (E := fun C' : Finset (ExcitationCandidate n isOcc) =>
        ¬ ∃ c' ∈ C', |cstar.grad H ρ| ≤ |c'.grad H ρ| + 2 * a * ε),
      probEvent_halt (E := fun C' : Finset (ExcitationCandidate n isOcc) =>
        ¬ ∃ c' ∈ C', |cstar.grad H ρ| ≤ |c'.grad H ρ| + 2 * a * ε)]
    have hex : ∃ c' ∈ C, |cstar.grad H ρ| ≤ |c'.grad H ρ| + 2 * a * ε :=
      ⟨cstar, hcstar, by linarith [mul_pos ha hε]⟩
    simp only [hex, not_true_eq_false, ↓reduceIte]
    linarith
  · rw [probEvent_ite_neg h1 (E := fun C' : Finset (ExcitationCandidate n isOcc) =>
        ¬ ∃ c' ∈ C', |cstar.grad H ρ| ≤ |c'.grad H ρ| + 2 * a * ε),
      probEvent_protocolMap (E := fun C' : Finset (ExcitationCandidate n isOcc) =>
        ¬ ∃ c' ∈ C', |cstar.grad H ρ| ≤ |c'.grad H ρ| + 2 * a * ε)]
    let law := AdaptiveBatchProtocol.transcriptLaw
      (protocolSeqFin (tournIndexProtocol hn1 H I C ε a p_comp)) (AdaptiveBatchProtocol.iidSupply ρ)
    let badC : ExcitationCandidate n isOcc →
        AdaptiveBatchProtocol.Transcript (protocolSeqFin (tournIndexProtocol hn1 H I C ε a p_comp)) → Prop :=
      fun c t => a * ε < |c.estGrad H (AdaptiveBatchProtocol.transcriptOut t) - c.grad H ρ|
    have hper_cand : ∀ c ∈ C, probEvent law (fun t => badC c t) ≤ 32 * p_comp := by
      intro c hcC
      have hsub : probEvent law (fun t => badC c t) ≤
          probEvent law (fun t => ∃ p ∈ c.components,
            a * ε / 8 < H.commonWeight p.1 * |(AdaptiveBatchProtocol.transcriptOut t) p.1 p.2 - H.componentZ ρ p.1 p.2|) := by
        apply probEvent_mono
        intro t ht
        by_contra hall; push Not at hall
        have herr := c.estGrad_error_le H ρ (AdaptiveBatchProtocol.transcriptOut t) (mul_pos ha hε).le hall
        exact not_le.mpr ht herr
      refine hsub.trans ((probEvent_biUnion_le law c.components _).trans ?_)
      have hper_p : ∀ p ∈ c.components,
          probEvent law (fun t => a * ε / 8 < H.commonWeight p.1 *
            |(AdaptiveBatchProtocol.transcriptOut t) p.1 p.2 - H.componentZ ρ p.1 p.2|) ≤ p_comp := by
        intro p hp
        have hiI : p.1 ∈ I := by
          apply hCI c hcC
          rcases Finset.mem_biUnion.mp hp with ⟨T, hTw, hpair⟩
          rcases Finset.mem_image.mp hpair with ⟨i', hi'T, hEq⟩
          have hi_eq : p.1 = i' := (Prod.mk.inj hEq).1.symm
          rw [hi_eq]
          exact Finset.mem_biUnion.mpr ⟨T, hTw, hi'T⟩
        rw [probEvent_seqFin_coord (E := fun est : Finset (Fin (2 * n)) → ℝ =>
          a * ε / 8 < H.commonWeight p.1 * |est p.2 - H.componentZ ρ p.1 p.2|)]
        exact tournIndexProtocol_comp_fail_le hn1 H I C hε ha hp0 hp1 ρ hcC hiI hp
      calc ∑ p ∈ c.components, _ ≤ ∑ _p ∈ c.components, p_comp := Finset.sum_le_sum hper_p
        _ = (c.components.card : ℝ) * p_comp := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 32 * p_comp := mul_le_mul_of_nonneg_right (by exact_mod_cast c.card_components_le) hp0.le
    have hC2 : 2 ≤ C.card := by omega
    have hthr_pos : (0 : ℝ) < (C.card : ℝ) / 2 := by
      have : (2 : ℝ) ≤ (C.card : ℝ) := by exact_mod_cast hC2
      linarith
    have hmarkov := markov_card_filter_le law C badC hthr_pos hper_cand
    have hmarkov_simp : (C.card : ℝ) * (32 * p_comp) / ((C.card : ℝ) / 2) = 64 * p_comp := by
      have hCne : (C.card : ℝ) ≠ 0 := by positivity
      field_simp [hCne]; ring
    rw [hmarkov_simp] at hmarkov
    have hu := probEvent_union_le law (fun t => badC cstar t)
      (fun t => (C.card : ℝ) / 2 ≤ ((C.filter (fun c => badC c t)).card : ℝ))
    refine (?_ : _ ≤ probEvent law (fun t => badC cstar t ∨ (C.card : ℝ) / 2 ≤ ((C.filter (fun c => badC c t)).card : ℝ))).trans
      (by linarith only [hu, hper_cand cstar hcstar, hmarkov])
    unfold probEvent
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun t ht => ?_) (fun _ _ _ => prob_nonneg _ _)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    by_contra hgood; push Not at hgood
    rcases hgood with ⟨hstar_ok, hbad_lt_half⟩
    have hbad_lt_k : (C.filter (fun c => badC c t)).card < (C.card + 1) / 2 := by
      have hlt_real : ((C.filter (fun c => badC c t)).card : ℝ) * 2 < (C.card : ℝ) := by linarith
      have hlt_nat : (C.filter (fun c => badC c t)).card * 2 < C.card := by exact_mod_cast hlt_real
      omega
    have hex := keepTopK_approx_max C (fun c => c.estGrad H (AdaptiveBatchProtocol.transcriptOut t))
      (fun c => c.grad H ρ) (k := (C.card + 1) / 2) (by omega) hcstar (mul_pos ha hε).le
      (not_lt.mp hstar_ok) hbad_lt_k
    have hrew : 2 * (a * ε) = 2 * a * ε := by ring
    rw [hrew] at hex
    exact ht hex

/-- Multi-round tournament schedule running `r` halving rounds (`b = 0, ..., r - 1`) starting from `C₀`. -/
private noncomputable def tournRoundsProtocol {n : ℕ} (hn1 : 1 ≤ n) {isOcc : Fin n → Bool}
    (H : FermionicObjective n) (I : Finset (Fin (2 * n)))
    (C₀ : Finset (ExcitationCandidate n isOcc)) (ε δ : ℝ) :
    ℕ → AdaptiveBatchProtocol (QubitVec n) (Finset (ExcitationCandidate n isOcc)) 1
  | 0 => .halt C₀
  | r + 1 =>
      protocolBind (tournRoundsProtocol hn1 H I C₀ ε δ r) fun Ccur =>
        tournRoundProtocol hn1 H I Ccur ε ((9 / 10 : ℝ) ^ r / 40) (δ * (2 : ℝ) ^ (-(r + 9 : ℤ)))

/-- Deterministic cardinality decay across `r` tournament rounds:
    `|C_r| ≤ (|C₀| + 2^r - 1) / 2^r` and `C_r ⊆ C₀` on every transcript. -/
private lemma tournRoundsProtocol_out_spec {n : ℕ} (hn1 : 1 ≤ n) {isOcc : Fin n → Bool}
    (H : FermionicObjective n) (I : Finset (Fin (2 * n)))
    (C₀ : Finset (ExcitationCandidate n isOcc)) (hC₀ : C₀.Nonempty) (ε δ : ℝ) :
    ∀ (r : ℕ) (t : AdaptiveBatchProtocol.Transcript (tournRoundsProtocol hn1 H I C₀ ε δ r)),
      AdaptiveBatchProtocol.transcriptOut t ⊆ C₀ ∧
      (AdaptiveBatchProtocol.transcriptOut t).Nonempty ∧
      (AdaptiveBatchProtocol.transcriptOut t).card ≤ (C₀.card + 2 ^ r - 1) / 2 ^ r
  | 0, _ => by
      have hpos : 1 ≤ C₀.card := Finset.card_pos.mpr hC₀
      refine ⟨Finset.Subset.refl C₀, hC₀, ?_⟩
      change C₀.card ≤ (C₀.card + 2 ^ 0 - 1) / 2 ^ 0
      simp
  | r + 1, t => by
      have hbind : ∀ {Out₁ Out₂ : Type} (P : AdaptiveBatchProtocol (QubitVec n) Out₁ 1)
          (Q : Out₁ → AdaptiveBatchProtocol (QubitVec n) Out₂ 1)
          (Inv₁ : Out₁ → Prop) (Inv₂ : Out₂ → Prop),
          (∀ tx : AdaptiveBatchProtocol.Transcript P, Inv₁ (AdaptiveBatchProtocol.transcriptOut tx)) →
          (∀ o, Inv₁ o → ∀ ty : AdaptiveBatchProtocol.Transcript (Q o), Inv₂ (AdaptiveBatchProtocol.transcriptOut ty)) →
          ∀ tz : AdaptiveBatchProtocol.Transcript (protocolBind P Q), Inv₂ (AdaptiveBatchProtocol.transcriptOut tz) := by
        intro Out₁ Out₂ P Q Inv₁ Inv₂ hP hQ
        induction P with
        | halt out => exact hQ out (hP PUnit.unit)
        | step _ _ _ _ _ next ih =>
            rintro ⟨y, tz'⟩
            exact ih y (fun tx => hP ⟨y, tx⟩) tz'
      exact hbind (tournRoundsProtocol hn1 H I C₀ ε δ r)
        (fun Ccur => tournRoundProtocol hn1 H I Ccur ε ((9 / 10 : ℝ) ^ r / 40) (δ * (2 : ℝ) ^ (-(r + 9 : ℤ))))
        (fun Ccur => Ccur ⊆ C₀ ∧ Ccur.Nonempty ∧ Ccur.card ≤ (C₀.card + 2 ^ r - 1) / 2 ^ r)
        (fun Cnext => Cnext ⊆ C₀ ∧ Cnext.Nonempty ∧ Cnext.card ≤ (C₀.card + 2 ^ (r + 1) - 1) / 2 ^ (r + 1))
        (tournRoundsProtocol_out_spec hn1 H I C₀ hC₀ ε δ r)
        (fun Ccur ⟨hsub, hne, hcard⟩ ty => by
          obtain ⟨hsub2, hcard2⟩ := tournRoundProtocol_out_spec hn1 H I Ccur ε _ _ ty
          refine ⟨hsub2.trans hsub, ?_, ?_⟩
          · have hpos : 0 < Ccur.card := Finset.card_pos.mpr hne
            rw [← Finset.card_pos, hcard2]
            split_ifs <;> omega
          · rw [hcard2]
            have hpow_pos : 0 < 2 ^ r := Nat.pow_pos (by norm_num)
            have hdiv_step : ((C₀.card + 2 ^ r - 1) / 2 ^ r + 1) / 2 =
                (C₀.card + 2 ^ (r + 1) - 1) / 2 ^ (r + 1) := by
              have h1 : (C₀.card + 2 ^ r - 1) / 2 ^ r + 1 = (C₀.card + 2 ^ r - 1 + 2 ^ r) / 2 ^ r :=
                (Nat.add_div_right _ hpow_pos).symm
              rw [h1, Nat.div_div_eq_div_mul, pow_succ]
              congr 1; omega
            split_ifs with hc1
            · have hpos0 : 1 ≤ C₀.card := Finset.card_pos.mpr hC₀
              have hge1 : 1 ≤ (C₀.card + 2 ^ (r + 1) - 1) / 2 ^ (r + 1) := by
                rw [Nat.le_div_iff_mul_le (Nat.pow_pos (by norm_num))]; omega
              omega
            · have hle : (Ccur.card + 1) / 2 ≤ ((C₀.card + 2 ^ r - 1) / 2 ^ r + 1) / 2 :=
                Nat.div_le_div_right (by omega)
              rwa [hdiv_step] at hle) t

/-- Cumulative real copy bound across `r ≤ Nat.clog 2 C₀.card` rounds of the tournament. -/
private lemma tournRoundsProtocol_copies_le {n : ℕ} (hn1 : 1 ≤ n) {isOcc : Fin n → Bool}
    (H : FermionicObjective n) (I : Finset (Fin (2 * n)))
    (C₀ : Finset (ExcitationCandidate n isOcc)) (hC₀ : C₀.Nonempty)
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∀ (r : ℕ), r ≤ Nat.clog 2 C₀.card →
      ∀ t : AdaptiveBatchProtocol.Transcript (tournRoundsProtocol hn1 H I C₀ ε δ r),
        (AdaptiveBatchProtocol.transcriptCopies t : ℝ) ≤
          ∑ b ∈ Finset.range r,
            13000 * Real.sqrt ((n : ℝ) * (((C₀.card + 2 ^ b - 1) / 2 ^ b : ℕ) : ℝ)) *
              ((9 / 10 : ℝ) ^ b / 40) ^ (-2 : ℤ) *
              (Real.log (2 / (δ * (2 : ℝ) ^ (-(b + 9 : ℤ)))) + 1) *
              ∑ i ∈ I, (H.commonWeight i / ε) ^ 2
  | 0, _, _ => by simp [tournRoundsProtocol, AdaptiveBatchProtocol.transcriptCopies]
  | r + 1, hr, t => by
      rw [Finset.sum_range_succ]
      have hbind_inv : ∀ {Out₁ Out₂ : Type} (P : AdaptiveBatchProtocol (QubitVec n) Out₁ 1)
          (Q : Out₁ → AdaptiveBatchProtocol (QubitVec n) Out₂ 1)
          (Inv₁ : Out₁ → Prop) (R₁ R₂ : ℝ),
          (∀ tx : AdaptiveBatchProtocol.Transcript P,
            Inv₁ (AdaptiveBatchProtocol.transcriptOut tx) ∧ (AdaptiveBatchProtocol.transcriptCopies tx : ℝ) ≤ R₁) →
          (∀ o, Inv₁ o → ∀ ty : AdaptiveBatchProtocol.Transcript (Q o),
            (AdaptiveBatchProtocol.transcriptCopies ty : ℝ) ≤ R₂) →
          ∀ tz : AdaptiveBatchProtocol.Transcript (protocolBind P Q),
            (AdaptiveBatchProtocol.transcriptCopies tz : ℝ) ≤ R₁ + R₂ := by
        intro Out₁ Out₂ P Q Inv₁ R₁ R₂ hP hQ
        induction P generalizing R₁ with
        | halt out =>
            intro tz
            have h0 : (0 : ℝ) ≤ R₁ := by
              have := (hP PUnit.unit).2; simpa [AdaptiveBatchProtocol.transcriptCopies] using this
            have hq := hQ out (hP PUnit.unit).1 tz
            change (AdaptiveBatchProtocol.transcriptCopies (P := Q out) tz : ℝ) ≤ R₁ + R₂
            linarith [h0, hq]
        | step k hk m hm Λ next ih =>
            rintro ⟨y, tz'⟩
            have hsub : ∀ tx, Inv₁ (AdaptiveBatchProtocol.transcriptOut tx) ∧
                (AdaptiveBatchProtocol.transcriptCopies (P := next y) tx : ℝ) ≤ R₁ - (k : ℝ) := by
              intro tx
              have h := hP ⟨y, tx⟩
              refine ⟨h.1, ?_⟩
              have hc := h.2
              change ((k + AdaptiveBatchProtocol.transcriptCopies tx : ℕ) : ℝ) ≤ R₁ at hc
              push_cast at hc; linarith
            have hr' := ih y (R₁ - (k : ℝ)) hsub tz'
            change ((k + AdaptiveBatchProtocol.transcriptCopies (P := protocolBind (next y) Q) tz' : ℕ) : ℝ) ≤ R₁ + R₂
            push_cast; linarith
      refine hbind_inv (tournRoundsProtocol hn1 H I C₀ ε δ r)
        (fun Ccur => tournRoundProtocol hn1 H I Ccur ε ((9 / 10 : ℝ) ^ r / 40) (δ * (2 : ℝ) ^ (-(r + 9 : ℤ))))
        (fun Ccur => Ccur.card ≤ (C₀.card + 2 ^ r - 1) / 2 ^ r)
        _ _
        (fun tx => ⟨(tournRoundsProtocol_out_spec hn1 H I C₀ hC₀ ε δ r tx).2.2,
          tournRoundsProtocol_copies_le hn1 H I C₀ hC₀ hε hδ0 hδ1 r (by omega) tx⟩)
        (fun Ccur hcard ty => ?_) t
      have ha : 0 < (9 / 10 : ℝ) ^ r / 40 := by positivity
      have hp0 : 0 < δ * (2 : ℝ) ^ (-(r + 9 : ℤ)) := by positivity
      have hp1 : δ * (2 : ℝ) ^ (-(r + 9 : ℤ)) < 1 := by
        have hpow : (2 : ℝ) ^ (-(r + 9 : ℤ)) ≤ 1 := by
          rw [show -(r + 9 : ℤ) = -((r + 9 : ℕ) : ℤ) by push_cast; rfl, _root_.zpow_neg, zpow_natCast]
          exact inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
        nlinarith
      have hround := tournRoundProtocol_copies_le hn1 H I Ccur hε ha hp0 hp1 ty
      refine hround.trans ?_
      have hsq_le : Real.sqrt ((n : ℝ) * (Ccur.card : ℝ)) ≤
          Real.sqrt ((n : ℝ) * (((C₀.card + 2 ^ r - 1) / 2 ^ r : ℕ) : ℝ)) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (Nat.cast_nonneg n))
      have hlog_nn : 0 ≤ Real.log (2 / (δ * (2 : ℝ) ^ (-(r + 9 : ℤ)))) + 1 := by
        have := Real.log_nonneg (show 1 ≤ 2 / (δ * (2 : ℝ) ^ (-(r + 9 : ℤ))) by rw [one_le_div hp0]; linarith)
        linarith
      have hfac_nn : 0 ≤ ((9 / 10 : ℝ) ^ r / 40) ^ (-2 : ℤ) *
          (Real.log (2 / (δ * (2 : ℝ) ^ (-(r + 9 : ℤ)))) + 1) * ∑ i ∈ I, (H.commonWeight i / ε) ^ 2 :=
        mul_nonneg (mul_nonneg (zpow_nonneg ha.le _) hlog_nn) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have h1 := mul_le_mul_of_nonneg_left hsq_le (show (0 : ℝ) ≤ 13000 by norm_num)
      have h2 := mul_le_mul_of_nonneg_right h1 hfac_nn
      linarith [show 13000 * Real.sqrt ((n : ℝ) * (Ccur.card : ℝ)) * ((9 / 10 : ℝ) ^ r / 40) ^ (-2 : ℤ) *
          (Real.log (2 / (δ * (2 : ℝ) ^ (-(r + 9 : ℤ)))) + 1) * ∑ i ∈ I, (H.commonWeight i / ε) ^ 2 =
          (13000 * Real.sqrt ((n : ℝ) * (Ccur.card : ℝ))) * (((9 / 10 : ℝ) ^ r / 40) ^ (-2 : ℤ) *
            (Real.log (2 / (δ * (2 : ℝ) ^ (-(r + 9 : ℤ)))) + 1) * ∑ i ∈ I, (H.commonWeight i / ε) ^ 2) by ring,
        show 13000 * Real.sqrt ((n : ℝ) * (((C₀.card + 2 ^ r - 1) / 2 ^ r : ℕ) : ℝ)) *
          ((9 / 10 : ℝ) ^ r / 40) ^ (-2 : ℤ) *
          (Real.log (2 / (δ * (2 : ℝ) ^ (-(r + 9 : ℤ)))) + 1) * ∑ i ∈ I, (H.commonWeight i / ε) ^ 2 =
          (13000 * Real.sqrt ((n : ℝ) * (((C₀.card + 2 ^ r - 1) / 2 ^ r : ℕ) : ℝ))) *
            (((9 / 10 : ℝ) ^ r / 40) ^ (-2 : ℤ) *
            (Real.log (2 / (δ * (2 : ℝ) ^ (-(r + 9 : ℤ)))) + 1) * ∑ i ∈ I, (H.commonWeight i / ε) ^ 2) by ring]

/-- Geometric-series arithmetic bound for the tournament copy budget (`eq:tournament`). -/
private lemma tourn_copies_series_le {n m : ℕ} {δ : ℝ} (hn1 : 1 ≤ n) (hm : 1 ≤ m)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∑ b ∈ Finset.range (Nat.clog 2 m),
      13000 * Real.sqrt ((n : ℝ) * (((m + 2 ^ b - 1) / 2 ^ b : ℕ) : ℝ)) *
        ((9 / 10 : ℝ) ^ b / 40) ^ (-2 : ℤ) *
        (Real.log (2 / (δ * (2 : ℝ) ^ (-(b + 9 : ℤ)))) + 1) ≤
      2 * 10 ^ 11 * Real.sqrt ((n : ℝ) * (m : ℝ)) * paperLog (1 / δ) := by
  have hln2 : Real.log 2 ≤ 7 / 10 := log_two_le_seven_tenths
  have hpl_ge1 : 1 ≤ paperLog (1 / δ) := paperLog_ge_one (1 / δ)
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hratio_le : (100 / 81 : ℝ) / Real.sqrt 2 ≤ 9 / 10 := by
    rw [div_le_iff₀ hsq2_pos]
    have hsq : ((100 / 81 : ℝ)) ^ 2 ≤ ((9 / 10 : ℝ) * Real.sqrt 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt zero_le_two]; norm_num
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 9 / 10 by norm_num) hsq2_pos.le]
  have hterm : ∀ b ∈ Finset.range (Nat.clog 2 m),
      13000 * Real.sqrt ((n : ℝ) * (((m + 2 ^ b - 1) / 2 ^ b : ℕ) : ℝ)) *
        ((9 / 10 : ℝ) ^ b / 40) ^ (-2 : ℤ) *
        (Real.log (2 / (δ * (2 : ℝ) ^ (-(b + 9 : ℤ)))) + 1) ≤
      10 ^ 9 * Real.sqrt ((n : ℝ) * (m : ℝ)) * paperLog (1 / δ) *
        ((9 / 10 : ℝ) ^ b + (b : ℝ) * (9 / 10 : ℝ) ^ b) := by
    intro b hb
    have hb_lt : b < Nat.clog 2 m := Finset.mem_range.mp hb
    have h2b_lt : 2 ^ b < m := (Nat.lt_clog_iff_pow_lt (by norm_num : 1 < 2)).mp hb_lt
    have hmb_le : (((m + 2 ^ b - 1) / 2 ^ b : ℕ) : ℝ) ≤ 2 * (m : ℝ) / (2 : ℝ) ^ b := by
      have hdiv : ((m + 2 ^ b - 1) / 2 ^ b : ℕ) * 2 ^ b ≤ m + 2 ^ b - 1 := Nat.div_mul_le_self _ _
      have hcast : (((m + 2 ^ b - 1) / 2 ^ b : ℕ) : ℝ) * (2 : ℝ) ^ b ≤ 2 * (m : ℝ) := by
        have hnat : ((m + 2 ^ b - 1) / 2 ^ b) * 2 ^ b ≤ 2 * m := by omega
        exact_mod_cast hnat
      rwa [le_div_iff₀ (pow_pos zero_lt_two b)]
    have hsq_mb : Real.sqrt ((n : ℝ) * (((m + 2 ^ b - 1) / 2 ^ b : ℕ) : ℝ)) ≤
        2 * Real.sqrt ((n : ℝ) * (m : ℝ)) * (1 / Real.sqrt 2) ^ b := by
      have hprod : (n : ℝ) * (((m + 2 ^ b - 1) / 2 ^ b : ℕ) : ℝ) ≤
          2 * ((n : ℝ) * (m : ℝ)) / (2 : ℝ) ^ b := by
        have h := mul_le_mul_of_nonneg_left hmb_le (Nat.cast_nonneg (α := ℝ) n)
        linarith [show (n : ℝ) * (2 * (m : ℝ) / (2 : ℝ) ^ b) = 2 * ((n : ℝ) * (m : ℝ)) / (2 : ℝ) ^ b by ring]
      calc Real.sqrt ((n : ℝ) * (((m + 2 ^ b - 1) / 2 ^ b : ℕ) : ℝ))
          ≤ Real.sqrt (2 * ((n : ℝ) * (m : ℝ)) / (2 : ℝ) ^ b) := Real.sqrt_le_sqrt hprod
        _ = Real.sqrt 2 * Real.sqrt ((n : ℝ) * (m : ℝ)) / Real.sqrt ((2 : ℝ) ^ b) := by
            rw [Real.sqrt_div (by positivity), Real.sqrt_mul zero_le_two]
        _ = Real.sqrt 2 * Real.sqrt ((n : ℝ) * (m : ℝ)) * (1 / Real.sqrt 2) ^ b := by
            have hsq_pow : ∀ k : ℕ, Real.sqrt ((2 : ℝ) ^ k) = (Real.sqrt 2) ^ k := fun k => by
              induction k with
              | zero => simp
              | succ k ih => rw [pow_succ, pow_succ, Real.sqrt_mul (by positivity), ih]
            rw [hsq_pow b, one_div, inv_pow, div_eq_mul_inv]
        _ ≤ 2 * Real.sqrt ((n : ℝ) * (m : ℝ)) * (1 / Real.sqrt 2) ^ b := by
            have hsq2_le2 : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sq_sqrt zero_le_two]
            have hnn : 0 ≤ Real.sqrt ((n : ℝ) * (m : ℝ)) * (1 / Real.sqrt 2) ^ b := by positivity
            nlinarith
    have ha_eq : ((9 / 10 : ℝ) ^ b / 40) ^ (-2 : ℤ) = 1600 * (100 / 81 : ℝ) ^ b := by
      rw [_root_.zpow_neg, zpow_ofNat, div_pow, inv_div, ← pow_mul, mul_comm b 2, pow_mul,
        div_eq_mul_inv, ← inv_pow]
      norm_num
    have hpow_le : (1 / Real.sqrt 2) ^ b * (100 / 81 : ℝ) ^ b ≤ (9 / 10 : ℝ) ^ b := by
      rw [← mul_pow]
      have heq : (1 / Real.sqrt 2) * (100 / 81 : ℝ) = (100 / 81 : ℝ) / Real.sqrt 2 := by ring
      rw [heq]
      exact pow_le_pow_left₀ (by positivity) hratio_le b
    have hlog_le : Real.log (2 / (δ * (2 : ℝ) ^ (-(b + 9 : ℤ)))) + 1 ≤
        10 * paperLog (1 / δ) + (b : ℝ) := by
      have hrew : 2 / (δ * (2 : ℝ) ^ (-(b + 9 : ℤ))) = (2 : ℝ) ^ (b + 10) * (1 / δ) := by
        rw [show -(b + 9 : ℤ) = -((b + 9 : ℕ) : ℤ) by push_cast; rfl, _root_.zpow_neg, zpow_natCast]
        have h1 : (2 : ℝ) ^ (b + 10) = 2 * (2 : ℝ) ^ (b + 9) := by rw [pow_succ]; ring
        rw [h1]; field_simp [hδ0.ne']
      rw [hrew, Real.log_mul (by positivity) (by positivity), Real.log_pow]
      have h1 : Real.log (1 / δ) ≤ paperLog (1 / δ) := by
        have := log_le_paperLog_mul_log_two (x := 1 / δ)
        nlinarith [paperLog_pos (1 / δ)]
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) b]
    have hlog_le2 : Real.log (2 / (δ * (2 : ℝ) ^ (-(b + 9 : ℤ)))) + 1 ≤
        10 * paperLog (1 / δ) * (1 + (b : ℝ)) := by
      have h1 : (b : ℝ) ≤ 10 * paperLog (1 / δ) * (b : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) b]
      linarith
    have hlog_nn : 0 ≤ Real.log (2 / (δ * (2 : ℝ) ^ (-(b + 9 : ℤ)))) + 1 := by
      have hge1 : 1 ≤ 2 / (δ * (2 : ℝ) ^ (-(b + 9 : ℤ))) := by
        rw [one_le_div (by positivity)]
        have hpow : (2 : ℝ) ^ (-(b + 9 : ℤ)) ≤ 1 := by
          rw [show -(b + 9 : ℤ) = -((b + 9 : ℕ) : ℤ) by push_cast; rfl, _root_.zpow_neg, zpow_natCast]
          exact inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
        nlinarith
      linarith [Real.log_nonneg hge1]
    rw [ha_eq]
    calc 13000 * Real.sqrt ((n : ℝ) * (((m + 2 ^ b - 1) / 2 ^ b : ℕ) : ℝ)) *
            (1600 * (100 / 81 : ℝ) ^ b) * (Real.log (2 / (δ * (2 : ℝ) ^ (-(b + 9 : ℤ)))) + 1)
        ≤ 13000 * (2 * Real.sqrt ((n : ℝ) * (m : ℝ)) * (1 / Real.sqrt 2) ^ b) *
            (1600 * (100 / 81 : ℝ) ^ b) * (10 * paperLog (1 / δ) * (1 + (b : ℝ))) := by
          apply mul_le_mul _ hlog_le2 hlog_nn (by positivity)
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left hsq_mb (by norm_num)
      _ = (416000000 * Real.sqrt ((n : ℝ) * (m : ℝ)) * paperLog (1 / δ) * (1 + (b : ℝ))) *
            ((1 / Real.sqrt 2) ^ b * (100 / 81 : ℝ) ^ b) := by ring
      _ ≤ (416000000 * Real.sqrt ((n : ℝ) * (m : ℝ)) * paperLog (1 / δ) * (1 + (b : ℝ))) *
            (9 / 10 : ℝ) ^ b :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ ≤ 10 ^ 9 * Real.sqrt ((n : ℝ) * (m : ℝ)) * paperLog (1 / δ) *
            ((9 / 10 : ℝ) ^ b + (b : ℝ) * (9 / 10 : ℝ) ^ b) := by
          have hnn : 0 ≤ Real.sqrt ((n : ℝ) * (m : ℝ)) * paperLog (1 / δ) *
              ((9 / 10 : ℝ) ^ b + (b : ℝ) * (9 / 10 : ℝ) ^ b) := by positivity
          linarith [show (416000000 * Real.sqrt ((n : ℝ) * (m : ℝ)) * paperLog (1 / δ) * (1 + (b : ℝ))) *
                (9 / 10 : ℝ) ^ b =
              416000000 * (Real.sqrt ((n : ℝ) * (m : ℝ)) * paperLog (1 / δ) *
                ((9 / 10 : ℝ) ^ b + (b : ℝ) * (9 / 10 : ℝ) ^ b)) by ring,
            show (10 : ℝ) ^ 9 * Real.sqrt ((n : ℝ) * (m : ℝ)) * paperLog (1 / δ) *
                ((9 / 10 : ℝ) ^ b + (b : ℝ) * (9 / 10 : ℝ) ^ b) =
              1000000000 * (Real.sqrt ((n : ℝ) * (m : ℝ)) * paperLog (1 / δ) *
                ((9 / 10 : ℝ) ^ b + (b : ℝ) * (9 / 10 : ℝ) ^ b)) by ring]
  calc ∑ b ∈ Finset.range (Nat.clog 2 m), _
      ≤ ∑ b ∈ Finset.range (Nat.clog 2 m),
          10 ^ 9 * Real.sqrt ((n : ℝ) * (m : ℝ)) * paperLog (1 / δ) *
            ((9 / 10 : ℝ) ^ b + (b : ℝ) * (9 / 10 : ℝ) ^ b) := Finset.sum_le_sum hterm
    _ = 10 ^ 9 * Real.sqrt ((n : ℝ) * (m : ℝ)) * paperLog (1 / δ) *
          (∑ b ∈ Finset.range (Nat.clog 2 m), (9 / 10 : ℝ) ^ b +
           ∑ b ∈ Finset.range (Nat.clog 2 m), (b : ℝ) * (9 / 10 : ℝ) ^ b) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ 10 ^ 9 * Real.sqrt ((n : ℝ) * (m : ℝ)) * paperLog (1 / δ) * (10 + 100) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have h1 := geom_sum_le_inv_sub (r := (9 / 10 : ℝ)) (by norm_num) (by norm_num) (Nat.clog 2 m)
          have h2 := weighted_geom_sum_le_inv_sub_sq (r := (9 / 10 : ℝ)) (by norm_num) (by norm_num) (Nat.clog 2 m)
          norm_num at h1 h2
          linarith
    _ ≤ 2 * 10 ^ 11 * Real.sqrt ((n : ℝ) * (m : ℝ)) * paperLog (1 / δ) := by
          have hnn : 0 ≤ Real.sqrt ((n : ℝ) * (m : ℝ)) * paperLog (1 / δ) := by positivity
          linarith [show 10 ^ 9 * Real.sqrt ((n : ℝ) * (m : ℝ)) * paperLog (1 / δ) * (10 + 100) =
              (110 * 10 ^ 9 : ℝ) * (Real.sqrt ((n : ℝ) * (m : ℝ)) * paperLog (1 / δ)) by ring,
            show 2 * (10 : ℝ) ^ 11 * Real.sqrt ((n : ℝ) * (m : ℝ)) * paperLog (1 / δ) =
              (200 * 10 ^ 9 : ℝ) * (Real.sqrt ((n : ℝ) * (m : ℝ)) * paperLog (1 / δ)) by ring]

/-- Multi-round tournament failure bound by induction on `r`. -/
private lemma tournRoundsProtocol_fail_le {n : ℕ} (hn1 : 1 ≤ n) {isOcc : Fin n → Bool}
    (H : FermionicObjective n) (I : Finset (Fin (2 * n)))
    (C₀ : Finset (ExcitationCandidate n isOcc)) (hC₀ : C₀.Nonempty)
    (hCI : ∀ c ∈ C₀, c.majoranaIndices ⊆ I)
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (ρ : MState (QubitVec n)) {copt : ExcitationCandidate n isOcc} (hcopt : copt ∈ C₀) :
    ∀ r : ℕ,
      probEvent (AdaptiveBatchProtocol.transcriptLaw (tournRoundsProtocol hn1 H I C₀ ε δ r)
          (AdaptiveBatchProtocol.iidSupply ρ))
        (fun t => ¬ ∃ c' ∈ AdaptiveBatchProtocol.transcriptOut t,
          |copt.grad H ρ| ≤ |c'.grad H ρ| + ∑ b ∈ Finset.range r, 2 * ((9 / 10 : ℝ) ^ b / 40) * ε) ≤
        ∑ b ∈ Finset.range r, (3 / 16 : ℝ) * δ * (1 / 2 : ℝ) ^ b
  | 0 => by
      rw [probEvent_protocol_eq (show tournRoundsProtocol hn1 H I C₀ ε δ 0 = .halt C₀ from rfl) _
            (fun C' : Finset (ExcitationCandidate n isOcc) =>
              ¬ ∃ c' ∈ C', |copt.grad H ρ| ≤ |c'.grad H ρ| + ∑ b ∈ Finset.range 0, 2 * ((9 / 10 : ℝ) ^ b / 40) * ε),
          probEvent_halt (E := fun C' : Finset (ExcitationCandidate n isOcc) =>
              ¬ ∃ c' ∈ C', |copt.grad H ρ| ≤ |c'.grad H ρ| + ∑ b ∈ Finset.range 0, 2 * ((9 / 10 : ℝ) ^ b / 40) * ε)]
      simp only [Finset.range_zero, Finset.sum_empty, add_zero]
      have hex : ∃ c' ∈ C₀, |copt.grad H ρ| ≤ |c'.grad H ρ| := ⟨copt, hcopt, le_rfl⟩
      simp [hex]
  | r + 1 => by
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      set loss_r := ∑ b ∈ Finset.range r, 2 * ((9 / 10 : ℝ) ^ b / 40) * ε
      set step_r := 2 * ((9 / 10 : ℝ) ^ r / 40) * ε
      rw [probEvent_protocol_eq
            (show tournRoundsProtocol hn1 H I C₀ ε δ (r + 1) =
              protocolBind (tournRoundsProtocol hn1 H I C₀ ε δ r) fun Ccur =>
                tournRoundProtocol hn1 H I Ccur ε ((9 / 10 : ℝ) ^ r / 40) (δ * (2 : ℝ) ^ (-(r + 9 : ℤ))) from rfl)
            _ (fun C' : Finset (ExcitationCandidate n isOcc) =>
              ¬ ∃ c' ∈ C', |copt.grad H ρ| ≤ |c'.grad H ρ| + (loss_r + step_r)),
          probEvent_protocolBind (E := fun C' : Finset (ExcitationCandidate n isOcc) =>
              ¬ ∃ c' ∈ C', |copt.grad H ρ| ≤ |c'.grad H ρ| + (loss_r + step_r))]
      have hstep : ∀ t₁ : AdaptiveBatchProtocol.Transcript (tournRoundsProtocol hn1 H I C₀ ε δ r),
          probEvent (AdaptiveBatchProtocol.transcriptLaw
              (tournRoundProtocol hn1 H I (AdaptiveBatchProtocol.transcriptOut t₁) ε
                ((9 / 10 : ℝ) ^ r / 40) (δ * (2 : ℝ) ^ (-(r + 9 : ℤ))))
              (AdaptiveBatchProtocol.iidSupply ρ))
            (fun t₂ => ¬ ∃ c' ∈ AdaptiveBatchProtocol.transcriptOut t₂,
              |copt.grad H ρ| ≤ |c'.grad H ρ| + (loss_r + step_r)) ≤
            (if ¬ ∃ c₁ ∈ AdaptiveBatchProtocol.transcriptOut t₁, |copt.grad H ρ| ≤ |c₁.grad H ρ| + loss_r
              then (1 : ℝ) else 0) + (3 / 16 : ℝ) * δ * (1 / 2 : ℝ) ^ r := by
        intro t₁
        by_cases hbad1 : ¬ ∃ c₁ ∈ AdaptiveBatchProtocol.transcriptOut t₁, |copt.grad H ρ| ≤ |c₁.grad H ρ| + loss_r
        · rw [ite_eq_left hbad1]
          have hnn : 0 ≤ (3 / 16 : ℝ) * δ * (1 / 2 : ℝ) ^ r := by positivity
          have hle1 : probEvent (AdaptiveBatchProtocol.transcriptLaw
              (tournRoundProtocol hn1 H I (AdaptiveBatchProtocol.transcriptOut t₁) ε
                ((9 / 10 : ℝ) ^ r / 40) (δ * (2 : ℝ) ^ (-(r + 9 : ℤ))))
              (AdaptiveBatchProtocol.iidSupply ρ))
              (fun t₂ => ¬ ∃ c' ∈ AdaptiveBatchProtocol.transcriptOut t₂,
                |copt.grad H ρ| ≤ |c'.grad H ρ| + (loss_r + step_r)) ≤ 1 := probEvent_le_one _ _
          linarith only [hle1, hnn]
        · rw [ite_eq_right hbad1, zero_add]
          push Not at hbad1
          rcases hbad1 with ⟨c₁, hc₁_mem, hc₁_le⟩
          have hCcur_sub : AdaptiveBatchProtocol.transcriptOut t₁ ⊆ C₀ :=
            (tournRoundsProtocol_out_spec hn1 H I C₀ hC₀ ε δ r t₁).1
          have ha : 0 < (9 / 10 : ℝ) ^ r / 40 := by positivity
          have hp0 : 0 < δ * (2 : ℝ) ^ (-(r + 9 : ℤ)) := by positivity
          have hp1 : δ * (2 : ℝ) ^ (-(r + 9 : ℤ)) < 1 := by
            have hpow : (2 : ℝ) ^ (-(r + 9 : ℤ)) ≤ 1 := by
              rw [show -(r + 9 : ℤ) = -((r + 9 : ℕ) : ℤ) by push_cast; rfl, _root_.zpow_neg, zpow_natCast]
              exact inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
            nlinarith
          have hmono := probEvent_mono
            (AdaptiveBatchProtocol.transcriptLaw
              (tournRoundProtocol hn1 H I (AdaptiveBatchProtocol.transcriptOut t₁) ε
                ((9 / 10 : ℝ) ^ r / 40) (δ * (2 : ℝ) ^ (-(r + 9 : ℤ))))
              (AdaptiveBatchProtocol.iidSupply ρ))
            (E := fun t₂ => ¬ ∃ c' ∈ AdaptiveBatchProtocol.transcriptOut t₂,
              |copt.grad H ρ| ≤ |c'.grad H ρ| + (loss_r + step_r))
            (F := fun t₂ => ¬ ∃ c' ∈ AdaptiveBatchProtocol.transcriptOut t₂,
              |c₁.grad H ρ| ≤ |c'.grad H ρ| + step_r)
            (fun t₂ ht₂ hex => ht₂ (by rcases hex with ⟨c', hc', hle'⟩; exact ⟨c', hc', by linarith⟩))
          have hr_fail := tournRoundProtocol_fail_le hn1 H I (AdaptiveBatchProtocol.transcriptOut t₁)
            (fun c hc => hCI c (hCcur_sub hc)) hε ha hp0 hp1 ρ hc₁_mem
          have hconst : 96 * (δ * (2 : ℝ) ^ (-(r + 9 : ℤ))) = (3 / 16 : ℝ) * δ * (1 / 2 : ℝ) ^ r := by
            rw [show -(r + 9 : ℤ) = -((r + 9 : ℕ) : ℤ) by push_cast; rfl, _root_.zpow_neg, zpow_natCast,
              pow_add, one_div, inv_pow]; norm_num; ring
          exact (hmono.trans hr_fail).trans (le_of_eq hconst)
      have h1 := probExpect_mono (AdaptiveBatchProtocol.transcriptLaw (tournRoundsProtocol hn1 H I C₀ ε δ r)
          (AdaptiveBatchProtocol.iidSupply ρ)) hstep
      rw [probExpect_add, probExpect_const, ← probEvent_eq_expect] at h1
      linarith only [h1, tournRoundsProtocol_fail_le hn1 H I C₀ hC₀ hCI hε hδ0 hδ1 ρ hcopt r]

/-- **Median-elimination tournament (`eq:tournament`, `app_selection.tex:34–60`):**
    Given any nonempty subset `C₀` of occupied-to-virtual excitations whose Majorana indices lie in `I`,
    finds a candidate `c_out ∈ C₀` with `|c.grad H ρ| ≤ |c_out.grad H ρ| + ε / 2` for all `c ∈ C₀`
    with probability at least `1 - δ`, using at most
    `O(√(n * |C₀|) * paperLog(1 / δ) * ∑_{i ∈ I} (u_i / ε)^2)` single copies (`B = 1`). -/
theorem median_elimination_tournament {n : ℕ} (hn1 : 1 ≤ n) {isOcc : Fin n → Bool}
    (H : FermionicObjective n) (I : Finset (Fin (2 * n)))
    (C₀ : Finset (ExcitationCandidate n isOcc)) (hC₀ : C₀.Nonempty)
    (hCI : ∀ c ∈ C₀, c.majoranaIndices ⊆ I)
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ (N : ℕ) (P : AdaptiveBatchProtocol (QubitVec n) (ExcitationCandidate n isOcc) 1),
      (N : ℝ) ≤ 4 * 10 ^ 11 * Real.sqrt ((n : ℝ) * (C₀.card : ℝ)) * paperLog (1 / δ) *
        (∑ i ∈ I, (H.commonWeight i / ε) ^ 2) ∧
      (∀ t : AdaptiveBatchProtocol.Transcript P, AdaptiveBatchProtocol.transcriptCopies t ≤ N) ∧
      ∀ ρ : MState (QubitVec n),
        probEvent (AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => AdaptiveBatchProtocol.transcriptOut t ∈ C₀ ∧
            ∀ c ∈ C₀, |c.grad H ρ| ≤ |(AdaptiveBatchProtocol.transcriptOut t).grad H ρ| + ε / 2) ≥ 1 - δ := by
  classical
  let c₀ : ExcitationCandidate n isOcc := Classical.choose hC₀
  have hc₀ : c₀ ∈ C₀ := Classical.choose_spec hC₀
  by_cases htriv : ∀ i ∈ I, H.commonWeight i / ε ≤ 1 / 16
  · refine ⟨0, .halt c₀, ?_, fun _ => le_rfl, fun ρ => ?_⟩
    · rw [Nat.cast_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
        (paperLog_pos _).le) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    · rw [ge_iff_le]
      have hdet : ∀ c ∈ C₀, |c.grad H ρ| ≤ |c₀.grad H ρ| + ε / 2 := by
        intro c hcC
        have hc_le : |c.grad H ρ| ≤ ε / 2 := by
          have herr := c.estGrad_error_le H ρ (fun _ _ => 0) (τ := ε / 2) (by linarith) fun p hp => by
            rw [zero_sub, abs_neg]
            have hiI : p.1 ∈ I := by
              apply hCI c hcC
              rcases Finset.mem_biUnion.mp hp with ⟨T, hTw, hpair⟩
              rcases Finset.mem_image.mp hpair with ⟨i', hi'T, hEq⟩
              rw [(Prod.mk.inj hEq).1.symm]
              exact Finset.mem_biUnion.mpr ⟨T, hTw, hi'T⟩
            have hz1 : |H.componentZ ρ p.1 p.2| ≤ 1 := by
              have h1 := H.componentZ_anticomm_sum_sq_le_one ρ p.1 {p.2}
                (fun _ h1 _ h2 hne => False.elim (hne ((Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm)))
              simp only [Finset.sum_singleton] at h1
              have hsq : |H.componentZ ρ p.1 p.2| ^ 2 ≤ 1 ^ 2 := by rw [sq_abs]; linarith
              nlinarith [abs_nonneg (H.componentZ ρ p.1 p.2)]
            have hu_le : H.commonWeight p.1 ≤ ε / 16 := by
              have := (div_le_iff₀ hε).mp (htriv p.1 hiI); linarith
            calc H.commonWeight p.1 * |H.componentZ ρ p.1 p.2|
                ≤ H.commonWeight p.1 * 1 := mul_le_mul_of_nonneg_left hz1 (H.commonWeight_nonneg p.1)
              _ ≤ (ε / 2) / 8 := by linarith
          have h0 : c.estGrad H (fun _ _ => 0) = 0 := by simp [ExcitationCandidate.estGrad]
          rw [h0, zero_sub, abs_neg] at herr
          exact herr
        linarith [abs_nonneg (c₀.grad H ρ)]
      rw [probEvent_halt (E := fun out : ExcitationCandidate n isOcc =>
          out ∈ C₀ ∧ ∀ c ∈ C₀, |c.grad H ρ| ≤ |out.grad H ρ| + ε / 2)]
      have hgood : c₀ ∈ C₀ ∧ ∀ c ∈ C₀, |c.grad H ρ| ≤ |c₀.grad H ρ| + ε / 2 := ⟨hc₀, hdet⟩
      rw [ite_eq_left hgood]; linarith only [hδ0]
  · push Not at htriv
    rcases htriv with ⟨i_big, hi_big_I, hi_big_gt⟩
    let R := Nat.clog 2 C₀.card
    let pickElem : Finset (ExcitationCandidate n isOcc) → ExcitationCandidate n isOcc := fun S =>
      if h : S.Nonempty then Classical.choose h else c₀
    let Ptourn : AdaptiveBatchProtocol (QubitVec n) (ExcitationCandidate n isOcc) 1 :=
      protocolMap pickElem (tournRoundsProtocol hn1 H I C₀ ε δ R)
    let Rbound : ℝ := 4 * 10 ^ 11 * Real.sqrt ((n : ℝ) * (C₀.card : ℝ)) * paperLog (1 / δ) *
      (∑ i ∈ I, (H.commonWeight i / ε) ^ 2)
    have hsum_ge : (1 / 256 : ℝ) ≤ ∑ i ∈ I, (H.commonWeight i / ε) ^ 2 := by
      have h1 : (1 / 256 : ℝ) ≤ (H.commonWeight i_big / ε) ^ 2 := by nlinarith
      exact h1.trans (Finset.single_le_sum (f := fun i => (H.commonWeight i / ε) ^ 2)
        (fun _ _ => sq_nonneg _) hi_big_I)
    have hC₀_pos : 1 ≤ C₀.card := Finset.card_pos.mpr hC₀
    have hseries := tourn_copies_series_le hn1 hC₀_pos hδ0 hδ1
    have hRbound_ge1 : (1 : ℝ) ≤ 2 * 10 ^ 11 * Real.sqrt ((n : ℝ) * (C₀.card : ℝ)) * paperLog (1 / δ) *
        (∑ i ∈ I, (H.commonWeight i / ε) ^ 2) := by
      have hsq : (1 : ℝ) ≤ Real.sqrt ((n : ℝ) * (C₀.card : ℝ)) := by
        rw [← Real.sqrt_one]
        apply Real.sqrt_le_sqrt
        have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
        have h2 : (1 : ℝ) ≤ C₀.card := by exact_mod_cast hC₀_pos
        nlinarith
      have hpl : (1 : ℝ) ≤ paperLog (1 / δ) := paperLog_ge_one _
      have hm1 := mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 2 * 10 ^ 11)
      have hm2 := mul_le_mul hm1 hpl (by norm_num) (by positivity)
      have hm3 := mul_le_mul hm2 hsum_ge (by norm_num) (mul_nonneg (by positivity) (by linarith))
      linarith only [hm3]
    let N : ℕ := Nat.floor Rbound
    have hN_le : (N : ℝ) ≤ Rbound := Nat.floor_le (by linarith)
    refine ⟨N, Ptourn, hN_le, ?_, ?_⟩
    · intro t
      have htr := transcriptCopies_map_real_le pickElem (tournRoundsProtocol hn1 H I C₀ ε δ R)
        (tournRoundsProtocol_copies_le hn1 H I C₀ hC₀ hε hδ0 hδ1 R le_rfl) t
      have hpull : ∑ b ∈ Finset.range R,
            13000 * Real.sqrt ((n : ℝ) * (((C₀.card + 2 ^ b - 1) / 2 ^ b : ℕ) : ℝ)) *
              ((9 / 10 : ℝ) ^ b / 40) ^ (-2 : ℤ) *
              (Real.log (2 / (δ * (2 : ℝ) ^ (-(b + 9 : ℤ)))) + 1) *
              ∑ i ∈ I, (H.commonWeight i / ε) ^ 2 ≤
          (2 * 10 ^ 11 * Real.sqrt ((n : ℝ) * (C₀.card : ℝ)) * paperLog (1 / δ)) *
            ∑ i ∈ I, (H.commonWeight i / ε) ^ 2 := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right hseries (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hle_R : (AdaptiveBatchProtocol.transcriptCopies t : ℝ) ≤ Rbound - 1 := by
        dsimp only [Rbound]
        linarith only [htr, hpull, hRbound_ge1]
      have hle_fl : (AdaptiveBatchProtocol.transcriptCopies t : ℝ) ≤ (N : ℝ) := by
        have hlt := Nat.lt_floor_add_one Rbound
        linarith only [hle_R, hlt]
      exact_mod_cast hle_fl
    · intro ρ
      rw [ge_iff_le]
      obtain ⟨copt, hcopt_mem, hcopt_max⟩ :=
        Finset.exists_max_image C₀ (fun c => |c.grad H ρ|) hC₀
      have hcompl : 1 - probEvent (AdaptiveBatchProtocol.transcriptLaw Ptourn (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => AdaptiveBatchProtocol.transcriptOut t ∈ C₀ ∧
            ∀ c ∈ C₀, |c.grad H ρ| ≤ |(AdaptiveBatchProtocol.transcriptOut t).grad H ρ| + ε / 2) =
          probEvent (AdaptiveBatchProtocol.transcriptLaw Ptourn (AdaptiveBatchProtocol.iidSupply ρ))
            (fun t => ¬ (AdaptiveBatchProtocol.transcriptOut t ∈ C₀ ∧
              ∀ c ∈ C₀, |c.grad H ρ| ≤ |(AdaptiveBatchProtocol.transcriptOut t).grad H ρ| + ε / 2)) :=
        (probEvent_compl _ _).symm
      suffices hfail : probEvent (AdaptiveBatchProtocol.transcriptLaw Ptourn (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => ¬ (AdaptiveBatchProtocol.transcriptOut t ∈ C₀ ∧
            ∀ c ∈ C₀, |c.grad H ρ| ≤ |(AdaptiveBatchProtocol.transcriptOut t).grad H ρ| + ε / 2)) ≤ δ by
        linarith only [hcompl, hfail]
      rw [probEvent_protocolMap (E := fun out : ExcitationCandidate n isOcc =>
          ¬ (out ∈ C₀ ∧ ∀ c ∈ C₀, |c.grad H ρ| ≤ |out.grad H ρ| + ε / 2))]
      have hloss_le : ∑ b ∈ Finset.range R, 2 * ((9 / 10 : ℝ) ^ b / 40) * ε ≤ ε / 2 := by
        have hpull : ∑ b ∈ Finset.range R, 2 * ((9 / 10 : ℝ) ^ b / 40) * ε =
            (ε / 20) * ∑ b ∈ Finset.range R, (9 / 10 : ℝ) ^ b := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
        rw [hpull]
        have hg := geom_sum_le_inv_sub (r := (9 / 10 : ℝ)) (by norm_num) (by norm_num) R
        norm_num at hg
        linarith [mul_le_mul_of_nonneg_left hg (div_nonneg hε.le (by norm_num : (0 : ℝ) ≤ 20))]
      have hmono : probEvent (AdaptiveBatchProtocol.transcriptLaw (tournRoundsProtocol hn1 H I C₀ ε δ R)
            (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => ¬ (pickElem (AdaptiveBatchProtocol.transcriptOut t) ∈ C₀ ∧
            ∀ c ∈ C₀, |c.grad H ρ| ≤ |(pickElem (AdaptiveBatchProtocol.transcriptOut t)).grad H ρ| + ε / 2)) ≤
          probEvent (AdaptiveBatchProtocol.transcriptLaw (tournRoundsProtocol hn1 H I C₀ ε δ R)
            (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => ¬ ∃ c' ∈ AdaptiveBatchProtocol.transcriptOut t,
            |copt.grad H ρ| ≤ |c'.grad H ρ| + ∑ b ∈ Finset.range R, 2 * ((9 / 10 : ℝ) ^ b / 40) * ε) := by
        apply probEvent_mono
        intro t hbad hex
        apply hbad
        obtain ⟨hsub, hne, hcard_le⟩ := tournRoundsProtocol_out_spec hn1 H I C₀ hC₀ ε δ R t
        have h2R : C₀.card ≤ 2 ^ R := Nat.le_pow_clog (by norm_num : 1 < 2) C₀.card
        have hcard1 : (AdaptiveBatchProtocol.transcriptOut t).card = 1 := by
          have hpos : 1 ≤ (AdaptiveBatchProtocol.transcriptOut t).card := Finset.card_pos.mpr hne
          have hle1 : (C₀.card + 2 ^ R - 1) / 2 ^ R ≤ 1 := by
            rw [Nat.div_le_iff_le_mul_add_pred (Nat.pow_pos (by norm_num))]; omega
          omega
        rcases Finset.card_eq_one.mp hcard1 with ⟨c_uniq, hc_uniq⟩
        have hpick_mem : pickElem (AdaptiveBatchProtocol.transcriptOut t) ∈ AdaptiveBatchProtocol.transcriptOut t := by
          simp only [pickElem, hne, ↓reduceDIte]; exact Classical.choose_spec hne
        have hpick_eq : pickElem (AdaptiveBatchProtocol.transcriptOut t) = c_uniq :=
          Finset.mem_singleton.mp (hc_uniq.subset hpick_mem)
        rcases hex with ⟨c', hc'_mem, hle'⟩
        have hc'_eq : c' = c_uniq := Finset.mem_singleton.mp (hc_uniq.subset hc'_mem)
        refine ⟨hsub hpick_mem, fun c hcC => ?_⟩
        rw [hpick_eq, ← hc'_eq]
        linarith only [hcopt_max c hcC, hle', hloss_le]
      refine hmono.trans ((tournRoundsProtocol_fail_le hn1 H I C₀ hC₀ hCI hε hδ0 hδ1 ρ hcopt_mem R).trans ?_)
      have hpull : ∑ b ∈ Finset.range R, (3 / 16 : ℝ) * δ * (1 / 2 : ℝ) ^ b =
          ((3 / 16 : ℝ) * δ) * ∑ b ∈ Finset.range R, (1 / 2 : ℝ) ^ b :=
        (Finset.mul_sum _ _ _).symm
      rw [hpull]
      have hg := geom_sum_half_le R
      nlinarith

/-! ### 5.4 Single-Copy Selection Upper Bound (`pool_selection_single_ub`, `eq:choose-bounds`) -/

/-- **Single-copy selection upper bound (`app_selection.tex:62–74`, `eq:choose-bounds`):**
    For any even ≤2-body fermionic objective `H` (`λ_H > 0`, `n ≥ 2`, `L = λ_H / ε ≥ 1`, `0 < δ < 1`)
    and any nonempty occupied-to-virtual excitation pool (`isOcc`), constructs a genuine single-copy
    adaptive protocol (`B = 1`) using `O(n^2 * L^2 * paperLog(1 / δ))` copies that outputs a gate
    whose gradient magnitude is within `ε` of the global maximum with probability at least `1 - δ`. -/
theorem pool_selection_single_ub {n : ℕ} (hn : 2 ≤ n) {isOcc : Fin n → Bool}
    (hne : (Finset.univ : Finset (ExcitationCandidate n isOcc)).Nonempty)
    (H : FermionicObjective n) (hlam : 0 < H.lambdaH)
    {ε δ : ℝ} (hε : 0 < ε) (hL : 1 ≤ H.lambdaH / ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let L := H.lambdaH / ε
    ∃ (N : ℕ) (P : AdaptiveBatchProtocol (QubitVec n) (ExcitationCandidate n isOcc) 1),
      (N : ℝ) ≤ 10 ^ 14 * (n : ℝ) ^ 2 * L ^ 2 * paperLog (1 / δ) ∧
      (∀ t : AdaptiveBatchProtocol.Transcript P, AdaptiveBatchProtocol.transcriptCopies t ≤ N) ∧
      ∀ ρ : MState (QubitVec n),
        probEvent (AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => ∀ c : ExcitationCandidate n isOcc,
            |c.grad H ρ| ≤ |(AdaptiveBatchProtocol.transcriptOut t).grad H ρ| + ε) ≥ 1 - δ := by
  classical
  intro L
  have _ := hL
  have hn1 : 1 ≤ n := by omega
  have hδ2_pos : 0 < δ / 2 := div_pos hδ0 zero_lt_two
  have hδ2_lt1 : δ / 2 < 1 := by linarith
  let cDefault : ExcitationCandidate n isOcc := Classical.choose hne
  let maxIdx : ExcitationCandidate n isOcc → Fin (2 * n) := fun c =>
    Classical.choose (Finset.exists_max_image c.majoranaIndices H.commonWeight c.majoranaIndices_nonempty)
  have hmaxIdx_mem : ∀ c : ExcitationCandidate n isOcc, maxIdx c ∈ c.majoranaIndices := fun c =>
    (Classical.choose_spec (Finset.exists_max_image c.majoranaIndices H.commonWeight c.majoranaIndices_nonempty)).1
  have hmaxIdx_ge : ∀ c : ExcitationCandidate n isOcc, ∀ i ∈ c.majoranaIndices,
      H.commonWeight i ≤ H.commonWeight (maxIdx c) := fun c =>
    (Classical.choose_spec (Finset.exists_max_image c.majoranaIndices H.commonWeight c.majoranaIndices_nonempty)).2
  let Class : Fin (2 * n) → Finset (ExcitationCandidate n isOcc) := fun j =>
    Finset.univ.filter (fun c => maxIdx c = j)
  let Ij : Fin (2 * n) → Finset (Fin (2 * n)) := fun j =>
    Finset.univ.filter (fun i => H.commonWeight i ≤ H.commonWeight j)
  have hClass_card : ∀ j : Fin (2 * n), (Class j).card ≤ 2 * n ^ 3 := by
    intro j
    have hsub : Class j ⊆ Finset.univ.filter (fun c : ExcitationCandidate n isOcc => j ∈ c.majoranaIndices) := by
      intro c hc
      have heq : maxIdx c = j := (Finset.mem_filter.mp hc).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ c, heq ▸ hmaxIdx_mem c⟩
    exact (Finset.card_le_card hsub).trans (ExcitationCandidate.card_candidates_touching_le hn1 isOcc j)
  have hClass_I : ∀ j : Fin (2 * n), ∀ c ∈ Class j, c.majoranaIndices ⊆ Ij j := by
    intro j c hc i hi
    have heq : maxIdx c = j := (Finset.mem_filter.mp hc).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq ▸ hmaxIdx_ge c i hi⟩
  have hclass_proto : ∀ j : Fin (2 * n),
      ∃ (Nj : ℕ) (Pj : AdaptiveBatchProtocol (QubitVec n) (ExcitationCandidate n isOcc) 1),
        (Nj : ℝ) ≤ (if (Class j).Nonempty then
          4 * 10 ^ 11 * Real.sqrt ((n : ℝ) * ((Class j).card : ℝ)) * paperLog (1 / (δ / 2)) *
            (∑ i ∈ Ij j, (H.commonWeight i / ε) ^ 2) else 0) ∧
        (∀ t, AdaptiveBatchProtocol.transcriptCopies (P := Pj) t ≤ Nj) ∧
        (∀ hneJ : (Class j).Nonempty, ∀ ρ : MState (QubitVec n),
          probEvent (AdaptiveBatchProtocol.transcriptLaw Pj (AdaptiveBatchProtocol.iidSupply ρ))
            (fun t => AdaptiveBatchProtocol.transcriptOut t ∈ Class j ∧
              ∀ c ∈ Class j, |c.grad H ρ| ≤ |(AdaptiveBatchProtocol.transcriptOut t).grad H ρ| + ε / 2) ≥
            1 - δ / 2) := by
    intro j
    by_cases hneJ : (Class j).Nonempty
    · obtain ⟨Nj, Pj, hNj, hcap, hprob⟩ :=
        median_elimination_tournament hn1 H (Ij j) (Class j) hneJ (hClass_I j) hε hδ2_pos hδ2_lt1
      exact ⟨Nj, Pj, by simp only [hneJ, ↓reduceIte]; exact hNj, hcap, fun _ => hprob⟩
    · exact ⟨0, .halt cDefault, by simp [hneJ], fun _ => le_rfl, fun h => False.elim (hneJ h)⟩
  choose Nj Pj hNj hcap_j hprob_j using hclass_proto
  let activeJ : Finset (Fin (2 * n)) := Finset.univ.filter (fun j => (Class j).Nonempty)
  have hactive_ne : activeJ.Nonempty := by
    refine ⟨maxIdx cDefault, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨cDefault, ?_⟩⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  let winSet (w : Fin (2 * n) → ExcitationCandidate n isOcc) : Finset (ExcitationCandidate n isOcc) :=
    activeJ.image w
  have hwin_ne : ∀ w, (winSet w).Nonempty := fun w => hactive_ne.image w
  have hwin_card : ∀ w, (winSet w).card ≤ 2 * n := fun w =>
    (Finset.card_image_le).trans ((Finset.card_le_univ activeJ).trans (by simp))
  have hfinal_proto : ∀ w : Fin (2 * n) → ExcitationCandidate n isOcc,
      ∃ (Nf : ℕ) (Pf : AdaptiveBatchProtocol (QubitVec n) (ExcitationCandidate n isOcc) 1),
        (Nf : ℝ) ≤ 4 * 10 ^ 11 * Real.sqrt ((n : ℝ) * (2 * (n : ℝ))) * paperLog (1 / (δ / 2)) *
          (∑ i : Fin (2 * n), (H.commonWeight i / ε) ^ 2) ∧
        (∀ t, AdaptiveBatchProtocol.transcriptCopies (P := Pf) t ≤ Nf) ∧
        ∀ ρ : MState (QubitVec n),
          probEvent (AdaptiveBatchProtocol.transcriptLaw Pf (AdaptiveBatchProtocol.iidSupply ρ))
            (fun t => AdaptiveBatchProtocol.transcriptOut t ∈ winSet w ∧
              ∀ c ∈ winSet w, |c.grad H ρ| ≤ |(AdaptiveBatchProtocol.transcriptOut t).grad H ρ| + ε / 2) ≥
            1 - δ / 2 := by
    intro w
    obtain ⟨Nf, Pf, hNf, hcap, hprob⟩ :=
      median_elimination_tournament hn1 H Finset.univ (winSet w) (hwin_ne w)
        (fun _ _ => Finset.subset_univ _) hε hδ2_pos hδ2_lt1
    refine ⟨Nf, Pf, hNf.trans ?_, hcap, hprob⟩
    have hsq : Real.sqrt ((n : ℝ) * ((winSet w).card : ℝ)) ≤ Real.sqrt ((n : ℝ) * (2 * (n : ℝ))) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by exact_mod_cast hwin_card w) (Nat.cast_nonneg n))
    have h1 := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 4 * 10 ^ 11)
    have h2 := mul_le_mul_of_nonneg_right h1
      (mul_nonneg (paperLog_pos (1 / (δ / 2))).le
        (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (H.commonWeight i / ε)))
    linarith [show 4 * 10 ^ 11 * Real.sqrt ((n : ℝ) * ((winSet w).card : ℝ)) * paperLog (1 / (δ / 2)) *
          ∑ i : Fin (2 * n), (H.commonWeight i / ε) ^ 2 =
        (4 * 10 ^ 11 * Real.sqrt ((n : ℝ) * ((winSet w).card : ℝ))) *
          (paperLog (1 / (δ / 2)) * ∑ i : Fin (2 * n), (H.commonWeight i / ε) ^ 2) by ring,
      show 4 * 10 ^ 11 * Real.sqrt ((n : ℝ) * (2 * (n : ℝ))) * paperLog (1 / (δ / 2)) *
          ∑ i : Fin (2 * n), (H.commonWeight i / ε) ^ 2 =
        (4 * 10 ^ 11 * Real.sqrt ((n : ℝ) * (2 * (n : ℝ)))) *
          (paperLog (1 / (δ / 2)) * ∑ i : Fin (2 * n), (H.commonWeight i / ε) ^ 2) by ring]
  choose Nf Pf hNf hcap_f hprob_f using hfinal_proto
  let NfMax : ℕ := Nat.floor (4 * 10 ^ 11 * Real.sqrt ((n : ℝ) * (2 * (n : ℝ))) * paperLog (1 / (δ / 2)) *
    (∑ i : Fin (2 * n), (H.commonWeight i / ε) ^ 2))
  have hNf_le_max : ∀ w, Nf w ≤ NfMax := fun w => Nat.le_floor (hNf w)
  let Pfull : AdaptiveBatchProtocol (QubitVec n) (ExcitationCandidate n isOcc) 1 :=
    protocolBind (protocolSeqFin Pj) Pf
  refine ⟨(∑ j : Fin (2 * n), Nj j) + NfMax, Pfull, ?_, ?_, ?_⟩
  · have hpl2 : paperLog (1 / (δ / 2)) ≤ 2 * paperLog (1 / δ) := by
      have heq : 1 / (δ / 2) = 2 * (1 / δ) := by field_simp [hδ0.ne']
      rw [heq]; unfold paperLog
      have h1 : 1 ≤ max 1 (Real.logb 2 (1 / δ)) := le_max_left _ _
      refine max_le (by linarith) ?_
      rw [Real.logb_mul (by norm_num) (div_pos one_pos hδ0).ne', Real.logb_self_eq_one (by norm_num)]
      linarith [le_max_right 1 (Real.logb 2 (1 / δ))]
    have hdouble_sum : ∑ j : Fin (2 * n), ∑ i ∈ Ij j, (H.commonWeight i / ε) ^ 2 ≤ 16 * L ^ 2 := by
      have hterm_j : ∀ j : Fin (2 * n), ∑ i ∈ Ij j, (H.commonWeight i / ε) ^ 2 ≤
          (H.commonWeight j / ε) * ∑ i : Fin (2 * n), (H.commonWeight i / ε) := by
        intro j
        rw [Finset.mul_sum]
        refine (Finset.sum_le_sum fun i hi => ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
            mul_nonneg (div_nonneg (H.commonWeight_nonneg j) hε.le)
              (div_nonneg (H.commonWeight_nonneg i) hε.le))
        have hle : H.commonWeight i / ε ≤ H.commonWeight j / ε :=
          div_le_div_of_nonneg_right (Finset.mem_filter.mp hi).2 hε.le
        rw [sq]
        exact mul_le_mul_of_nonneg_right hle (div_nonneg (H.commonWeight_nonneg i) hε.le)
      have hsum_u : ∑ i : Fin (2 * n), (H.commonWeight i / ε) ≤ 4 * L := by
        rw [← Finset.sum_div]
        calc (∑ i : Fin (2 * n), H.commonWeight i) / ε ≤ (4 * H.lambdaH) / ε :=
              div_le_div_of_nonneg_right H.sum_commonWeight_le hε.le
          _ = 4 * L := by dsimp [L]; ring
      calc ∑ j : Fin (2 * n), ∑ i ∈ Ij j, (H.commonWeight i / ε) ^ 2
          ≤ ∑ j : Fin (2 * n), (H.commonWeight j / ε) * ∑ i : Fin (2 * n), (H.commonWeight i / ε) :=
            Finset.sum_le_sum fun j _ => hterm_j j
        _ = (∑ j : Fin (2 * n), (H.commonWeight j / ε)) * (∑ i : Fin (2 * n), (H.commonWeight i / ε)) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ (4 * L) * (4 * L) := mul_le_mul hsum_u hsum_u
            (Finset.sum_nonneg fun i _ => div_nonneg (H.commonWeight_nonneg i) hε.le) (by positivity)
        _ = 16 * L ^ 2 := by ring
    have hsum_sq : ∑ i : Fin (2 * n), (H.commonWeight i / ε) ^ 2 ≤ 4 * L ^ 2 := by
      simp_rw [div_pow, ← Finset.sum_div]
      calc (∑ i : Fin (2 * n), (H.commonWeight i) ^ 2) / ε ^ 2
          ≤ (4 * H.lambdaH ^ 2) / ε ^ 2 := div_le_div_of_nonneg_right H.sum_commonWeight_sq_le (sq_nonneg ε)
        _ = 4 * L ^ 2 := by dsimp [L]; rw [div_pow]; ring
    have hpart1 : ((∑ j : Fin (2 * n), Nj j : ℕ) : ℝ) ≤
        4 * 10 ^ 13 * (n : ℝ) ^ 2 * L ^ 2 * paperLog (1 / δ) := by
      rw [Nat.cast_sum]
      have hsq_j : ∀ j : Fin (2 * n), Real.sqrt ((n : ℝ) * ((Class j).card : ℝ)) ≤ 2 * (n : ℝ) ^ 2 := by
        intro j
        have hc : ((Class j).card : ℝ) ≤ 2 * (n : ℝ) ^ 3 := by exact_mod_cast hClass_card j
        have hle : (n : ℝ) * ((Class j).card : ℝ) ≤ (2 * (n : ℝ) ^ 2) ^ 2 := by
          have : (n : ℝ) * (2 * (n : ℝ) ^ 3) = 2 * (n : ℝ) ^ 4 := by ring
          have : (2 * (n : ℝ) ^ 2) ^ 2 = 4 * (n : ℝ) ^ 4 := by ring
          nlinarith [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) n), pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 4]
        calc Real.sqrt ((n : ℝ) * ((Class j).card : ℝ))
            ≤ Real.sqrt ((2 * (n : ℝ) ^ 2) ^ 2) := Real.sqrt_le_sqrt hle
          _ = 2 * (n : ℝ) ^ 2 := Real.sqrt_sq (by positivity)
      have hper_j : ∀ j : Fin (2 * n), (Nj j : ℝ) ≤
          (16 * 10 ^ 11 * (n : ℝ) ^ 2 * paperLog (1 / δ)) * ∑ i ∈ Ij j, (H.commonWeight i / ε) ^ 2 := by
        intro j
        refine (hNj j).trans ?_
        split_ifs
        · have h1 := mul_le_mul_of_nonneg_left (hsq_j j) (by positivity : (0 : ℝ) ≤ 4 * 10 ^ 11)
          have h2 := mul_le_mul h1 hpl2 (paperLog_pos _).le (by positivity)
          have h3 := mul_le_mul_of_nonneg_right h2
            (Finset.sum_nonneg fun i (_ : i ∈ Ij j) => sq_nonneg (H.commonWeight i / ε))
          linarith [show 4 * 10 ^ 11 * Real.sqrt ((n : ℝ) * ((Class j).card : ℝ)) * paperLog (1 / (δ / 2)) *
                ∑ i ∈ Ij j, (H.commonWeight i / ε) ^ 2 =
              (4 * 10 ^ 11 * Real.sqrt ((n : ℝ) * ((Class j).card : ℝ))) * paperLog (1 / (δ / 2)) *
                ∑ i ∈ Ij j, (H.commonWeight i / ε) ^ 2 by ring,
            show (4 * 10 ^ 11 * (2 * (n : ℝ) ^ 2)) * (2 * paperLog (1 / δ)) *
                ∑ i ∈ Ij j, (H.commonWeight i / ε) ^ 2 =
              (16 * 10 ^ 11 * (n : ℝ) ^ 2 * paperLog (1 / δ)) * ∑ i ∈ Ij j, (H.commonWeight i / ε) ^ 2 by ring]
        · exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (paperLog_pos _).le)
            (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      calc ∑ j : Fin (2 * n), (Nj j : ℝ)
          ≤ ∑ j : Fin (2 * n), (16 * 10 ^ 11 * (n : ℝ) ^ 2 * paperLog (1 / δ)) *
              ∑ i ∈ Ij j, (H.commonWeight i / ε) ^ 2 := Finset.sum_le_sum fun j _ => hper_j j
        _ = (16 * 10 ^ 11 * (n : ℝ) ^ 2 * paperLog (1 / δ)) *
              ∑ j : Fin (2 * n), ∑ i ∈ Ij j, (H.commonWeight i / ε) ^ 2 := (Finset.mul_sum _ _ _).symm
        _ ≤ (16 * 10 ^ 11 * (n : ℝ) ^ 2 * paperLog (1 / δ)) * (16 * L ^ 2) :=
            mul_le_mul_of_nonneg_left hdouble_sum
              (mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (paperLog_pos (1 / δ)).le)
        _ ≤ 4 * 10 ^ 13 * (n : ℝ) ^ 2 * L ^ 2 * paperLog (1 / δ) := by
            have hnn : 0 ≤ (n : ℝ) ^ 2 * L ^ 2 * paperLog (1 / δ) :=
              mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (paperLog_pos _).le
            linarith [show (16 * 10 ^ 11 * (n : ℝ) ^ 2 * paperLog (1 / δ)) * (16 * L ^ 2) =
                (256 * 10 ^ 11 : ℝ) * ((n : ℝ) ^ 2 * L ^ 2 * paperLog (1 / δ)) by ring,
              show 4 * 10 ^ 13 * (n : ℝ) ^ 2 * L ^ 2 * paperLog (1 / δ) =
                (400 * 10 ^ 11 : ℝ) * ((n : ℝ) ^ 2 * L ^ 2 * paperLog (1 / δ)) by ring]
    have hpart2 : (NfMax : ℝ) ≤ 10 ^ 13 * (n : ℝ) ^ 2 * L ^ 2 * paperLog (1 / δ) := by
      have hpl2_nn : 0 ≤ paperLog (1 / (δ / 2)) := (paperLog_pos _).le
      have hfl : (NfMax : ℝ) ≤ 4 * 10 ^ 11 * Real.sqrt ((n : ℝ) * (2 * (n : ℝ))) *
          paperLog (1 / (δ / 2)) * (∑ i : Fin (2 * n), (H.commonWeight i / ε) ^ 2) :=
        Nat.floor_le (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _)) hpl2_nn)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      have hsq : Real.sqrt ((n : ℝ) * (2 * (n : ℝ))) ≤ (n : ℝ) ^ 2 := by
        have h2n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hle : (n : ℝ) * (2 * (n : ℝ)) ≤ ((n : ℝ) ^ 2) ^ 2 := by
          have h2le : (2 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
          have : (2 : ℝ) * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 4 := by nlinarith [sq_nonneg (n : ℝ)]
          linarith [show (n : ℝ) * (2 * (n : ℝ)) = 2 * (n : ℝ) ^ 2 by ring,
            show ((n : ℝ) ^ 2) ^ 2 = (n : ℝ) ^ 4 by ring]
        calc Real.sqrt ((n : ℝ) * (2 * (n : ℝ))) ≤ Real.sqrt (((n : ℝ) ^ 2) ^ 2) := Real.sqrt_le_sqrt hle
          _ = (n : ℝ) ^ 2 := Real.sqrt_sq (sq_nonneg _)
      have h1 := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 4 * 10 ^ 11)
      have h2 := mul_le_mul h1 hpl2 hpl2_nn (by positivity)
      have h3 := mul_le_mul h2 hsum_sq (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (mul_nonneg (by positivity) (mul_nonneg zero_le_two (paperLog_pos (1 / δ)).le))
      have hnn : 0 ≤ (n : ℝ) ^ 2 * L ^ 2 * paperLog (1 / δ) :=
        mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (paperLog_pos _).le
      linarith [hfl, h3,
        show 4 * 10 ^ 11 * (n : ℝ) ^ 2 * (2 * paperLog (1 / δ)) * (4 * L ^ 2) =
          (32 * 10 ^ 11 : ℝ) * ((n : ℝ) ^ 2 * L ^ 2 * paperLog (1 / δ)) by ring,
        show (10 : ℝ) ^ 13 * (n : ℝ) ^ 2 * L ^ 2 * paperLog (1 / δ) =
          (100 * 10 ^ 11 : ℝ) * ((n : ℝ) ^ 2 * L ^ 2 * paperLog (1 / δ)) by ring]
    rw [Nat.cast_add]
    have hnn : 0 ≤ (n : ℝ) ^ 2 * L ^ 2 * paperLog (1 / δ) :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (paperLog_pos _).le
    linarith [hpart1, hpart2,
      show (10 : ℝ) ^ 14 * (n : ℝ) ^ 2 * L ^ 2 * paperLog (1 / δ) =
        (100 * 10 ^ 12 : ℝ) * ((n : ℝ) ^ 2 * L ^ 2 * paperLog (1 / δ)) by ring,
      show 4 * 10 ^ 13 * (n : ℝ) ^ 2 * L ^ 2 * paperLog (1 / δ) +
          10 ^ 13 * (n : ℝ) ^ 2 * L ^ 2 * paperLog (1 / δ) =
        (50 * 10 ^ 12 : ℝ) * ((n : ℝ) ^ 2 * L ^ 2 * paperLog (1 / δ)) by ring]
  · intro t
    exact transcriptCopies_bind_le' (protocolSeqFin Pj) Pf
      (transcriptCopies_seqFin_le Pj Nj hcap_j)
      (fun w tf => (hcap_f w tf).trans (hNf_le_max w)) t
  · intro ρ
    rw [ge_iff_le]
    obtain ⟨copt, _, hcopt_max⟩ := Finset.exists_max_image (Finset.univ : Finset (ExcitationCandidate n isOcc))
      (fun c => |c.grad H ρ|) hne
    let jopt : Fin (2 * n) := maxIdx copt
    have hcopt_class : copt ∈ Class jopt := Finset.mem_filter.mpr ⟨Finset.mem_univ copt, rfl⟩
    have hjopt_ne : (Class jopt).Nonempty := ⟨copt, hcopt_class⟩
    have hjopt_act : jopt ∈ activeJ := Finset.mem_filter.mpr ⟨Finset.mem_univ jopt, hjopt_ne⟩
    let badStage1 : (Fin (2 * n) → ExcitationCandidate n isOcc) → Prop := fun w =>
      ¬ (w jopt ∈ Class jopt ∧ |copt.grad H ρ| ≤ |(w jopt).grad H ρ| + ε / 2)
    let badFinal : ExcitationCandidate n isOcc → Prop := fun out =>
      ¬ ∀ c : ExcitationCandidate n isOcc, |c.grad H ρ| ≤ |out.grad H ρ| + ε
    have hcompl : 1 - probEvent (AdaptiveBatchProtocol.transcriptLaw Pfull (AdaptiveBatchProtocol.iidSupply ρ))
        (fun t => ∀ c : ExcitationCandidate n isOcc,
          |c.grad H ρ| ≤ |(AdaptiveBatchProtocol.transcriptOut t).grad H ρ| + ε) =
        probEvent (AdaptiveBatchProtocol.transcriptLaw Pfull (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => badFinal (AdaptiveBatchProtocol.transcriptOut t)) :=
      (probEvent_compl _ _).symm
    suffices hfail : probEvent (AdaptiveBatchProtocol.transcriptLaw Pfull (AdaptiveBatchProtocol.iidSupply ρ))
        (fun t => badFinal (AdaptiveBatchProtocol.transcriptOut t)) ≤ δ by linarith only [hcompl, hfail]
    have hS1 : probEvent (AdaptiveBatchProtocol.transcriptLaw (protocolSeqFin Pj) (AdaptiveBatchProtocol.iidSupply ρ))
        (fun t => badStage1 (AdaptiveBatchProtocol.transcriptOut t)) ≤ δ / 2 := by
      rw [probEvent_seqFin_coord (E := fun out : ExcitationCandidate n isOcc =>
        ¬ (out ∈ Class jopt ∧ |copt.grad H ρ| ≤ |out.grad H ρ| + ε / 2))]
      have hmono : probEvent (AdaptiveBatchProtocol.transcriptLaw (Pj jopt) (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => ¬ (AdaptiveBatchProtocol.transcriptOut t ∈ Class jopt ∧
            |copt.grad H ρ| ≤ |(AdaptiveBatchProtocol.transcriptOut t).grad H ρ| + ε / 2)) ≤
          probEvent (AdaptiveBatchProtocol.transcriptLaw (Pj jopt) (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => ¬ (AdaptiveBatchProtocol.transcriptOut t ∈ Class jopt ∧
            ∀ c ∈ Class jopt, |c.grad H ρ| ≤ |(AdaptiveBatchProtocol.transcriptOut t).grad H ρ| + ε / 2)) :=
        probEvent_mono _ fun t ht hgood => ht ⟨hgood.1, hgood.2 copt hcopt_class⟩
      have hfail_all : probEvent (AdaptiveBatchProtocol.transcriptLaw (Pj jopt) (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => ¬ (AdaptiveBatchProtocol.transcriptOut t ∈ Class jopt ∧
            ∀ c ∈ Class jopt, |c.grad H ρ| ≤ |(AdaptiveBatchProtocol.transcriptOut t).grad H ρ| + ε / 2)) ≤ δ / 2 := by
        rw [probEvent_compl]
        have := hprob_j jopt hjopt_ne ρ
        linarith
      exact hmono.trans hfail_all
    have hS2 : ∀ w, ¬ badStage1 w →
        probEvent (AdaptiveBatchProtocol.transcriptLaw (Pf w) (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => badFinal (AdaptiveBatchProtocol.transcriptOut t)) ≤ δ / 2 := by
      intro w hgood1
      push Not at hgood1
      have hw_mem : w jopt ∈ winSet w := Finset.mem_image_of_mem w hjopt_act
      have hmono : probEvent (AdaptiveBatchProtocol.transcriptLaw (Pf w) (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => badFinal (AdaptiveBatchProtocol.transcriptOut t)) ≤
          probEvent (AdaptiveBatchProtocol.transcriptLaw (Pf w) (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => ¬ (AdaptiveBatchProtocol.transcriptOut t ∈ winSet w ∧
            ∀ c ∈ winSet w, |c.grad H ρ| ≤ |(AdaptiveBatchProtocol.transcriptOut t).grad H ρ| + ε / 2)) :=
        probEvent_mono _ fun t hbad hok => hbad fun c => by
          have hc1 := hcopt_max c (Finset.mem_univ c)
          have hc2 := hgood1.2
          have hc3 := hok.2 (w jopt) hw_mem
          linarith only [hc1, hc2, hc3]
      have hfail_all : probEvent (AdaptiveBatchProtocol.transcriptLaw (Pf w) (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => ¬ (AdaptiveBatchProtocol.transcriptOut t ∈ winSet w ∧
            ∀ c ∈ winSet w, |c.grad H ρ| ≤ |(AdaptiveBatchProtocol.transcriptOut t).grad H ρ| + ε / 2)) ≤ δ / 2 := by
        rw [probEvent_compl]
        have := hprob_f w ρ
        linarith
      exact hmono.trans hfail_all
    have hcomb := probEvent_protocolBind_le (protocolSeqFin Pj) Pf (AdaptiveBatchProtocol.iidSupply ρ)
      badStage1 badFinal (div_nonneg hδ0.le zero_le_two) hS1 hS2
    linarith only [hcomb]

/-! ### 5.5 Two-Copy Selection Upper Bound (`pool_selection_pairs_ub`, `app_selection.tex:76–142`) -/

/-- Helper Lemma 5.5a: When Bell screening produces at most `⌊h⌋` failed squared estimates at index `i`,
    the surviving singletons fit in `singCap` and the surviving triples are covered `≥ r_i` times
    within `Tcap` steps of the halving-weight greedy-matching schedule (`app_selection.tex:101–117`). -/
private lemma pairsSel_stage2_cov_of_B0_le {n : ℕ} (hn : 2 ≤ n)
    (H : FermionicObjective n) (i : Fin (2 * n))
    {ε L : ℝ} (hε : 0 < ε) (hL : 1 ≤ L) (hLn : L < (n : ℝ))
    (hl_gt : 1 / 32 < H.commonWeight i / ε) (hl_le : H.commonWeight i / ε ≤ L)
    (ρ : MState (QubitVec n)) (bEst : Finset (Fin (2 * n)) → ℝ)
    (r_i Tcap : ℕ)
    (hTcap : (50000 * L ^ 2) * ((r_i : ℝ) * Real.log 2 + 3 * Real.log (2 * (n : ℝ)) + 1) ≤ (Tcap : ℝ))
    (hB0_le : ((singletonsAt n i ∪ (triplesAt n i).image (insert i)).filter
      (fun T => (ε / (32 * H.commonWeight i)) ^ 2 / 4 < |bEst T - (H.componentZ ρ i T) ^ 2|)).card ≤
      Nat.floor (L ^ 4 / (n : ℝ))) :
    let hn1 : 1 ≤ n := by omega
    let ηi := ε / (32 * H.commonWeight i)
    let h := L ^ 4 / (n : ℝ)
    let Ssing := (singletonsAt n i).filter (fun T => ηi ^ 2 / 2 < bEst T)
    let Strip := (triplesAt n i).filter (fun e => ηi ^ 2 / 2 < bEst (insert i e))
    Ssing.card ≤ Nat.floor (4 / ηi ^ 2) + min (Nat.floor h) (2 * n) ∧
    ∀ e ∈ Strip, r_i ≤ (Finset.univ.filter (fun s : Fin Tcap =>
      e ∈ halvingGroup (pickHeavyMatching hn1 Strip) s.val)).card := by
  classical
  intro hn1 ηi h Ssing Strip
  have _ := hLn
  have hui : 0 < H.commonWeight i := by
    have h1 := (lt_div_iff₀ hε).mp hl_gt; linarith
  have hη0 : 0 < ηi := div_pos hε (mul_pos (by norm_num) hui)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hh_nn : 0 ≤ h := div_nonneg (pow_nonneg (by linarith) 4) hn_pos.le
  have hfl_le : (Nat.floor h : ℝ) ≤ h := Nat.floor_le hh_nn
  have hη_inv : 1 / ηi ^ 2 ≤ 1024 * L ^ 2 := by
    dsimp only [ηi]
    rw [one_div, div_pow, inv_div]
    have h1 : (32 * H.commonWeight i) ^ 2 / ε ^ 2 = 1024 * (H.commonWeight i / ε) ^ 2 := by ring
    rw [h1]
    have hsq : (H.commonWeight i / ε) ^ 2 ≤ L ^ 2 :=
      pow_le_pow_left₀ (div_nonneg hui.le hε.le) hl_le 2
    linarith
  let allSupps := singletonsAt n i ∪ (triplesAt n i).image (insert i)
  let B0 := allSupps.filter (fun T => ηi ^ 2 / 4 < |bEst T - (H.componentZ ρ i T) ^ 2|)
  constructor
  · -- Singleton survivor count `≤ ⌊4 / ηi^2⌋ + min(⌊h⌋, 2n)`
    let Sgood := Ssing.filter (fun T => ηi ^ 2 / 4 ≤ (H.componentZ ρ i T) ^ 2)
    let Sbad := Ssing.filter (fun T => (H.componentZ ρ i T) ^ 2 < ηi ^ 2 / 4)
    have hsplit : Ssing.card ≤ Sgood.card + Sbad.card := by
      have hsub : Ssing ⊆ Sgood ∪ Sbad := by
        intro T hT
        by_cases hg : ηi ^ 2 / 4 ≤ (H.componentZ ρ i T) ^ 2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hT, hg⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hT, not_le.mp hg⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hgood_le : Sgood.card ≤ Nat.floor (4 / ηi ^ 2) := by
      have hanti : ∀ T₁ ∈ Sgood, ∀ T₂ ∈ Sgood, T₁ ≠ T₂ →
          majoranaWord n T₁ * majoranaWord n T₂ = -(majoranaWord n T₂ * majoranaWord n T₁) := by
        intro T₁ h1 T₂ h2 hne
        rcases Finset.mem_image.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1 with ⟨j₁, hj₁, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1 with ⟨j₂, hj₂, rfl⟩
        have hne1 : j₁ ≠ i := (Finset.mem_erase.mp hj₁).1
        have hne2 : j₂ ≠ i := (Finset.mem_erase.mp hj₂).1
        have hne_j : j₁ ≠ j₂ := fun heq => hne (by rw [heq])
        have hinter : ({i, j₁} ∩ {i, j₂} : Finset (Fin (2 * n))) = {i} := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨h1 | h1, h2 | h2⟩ <;> simp_all
          · rintro rfl; exact ⟨Or.inl rfl, Or.inl rfl⟩
        refine majoranaWord_even_anticomm (Or.inl ?_) ?_
        · rw [Finset.card_pair hne1.symm]; exact ⟨1, rfl⟩
        · rw [hinter, Finset.card_singleton]; exact ⟨0, rfl⟩
      have hsum := H.componentZ_anticomm_sum_sq_le_one ρ i Sgood hanti
      have hlow : (Sgood.card : ℝ) * (ηi ^ 2 / 4) ≤ ∑ T ∈ Sgood, (H.componentZ ρ i T) ^ 2 := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum fun T hT => (Finset.mem_filter.mp hT).2
      have hle : (Sgood.card : ℝ) ≤ 4 / ηi ^ 2 := by
        rw [le_div_iff₀ (pow_pos hη0 2)]; linarith only [hlow, hsum]
      exact Nat.le_floor hle
    have hbad_le : Sbad.card ≤ min (Nat.floor h) (2 * n) := by
      refine le_min ?_ ?_
      · have hsub : Sbad ⊆ B0 := by
          intro T hT
          rcases Finset.mem_filter.mp hT with ⟨hTsing, hz_lt⟩
          rcases Finset.mem_filter.mp hTsing with ⟨hTs, hb_gt⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hTs, ?_⟩
          have hdiff : ηi ^ 2 / 4 < bEst T - (H.componentZ ρ i T) ^ 2 := by linarith
          exact hdiff.trans_le (le_abs_self _)
        exact (Finset.card_le_card hsub).trans hB0_le
      · exact (Finset.card_le_card ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))).trans
          (card_singletonsAt_le n i)
    omega
  · -- Triple halving-schedule coverage via `lem_triple` + `triples_partition_sqrt_nm` + `greedyMatchingAt_half_approx`
    let pick := pickHeavyMatching hn1 Strip
    refine halving_schedule_coverage Strip pick (α_frac := 1 / (25000 * L ^ 2))
      (by positivity) (fun w => pickHeavyMatching_subset hn1 Strip w) ?_ Tcap r_i ?_
    · intro w hw
      let Tgood := Strip.filter (fun e => ηi ^ 2 / 4 ≤ (H.componentZ ρ i (insert i e)) ^ 2)
      let Tbad := Strip.filter (fun e => (H.componentZ ρ i (insert i e)) ^ 2 < ηi ^ 2 / 4)
      have hW_eq : ∑ e ∈ pick w, w e = maxGreedyMatchingWeight hn1 Strip w :=
        pickHeavyMatching_weight_eq hn1 Strip w
      set W := maxGreedyMatchingWeight hn1 Strip w
      have hW_nn : 0 ≤ W := maxGreedyMatchingWeight_nonneg hn1 Strip w hw
      have hsum_split : ∑ e ∈ Strip, w e ≤ ∑ e ∈ Tgood, w e + ∑ e ∈ Tbad, w e := by
        have hdisj : Disjoint Tgood Tbad := by
          rw [Finset.disjoint_left]; intro e h1 h2
          linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
        have hunion : Tgood ∪ Tbad = Strip := by
          ext e; simp only [Tgood, Tbad, Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro h; by_cases hg : ηi ^ 2 / 4 ≤ (H.componentZ ρ i (insert i e)) ^ 2
            · exact Or.inl ⟨h, hg⟩
            · exact Or.inr ⟨h, not_le.mp hg⟩
        rw [← hunion, Finset.sum_union hdisj]
      -- Good surviving triples: `∑_{Tgood} w ≤ (24 / ηi^2) * W ≤ 24576 * L^2 * W` by `lem_triple`
      have hgood_w : ∑ e ∈ Tgood, w e ≤ 24576 * L ^ 2 * W := by
        have hlem := (lem_triple hn1 i Strip
          (fun e he => triplesAt_mem_iff.mp (Finset.mem_filter.mp he).1)
          (fun _ => 1) (fun _ _ => Or.inl rfl) w hw).2 H ρ
        have hlow : (ηi ^ 2 / 4) * ∑ e ∈ Tgood, w e ≤ ∑ e ∈ Strip, w e * (H.componentZ ρ i (insert i e)) ^ 2 := by
          calc (ηi ^ 2 / 4) * ∑ e ∈ Tgood, w e
              = ∑ e ∈ Tgood, w e * (ηi ^ 2 / 4) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => by ring
            _ ≤ ∑ e ∈ Tgood, w e * (H.componentZ ρ i (insert i e)) ^ 2 :=
                Finset.sum_le_sum fun e he =>
                  mul_le_mul_of_nonneg_left (Finset.mem_filter.mp he).2 (hw e (Finset.mem_filter.mp he).1)
            _ ≤ ∑ e ∈ Strip, w e * (H.componentZ ρ i (insert i e)) ^ 2 :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  (fun e he _ => mul_nonneg (hw e he) (sq_nonneg _))
        have hdiv : ∑ e ∈ Tgood, w e ≤ 24 * (1 / ηi ^ 2) * W := by
          have h1 : (ηi ^ 2 / 4) * ∑ e ∈ Tgood, w e ≤ 6 * W := hlow.trans hlem
          have hmul := mul_le_mul_of_nonneg_left h1 (div_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg ηi))
          have hs1 : (4 / ηi ^ 2) * ((ηi ^ 2 / 4) * ∑ e ∈ Tgood, w e) = ∑ e ∈ Tgood, w e := by
            field_simp [hη0.ne']
          have hs2 : (4 / ηi ^ 2) * (6 * W) = 24 * (1 / ηi ^ 2) * W := by ring
          linarith only [hmul, hs1, hs2]
        have hmul2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη_inv (by norm_num : (0 : ℝ) ≤ 24)) hW_nn
        linarith only [hdiv, hmul2]
      -- Bad surviving triples: `|Tbad| ≤ ⌊h⌋`, partition into `≤ 20 √(n * h) = 20 L^2` matchings, each `≤ 2 W`!
      have hbad_card : Tbad.card ≤ Nat.floor h := by
        have hinj : Tbad.card ≤ B0.card := by
          refine Finset.card_le_card_of_injOn (insert i) ?_ ?_
          · intro e he
            rcases Finset.mem_filter.mp he with ⟨heStrip, hz_lt⟩
            rcases Finset.mem_filter.mp heStrip with ⟨heT, hb_gt⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ heT), ?_⟩
            have hdiff : ηi ^ 2 / 4 < bEst (insert i e) - (H.componentZ ρ i (insert i e)) ^ 2 := by linarith
            exact hdiff.trans_le (le_abs_self _)
          · intro e₁ h1 e₂ h2 heq
            have hni1 : i ∉ e₁ := (triplesAt_mem_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1).2
            have hni2 : i ∉ e₂ := (triplesAt_mem_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1).2
            have := congrArg (fun s => s.erase i) heq
            simpa [Finset.erase_insert hni1, Finset.erase_insert hni2] using this
        exact hinj.trans hB0_le
      have hbad_w : ∑ e ∈ Tbad, w e ≤ 40 * L ^ 2 * W := by
        obtain ⟨Pbad, hPbad_num⟩ := triples_partition_sqrt_nm hn1 Tbad
          (fun e he => (triplesAt_mem_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1).1)
        have hpart_sum : ∑ e ∈ Tbad, w e = ∑ g : Fin Pbad.numGroups, ∑ e ∈ Pbad.group g, w e := by
          have hdisj_g : ∀ g₁ g₂ : Fin Pbad.numGroups, g₁ ≠ g₂ → Disjoint (Pbad.group g₁) (Pbad.group g₂) := by
            intro g₁ g₂ hne
            rw [Finset.disjoint_left]; intro e h1 h2
            obtain ⟨_, _, huniq⟩ := Pbad.covers e (Pbad.group_sub g₁ h1)
            exact hne ((huniq g₁ h1).trans (huniq g₂ h2).symm)
          have hunion_g : (Finset.univ : Finset (Fin Pbad.numGroups)).biUnion Pbad.group = Tbad := by
            ext e; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨g, hg⟩; exact Pbad.group_sub g hg
            · intro he; obtain ⟨g, hg, _⟩ := Pbad.covers e he; exact ⟨g, hg⟩
          conv_lhs => rw [← hunion_g]
          rw [Finset.sum_biUnion (fun g₁ _ g₂ _ hne => hdisj_g g₁ g₂ hne)]
        have hgrp_le : ∀ g : Fin Pbad.numGroups, ∑ e ∈ Pbad.group g, w e ≤ 2 * W := by
          intro g
          let v := Pbad.vertex g
          have hsub_v : Pbad.group g ⊆ Strip.filter (fun e => v ∈ e) := by
            intro e he
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Pbad.group_sub g he)).1,
              (Pbad.group_matching g e he e he).1⟩
          have hdisj_v : ∀ e₁ ∈ Pbad.group g, ∀ e₂ ∈ Pbad.group g, e₁ ≠ e₂ →
              Disjoint (e₁.erase v) (e₂.erase v) := by
            intro e₁ h1 e₂ h2 hne
            have hinter := (Pbad.group_matching g e₁ h1 e₂ h2).2.2 hne
            rw [Finset.disjoint_left]; intro x hx1 hx2
            have hxv : x ≠ v := (Finset.mem_erase.mp hx1).1
            have hmem : x ∈ e₁ ∩ e₂ := Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hx1).2, (Finset.mem_erase.mp hx2).2⟩
            rw [hinter, Finset.mem_singleton] at hmem
            exact hxv hmem
          have happrox := greedyMatchingAt_half_approx Strip
            (fun e he => (triplesAt_mem_iff.mp (Finset.mem_filter.mp he).1).1) w hw v (Pbad.group g) hsub_v hdisj_v
          have hle_W := sum_greedyMatchingAt_le_max hn1 Strip w v
          linarith only [happrox, hle_W]
        have hnum_le : (Pbad.numGroups : ℝ) ≤ 20 * L ^ 2 := by
          have hnh : (n : ℝ) * (Tbad.card : ℝ) ≤ L ^ 4 := by
            have hc : (Tbad.card : ℝ) ≤ h := (by exact_mod_cast hbad_card : (Tbad.card : ℝ) ≤ (Nat.floor h : ℝ)).trans hfl_le
            have hmul := mul_le_mul_of_nonneg_left hc hn_pos.le
            have hsimp : (n : ℝ) * h = L ^ 4 := by dsimp [h]; field_simp [hn_pos.ne']
            linarith only [hmul, hsimp]
          calc (Pbad.numGroups : ℝ) ≤ 20 * Real.sqrt ((n : ℝ) * (Tbad.card : ℝ)) := hPbad_num
            _ ≤ 20 * Real.sqrt (L ^ 4) := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hnh) (by norm_num)
            _ = 20 * L ^ 2 := by
                rw [show L ^ 4 = (L ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg L)]
        rw [hpart_sum]
        calc ∑ g : Fin Pbad.numGroups, ∑ e ∈ Pbad.group g, w e
            ≤ ∑ _g : Fin Pbad.numGroups, (2 * W) := Finset.sum_le_sum fun g _ => hgrp_le g
          _ = (Pbad.numGroups : ℝ) * (2 * W) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ ≤ (20 * L ^ 2) * (2 * W) := mul_le_mul_of_nonneg_right hnum_le (by linarith)
          _ = 40 * L ^ 2 * W := by ring
      -- Combine good + bad: `∑_{Strip} w ≤ 25000 * L^2 * W`
      have htot : ∑ e ∈ Strip, w e ≤ 25000 * L ^ 2 * W := by
        have hnn : 0 ≤ L ^ 2 * W := mul_nonneg (sq_nonneg L) hW_nn
        linarith only [hsum_split, hgood_w, hbad_w, hnn]
      rw [hW_eq, one_div, inv_mul_eq_div, div_le_iff₀ (by positivity : (0 : ℝ) < 25000 * L ^ 2)]
      linarith only [htot]
    · -- Exponential decay condition `Strip.card * exp(-Tcap * α / 2) < (1/2)^r_i`
      have hStrip_card : (Strip.card : ℝ) ≤ (2 * (n : ℝ)) ^ 3 := by
        have h1 : Strip.card ≤ (triplesAt n i).card := Finset.card_le_card (Finset.filter_subset _ _)
        exact_mod_cast (h1.trans (card_triplesAt_le n i))
      have h1 : (r_i : ℝ) * Real.log 2 + 3 * Real.log (2 * (n : ℝ)) + 1 ≤
          (Tcap : ℝ) * (1 / (25000 * L ^ 2)) / 2 := by
        have hmul := mul_le_mul_of_nonneg_right hTcap (by positivity : (0 : ℝ) ≤ (1 / (25000 * L ^ 2)) / 2)
        have hsimp : (50000 * L ^ 2) * ((r_i : ℝ) * Real.log 2 + 3 * Real.log (2 * (n : ℝ)) + 1) *
            ((1 / (25000 * L ^ 2)) / 2) = (r_i : ℝ) * Real.log 2 + 3 * Real.log (2 * (n : ℝ)) + 1 := by
          have hLne : L ≠ 0 := by linarith
          field_simp [hLne]; ring
        linarith only [hmul, hsimp]
      have hpow_eq : (2 * (n : ℝ)) ^ 3 = Real.exp (3 * Real.log (2 * (n : ℝ))) := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, ← Real.log_pow,
          Real.exp_log (pow_pos (mul_pos zero_lt_two hn_pos) 3)]
      have hrhs_eq : (1 / 2 : ℝ) ^ r_i = Real.exp (-((r_i : ℝ) * Real.log 2)) := by
        rw [one_div, inv_pow, ← Real.log_pow, Real.exp_neg, Real.exp_log (pow_pos zero_lt_two r_i)]
      have hexp_lt : (2 * (n : ℝ)) ^ 3 * Real.exp (-(Tcap : ℝ) * (1 / (25000 * L ^ 2)) / 2) < (1 / 2 : ℝ) ^ r_i := by
        rw [hpow_eq, hrhs_eq, ← Real.exp_add]
        exact Real.exp_lt_exp.mpr (by linarith only [h1])
      exact (mul_le_mul_of_nonneg_right hStrip_card (Real.exp_pos _).le).trans_lt hexp_lt

/-- Helper Lemma 5.5b: Per-index two-copy Bell + halving-schedule protocol for selection (`L < n`).
    Returns `(bEst, est)` where `bEst` is the Stage-1 Bell squared estimate and `est` is the
    Stage-2 signed estimate (or `0` on abort), with exact copy and unconditional failure bounds. -/
private noncomputable def pairsSelIndexProtocol {n : ℕ} (hn1 : 1 ≤ n)
    (H : FermionicObjective n) (i : Fin (2 * n)) (ε L δ : ℝ) :
    AdaptiveBatchProtocol (QubitVec n) ((Finset (Fin (2 * n)) → ℝ) × (Finset (Fin (2 * n)) → ℝ)) 2 :=
  if hact : 1 / 32 < H.commonWeight i / ε ∧ 0 < ε ∧ 1 ≤ L ∧ L < (n : ℝ) ∧ 0 < δ ∧ δ < 1 ∧
      H.commonWeight i / ε ≤ L then
    have hui : 0 < H.commonWeight i := by have := (lt_div_iff₀ hact.2.1).mp hact.1; linarith
    let ηi := ε / (32 * H.commonWeight i)
    let li := H.commonWeight i / ε
    let pi := (1 / 100000 : ℝ) * δ * (li / (n : ℝ)) ^ 4
    let h := L ^ 4 / (n : ℝ)
    let mBell := Nat.ceil (32 * ηi ^ (-4 : ℤ) * Real.log (2 / pi))
    let r_i := Nat.ceil (2 * ηi ^ (-2 : ℤ) * Real.log (2 / pi))
    let singCap := Nat.floor (4 / ηi ^ 2) + min (Nat.floor h) (2 * n)
    let Tcap := Nat.ceil (50000 * L ^ 2 * ((r_i : ℝ) * Real.log 2 + 3 * Real.log (2 * (n : ℝ)) + 1))
    let allSupps := singletonsAt n i ∪ (triplesAt n i).image (insert i)
    let eAll : Fin allSupps.card ≃ allSupps := (Fintype.equivFinOfCardEq (Fintype.card_coe allSupps)).symm
    let Lbell : Fin allSupps.card → Finset (Fin (2 * n)) := fun r => (eAll r).1
    let Pbell : AdaptiveBatchProtocol (QubitVec n) (Finset (Fin (2 * n)) → ℝ) 2 :=
      protocolMap
        (fun outcomes T =>
          if hT : T ∈ allSupps then
            (mBell : ℝ)⁻¹ * ∑ t : Fin mBell, shiftedBellSample H i Lbell (eAll.symm ⟨T, hT⟩) (outcomes t)
          else 0)
        (protocolSeqSteps (B := 2) 2 le_rfl (T := mBell)
          (fun _ => Fintype.card ((H.ι × H.ι) × (Fin allSupps.card → Bool)))
          (fun _ => card_shiftedBell_pos H i hui)
          (fun _ => shiftedBellPOVM H i hui Lbell))
    protocolBind Pbell fun bEst =>
      let Ssing := (singletonsAt n i).filter (fun T => ηi ^ 2 / 2 < bEst T)
      let Strip := (triplesAt n i).filter (fun e => ηi ^ 2 / 2 < bEst (insert i e))
      let pick := pickHeavyMatching hn1 Strip
      if Ssing.card ≤ singCap ∧
          ∀ e ∈ Strip, r_i ≤ (Finset.univ.filter (fun s : Fin Tcap => e ∈ halvingGroup pick s.val)).card then
        protocolMap (fun est => (bEst, est))
          (poolPairsStage2Pos hn1 H i hui Ssing Strip (Finset.filter_subset _ _) r_i Tcap)
      else
        .halt (bEst, fun _ => 0)
  else
    .halt (fun _ => 0, fun _ => 0)

/-- Pure real arithmetic bound for a single active index in `pairsSel_index_copies_le`. -/
private lemma pairsSel_index_copies_arith {n : ℕ} (hn : 2 ≤ n) {li L δ : ℝ}
    (hL : 1 ≤ L) (hLn : L < (n : ℝ)) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hli_gt : 1 / 32 < li) (hli_le_L : li ≤ L) :
    let ηi := 1 / (32 * li)
    let pi := (1 / 100000 : ℝ) * δ * (li / (n : ℝ)) ^ 4
    let h := L ^ 4 / (n : ℝ)
    let mBell := Nat.ceil (32 * ηi ^ (-4 : ℤ) * Real.log (2 / pi))
    let r_i := Nat.ceil (2 * ηi ^ (-2 : ℤ) * Real.log (2 / pi))
    let singCap := Nat.floor (4 / ηi ^ 2) + min (Nat.floor h) (2 * n)
    let Tcap := Nat.ceil (50000 * L ^ 2 * ((r_i : ℝ) * Real.log 2 + 3 * Real.log (2 * (n : ℝ)) + 1))
    2 * (mBell : ℝ) + ((singCap : ℝ) * (r_i : ℝ) + (Tcap : ℝ)) ≤
      5 * 10 ^ 10 * L ^ 2 * li ^ 2 * (paperLog ((n : ℝ) / (L * δ)) + Real.log (L / li)) := by
  intro ηi pi h mBell r_i singCap Tcap
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hL_pos : (0 : ℝ) < L := by linarith
  have hli_pos : 0 < li := by linarith
  have hη2_eq : ηi ^ (-2 : ℤ) = 1024 * li ^ 2 := by
    dsimp only [ηi]; rw [_root_.zpow_neg, zpow_ofNat]; field_simp [hli_pos.ne']; ring
  have hη4_eq : ηi ^ (-4 : ℤ) = 1048576 * li ^ 4 := by
    dsimp only [ηi]; rw [_root_.zpow_neg, zpow_ofNat]; field_simp [hli_pos.ne']; ring
  have hli2_ge : (1 : ℝ) ≤ 1024 * li ^ 2 := by nlinarith
  have hpi_pos : 0 < pi := by dsimp [pi]; positivity
  have hpi_lt1 : pi < 1 / 100000 := by
    dsimp only [pi]
    have hrat : li / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (hli_le_L.trans hLn.le)
    have hpow : (li / (n : ℝ)) ^ 4 ≤ 1 := pow_le_one₀ (div_nonneg hli_pos.le hn_pos.le) hrat
    nlinarith
  have hlog_ge1 : 1 ≤ Real.log (2 / pi) := by
    have h2pi : Real.exp 1 ≤ 2 / pi := by
      have h4 : (4 : ℝ) ≤ 2 / pi := by rw [le_div_iff₀ hpi_pos]; linarith
      linarith [real_exp_one_le_four]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (2 / pi) := Real.log_le_log (Real.exp_pos 1) h2pi
  have hlog_Lli_nn : 0 ≤ Real.log (L / li) := Real.log_nonneg ((one_le_div hli_pos).mpr hli_le_L)
  have hlog_pi_le : Real.log (2 / pi) ≤ 25 * (paperLog ((n : ℝ) / (L * δ)) + Real.log (L / li)) := by
    have hrew : 2 / pi = (200000 : ℝ) * (1 / δ) * ((n : ℝ) / L) ^ 4 * (L / li) ^ 4 := by
      dsimp only [pi]; field_simp [hδ0.ne', hli_pos.ne', hL_pos.ne', hn_pos.ne']; ring
    have hpl_ge1 : 1 ≤ paperLog ((n : ℝ) / (L * δ)) := paperLog_ge_one _
    have hlog_nd : Real.log ((n : ℝ) / (L * δ)) ≤ paperLog ((n : ℝ) / (L * δ)) := by
      have := log_le_paperLog_mul_log_two (x := (n : ℝ) / (L * δ))
      nlinarith [log_two_le_seven_tenths, paperLog_pos ((n : ℝ) / (L * δ))]
    have hlog_200k : Real.log 200000 ≤ 13 := by
      have hlt : (200000 : ℝ) ≤ (2 : ℝ) ^ 18 := by norm_num
      calc Real.log 200000 ≤ Real.log ((2 : ℝ) ^ 18) := Real.log_le_log (by norm_num) hlt
        _ = 18 * Real.log 2 := Real.log_pow _ 18
        _ ≤ 18 * (7 / 10) := mul_le_mul_of_nonneg_left log_two_le_seven_tenths (by norm_num)
        _ ≤ 13 := by norm_num
    have h1d : Real.log (1 / δ) ≤ Real.log ((n : ℝ) / (L * δ)) := by
      apply Real.log_le_log (div_pos one_pos hδ0)
      rw [div_le_div_iff₀ hδ0 (mul_pos hL_pos hδ0)]; nlinarith
    have hnL : Real.log ((n : ℝ) / L) ≤ Real.log ((n : ℝ) / (L * δ)) := by
      apply Real.log_le_log (div_pos hn_pos hL_pos)
      rw [div_le_div_iff₀ hL_pos (mul_pos hL_pos hδ0)]
      have : 0 < (n : ℝ) * L := mul_pos hn_pos hL_pos
      nlinarith
    rw [hrew, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    linarith only [hlog_200k, h1d, hnL, hlog_nd, hpl_ge1, hlog_Lli_nn]
  set LogTerm := paperLog ((n : ℝ) / (L * δ)) + Real.log (L / li)
  have hLogTerm_ge1 : 1 ≤ LogTerm := by linarith [paperLog_ge_one ((n : ℝ) / (L * δ))]
  have hL2_ge1 : (1 : ℝ) ≤ L ^ 2 := one_le_pow₀ hL
  have h1_prod : (1 : ℝ) ≤ (L ^ 2 * (1024 * li ^ 2)) * Real.log (2 / pi) := by
    have hmul1 : (1 : ℝ) ≤ L ^ 2 * (1024 * li ^ 2) := by
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ L ^ 2 * (1024 * li ^ 2) := mul_le_mul hL2_ge1 hli2_ge zero_le_one (sq_nonneg L)
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ (L ^ 2 * (1024 * li ^ 2)) * Real.log (2 / pi) :=
        mul_le_mul hmul1 hlog_ge1 zero_le_one (by linarith only [hmul1])
  have hnn : 0 ≤ L ^ 2 * li ^ 2 * LogTerm := mul_nonneg (mul_nonneg (sq_nonneg L) (sq_nonneg li)) (by linarith)
  have hmBell_le : 2 * (mBell : ℝ) ≤ 2 * 10 ^ 9 * L ^ 2 * li ^ 2 * LogTerm := by
    have hlt : (mBell : ℝ) < 32 * ηi ^ (-4 : ℤ) * Real.log (2 / pi) + 1 :=
      Nat.ceil_lt_add_one (by rw [hη4_eq]; positivity)
    rw [hη4_eq] at hlt
    have hli4_le : li ^ 4 ≤ L ^ 2 * li ^ 2 := by
      have hsq : li ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hli_pos.le hli_le_L 2
      calc li ^ 4 = li ^ 2 * li ^ 2 := by ring
        _ ≤ L ^ 2 * li ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg li)
    have hmul2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hli4_le (show (0 : ℝ) ≤ 32 * 1048576 by norm_num))
      (by linarith : 0 ≤ Real.log (2 / pi))
    have h2 : 2 * (mBell : ℝ) ≤ 2 * (33 * 1048576 * L ^ 2 * li ^ 2 * Real.log (2 / pi)) := by
      linarith only [hlt, hmul2, h1_prod,
        show 1048576 * L ^ 2 * li ^ 2 * Real.log (2 / pi) =
          1024 * ((L ^ 2 * (1024 * li ^ 2)) * Real.log (2 / pi)) by ring]
    have h3 := mul_le_mul_of_nonneg_left hlog_pi_le (show (0 : ℝ) ≤ 2 * (33 * 1048576 * L ^ 2 * li ^ 2) by positivity)
    linarith only [h2, h3, hnn,
      show 2 * (33 * 1048576 * L ^ 2 * li ^ 2) * (25 * LogTerm) =
        1730150400 * (L ^ 2 * li ^ 2 * LogTerm) by ring,
      show 2 * (10 : ℝ) ^ 9 * L ^ 2 * li ^ 2 * LogTerm =
        2000000000 * (L ^ 2 * li ^ 2 * LogTerm) by ring]
  have hri_le : (r_i : ℝ) ≤ 3072 * li ^ 2 * Real.log (2 / pi) := by
    have hlt : (r_i : ℝ) < 2 * ηi ^ (-2 : ℤ) * Real.log (2 / pi) + 1 :=
      Nat.ceil_lt_add_one (by rw [hη2_eq]; positivity)
    rw [hη2_eq] at hlt
    have h1_le : (1 : ℝ) ≤ 1024 * li ^ 2 * Real.log (2 / pi) := by
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ (1024 * li ^ 2) * Real.log (2 / pi) := mul_le_mul hli2_ge hlog_ge1 zero_le_one (by positivity)
    linarith only [hlt, h1_le]
  have hsingCap_le : (singCap : ℝ) ≤ 4098 * L ^ 2 := by
    have hcast_sc : (singCap : ℝ) = (Nat.floor (4 / ηi ^ 2) : ℝ) + ((min (Nat.floor h) (2 * n) : ℕ) : ℝ) := by
      dsimp only [singCap]; rw [Nat.cast_add]
    rw [hcast_sc]
    have h1 : (Nat.floor (4 / ηi ^ 2) : ℝ) ≤ 4096 * L ^ 2 := by
      have hη_inv : 1 / ηi ^ 2 ≤ 1024 * L ^ 2 := by
        rw [one_div, show (ηi ^ 2)⁻¹ = ηi ^ (-2 : ℤ) by rw [_root_.zpow_neg, zpow_ofNat], hη2_eq]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hli_pos.le hli_le_L 2) (by norm_num)
      have hfl := Nat.floor_le (div_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg ηi))
      linarith only [hfl, hη_inv, show 4 / ηi ^ 2 = 4 * (1 / ηi ^ 2) by ring]
    have h2 : ((min (Nat.floor h) (2 * n) : ℕ) : ℝ) ≤ 2 * L ^ 2 := by
      have hle1 : ((min (Nat.floor h) (2 * n) : ℕ) : ℝ) ≤ h :=
        (by exact_mod_cast Nat.min_le_left _ _ : ((min (Nat.floor h) (2 * n) : ℕ) : ℝ) ≤ (Nat.floor h : ℝ)).trans
          (Nat.floor_le (by dsimp [h]; positivity))
      have hle2 : ((min (Nat.floor h) (2 * n) : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
        exact_mod_cast Nat.min_le_right _ _
      have hsq : ((min (Nat.floor h) (2 * n) : ℕ) : ℝ) ^ 2 ≤ (2 * L ^ 2) ^ 2 := by
        have hprod : h * (2 * (n : ℝ)) = 2 * L ^ 4 := by dsimp [h]; field_simp [hn_pos.ne']
        have hm := mul_le_mul hle1 hle2 (Nat.cast_nonneg _) (by dsimp [h]; positivity)
        linarith only [hm, hprod, pow_nonneg hL_pos.le 4,
          show (2 * L ^ 2) ^ 2 = 4 * L ^ 4 by ring,
          show ((min (Nat.floor h) (2 * n) : ℕ) : ℝ) * ((min (Nat.floor h) (2 * n) : ℕ) : ℝ) =
            ((min (Nat.floor h) (2 * n) : ℕ) : ℝ) ^ 2 by ring]
      nlinarith only [hsq, Nat.cast_nonneg (α := ℝ) (min (Nat.floor h) (2 * n)), sq_nonneg L]
    linarith only [h1, h2]
  have hsing_cost : (singCap : ℝ) * (r_i : ℝ) ≤ 5 * 10 ^ 8 * L ^ 2 * li ^ 2 * LogTerm := by
    have h1 := mul_le_mul hsingCap_le hri_le (Nat.cast_nonneg _) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left hlog_pi_le (show (0 : ℝ) ≤ 4098 * L ^ 2 * (3072 * li ^ 2) by positivity)
    linarith only [h1, h2, hnn,
      show 4098 * L ^ 2 * (3072 * li ^ 2) * (25 * LogTerm) = 314726400 * (L ^ 2 * li ^ 2 * LogTerm) by ring,
      show 5 * (10 : ℝ) ^ 8 * L ^ 2 * li ^ 2 * LogTerm = 500000000 * (L ^ 2 * li ^ 2 * LogTerm) by ring]
  have hTcap_le : (Tcap : ℝ) ≤ 2 * 10 ^ 10 * L ^ 2 * li ^ 2 * LogTerm := by
    have hlog2n : Real.log (2 * (n : ℝ)) ≤ Real.log (2 / pi) + 64 * li ^ 2 := by
      have hsplit : 2 * (n : ℝ) = ((n : ℝ) / li) * (2 * li) := by field_simp [hli_pos.ne']
      rw [hsplit, Real.log_mul (by positivity) (by positivity)]
      have h1 : Real.log ((n : ℝ) / li) ≤ Real.log (2 / pi) := by
        apply Real.log_le_log (by positivity)
        dsimp only [pi]
        have hnli_ge1 : (1 : ℝ) ≤ (n : ℝ) / li := (one_le_div hli_pos).mpr (hli_le_L.trans hLn.le)
        have hpow : (n : ℝ) / li ≤ ((n : ℝ) / li) ^ 4 := by
          have h2 : (1 : ℝ) ≤ ((n : ℝ) / li) ^ 3 := one_le_pow₀ hnli_ge1
          have hm := mul_le_mul_of_nonneg_left h2 (div_nonneg hn_pos.le hli_pos.le)
          linarith only [hm, show (n : ℝ) / li * ((n : ℝ) / li) ^ 3 = ((n : ℝ) / li) ^ 4 by ring]
        have hrew : 2 / ((1 / 100000 : ℝ) * δ * (li / (n : ℝ)) ^ 4) = (200000 / δ) * ((n : ℝ) / li) ^ 4 := by
          field_simp [hδ0.ne', hli_pos.ne', hn_pos.ne']; ring
        rw [hrew]
        have h200k : (1 : ℝ) ≤ 200000 / δ := by rw [one_le_div hδ0]; linarith only [hδ1]
        have hm := mul_le_mul_of_nonneg_right h200k (pow_nonneg (div_nonneg hn_pos.le hli_pos.le) 4)
        linarith only [hpow, hm]
      have h2 : Real.log (2 * li) ≤ 64 * li ^ 2 := by
        have hl := Real.log_le_sub_one_of_pos (mul_pos zero_lt_two hli_pos)
        nlinarith only [hl, hli_gt]
      linarith only [h1, h2]
    have hlt : (Tcap : ℝ) < 50000 * L ^ 2 * ((r_i : ℝ) * Real.log 2 + 3 * Real.log (2 * (n : ℝ)) + 1) + 1 :=
      Nat.ceil_lt_add_one (by
        have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hlog2n_nn : 0 ≤ Real.log (2 * (n : ℝ)) := Real.log_nonneg (by linarith only [hn2])
        exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg L))
          (add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_pos one_lt_two).le)
            (mul_nonneg (by norm_num) hlog2n_nn)) zero_le_one))
    have hinner' : (r_i : ℝ) * Real.log 2 + 3 * Real.log (2 * (n : ℝ)) + 1 ≤ 7500 * li ^ 2 * Real.log (2 / pi) := by
      have h1 : (r_i : ℝ) * Real.log 2 ≤ 3072 * li ^ 2 * Real.log (2 / pi) := by
        have hm := mul_le_mul_of_nonneg_right hri_le (Real.log_pos one_lt_two).le
        have hln2 := log_two_le_seven_tenths
        have hnn_li : 0 ≤ 3072 * li ^ 2 * Real.log (2 / pi) :=
          mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg li)) (by linarith only [hlog_ge1])
        nlinarith only [hm, hln2, hnn_li]
      have h3 : 3 * Real.log (2 / pi) ≤ 3072 * li ^ 2 * Real.log (2 / pi) := by
        have := mul_le_mul_of_nonneg_right hli2_ge (show 0 ≤ 3 * Real.log (2 / pi) by linarith only [hlog_ge1])
        linarith only [this]
      have h4 : 192 * li ^ 2 ≤ 192 * li ^ 2 * Real.log (2 / pi) := by
        have := mul_le_mul_of_nonneg_left hlog_ge1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 192) (sq_nonneg li))
        linarith only [this]
      have h5 : (1 : ℝ) ≤ 1024 * li ^ 2 * Real.log (2 / pi) := by
        calc (1 : ℝ) = 1 * 1 := by ring
          _ ≤ (1024 * li ^ 2) * Real.log (2 / pi) :=
            mul_le_mul hli2_ge hlog_ge1 zero_le_one (mul_nonneg (by norm_num) (sq_nonneg li))
      linarith only [h1, hlog2n, h3, h4, h5]
    have hm1 := mul_le_mul_of_nonneg_left hinner' (mul_nonneg (by norm_num : (0 : ℝ) ≤ 50000) (sq_nonneg L))
    have hm2 := mul_le_mul_of_nonneg_left hlog_pi_le
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 50000) (sq_nonneg L))
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8524) (sq_nonneg li)))
    linarith only [hlt, hm1, h1_prod, hm2, hnn,
      show 50000 * L ^ 2 * (1024 * li ^ 2 * Real.log (2 / pi)) =
        50000 * ((L ^ 2 * (1024 * li ^ 2)) * Real.log (2 / pi)) by ring,
      show 50000 * L ^ 2 * (7500 * li ^ 2 * Real.log (2 / pi)) +
          50000 * L ^ 2 * (1024 * li ^ 2 * Real.log (2 / pi)) =
        50000 * L ^ 2 * (8524 * li ^ 2) * Real.log (2 / pi) by ring,
      show 50000 * L ^ 2 * (8524 * li ^ 2) * (25 * LogTerm) =
        10655000000 * (L ^ 2 * li ^ 2 * LogTerm) by ring,
      show 2 * (10 : ℝ) ^ 10 * L ^ 2 * li ^ 2 * LogTerm =
        20000000000 * (L ^ 2 * li ^ 2 * LogTerm) by ring]
  linarith only [hmBell_le, hsing_cost, hTcap_le, hnn,
    show 2 * (10 : ℝ) ^ 9 * L ^ 2 * li ^ 2 * LogTerm +
        (5 * 10 ^ 8 * L ^ 2 * li ^ 2 * LogTerm + 2 * (10 : ℝ) ^ 10 * L ^ 2 * li ^ 2 * LogTerm) =
      22500000000 * (L ^ 2 * li ^ 2 * LogTerm) by ring,
    show 5 * (10 : ℝ) ^ 10 * L ^ 2 * li ^ 2 * LogTerm =
      50000000000 * (L ^ 2 * li ^ 2 * LogTerm) by ring]

/-- Helper Lemma 5.5c: Real arithmetic copy-sum bound `∑_i N_i ≤ C * L^4 * paperLog(n / (L * δ))`
    using `x^2 * log(1/x) ≤ x` (`app_selection.tex:136–141`). -/
private lemma pairsSel_index_copies_le {n : ℕ} (hn : 2 ≤ n)
    (H : FermionicObjective n) (hlam : 0 < H.lambdaH)
    {ε δ : ℝ} (hε : 0 < ε) (hL : 1 ≤ H.lambdaH / ε) (hLn : H.lambdaH / ε < (n : ℝ))
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (i : Fin (2 * n)) :
    let hn1 : 1 ≤ n := by omega
    let L := H.lambdaH / ε
    ∀ t : AdaptiveBatchProtocol.Transcript (pairsSelIndexProtocol hn1 H i ε L δ),
      (AdaptiveBatchProtocol.transcriptCopies t : ℝ) ≤
        if 1 / 32 < H.commonWeight i / ε then
          5 * 10 ^ 10 * L ^ 2 * (H.commonWeight i / ε) ^ 2 *
            (paperLog ((n : ℝ) / (L * δ)) + Real.log (L / (H.commonWeight i / ε)))
        else 0 := by
  classical
  have _ := hlam
  intro hn1 L t
  have hli_le_L : H.commonWeight i / ε ≤ L :=
    div_le_div_of_nonneg_right (H.commonWeight_le_lambdaH i) hε.le
  unfold pairsSelIndexProtocol at t ⊢
  by_cases hact : 1 / 32 < H.commonWeight i / ε ∧ 0 < ε ∧ 1 ≤ L ∧ L < (n : ℝ) ∧ 0 < δ ∧ δ < 1 ∧
      H.commonWeight i / ε ≤ L
  · simp only [hact.1, ↓reduceIte]
    have hui : 0 < H.commonWeight i := by have := (lt_div_iff₀ hε).mp hact.1; linarith
    let li := H.commonWeight i / ε
    let ηi := ε / (32 * H.commonWeight i)
    let pi := (1 / 100000 : ℝ) * δ * (li / (n : ℝ)) ^ 4
    let h := L ^ 4 / (n : ℝ)
    let mBell := Nat.ceil (32 * ηi ^ (-4 : ℤ) * Real.log (2 / pi))
    let r_i := Nat.ceil (2 * ηi ^ (-2 : ℤ) * Real.log (2 / pi))
    let singCap := Nat.floor (4 / ηi ^ 2) + min (Nat.floor h) (2 * n)
    let Tcap := Nat.ceil (50000 * L ^ 2 * ((r_i : ℝ) * Real.log 2 + 3 * Real.log (2 * (n : ℝ)) + 1))
    have ht_nat : AdaptiveBatchProtocol.transcriptCopies t ≤ 2 * mBell + (singCap * r_i + Tcap) := by
      refine transcriptCopies_dite_le _ _ (fun hc t' => ?_) (fun hc _ => False.elim (hc hact)) t
      refine transcriptCopies_bind_le' _ _ (N₁ := 2 * mBell) (N₂ := singCap * r_i + Tcap) ?_ ?_ t'
      · intro tb
        have h1 := transcriptCopies_map_le _ _
          (fun ts => transcriptCopies_seqSteps_le (B := 2) 2 le_rfl (T := mBell) _ _ _ ts) tb
        omega
      · intro bEst t2
        refine transcriptCopies_ite_le _ _ ?_ (fun _ _ => Nat.zero_le _) t2
        intro hcov ts2
        have h2 := transcriptCopies_map_le _ _ (poolPairsStage2Pos_copies_le hn1 H i _ _ _ _ r_i Tcap) ts2
        exact h2.trans (Nat.add_le_add_right (Nat.mul_le_mul_right r_i hcov.1) Tcap)
    have hη_eq : ηi = 1 / (32 * li) := by
      dsimp only [ηi, li]; field_simp [hε.ne', hui.ne']
    have ht_real : (AdaptiveBatchProtocol.transcriptCopies t : ℝ) ≤
        2 * (mBell : ℝ) + ((singCap : ℝ) * (r_i : ℝ) + (Tcap : ℝ)) := by exact_mod_cast ht_nat
    have harith := pairsSel_index_copies_arith hn hL hLn hδ0 hδ1 hact.1 hli_le_L
    dsimp only [mBell, r_i, singCap, Tcap, h, pi] at ht_real
    rw [hη_eq] at ht_real
    exact ht_real.trans harith
  · have ht0 : AdaptiveBatchProtocol.transcriptCopies t = 0 := by
      have hle := transcriptCopies_dite_le (p := 1 / 32 < H.commonWeight i / ε ∧ 0 < ε ∧ 1 ≤ L ∧ L < (n : ℝ) ∧
        0 < δ ∧ δ < 1 ∧ H.commonWeight i / ε ≤ L) _ _ (N := 0)
        (fun hc _ => False.elim (hact hc)) (fun _ _ => le_rfl) t
      omega
    rw [ht0, Nat.cast_zero]
    split_ifs with hgt
    · exact False.elim (hact ⟨hgt, hε, hL, hLn, hδ0, hδ1, hli_le_L⟩)
    · exact le_rfl

/-- Helper Lemma 5.5d: Unconditional per-component Bell & Stage-2 failure probabilities `≤ p_i`
    for `pairsSelIndexProtocol`. -/
private lemma pairsSel_index_comp_fail_le {n : ℕ} (hn : 2 ≤ n)
    (H : FermionicObjective n) (i : Fin (2 * n))
    {ε L δ : ℝ} (hε : 0 < ε) (hL : 1 ≤ L) (hLn : L < (n : ℝ)) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hl_gt : 1 / 32 < H.commonWeight i / ε) (hl_le : H.commonWeight i / ε ≤ L)
    (ρ : MState (QubitVec n))
    {T : Finset (Fin (2 * n))} (hT : T ∈ singletonsAt n i ∪ (triplesAt n i).image (insert i)) :
    let hn1 : 1 ≤ n := by omega
    let ηi := ε / (32 * H.commonWeight i)
    let li := H.commonWeight i / ε
    let pi := (1 / 100000 : ℝ) * δ * (li / (n : ℝ)) ^ 4
    let h := L ^ 4 / (n : ℝ)
    let r_i := Nat.ceil (2 * ηi ^ (-2 : ℤ) * Real.log (2 / pi))
    let singCap := Nat.floor (4 / ηi ^ 2) + min (Nat.floor h) (2 * n)
    let Tcap := Nat.ceil (50000 * L ^ 2 * ((r_i : ℝ) * Real.log 2 + 3 * Real.log (2 * (n : ℝ)) + 1))
    let law := AdaptiveBatchProtocol.transcriptLaw (pairsSelIndexProtocol hn1 H i ε L δ) (AdaptiveBatchProtocol.iidSupply ρ)
    probEvent law (fun t => ηi ^ 2 / 4 < |(AdaptiveBatchProtocol.transcriptOut t).1 T - (H.componentZ ρ i T) ^ 2|) ≤ pi ∧
    probEvent law (fun t =>
      let bEst := (AdaptiveBatchProtocol.transcriptOut t).1
      let Ssing := (singletonsAt n i).filter (fun T' => ηi ^ 2 / 2 < bEst T')
      let Strip := (triplesAt n i).filter (fun e => ηi ^ 2 / 2 < bEst (insert i e))
      (Ssing.card ≤ singCap ∧
        ∀ e ∈ Strip, r_i ≤ (Finset.univ.filter (fun s : Fin Tcap =>
          e ∈ halvingGroup (pickHeavyMatching hn1 Strip) s.val)).card) ∧
      (T ∈ Ssing ∨ (T.erase i ∈ Strip ∧ T = insert i (T.erase i))) ∧
      ηi < |(AdaptiveBatchProtocol.transcriptOut t).2 T - H.componentZ ρ i T|) ≤ pi := by
  classical
  intro hn1 ηi li pi h r_i singCap Tcap law
  have hui : 0 < H.commonWeight i := by have := (lt_div_iff₀ hε).mp hl_gt; linarith
  have hact : 1 / 32 < H.commonWeight i / ε ∧ 0 < ε ∧ 1 ≤ L ∧ L < (n : ℝ) ∧ 0 < δ ∧ δ < 1 ∧
      H.commonWeight i / ε ≤ L := ⟨hl_gt, hε, hL, hLn, hδ0, hδ1, hl_le⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hli_pos : 0 < li := by linarith
  have hη0 : 0 < ηi := div_pos hε (mul_pos (by norm_num) hui)
  have hpi_pos : 0 < pi := by dsimp [pi]; positivity
  have hpi_lt1 : pi < 1 := by
    dsimp only [pi]
    have hrat : li / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (hl_le.trans hLn.le)
    have hpow : (li / (n : ℝ)) ^ 4 ≤ 1 := pow_le_one₀ (div_nonneg hli_pos.le hn_pos.le) hrat
    nlinarith
  have hlog_pos : 0 < Real.log (2 / pi) := Real.log_pos (by rw [one_lt_div hpi_pos]; linarith)
  set mBell := Nat.ceil (32 * ηi ^ (-4 : ℤ) * Real.log (2 / pi))
  have hmBell_pos : 0 < mBell := Nat.ceil_pos.mpr (by positivity)
  have hr_pos : 0 < r_i := Nat.ceil_pos.mpr (by positivity)
  have hexp_bell : 2 * Real.exp (-(mBell : ℝ) * (ηi ^ 2 / 4) ^ 2 / 2) ≤ pi := by
    have hge : 32 * ηi ^ (-4 : ℤ) * Real.log (2 / pi) ≤ (mBell : ℝ) := Nat.le_ceil _
    have harg : -(mBell : ℝ) * (ηi ^ 2 / 4) ^ 2 / 2 ≤ -Real.log (2 / pi) := by
      have hmul := mul_le_mul_of_nonneg_right hge (div_nonneg (sq_nonneg (ηi ^ 2 / 4)) zero_le_two)
      have hsimp : 32 * ηi ^ (-4 : ℤ) * Real.log (2 / pi) * ((ηi ^ 2 / 4) ^ 2 / 2) = Real.log (2 / pi) := by
        rw [_root_.zpow_neg, zpow_ofNat]; field_simp [hη0.ne']; ring
      linarith only [hmul, hsimp]
    calc 2 * Real.exp (-(mBell : ℝ) * (ηi ^ 2 / 4) ^ 2 / 2)
        ≤ 2 * Real.exp (-Real.log (2 / pi)) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) zero_le_two
      _ = 2 * (2 / pi)⁻¹ := by rw [Real.exp_neg, Real.exp_log (div_pos zero_lt_two hpi_pos)]
      _ = pi := by field_simp [hpi_pos.ne']
  have hexp_r : 2 * Real.exp (-(r_i : ℝ) * ηi ^ 2 / 2) ≤ pi := by
    have hge : 2 * ηi ^ (-2 : ℤ) * Real.log (2 / pi) ≤ (r_i : ℝ) := Nat.le_ceil _
    have harg : -(r_i : ℝ) * ηi ^ 2 / 2 ≤ -Real.log (2 / pi) := by
      have hmul := mul_le_mul_of_nonneg_right hge (div_nonneg (sq_nonneg ηi) zero_le_two)
      have hsimp : 2 * ηi ^ (-2 : ℤ) * Real.log (2 / pi) * (ηi ^ 2 / 2) = Real.log (2 / pi) := by
        rw [_root_.zpow_neg, zpow_ofNat]; field_simp [hη0.ne']
      linarith only [hmul, hsimp]
    calc 2 * Real.exp (-(r_i : ℝ) * ηi ^ 2 / 2)
        ≤ 2 * Real.exp (-Real.log (2 / pi)) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) zero_le_two
      _ = 2 * (2 / pi)⁻¹ := by rw [Real.exp_neg, Real.exp_log (div_pos zero_lt_two hpi_pos)]
      _ = pi := by field_simp [hpi_pos.ne']
  constructor
  · -- Part 1: Bell squared estimate failure `≤ pi`
    dsimp only [law]
    unfold pairsSelIndexProtocol
    rw [probEvent_dite_pos hact (E := fun p : (Finset (Fin (2 * n)) → ℝ) × (Finset (Fin (2 * n)) → ℝ) =>
        ηi ^ 2 / 4 < |p.1 T - (H.componentZ ρ i T) ^ 2|)]
    rw [probEvent_protocolBind (E := fun p : (Finset (Fin (2 * n)) → ℝ) × (Finset (Fin (2 * n)) → ℝ) =>
        ηi ^ 2 / 4 < |p.1 T - (H.componentZ ρ i T) ^ 2|)]
    let allSupps := singletonsAt n i ∪ (triplesAt n i).image (insert i)
    let eAll : Fin allSupps.card ≃ allSupps := (Fintype.equivFinOfCardEq (Fintype.card_coe allSupps)).symm
    let Lbell : Fin allSupps.card → Finset (Fin (2 * n)) := fun r => (eAll r).1
    let Pbell : AdaptiveBatchProtocol (QubitVec n) (Finset (Fin (2 * n)) → ℝ) 2 :=
      protocolMap
        (fun outcomes T =>
          if hT' : T ∈ allSupps then
            (mBell : ℝ)⁻¹ * ∑ t : Fin mBell, shiftedBellSample H i Lbell (eAll.symm ⟨T, hT'⟩) (outcomes t)
          else 0)
        (protocolSeqSteps (B := 2) 2 le_rfl (T := mBell)
          (fun _ => Fintype.card ((H.ι × H.ι) × (Fin allSupps.card → Bool)))
          (fun _ => card_shiftedBell_pos H i hui)
          (fun _ => shiftedBellPOVM H i hui Lbell))
    have hstep_bell : ∀ t₁ : AdaptiveBatchProtocol.Transcript Pbell,
        probEvent (AdaptiveBatchProtocol.transcriptLaw
            (let bEst := AdaptiveBatchProtocol.transcriptOut t₁
             let Ssing := (singletonsAt n i).filter (fun T' => ηi ^ 2 / 2 < bEst T')
             let Strip := (triplesAt n i).filter (fun e => ηi ^ 2 / 2 < bEst (insert i e))
             let pick := pickHeavyMatching hn1 Strip
             if Ssing.card ≤ singCap ∧
                 ∀ e ∈ Strip, r_i ≤ (Finset.univ.filter (fun s : Fin Tcap => e ∈ halvingGroup pick s.val)).card then
               protocolMap (fun est => (bEst, est))
                 (poolPairsStage2Pos hn1 H i hui Ssing Strip (Finset.filter_subset _ _) r_i Tcap)
             else .halt (bEst, fun _ => 0))
            (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t₂ => ηi ^ 2 / 4 < |(AdaptiveBatchProtocol.transcriptOut t₂).1 T - (H.componentZ ρ i T) ^ 2|) =
        if ηi ^ 2 / 4 < |(AdaptiveBatchProtocol.transcriptOut t₁) T - (H.componentZ ρ i T) ^ 2| then (1 : ℝ) else 0 := by
      intro t₁
      set bEst := AdaptiveBatchProtocol.transcriptOut t₁
      set Ssing := (singletonsAt n i).filter (fun T' => ηi ^ 2 / 2 < bEst T')
      set Strip := (triplesAt n i).filter (fun e => ηi ^ 2 / 2 < bEst (insert i e))
      by_cases hcov : Ssing.card ≤ singCap ∧
          ∀ e ∈ Strip, r_i ≤ (Finset.univ.filter (fun s : Fin Tcap =>
            e ∈ halvingGroup (pickHeavyMatching hn1 Strip) s.val)).card
      · rw [probEvent_ite_pos hcov (E := fun p : (Finset (Fin (2 * n)) → ℝ) × (Finset (Fin (2 * n)) → ℝ) =>
              ηi ^ 2 / 4 < |p.1 T - (H.componentZ ρ i T) ^ 2|),
            probEvent_protocolMap (E := fun p : (Finset (Fin (2 * n)) → ℝ) × (Finset (Fin (2 * n)) → ℝ) =>
              ηi ^ 2 / 4 < |p.1 T - (H.componentZ ρ i T) ^ 2|),
            probEvent_eq_expect]
        unfold probExpect
        dsimp only
        by_cases hlt : ηi ^ 2 / 4 < |bEst T - (H.componentZ ρ i T) ^ 2|
        · simp only [hlt, ↓reduceIte, mul_one]
          exact (AdaptiveBatchProtocol.transcriptLaw _ _).2
        · simp only [hlt, ↓reduceIte, mul_zero, Finset.sum_const_zero]
      · rw [probEvent_ite_neg hcov (E := fun p : (Finset (Fin (2 * n)) → ℝ) × (Finset (Fin (2 * n)) → ℝ) =>
              ηi ^ 2 / 4 < |p.1 T - (H.componentZ ρ i T) ^ 2|),
            probEvent_halt (E := fun p : (Finset (Fin (2 * n)) → ℝ) × (Finset (Fin (2 * n)) → ℝ) =>
              ηi ^ 2 / 4 < |p.1 T - (H.componentZ ρ i T) ^ 2|)]
    have heq_exp : probExpect (AdaptiveBatchProtocol.transcriptLaw Pbell (AdaptiveBatchProtocol.iidSupply ρ))
        (fun t₁ =>
          probEvent (AdaptiveBatchProtocol.transcriptLaw
              (let bEst := AdaptiveBatchProtocol.transcriptOut t₁
               let Ssing := (singletonsAt n i).filter (fun T' => ηi ^ 2 / 2 < bEst T')
               let Strip := (triplesAt n i).filter (fun e => ηi ^ 2 / 2 < bEst (insert i e))
               let pick := pickHeavyMatching hn1 Strip
               if Ssing.card ≤ singCap ∧
                   ∀ e ∈ Strip, r_i ≤ (Finset.univ.filter (fun s : Fin Tcap => e ∈ halvingGroup pick s.val)).card then
                 protocolMap (fun est => (bEst, est))
                   (poolPairsStage2Pos hn1 H i hui Ssing Strip (Finset.filter_subset _ _) r_i Tcap)
               else .halt (bEst, fun _ => 0))
              (AdaptiveBatchProtocol.iidSupply ρ))
            (fun t₂ => ηi ^ 2 / 4 < |(AdaptiveBatchProtocol.transcriptOut t₂).1 T - (H.componentZ ρ i T) ^ 2|)) =
        probExpect (AdaptiveBatchProtocol.transcriptLaw Pbell (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t₁ => if ηi ^ 2 / 4 < |(AdaptiveBatchProtocol.transcriptOut t₁) T - (H.componentZ ρ i T) ^ 2| then (1 : ℝ) else 0) := by
      unfold probExpect
      exact Finset.sum_congr rfl fun t₁ _ => congrArg _ (hstep_bell t₁)
    change probExpect (AdaptiveBatchProtocol.transcriptLaw Pbell (AdaptiveBatchProtocol.iidSupply ρ)) _ ≤ pi
    rw [heq_exp, ← probEvent_eq_expect]
    dsimp only [Pbell]
    rw [probEvent_protocolMap (E := fun bEst : Finset (Fin (2 * n)) → ℝ =>
        ηi ^ 2 / 4 < |bEst T - (H.componentZ ρ i T) ^ 2|)]
    have hT_all : T ∈ allSupps := hT
    simp only [hT_all, ↓reduceDIte]
    rw [probEvent_protocolSeqSteps (E := fun outs : Fin mBell → Fin (Fintype.card ((H.ι × H.ι) × (Fin allSupps.card → Bool))) =>
        ηi ^ 2 / 4 < |(mBell : ℝ)⁻¹ * ∑ t : Fin mBell, shiftedBellSample H i Lbell (eAll.symm ⟨T, hT⟩) (outs t) -
          (H.componentZ ρ i T) ^ 2|)]
    set r0 := eAll.symm ⟨T, hT⟩
    have hLr0 : Lbell r0 = T := congrArg Subtype.val (Equiv.apply_symm_apply eAll ⟨T, hT⟩)
    refine (probEvent_mono
        (probProdPi (fun _ : Fin mBell => (shiftedBellPOVM H i hui Lbell).measure (ρ ⊗ᴹ^ 2)))
        (F := fun outs => ηi ^ 2 / 4 ≤ |(mBell : ℝ)⁻¹ * ∑ t : Fin mBell, shiftedBellSample H i Lbell r0 (outs t) -
          (H.componentZ ρ i T) ^ 2|)
        (fun _ h => h.le)).trans ?_
    have hh := hoeffding_subset_avg
      (fun _ : Fin mBell => (shiftedBellPOVM H i hui Lbell).measure (ρ ⊗ᴹ^ 2))
      (fun _ y => shiftedBellSample H i Lbell r0 y)
      Finset.univ (by simpa using hmBell_pos)
      (fun _ _ y => shiftedBellSample_bounds H i Lbell r0 y)
      (μ := (H.componentZ ρ i T) ^ 2)
      (fun _ _ => by rw [shiftedBellPOVM_expect, hLr0])
      (τ := ηi ^ 2 / 4) (by positivity)
    rw [Finset.card_univ, Fintype.card_fin] at hh
    exact hh.trans hexp_bell
  · -- Part 2: Stage-2 conditional signed failure `≤ pi` unconditionally
    dsimp only [law]
    unfold pairsSelIndexProtocol
    let E2 : (Finset (Fin (2 * n)) → ℝ) × (Finset (Fin (2 * n)) → ℝ) → Prop := fun p =>
      let bEst := p.1
      let Ssing := (singletonsAt n i).filter (fun T' => ηi ^ 2 / 2 < bEst T')
      let Strip := (triplesAt n i).filter (fun e => ηi ^ 2 / 2 < bEst (insert i e))
      (Ssing.card ≤ singCap ∧
        ∀ e ∈ Strip, r_i ≤ (Finset.univ.filter (fun s : Fin Tcap =>
          e ∈ halvingGroup (pickHeavyMatching hn1 Strip) s.val)).card) ∧
      (T ∈ Ssing ∨ (T.erase i ∈ Strip ∧ T = insert i (T.erase i))) ∧
      ηi < |p.2 T - H.componentZ ρ i T|
    rw [probEvent_dite_pos hact (E := E2), probEvent_protocolBind (E := E2)]
    refine (probExpect_mono _ fun t₁ => ?_).trans (le_of_eq (probExpect_const _ pi))
    set bEst := AdaptiveBatchProtocol.transcriptOut t₁
    set Ssing := (singletonsAt n i).filter (fun T' => ηi ^ 2 / 2 < bEst T')
    set Strip := (triplesAt n i).filter (fun e => ηi ^ 2 / 2 < bEst (insert i e))
    by_cases hcov : Ssing.card ≤ singCap ∧
        ∀ e ∈ Strip, r_i ≤ (Finset.univ.filter (fun s : Fin Tcap =>
          e ∈ halvingGroup (pickHeavyMatching hn1 Strip) s.val)).card
    · rw [probEvent_ite_pos hcov (E := E2), probEvent_protocolMap (E := E2)]
      by_cases hTs : T ∈ Ssing
      · refine (probEvent_mono _ (F := fun t₂ => ηi < |(AdaptiveBatchProtocol.transcriptOut t₂) T - H.componentZ ρ i T|)
            (fun _ ht => ht.2.2)).trans ?_
        exact (poolPairsStage2Pos_fail_singleton hn1 H i hui Ssing Strip (Finset.filter_subset _ _)
          hr_pos ρ hTs hη0.le).trans hexp_r
      · by_cases hTt : T.erase i ∈ Strip ∧ T = insert i (T.erase i)
        · refine (probEvent_mono _ (F := fun t₂ => ηi < |(AdaptiveBatchProtocol.transcriptOut t₂) T - H.componentZ ρ i T|)
              (fun _ ht => ht.2.2)).trans ?_
          exact (poolPairsStage2Pos_fail_triple hn1 H i hui Ssing Strip (Finset.filter_subset _ _)
            hr_pos ρ hTs hTt (hcov.2 (T.erase i) hTt.1) hη0.le).trans hexp_r
        · have hff : ∀ t₂ : AdaptiveBatchProtocol.Transcript
              (poolPairsStage2Pos hn1 H i hui Ssing Strip (Finset.filter_subset _ _) r_i Tcap),
              ¬ E2 (bEst, AdaptiveBatchProtocol.transcriptOut t₂) := by
            intro t₂ he2; rcases he2.2.1 with h1 | h2
            · exact hTs h1
            · exact hTt h2
          simp only [probEvent, hff, Finset.filter_false, Finset.sum_empty]
          exact hpi_pos.le
    · rw [probEvent_ite_neg hcov (E := E2), probEvent_halt (E := E2)]
      have hff : ¬ E2 (bEst, fun _ => 0) := fun he2 => hcov he2.1
      simp only [hff, ↓reduceIte]
      exact hpi_pos.le

/-- Helper Lemma 5.5e: Transcript output extraction through `protocolBind`, `protocolMap`,
    protocol equality, and `protocolSeqFin`. -/
private lemma transcriptOut_protocolBind {d O₁ O₂ : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (Q₁ : AdaptiveBatchProtocol d O₁ B) (Q₂ : O₁ → AdaptiveBatchProtocol d O₂ B)
    (tq : AdaptiveBatchProtocol.Transcript (protocolBind Q₁ Q₂)) :
    ∃ (t1 : AdaptiveBatchProtocol.Transcript Q₁)
      (t2 : AdaptiveBatchProtocol.Transcript (Q₂ (AdaptiveBatchProtocol.transcriptOut t1))),
      AdaptiveBatchProtocol.transcriptOut tq = AdaptiveBatchProtocol.transcriptOut t2 := by
  induction Q₁ with
  | halt o => exact ⟨PUnit.unit, tq, rfl⟩
  | step _ _ _ _ _ next ihQ =>
    rcases tq with ⟨y, tq'⟩
    obtain ⟨t1, t2, heq⟩ := ihQ y tq'
    exact ⟨⟨y, t1⟩, t2, heq⟩

private lemma transcriptOut_protocolMap {d O₁ O₂ : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (f : O₁ → O₂) (Q : AdaptiveBatchProtocol d O₁ B)
    (tq : AdaptiveBatchProtocol.Transcript (protocolMap f Q)) :
    ∃ t1 : AdaptiveBatchProtocol.Transcript Q,
      AdaptiveBatchProtocol.transcriptOut tq = f (AdaptiveBatchProtocol.transcriptOut t1) := by
  induction Q with
  | halt o => exact ⟨PUnit.unit, rfl⟩
  | step _ _ _ _ _ next ihQ =>
    rcases tq with ⟨y, tq'⟩
    obtain ⟨t1, heq⟩ := ihQ y tq'
    exact ⟨⟨y, t1⟩, heq⟩

private lemma transcriptOut_protocol_eq {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    {P Q : AdaptiveBatchProtocol d Out B} (he : P = Q)
    (tP : AdaptiveBatchProtocol.Transcript P) :
    ∃ tQ : AdaptiveBatchProtocol.Transcript Q,
      AdaptiveBatchProtocol.transcriptOut tP = AdaptiveBatchProtocol.transcriptOut tQ := by
  subst he; exact ⟨tP, rfl⟩

private lemma transcriptOut_protocolSeqFin_coord {d Out : Type} [Fintype d] [DecidableEq d] {B r : ℕ}
    (P : Fin r → AdaptiveBatchProtocol d Out B)
    (ts : AdaptiveBatchProtocol.Transcript (protocolSeqFin P)) (j : Fin r) :
    ∃ tj : AdaptiveBatchProtocol.Transcript (P j),
      AdaptiveBatchProtocol.transcriptOut tj = (AdaptiveBatchProtocol.transcriptOut ts) j := by
  induction r with
  | zero => exact Fin.elim0 j
  | succ r ih =>
    change AdaptiveBatchProtocol.Transcript
      (protocolBind (P 0) fun x₀ => protocolMap (Fin.cons (α := fun _ => Out) x₀)
        (protocolSeqFin fun k => P k.succ)) at ts
    change ∃ tj : AdaptiveBatchProtocol.Transcript (P j),
      AdaptiveBatchProtocol.transcriptOut tj =
        (AdaptiveBatchProtocol.transcriptOut
          (P := protocolBind (P 0) fun x₀ => protocolMap (Fin.cons (α := fun _ => Out) x₀)
            (protocolSeqFin fun k => P k.succ)) ts) j
    obtain ⟨t0, tm, hm_eq⟩ := transcriptOut_protocolBind (P 0)
      (fun x₀ => protocolMap (Fin.cons (α := fun _ => Out) x₀) (protocolSeqFin (fun k => P k.succ))) ts
    obtain ⟨trest, hr_eq⟩ := transcriptOut_protocolMap (Fin.cons (α := fun _ => Out) (AdaptiveBatchProtocol.transcriptOut t0))
      (protocolSeqFin (fun k => P k.succ)) tm
    refine Fin.cases ?_ ?_ j
    · exact ⟨t0, by rw [hm_eq, hr_eq]; simp⟩
    · intro j'
      obtain ⟨tj', hj'⟩ := ih (fun k => P k.succ) trest j'
      exact ⟨tj', by rw [hm_eq, hr_eq]; simp [hj']⟩

private lemma candidate_component_mem_allSupps {n : ℕ} {isOcc : Fin n → Bool}
    (c : ExcitationCandidate n isOcc) {p : Fin (2 * n) × Finset (Fin (2 * n))}
    (hp : p ∈ c.components) :
    p.2 ∈ singletonsAt n p.1 ∪ (triplesAt n p.1).image (insert p.1) := by
  rcases Finset.mem_biUnion.mp hp with ⟨T, hTw, hpair⟩
  rcases Finset.mem_image.mp hpair with ⟨i', hi'T, hEq⟩
  have hi_eq : p.1 = i' := (Prod.mk.inj hEq).1.symm
  have hT_eq : p.2 = T := (Prod.mk.inj hEq).2.symm
  rcases Finset.mem_image.mp hTw with ⟨j₀, _, rfl⟩
  rw [hi_eq, hT_eq]
  rcases c.wordSupp_card_two_or_four j₀ with h2 | h4
  · apply Finset.mem_union_left
    have hc1 : ((c.wordSupp j₀).erase i').card = 1 := by rw [Finset.card_erase_of_mem hi'T, h2]
    rcases Finset.card_eq_one.mp hc1 with ⟨j, hj⟩
    have hji : j ≠ i' := fun heq => by
      have := Finset.notMem_erase i' (c.wordSupp j₀)
      rw [hj, ← heq] at this; exact this (Finset.mem_singleton_self j)
    refine Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩, ?_⟩
    rw [← Finset.insert_erase hi'T, hj]
  · apply Finset.mem_union_right
    refine Finset.mem_image.mpr ⟨(c.wordSupp j₀).erase i', ?_, Finset.insert_erase hi'T⟩
    rw [triplesAt_mem_iff]
    exact ⟨by rw [Finset.card_erase_of_mem hi'T, h4], Finset.notMem_erase i' _⟩

private lemma pairsSelIndexProtocol_inactive_zero {n : ℕ} (hn1 : 1 ≤ n)
    (H : FermionicObjective n) (i : Fin (2 * n)) (ε L δ : ℝ)
    (hnotact : ¬ (1 / 32 < H.commonWeight i / ε ∧ 0 < ε ∧ 1 ≤ L ∧ L < (n : ℝ) ∧ 0 < δ ∧ δ < 1 ∧
      H.commonWeight i / ε ≤ L))
    (tx : AdaptiveBatchProtocol.Transcript (pairsSelIndexProtocol hn1 H i ε L δ)) :
    (AdaptiveBatchProtocol.transcriptOut tx).2 = fun _ => 0 := by
  classical
  have hdef : pairsSelIndexProtocol hn1 H i ε L δ = .halt (fun _ => 0, fun _ => 0) := by
    unfold pairsSelIndexProtocol; exact dite_eq_right hnotact
  obtain ⟨ti', hti'⟩ := transcriptOut_protocol_eq hdef tx
  have h0 : AdaptiveBatchProtocol.transcriptOut ti' = (fun _ => 0, fun _ => 0) := rfl
  rw [hti', h0]

private lemma poolPairsStage2Pos_omitted_zero {n : ℕ} (hn1 : 1 ≤ n)
    (H : FermionicObjective n) (i : Fin (2 * n)) (hi : 0 < H.commonWeight i)
    (Ssing Strip : Finset (Finset (Fin (2 * n)))) (hStrip : Strip ⊆ triplesAt n i)
    (sShots Tcap : ℕ)
    (t : AdaptiveBatchProtocol.Transcript (poolPairsStage2Pos hn1 H i hi Ssing Strip hStrip sShots Tcap))
    {T : Finset (Fin (2 * n))} (hns1 : T ∉ Ssing)
    (hns2 : ¬ (T.erase i ∈ Strip ∧ T = insert i (T.erase i))) :
    (AdaptiveBatchProtocol.transcriptOut t) T = 0 := by
  unfold poolPairsStage2Pos at t ⊢
  dsimp only at t ⊢
  obtain ⟨tsing, tm2, htm2⟩ := transcriptOut_protocolBind _ _ t
  obtain ⟨ttrip, httrip⟩ := transcriptOut_protocolMap _ _ tm2
  rw [htm2, httrip]
  dsimp only
  rw [dite_eq_right hns1, ite_eq_right hns2]

private lemma pairsSelIndexProtocol_omitted_zero {n : ℕ} (hn1 : 1 ≤ n)
    (H : FermionicObjective n) (i : Fin (2 * n)) {ε L δ : ℝ}
    (hact : 1 / 32 < H.commonWeight i / ε ∧ 0 < ε ∧ 1 ≤ L ∧ L < (n : ℝ) ∧ 0 < δ ∧ δ < 1 ∧
      H.commonWeight i / ε ≤ L)
    (tx : AdaptiveBatchProtocol.Transcript (pairsSelIndexProtocol hn1 H i ε L δ))
    (T : Finset (Fin (2 * n)))
    (hns : let ηi := ε / (32 * H.commonWeight i)
      let bE := (AdaptiveBatchProtocol.transcriptOut tx).1
      ¬ (T ∈ (singletonsAt n i).filter (fun T' => ηi ^ 2 / 2 < bE T') ∨
         (T.erase i ∈ (triplesAt n i).filter (fun e => ηi ^ 2 / 2 < bE (insert i e)) ∧
          T = insert i (T.erase i)))) :
    (AdaptiveBatchProtocol.transcriptOut tx).2 T = 0 := by
  classical
  have hui : 0 < H.commonWeight i := by have := (lt_div_iff₀ hact.2.1).mp hact.1; linarith
  let li := H.commonWeight i / ε
  let ηi := ε / (32 * H.commonWeight i)
  let h := L ^ 4 / (n : ℝ)
  let pi := (1 / 100000 : ℝ) * δ * (li / (n : ℝ)) ^ 4
  let mBell := Nat.ceil (32 * ηi ^ (-4 : ℤ) * Real.log (2 / pi))
  let r_i := Nat.ceil (2 * ηi ^ (-2 : ℤ) * Real.log (2 / pi))
  let singCap := Nat.floor (4 / ηi ^ 2) + min (Nat.floor h) (2 * n)
  let Tcap := Nat.ceil (50000 * L ^ 2 * ((r_i : ℝ) * Real.log 2 + 3 * Real.log (2 * (n : ℝ)) + 1))
  let allSupps := singletonsAt n i ∪ (triplesAt n i).image (insert i)
  let eAll : Fin allSupps.card ≃ allSupps := (Fintype.equivFinOfCardEq (Fintype.card_coe allSupps)).symm
  let Lbell : Fin allSupps.card → Finset (Fin (2 * n)) := fun r => (eAll r).1
  let Pbell : AdaptiveBatchProtocol (QubitVec n) (Finset (Fin (2 * n)) → ℝ) 2 :=
    protocolMap
      (fun outcomes T' =>
        if hT' : T' ∈ allSupps then
          (mBell : ℝ)⁻¹ * ∑ t : Fin mBell, shiftedBellSample H i Lbell (eAll.symm ⟨T', hT'⟩) (outcomes t)
        else 0)
      (protocolSeqSteps (B := 2) 2 le_rfl (T := mBell)
        (fun _ => Fintype.card ((H.ι × H.ι) × (Fin allSupps.card → Bool)))
        (fun _ => card_shiftedBell_pos H i hui)
        (fun _ => shiftedBellPOVM H i hui Lbell))
  have hdef : pairsSelIndexProtocol hn1 H i ε L δ =
      protocolBind Pbell (fun bEst =>
        let Ssing := (singletonsAt n i).filter (fun T' => ηi ^ 2 / 2 < bEst T')
        let Strip := (triplesAt n i).filter (fun e => ηi ^ 2 / 2 < bEst (insert i e))
        let pick := pickHeavyMatching hn1 Strip
        if Ssing.card ≤ singCap ∧
            ∀ e ∈ Strip, r_i ≤ (Finset.univ.filter (fun s : Fin Tcap => e ∈ halvingGroup pick s.val)).card then
          protocolMap (fun est => (bEst, est))
            (poolPairsStage2Pos hn1 H i hui Ssing Strip (Finset.filter_subset _ _) r_i Tcap)
        else .halt (bEst, fun _ => 0)) := by
    unfold pairsSelIndexProtocol; exact dite_eq_left hact
  obtain ⟨tx1, htx1⟩ := transcriptOut_protocol_eq hdef tx
  obtain ⟨tb, t2, ht2⟩ := transcriptOut_protocolBind Pbell _ tx1
  let bEst := AdaptiveBatchProtocol.transcriptOut tb
  let Ssing := (singletonsAt n i).filter (fun T' => ηi ^ 2 / 2 < bEst T')
  let Strip := (triplesAt n i).filter (fun e => ηi ^ 2 / 2 < bEst (insert i e))
  by_cases hcv : Ssing.card ≤ singCap ∧
      ∀ e ∈ Strip, r_i ≤ (Finset.univ.filter (fun s : Fin Tcap =>
        e ∈ halvingGroup (pickHeavyMatching hn1 Strip) s.val)).card
  · obtain ⟨t2', ht2'⟩ := transcriptOut_protocol_eq (ite_eq_left hcv) t2
    obtain ⟨tp2, htp2⟩ := transcriptOut_protocolMap _ _ t2'
    have heq_out : AdaptiveBatchProtocol.transcriptOut tx = (bEst, AdaptiveBatchProtocol.transcriptOut tp2) := by
      rw [htx1, ht2, ht2', htp2]
    rw [heq_out] at hns ⊢
    dsimp only at hns ⊢
    exact poolPairsStage2Pos_omitted_zero hn1 H i hui Ssing Strip (Finset.filter_subset _ _) r_i Tcap tp2
      (fun h1 => hns (Or.inl h1)) (fun h2 => hns (Or.inr h2))
  · obtain ⟨t2', ht2'⟩ := transcriptOut_protocol_eq (ite_eq_right hcv) t2
    have heq_out : AdaptiveBatchProtocol.transcriptOut tx = (bEst, fun _ => 0) := by
      rw [htx1, ht2, ht2']; rfl
    rw [heq_out]

/-- Helper Lemma 5.5f: Stage-1 shortlist failure probability `≤ δ / 2` for `pool_selection_pairs_ub`
    (unified Markov on `B₀ + B₁ ≥ ⌊h⌋ + 1` covering both `h < 1` and `h ≥ 1`, plus union bound on `copt`). -/
private lemma pairsSel_stage1_fail_le {n : ℕ} (hn : 2 ≤ n) {isOcc : Fin n → Bool}
    (H : FermionicObjective n)
    {ε δ : ℝ} (hε : 0 < ε) (hL : 1 ≤ H.lambdaH / ε) (hLn : H.lambdaH / ε < (n : ℝ))
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (ρ : MState (QubitVec n))
    (copt : ExcitationCandidate n isOcc) :
    let hn1 : 1 ≤ n := by omega
    let L := H.lambdaH / ε
    let h := L ^ 4 / (n : ℝ)
    let kShort : ℕ := min (Nat.floor h + 1) (Finset.univ : Finset (ExcitationCandidate n isOcc)).card
    let Pstage1 := protocolSeqFin (fun i => pairsSelIndexProtocol hn1 H i ε L δ)
    probEvent (AdaptiveBatchProtocol.transcriptLaw Pstage1 (AdaptiveBatchProtocol.iidSupply ρ))
      (fun t => ¬ ∃ c' ∈ keepTopK (Finset.univ : Finset (ExcitationCandidate n isOcc))
          (fun c : ExcitationCandidate n isOcc => |c.estGrad H (fun i => ((AdaptiveBatchProtocol.transcriptOut t) i).2)|) kShort,
        |copt.grad H ρ| ≤ |c'.grad H ρ| + ε / 2) ≤ δ / 2 := by
  classical
  intro hn1 L h kShort Pstage1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hL_pos : (0 : ℝ) < L := by linarith
  have hh_pos : 0 < h := div_pos (pow_pos hL_pos 4) hn_pos
  have hkShort_le : kShort ≤ (Finset.univ : Finset (ExcitationCandidate n isOcc)).card := Nat.min_le_right _ _
  let shortlistOf (out : Fin (2 * n) → (Finset (Fin (2 * n)) → ℝ) × (Finset (Fin (2 * n)) → ℝ)) :
      Finset (ExcitationCandidate n isOcc) :=
    keepTopK Finset.univ (fun c => |c.estGrad H (fun i => (out i).2)|) kShort
  have hshort_card : ∀ out, (shortlistOf out).card = kShort := fun out => keepTopK_card _ _ hkShort_le
  let isAct : Fin (2 * n) → Prop := fun i => 1 / 32 < H.commonWeight i / ε
  let ηOf : Fin (2 * n) → ℝ := fun i => ε / (32 * H.commonWeight i)
  let pOf : Fin (2 * n) → ℝ := fun i => (1 / 100000 : ℝ) * δ * ((H.commonWeight i / ε) / (n : ℝ)) ^ 4
  let allSuppsOf : Fin (2 * n) → Finset (Finset (Fin (2 * n))) := fun i =>
    singletonsAt n i ∪ (triplesAt n i).image (insert i)
  let covOkOf : Fin (2 * n) → (Finset (Fin (2 * n)) → ℝ) → Prop := fun i bEst =>
    let r_i := Nat.ceil (2 * (ηOf i) ^ (-2 : ℤ) * Real.log (2 / pOf i))
    let singCap := Nat.floor (4 / (ηOf i) ^ 2) + min (Nat.floor h) (2 * n)
    let Tcap := Nat.ceil (50000 * L ^ 2 * ((r_i : ℝ) * Real.log 2 + 3 * Real.log (2 * (n : ℝ)) + 1))
    let Ssing := (singletonsAt n i).filter (fun T' => (ηOf i) ^ 2 / 2 < bEst T')
    let Strip := (triplesAt n i).filter (fun e => (ηOf i) ^ 2 / 2 < bEst (insert i e))
    Ssing.card ≤ singCap ∧
      ∀ e ∈ Strip, r_i ≤ (Finset.univ.filter (fun s : Fin Tcap =>
        e ∈ halvingGroup (pickHeavyMatching hn1 Strip) s.val)).card
  let badBellOf : Fin (2 * n) → Finset (Fin (2 * n)) → (Finset (Fin (2 * n)) → ℝ) → Prop :=
    fun i T bEst => (ηOf i) ^ 2 / 4 < |bEst T - (H.componentZ ρ i T) ^ 2|
  let badSignedOf : Fin (2 * n) → Finset (Fin (2 * n)) →
      (Finset (Fin (2 * n)) → ℝ) → (Finset (Fin (2 * n)) → ℝ) → Prop :=
    fun i T bEst est =>
      let Ssing := (singletonsAt n i).filter (fun T' => (ηOf i) ^ 2 / 2 < bEst T')
      let Strip := (triplesAt n i).filter (fun e => (ηOf i) ^ 2 / 2 < bEst (insert i e))
      covOkOf i bEst ∧ (T ∈ Ssing ∨ (T.erase i ∈ Strip ∧ T = insert i (T.erase i))) ∧
      ηOf i < |est T - H.componentZ ρ i T|
  let allPairs : Finset (Fin (2 * n) × Finset (Fin (2 * n))) :=
    (Finset.univ.filter isAct).biUnion fun i => (allSuppsOf i).image fun T => (i, T)
  let B01 (out : Fin (2 * n) → (Finset (Fin (2 * n)) → ℝ) × (Finset (Fin (2 * n)) → ℝ)) : ℕ :=
    (allPairs.filter (fun p => badBellOf p.1 p.2 (out p.1).1)).card +
    (allPairs.filter (fun p => badSignedOf p.1 p.2 (out p.1).1 (out p.1).2)).card
  let law1 := AdaptiveBatchProtocol.transcriptLaw Pstage1 (AdaptiveBatchProtocol.iidSupply ρ)
  have hpair_probs : ∀ p ∈ allPairs,
      probEvent law1 (fun t => badBellOf p.1 p.2 ((AdaptiveBatchProtocol.transcriptOut t) p.1).1) ≤ pOf p.1 ∧
      probEvent law1 (fun t => badSignedOf p.1 p.2 ((AdaptiveBatchProtocol.transcriptOut t) p.1).1
          ((AdaptiveBatchProtocol.transcriptOut t) p.1).2) ≤ pOf p.1 := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨i, hiAct, hpair⟩
    rcases Finset.mem_image.mp hpair with ⟨T, hT, rfl⟩
    have hli_gt : 1 / 32 < H.commonWeight i / ε := (Finset.mem_filter.mp hiAct).2
    have hli_le : H.commonWeight i / ε ≤ L := div_le_div_of_nonneg_right (H.commonWeight_le_lambdaH i) hε.le
    have hboth := pairsSel_index_comp_fail_le hn H i hε hL hLn hδ0 hδ1 hli_gt hli_le ρ hT
    constructor
    · rw [probEvent_seqFin_coord (E := fun x : (Finset (Fin (2 * n)) → ℝ) × (Finset (Fin (2 * n)) → ℝ) =>
          badBellOf i T x.1)]
      exact hboth.1
    · rw [probEvent_seqFin_coord (E := fun x : (Finset (Fin (2 * n)) → ℝ) × (Finset (Fin (2 * n)) → ℝ) =>
          badSignedOf i T x.1 x.2)]
      exact hboth.2
  have hEB01 : probExpect law1 (fun t => (B01 (AdaptiveBatchProtocol.transcriptOut t) : ℝ)) ≤
      128 * (1 / 100000 : ℝ) * δ * h := by
    have hsum_eq : probExpect law1 (fun t => (B01 (AdaptiveBatchProtocol.transcriptOut t) : ℝ)) =
        ∑ p ∈ allPairs, (probEvent law1 (fun t => badBellOf p.1 p.2 ((AdaptiveBatchProtocol.transcriptOut t) p.1).1) +
          probEvent law1 (fun t => badSignedOf p.1 p.2 ((AdaptiveBatchProtocol.transcriptOut t) p.1).1
            ((AdaptiveBatchProtocol.transcriptOut t) p.1).2)) := by
      unfold probExpect
      have hcard : ∀ t : AdaptiveBatchProtocol.Transcript Pstage1,
          (B01 (AdaptiveBatchProtocol.transcriptOut t) : ℝ) =
          ∑ p ∈ allPairs, ((if badBellOf p.1 p.2 ((AdaptiveBatchProtocol.transcriptOut t) p.1).1 then (1 : ℝ) else 0) +
            (if badSignedOf p.1 p.2 ((AdaptiveBatchProtocol.transcriptOut t) p.1).1
              ((AdaptiveBatchProtocol.transcriptOut t) p.1).2 then (1 : ℝ) else 0)) := by
        intro t; dsimp only [B01]; rw [Nat.cast_add, Finset.card_filter, Finset.card_filter, Finset.sum_add_distrib]
        push_cast; rfl
      simp_rw [hcard, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib]
      simp only [probEvent_eq_expect, probExpect]
    rw [hsum_eq]
    have hsum_le : ∑ p ∈ allPairs, (probEvent law1 (fun t => badBellOf p.1 p.2 ((AdaptiveBatchProtocol.transcriptOut t) p.1).1) +
          probEvent law1 (fun t => badSignedOf p.1 p.2 ((AdaptiveBatchProtocol.transcriptOut t) p.1).1
            ((AdaptiveBatchProtocol.transcriptOut t) p.1).2)) ≤
        ∑ i : Fin (2 * n), (16 * (n : ℝ) ^ 3) * (2 * pOf i) := by
      have h1 : ∑ p ∈ allPairs, (probEvent law1 (fun t => badBellOf p.1 p.2 ((AdaptiveBatchProtocol.transcriptOut t) p.1).1) +
            probEvent law1 (fun t => badSignedOf p.1 p.2 ((AdaptiveBatchProtocol.transcriptOut t) p.1).1
              ((AdaptiveBatchProtocol.transcriptOut t) p.1).2)) ≤ ∑ p ∈ allPairs, (2 * pOf p.1) :=
        Finset.sum_le_sum fun p hp => by linarith only [(hpair_probs p hp).1, (hpair_probs p hp).2]
      refine h1.trans ?_
      have hdisj_i : ∀ i₁ ∈ Finset.univ.filter isAct, ∀ i₂ ∈ Finset.univ.filter isAct, i₁ ≠ i₂ →
          Disjoint ((allSuppsOf i₁).image fun T => (i₁, T)) ((allSuppsOf i₂).image fun T => (i₂, T)) := by
        intro i₁ _ i₂ _ hne; rw [Finset.disjoint_left]
        intro p h1 h2
        rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩
        exact hne (Prod.mk.inj heq).1.symm
      rw [Finset.sum_biUnion hdisj_i]
      refine (Finset.sum_le_sum fun i _ => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ => by
          dsimp [pOf]; positivity)
      rw [Finset.sum_image (fun _ _ _ _ heq => (Prod.mk.inj heq).2)]
      dsimp only
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard_supp : ((allSuppsOf i).card : ℝ) ≤ 16 * (n : ℝ) ^ 3 := by
        have h1 : (allSuppsOf i).card ≤ 2 * n + (2 * n) ^ 3 := by
          calc (allSuppsOf i).card ≤ (singletonsAt n i).card + ((triplesAt n i).image (insert i)).card :=
                Finset.card_union_le _ _
            _ ≤ 2 * n + (triplesAt n i).card := Nat.add_le_add (card_singletonsAt_le n i) Finset.card_image_le
            _ ≤ 2 * n + (2 * n) ^ 3 := Nat.add_le_add_left (card_triplesAt_le n i) _
        have h2 : 2 * n + (2 * n) ^ 3 ≤ 16 * n ^ 3 := by
          have : 2 * n ≤ (2 * n) ^ 3 := by
            have : 1 ≤ (2 * n) ^ 2 := by nlinarith
            nlinarith
          nlinarith
        exact_mod_cast h1.trans h2
      exact mul_le_mul_of_nonneg_right hcard_supp (by dsimp [pOf]; positivity)
    refine hsum_le.trans ?_
    have hsum_l4 : ∑ i : Fin (2 * n), (H.commonWeight i / ε) ^ 4 ≤ 4 * L ^ 4 := by
      simp_rw [div_pow, ← Finset.sum_div]
      calc (∑ i : Fin (2 * n), (H.commonWeight i) ^ 4) / ε ^ 4 ≤ (4 * H.lambdaH ^ 4) / ε ^ 4 :=
            div_le_div_of_nonneg_right H.sum_commonWeight_pow_four_le (pow_nonneg hε.le 4)
        _ = 4 * L ^ 4 := by dsimp [L]; rw [div_pow]; ring
    have hpull : ∑ i : Fin (2 * n), (16 * (n : ℝ) ^ 3) * (2 * pOf i) =
        (32 * (1 / 100000 : ℝ) * δ / (n : ℝ)) * ∑ i : Fin (2 * n), (H.commonWeight i / ε) ^ 4 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [pOf]; rw [div_pow]; field_simp [hn_pos.ne']; ring
    rw [hpull]
    calc (32 * (1 / 100000 : ℝ) * δ / (n : ℝ)) * ∑ i : Fin (2 * n), (H.commonWeight i / ε) ^ 4
        ≤ (32 * (1 / 100000 : ℝ) * δ / (n : ℝ)) * (4 * L ^ 4) :=
          mul_le_mul_of_nonneg_left hsum_l4 (by positivity)
      _ = 128 * (1 / 100000 : ℝ) * δ * h := by dsimp [h]; ring
  have hmarkov_B01 : probEvent law1 (fun t => Nat.floor h + 1 ≤ B01 (AdaptiveBatchProtocol.transcriptOut t)) ≤
      128 * (1 / 100000 : ℝ) * δ := by
    have hfl_gt : h < (Nat.floor h : ℝ) + 1 := Nat.lt_floor_add_one h
    have hthr_pos : (0 : ℝ) < (Nat.floor h : ℝ) + 1 := by linarith
    have h1 : probEvent law1 (fun t => Nat.floor h + 1 ≤ B01 (AdaptiveBatchProtocol.transcriptOut t)) *
        ((Nat.floor h : ℝ) + 1) ≤ probExpect law1 (fun t => (B01 (AdaptiveBatchProtocol.transcriptOut t) : ℝ)) := by
      rw [probEvent_eq_expect, mul_comm, ← probExpect_smul]
      refine probExpect_mono law1 fun t => ?_
      split_ifs with hge
      · have hcast : (Nat.floor h : ℝ) + 1 ≤ (B01 (AdaptiveBatchProtocol.transcriptOut t) : ℝ) := by
          exact_mod_cast hge
        simpa using hcast
      · simp [Nat.cast_nonneg]
    rw [← le_div_iff₀ hthr_pos] at h1
    refine h1.trans ?_
    calc probExpect law1 (fun t => (B01 (AdaptiveBatchProtocol.transcriptOut t) : ℝ)) / ((Nat.floor h : ℝ) + 1)
        ≤ (128 * (1 / 100000 : ℝ) * δ * h) / ((Nat.floor h : ℝ) + 1) :=
          div_le_div_of_nonneg_right hEB01 hthr_pos.le
      _ ≤ (128 * (1 / 100000 : ℝ) * δ * h) / h :=
          div_le_div_of_nonneg_left (by positivity) hh_pos hfl_gt.le
      _ = 128 * (1 / 100000 : ℝ) * δ := mul_div_cancel_right₀ _ hh_pos.ne'
  have hcopt_fail : probEvent law1 (fun t => ∃ p ∈ copt.components, isAct p.1 ∧
        (badBellOf p.1 p.2 ((AdaptiveBatchProtocol.transcriptOut t) p.1).1 ∨
         badSignedOf p.1 p.2 ((AdaptiveBatchProtocol.transcriptOut t) p.1).1
           ((AdaptiveBatchProtocol.transcriptOut t) p.1).2)) ≤
      64 * (1 / 100000 : ℝ) * δ := by
    refine (probEvent_biUnion_le law1 copt.components _).trans ?_
    have hper : ∀ p ∈ copt.components,
        probEvent law1 (fun t => isAct p.1 ∧
          (badBellOf p.1 p.2 ((AdaptiveBatchProtocol.transcriptOut t) p.1).1 ∨
           badSignedOf p.1 p.2 ((AdaptiveBatchProtocol.transcriptOut t) p.1).1
             ((AdaptiveBatchProtocol.transcriptOut t) p.1).2)) ≤
          2 * ((1 / 100000 : ℝ) * δ) := by
      intro p hp
      by_cases ha : isAct p.1
      · have hp_mem : p ∈ allPairs :=
          Finset.mem_biUnion.mpr ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩,
            Finset.mem_image.mpr ⟨p.2, candidate_component_mem_allSupps copt hp, Prod.mk.eta⟩⟩
        have hsub := probEvent_mono law1
          (E := fun t => isAct p.1 ∧ (badBellOf p.1 p.2 ((AdaptiveBatchProtocol.transcriptOut t) p.1).1 ∨
            badSignedOf p.1 p.2 ((AdaptiveBatchProtocol.transcriptOut t) p.1).1
              ((AdaptiveBatchProtocol.transcriptOut t) p.1).2))
          (F := fun t => badBellOf p.1 p.2 ((AdaptiveBatchProtocol.transcriptOut t) p.1).1 ∨
            badSignedOf p.1 p.2 ((AdaptiveBatchProtocol.transcriptOut t) p.1).1
              ((AdaptiveBatchProtocol.transcriptOut t) p.1).2)
          (fun _ h => h.2)
        have hu := probEvent_union_le law1
          (fun t => badBellOf p.1 p.2 ((AdaptiveBatchProtocol.transcriptOut t) p.1).1)
          (fun t => badSignedOf p.1 p.2 ((AdaptiveBatchProtocol.transcriptOut t) p.1).1
            ((AdaptiveBatchProtocol.transcriptOut t) p.1).2)
        have hbp := hpair_probs p hp_mem
        have hp_le : pOf p.1 ≤ (1 / 100000 : ℝ) * δ := by
          dsimp only [pOf]
          have hli_le : H.commonWeight p.1 / ε ≤ L := div_le_div_of_nonneg_right (H.commonWeight_le_lambdaH p.1) hε.le
          have hrat : (H.commonWeight p.1 / ε) / (n : ℝ) ≤ 1 :=
            (div_le_one hn_pos).mpr (hli_le.trans hLn.le)
          have hpow : ((H.commonWeight p.1 / ε) / (n : ℝ)) ^ 4 ≤ 1 :=
            pow_le_one₀ (div_nonneg (div_nonneg (H.commonWeight_nonneg p.1) hε.le) hn_pos.le) hrat
          nlinarith
        linarith only [hsub, hu, hbp.1, hbp.2, hp_le]
      · simp only [ha, false_and, probEvent, Finset.filter_false, Finset.sum_empty]
        positivity
    calc ∑ p ∈ copt.components, _ ≤ ∑ _p ∈ copt.components, (2 * ((1 / 100000 : ℝ) * δ)) :=
          Finset.sum_le_sum hper
      _ = (copt.components.card : ℝ) * (2 * ((1 / 100000 : ℝ) * δ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 32 * (2 * ((1 / 100000 : ℝ) * δ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast copt.card_components_le) (by positivity)
      _ = 64 * (1 / 100000 : ℝ) * δ := by ring
  have hu := probEvent_union_le law1
    (fun t => Nat.floor h + 1 ≤ B01 (AdaptiveBatchProtocol.transcriptOut t))
    (fun t => ∃ p ∈ copt.components, isAct p.1 ∧
      (badBellOf p.1 p.2 ((AdaptiveBatchProtocol.transcriptOut t) p.1).1 ∨
       badSignedOf p.1 p.2 ((AdaptiveBatchProtocol.transcriptOut t) p.1).1
         ((AdaptiveBatchProtocol.transcriptOut t) p.1).2))
  refine (?_ : _ ≤ probEvent law1 (fun t => (Nat.floor h + 1 ≤ B01 (AdaptiveBatchProtocol.transcriptOut t)) ∨
        ∃ p ∈ copt.components, isAct p.1 ∧
          (badBellOf p.1 p.2 ((AdaptiveBatchProtocol.transcriptOut t) p.1).1 ∨
           badSignedOf p.1 p.2 ((AdaptiveBatchProtocol.transcriptOut t) p.1).1
             ((AdaptiveBatchProtocol.transcriptOut t) p.1).2))).trans
    (by linarith only [hu, hmarkov_B01, hcopt_fail, hδ0])
  unfold probEvent
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun t ht => ?_) (fun _ _ _ => prob_nonneg _ _)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
  have hbad1 : ¬ ∃ c' ∈ shortlistOf (AdaptiveBatchProtocol.transcriptOut t),
      |copt.grad H ρ| ≤ |c'.grad H ρ| + ε / 2 := ht
  by_contra hgood; push Not at hgood
  rcases hgood with ⟨hB_lt, hcopt_ok⟩
  set out := AdaptiveBatchProtocol.transcriptOut t
  have hall_cov : ∀ i : Fin (2 * n), isAct i → covOkOf i (out i).1 := by
    intro i hiAct
    have hli_le := div_le_div_of_nonneg_right (H.commonWeight_le_lambdaH i) hε.le
    have hB0i : ((allSuppsOf i).filter (fun T => badBellOf i T (out i).1)).card ≤ Nat.floor h := by
      have hinj : ((allSuppsOf i).filter (fun T => badBellOf i T (out i).1)).card ≤
          (allPairs.filter (fun p => badBellOf p.1 p.2 (out p.1).1)).card := by
        refine Finset.card_le_card_of_injOn (fun T => (i, T)) ?_ (fun _ _ _ _ h => (Prod.mk.inj h).2)
        intro T hT
        rcases Finset.mem_filter.mp hT with ⟨hTs, hbb⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨i,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiAct⟩, Finset.mem_image_of_mem _ hTs⟩, hbb⟩
      dsimp only [B01] at hB_lt
      omega
    exact pairsSel_stage2_cov_of_B0_le hn H i hε hL hLn hiAct hli_le ρ (out i).1 _ _ (Nat.le_ceil _) hB0i
  have hcomp_ok : ∀ (c : ExcitationCandidate n isOcc) (p : Fin (2 * n) × Finset (Fin (2 * n))),
      p ∈ c.components →
      (isAct p.1 → ¬ badBellOf p.1 p.2 (out p.1).1 ∧ ¬ badSignedOf p.1 p.2 (out p.1).1 (out p.1).2) →
      H.commonWeight p.1 * |(out p.1).2 p.2 - H.componentZ ρ p.1 p.2| ≤ (ε / 4) / 8 := by
    intro c p hp hnotbad
    by_cases ha : isAct p.1
    · obtain ⟨hnbB, hnbS⟩ := hnotbad ha
      have hui : 0 < H.commonWeight p.1 := by have := (lt_div_iff₀ hε).mp ha; linarith
      have hcov := hall_cov p.1 ha
      have hη0 : 0 < ηOf p.1 := div_pos hε (mul_pos (by norm_num) hui)
      have hTsupp : p.2 ∈ allSuppsOf p.1 := candidate_component_mem_allSupps c hp
      let Ssing := (singletonsAt n p.1).filter (fun T' => (ηOf p.1) ^ 2 / 2 < (out p.1).1 T')
      let Strip := (triplesAt n p.1).filter (fun e => (ηOf p.1) ^ 2 / 2 < (out p.1).1 (insert p.1 e))
      have herr_η : |(out p.1).2 p.2 - H.componentZ ρ p.1 p.2| ≤ ηOf p.1 := by
        by_cases hsurv : p.2 ∈ Ssing ∨ (p.2.erase p.1 ∈ Strip ∧ p.2 = insert p.1 (p.2.erase p.1))
        · by_contra hgt; push Not at hgt; exact hnbS ⟨hcov, hsurv, hgt⟩
        · have hnot_big : ¬ ((ηOf p.1) ^ 2 / 2 < (out p.1).1 p.2) := by
            intro hbig; apply hsurv
            rcases Finset.mem_union.mp hTsupp with hS | hImg
            · exact Or.inl (Finset.mem_filter.mpr ⟨hS, hbig⟩)
            · rcases Finset.mem_image.mp hImg with ⟨e, he, heq⟩
              have herase : p.2.erase p.1 = e := by rw [← heq]; exact Finset.erase_insert (triplesAt_mem_iff.mp he).2
              exact Or.inr ⟨by rw [herase]; exact Finset.mem_filter.mpr ⟨he, by rwa [heq]⟩, by rw [herase, heq]⟩
          have hbell_ok : |(out p.1).1 p.2 - (H.componentZ ρ p.1 p.2) ^ 2| ≤ (ηOf p.1) ^ 2 / 4 := not_lt.mp hnbB
          have hz_le : |H.componentZ ρ p.1 p.2| ≤ ηOf p.1 := by
            have h1 := abs_sub_le_iff.mp hbell_ok
            have hle := not_lt.mp hnot_big
            have hsq : |H.componentZ ρ p.1 p.2| ^ 2 ≤ (ηOf p.1) ^ 2 := by
              rw [sq_abs]; linarith only [h1.2, hle, sq_nonneg (ηOf p.1)]
            nlinarith only [hsq, abs_nonneg (H.componentZ ρ p.1 p.2), hη0]
          have hout0 : (out p.1).2 p.2 = 0 := by
            obtain ⟨ti, hti⟩ := transcriptOut_protocolSeqFin_coord (fun k => pairsSelIndexProtocol hn1 H k ε L δ) t p.1
            have hact_p : 1 / 32 < H.commonWeight p.1 / ε ∧ 0 < ε ∧ 1 ≤ L ∧ L < (n : ℝ) ∧ 0 < δ ∧ δ < 1 ∧
                H.commonWeight p.1 / ε ≤ L :=
              ⟨ha, hε, hL, hLn, hδ0, hδ1, div_le_div_of_nonneg_right (H.commonWeight_le_lambdaH p.1) hε.le⟩
            have h0 := pairsSelIndexProtocol_omitted_zero hn1 H p.1 hact_p ti p.2 (by rwa [hti])
            rwa [hti] at h0
          rw [hout0, zero_sub, abs_neg]
          exact hz_le
      have hmul := mul_le_mul_of_nonneg_left herr_η hui.le
      have hsimp : H.commonWeight p.1 * ηOf p.1 = (ε / 4) / 8 := by
        dsimp only [ηOf]; field_simp [hui.ne']; ring
      linarith only [hmul, hsimp]
    · have hle32 : H.commonWeight p.1 / ε ≤ 1 / 32 := not_lt.mp ha
      have hu_le : H.commonWeight p.1 ≤ ε / 32 := by
        have := (div_le_iff₀ hε).mp hle32; linarith
      have hout0 : (out p.1).2 = fun _ => 0 := by
        obtain ⟨ti, hti⟩ := transcriptOut_protocolSeqFin_coord (fun k => pairsSelIndexProtocol hn1 H k ε L δ) t p.1
        have hnotact : ¬ (1 / 32 < H.commonWeight p.1 / ε ∧ 0 < ε ∧ 1 ≤ L ∧ L < (n : ℝ) ∧ 0 < δ ∧ δ < 1 ∧
            H.commonWeight p.1 / ε ≤ L) := fun h => ha h.1
        have h0 := pairsSelIndexProtocol_inactive_zero hn1 H p.1 ε L δ hnotact ti
        rwa [hti] at h0
      rw [hout0, zero_sub, abs_neg]
      have hz1 : |H.componentZ ρ p.1 p.2| ≤ 1 := by
        have h1 := H.componentZ_anticomm_sum_sq_le_one ρ p.1 {p.2}
          (fun _ h1 _ h2 hne => False.elim (hne ((Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm)))
        simp only [Finset.sum_singleton] at h1
        have hsq : |H.componentZ ρ p.1 p.2| ^ 2 ≤ 1 ^ 2 := by rw [sq_abs]; linarith
        nlinarith [abs_nonneg (H.componentZ ρ p.1 p.2)]
      calc H.commonWeight p.1 * |H.componentZ ρ p.1 p.2|
          ≤ H.commonWeight p.1 * 1 := mul_le_mul_of_nonneg_left hz1 (H.commonWeight_nonneg p.1)
        _ ≤ (ε / 4) / 8 := by linarith
  have hcopt_err : |copt.estGrad H (fun i => (out i).2) - copt.grad H ρ| ≤ ε / 4 :=
    copt.estGrad_error_le H ρ (fun i => (out i).2) (div_nonneg hε.le (by norm_num)) fun p hp =>
      hcomp_ok copt p hp fun ha => hcopt_ok p hp ha
  let badCands := (Finset.univ : Finset (ExcitationCandidate n isOcc)).filter
    (fun c => ε / 4 < |c.estGrad H (fun i => (out i).2) - c.grad H ρ|)
  have hbad_card_le : badCands.card ≤ B01 out := by
    let badP := allPairs.filter (fun p => badBellOf p.1 p.2 (out p.1).1) ∪
      allPairs.filter (fun p => badSignedOf p.1 p.2 (out p.1).1 (out p.1).2)
    have hbad_exists : ∀ c ∈ badCands, ∃ p ∈ badP, p ∈ c.components := by
      intro c hc
      have herr := (Finset.mem_filter.mp hc).2
      by_contra hall; push Not at hall
      have hle := c.estGrad_error_le H ρ (fun i => (out i).2) (τ := ε / 4) (div_nonneg hε.le (by norm_num)) fun p hp => by
        refine hcomp_ok c p hp fun ha => ?_
        have hp_mem : p ∈ allPairs :=
          Finset.mem_biUnion.mpr ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩,
            Finset.mem_image.mpr ⟨p.2, candidate_component_mem_allSupps c hp, Prod.mk.eta⟩⟩
        constructor
        · intro hbb; exact hall p (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp_mem, hbb⟩)) hp
        · intro hbs; exact hall p (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp_mem, hbs⟩)) hp
      exact not_le.mpr herr hle
    have hle_P : badCands.card ≤ badP.card := by
      refine Finset.card_le_card_of_injOn
        (fun c => if h : c ∈ badCands then Classical.choose (hbad_exists c h) else (⟨0, by omega⟩, ∅))
        (fun c hc => by
          dsimp only
          rw [dite_eq_left (Finset.mem_coe.mp hc)]
          exact Finset.mem_coe.mpr (Classical.choose_spec (hbad_exists c (Finset.mem_coe.mp hc))).1)
        (fun c₁ h1 c₂ h2 heq => by
          dsimp only at heq
          rw [dite_eq_left (Finset.mem_coe.mp h1), dite_eq_left (Finset.mem_coe.mp h2)] at heq
          have hm1 := (Classical.choose_spec (hbad_exists c₁ (Finset.mem_coe.mp h1))).2
          have hm2 := (Classical.choose_spec (hbad_exists c₂ (Finset.mem_coe.mp h2))).2
          rw [← heq] at hm2
          exact ExcitationCandidate.component_unique_candidate hm1 hm2)
    exact hle_P.trans (Finset.card_union_le _ _)
  apply hbad1
  by_cases hfull : (Finset.univ : Finset (ExcitationCandidate n isOcc)).card ≤ Nat.floor h + 1
  · have hk_all : kShort = (Finset.univ : Finset (ExcitationCandidate n isOcc)).card := min_eq_right hfull
    have hall_eq : shortlistOf out = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [hshort_card out, hk_all, Finset.card_univ])
    exact ⟨copt, by rw [hall_eq]; exact Finset.mem_univ copt, by linarith⟩
  · have hk_fl : kShort = Nat.floor h + 1 := min_eq_left (by omega)
    have hlt_k : badCands.card < kShort := by omega
    have hex := keepTopK_approx_max Finset.univ (fun c => c.estGrad H (fun i => (out i).2))
      (fun c => c.grad H ρ) hkShort_le (Finset.mem_univ copt) (div_nonneg hε.le (by norm_num))
      hcopt_err hlt_k
    have hrew : 2 * (ε / 4) = ε / 2 := by ring
    rw [hrew] at hex
    exact hex

/-- **Two-copy selection upper bound (`app_selection.tex:76–142`, `eq:choose-bounds`, Blueprint §4.7):**
    For any even ≤2-body fermionic objective `H` (`λ_H > 0`, `n ≥ 2`, `L = λ_H / ε ≥ 1`, `0 < δ < 1`)
    and any nonempty occupied-to-virtual excitation pool (`isOcc`), with `s = min(n, L)`, constructs
    a genuine two-copy adaptive protocol (`B = 2`) using `O(s^2 * L^2 * paperLog(n / (s * δ)))` copies
    (handling both `h = L^4 / n < 1` and `h ≥ 1`) that outputs a gate whose gradient magnitude is
    within `ε` of the global maximum with probability at least `1 - δ`. -/
theorem pool_selection_pairs_ub {n : ℕ} (hn : 2 ≤ n) {isOcc : Fin n → Bool}
    (hne : (Finset.univ : Finset (ExcitationCandidate n isOcc)).Nonempty)
    (H : FermionicObjective n) (hlam : 0 < H.lambdaH)
    {ε δ : ℝ} (hε : 0 < ε) (hL : 1 ≤ H.lambdaH / ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let L := H.lambdaH / ε
    let s := min (n : ℝ) L
    ∃ (N : ℕ) (P : AdaptiveBatchProtocol (QubitVec n) (ExcitationCandidate n isOcc) 2),
      (N : ℝ) ≤ 10 ^ 15 * s ^ 2 * L ^ 2 * paperLog ((n : ℝ) / (s * δ)) ∧
      (∀ t : AdaptiveBatchProtocol.Transcript P, AdaptiveBatchProtocol.transcriptCopies t ≤ N) ∧
      ∀ ρ : MState (QubitVec n),
        probEvent (AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => ∀ c : ExcitationCandidate n isOcc,
            |c.grad H ρ| ≤ |(AdaptiveBatchProtocol.transcriptOut t).grad H ρ| + ε) ≥ 1 - δ := by
  classical
  intro L s
  have hn1 : 1 ≤ n := by omega
  by_cases hLn : (n : ℝ) ≤ L
  · -- Regime `L ≥ n`: `s = n`; lift `pool_selection_single_ub` to `B = 2`!
    have hs : s = (n : ℝ) := min_eq_left hLn
    obtain ⟨N, P₁, hN, hcap, hprob⟩ := pool_selection_single_ub hn hne H hlam hε hL hδ0 hδ1
    refine ⟨N, protocolLiftBatch (by omega : 1 ≤ 2) P₁, ?_,
      fun t => transcriptCopies_liftBatch_le (by omega) P₁ hcap t,
      fun ρ => by
        rw [probEvent_protocolLiftBatch (E := fun out : ExcitationCandidate n isOcc =>
          ∀ c : ExcitationCandidate n isOcc, |c.grad H ρ| ≤ |out.grad H ρ| + ε)]
        exact hprob ρ⟩
    rw [hs]
    have hrew : (n : ℝ) / ((n : ℝ) * δ) = 1 / δ := by
      have hn_ne : (n : ℝ) ≠ 0 := by positivity
      field_simp [hn_ne, hδ0.ne']
    rw [hrew]
    have hnn : 0 ≤ (n : ℝ) ^ 2 * L ^ 2 * paperLog (1 / δ) :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (paperLog_pos _).le
    linarith [hN,
      show (10 : ℝ) ^ 14 * (n : ℝ) ^ 2 * L ^ 2 * paperLog (1 / δ) =
        (10 ^ 14 : ℝ) * ((n : ℝ) ^ 2 * L ^ 2 * paperLog (1 / δ)) by ring,
      show (10 : ℝ) ^ 15 * (n : ℝ) ^ 2 * L ^ 2 * paperLog (1 / δ) =
        (10 ^ 15 : ℝ) * ((n : ℝ) ^ 2 * L ^ 2 * paperLog (1 / δ)) by ring]
  · -- Regime `L < n`: `s = L`, `h = L^4 / n` (handles BOTH `h < 1` and `h ≥ 1`!)
    push Not at hLn
    have hs : s = L := min_eq_right hLn.le
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hL_pos : (0 : ℝ) < L := by linarith
    have hδ2_pos : 0 < δ / 2 := div_pos hδ0 zero_lt_two
    have hδ2_lt1 : δ / 2 < 1 := by linarith
    let cDefault : ExcitationCandidate n isOcc := Classical.choose hne
    let h := L ^ 4 / (n : ℝ)
    have hh_pos : 0 < h := div_pos (pow_pos hL_pos 4) hn_pos
    let kShort : ℕ := min (Nat.floor h + 1) (Finset.univ : Finset (ExcitationCandidate n isOcc)).card
    have hkShort_pos : 1 ≤ kShort := le_min (by omega) (Finset.card_pos.mpr hne)
    have hkShort_le : kShort ≤ (Finset.univ : Finset (ExcitationCandidate n isOcc)).card := Nat.min_le_right _ _
    let Pstage1 : AdaptiveBatchProtocol (QubitVec n)
        (Fin (2 * n) → (Finset (Fin (2 * n)) → ℝ) × (Finset (Fin (2 * n)) → ℝ)) 2 :=
      protocolSeqFin (fun i => pairsSelIndexProtocol hn1 H i ε L δ)
    let shortlistOf (out : Fin (2 * n) → (Finset (Fin (2 * n)) → ℝ) × (Finset (Fin (2 * n)) → ℝ)) :
        Finset (ExcitationCandidate n isOcc) :=
      keepTopK Finset.univ (fun c => |c.estGrad H (fun i => (out i).2)|) kShort
    have hshort_ne : ∀ out, (shortlistOf out).Nonempty := fun out =>
      Finset.card_pos.mp (by rw [keepTopK_card _ _ hkShort_le]; omega)
    have hshort_card : ∀ out, (shortlistOf out).card = kShort := fun out =>
      keepTopK_card _ _ hkShort_le
    -- Stage 2: if `h < 1` (`kShort = 1`), output the unique shortlist element at cost `0`;
    -- if `1 ≤ h`, run `median_elimination_tournament` (lifted to `B = 2`) on `shortlistOf out` at `δ / 2`!
    have hstage2_ex : ∀ out : Fin (2 * n) → (Finset (Fin (2 * n)) → ℝ) × (Finset (Fin (2 * n)) → ℝ),
        ∃ (N₂ : ℕ) (P₂ : AdaptiveBatchProtocol (QubitVec n) (ExcitationCandidate n isOcc) 2),
          (N₂ : ℝ) ≤ (if h < 1 then 0 else
            4 * 10 ^ 11 * Real.sqrt ((n : ℝ) * (2 * h)) * paperLog (1 / (δ / 2)) *
              ∑ i : Fin (2 * n), (H.commonWeight i / ε) ^ 2) ∧
          (∀ t, AdaptiveBatchProtocol.transcriptCopies (P := P₂) t ≤ N₂) ∧
          ∀ ρ : MState (QubitVec n),
            probEvent (AdaptiveBatchProtocol.transcriptLaw P₂ (AdaptiveBatchProtocol.iidSupply ρ))
              (fun t => AdaptiveBatchProtocol.transcriptOut t ∈ shortlistOf out ∧
                ∀ c ∈ shortlistOf out, |c.grad H ρ| ≤ |(AdaptiveBatchProtocol.transcriptOut t).grad H ρ| + ε / 2) ≥
              1 - δ / 2 := by
      intro out
      by_cases hh1 : h < 1
      · have hfl0 : Nat.floor h = 0 := Nat.floor_eq_zero.mpr hh1
        have hk1 : (shortlistOf out).card = 1 := by
          rw [hshort_card out]; dsimp only [kShort]; rw [hfl0, zero_add]
          exact min_eq_left (Finset.card_pos.mpr hne)
        let c1 := Classical.choose (hshort_ne out)
        have hc1_mem : c1 ∈ shortlistOf out := Classical.choose_spec (hshort_ne out)
        refine ⟨0, .halt c1, by simp [hh1], fun _ => le_rfl, fun ρ => ?_⟩
        rw [ge_iff_le, probEvent_halt (E := fun x : ExcitationCandidate n isOcc =>
          x ∈ shortlistOf out ∧ ∀ c ∈ shortlistOf out, |c.grad H ρ| ≤ |x.grad H ρ| + ε / 2)]
        have hok : c1 ∈ shortlistOf out ∧ ∀ c ∈ shortlistOf out, |c.grad H ρ| ≤ |c1.grad H ρ| + ε / 2 := by
          refine ⟨hc1_mem, fun c hc => ?_⟩
          rcases Finset.card_eq_one.mp hk1 with ⟨u, hu⟩
          have h1 : c = u := Finset.mem_singleton.mp (hu.subset hc)
          have h2 : c1 = u := Finset.mem_singleton.mp (hu.subset hc1_mem)
          rw [h1, h2]; linarith
        rw [ite_eq_left hok]; linarith only [hδ2_pos]
      · push Not at hh1
        obtain ⟨N₂, P₂, hN₂, hcap₂, hprob₂⟩ :=
          median_elimination_tournament hn1 H Finset.univ (shortlistOf out) (hshort_ne out)
            (fun _ _ => Finset.subset_univ _) hε hδ2_pos hδ2_lt1
        refine ⟨N₂, protocolLiftBatch (by omega : 1 ≤ 2) P₂, ?_,
          fun t => transcriptCopies_liftBatch_le (by omega) P₂ hcap₂ t,
          fun ρ => by
            rw [probEvent_protocolLiftBatch (E := fun x : ExcitationCandidate n isOcc =>
              x ∈ shortlistOf out ∧ ∀ c ∈ shortlistOf out, |c.grad H ρ| ≤ |x.grad H ρ| + ε / 2)]
            exact hprob₂ ρ⟩
        simp only [not_lt.mpr hh1, ↓reduceIte]
        have hcard_le_2h : ((shortlistOf out).card : ℝ) ≤ 2 * h := by
          rw [hshort_card out]
          have h1 : (kShort : ℝ) ≤ (Nat.floor h : ℝ) + 1 := by exact_mod_cast Nat.min_le_left _ _
          have h2 : (Nat.floor h : ℝ) ≤ h := Nat.floor_le hh_pos.le
          linarith
        have hsq : Real.sqrt ((n : ℝ) * ((shortlistOf out).card : ℝ)) ≤ Real.sqrt ((n : ℝ) * (2 * h)) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hcard_le_2h hn_pos.le)
        have hm1 := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 4 * 10 ^ 11)
        have hm2 := mul_le_mul_of_nonneg_right hm1
          (mul_nonneg (paperLog_pos (1 / (δ / 2))).le
            (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (H.commonWeight i / ε)))
        linarith [hN₂, hm2,
          show 4 * 10 ^ 11 * Real.sqrt ((n : ℝ) * ((shortlistOf out).card : ℝ)) * paperLog (1 / (δ / 2)) *
                ∑ i : Fin (2 * n), (H.commonWeight i / ε) ^ 2 =
              (4 * 10 ^ 11 * Real.sqrt ((n : ℝ) * ((shortlistOf out).card : ℝ))) *
                (paperLog (1 / (δ / 2)) * ∑ i : Fin (2 * n), (H.commonWeight i / ε) ^ 2) by ring,
          show 4 * 10 ^ 11 * Real.sqrt ((n : ℝ) * (2 * h)) * paperLog (1 / (δ / 2)) *
                ∑ i : Fin (2 * n), (H.commonWeight i / ε) ^ 2 =
              (4 * 10 ^ 11 * Real.sqrt ((n : ℝ) * (2 * h))) *
                (paperLog (1 / (δ / 2)) * ∑ i : Fin (2 * n), (H.commonWeight i / ε) ^ 2) by ring]
    choose N₂ P₂ hN₂ hcap₂ hprob₂ using hstage2_ex
    -- Uniform upper bounds `N₁` on Stage 1 and `N₂Max` on Stage 2
    let R1 : ℝ := ∑ i : Fin (2 * n), if 1 / 32 < H.commonWeight i / ε then
      5 * 10 ^ 10 * L ^ 2 * (H.commonWeight i / ε) ^ 2 *
        (paperLog ((n : ℝ) / (L * δ)) + Real.log (L / (H.commonWeight i / ε))) else 0
    let R2 : ℝ := 4 * 10 ^ 11 * Real.sqrt ((n : ℝ) * (2 * h)) * paperLog (1 / (δ / 2)) *
      ∑ i : Fin (2 * n), (H.commonWeight i / ε) ^ 2
    let N₁ : ℕ := Nat.floor R1
    let N₂Max : ℕ := Nat.floor R2
    have hR1_le : R1 ≤ 5 * 10 ^ 12 * L ^ 4 * paperLog ((n : ℝ) / (L * δ)) := by
      have hterm : ∀ i : Fin (2 * n), (if 1 / 32 < H.commonWeight i / ε then
          5 * 10 ^ 10 * L ^ 2 * (H.commonWeight i / ε) ^ 2 *
            (paperLog ((n : ℝ) / (L * δ)) + Real.log (L / (H.commonWeight i / ε))) else 0) ≤
          5 * 10 ^ 10 * L ^ 2 * ((H.commonWeight i / ε) ^ 2 * paperLog ((n : ℝ) / (L * δ)) +
            L * (H.commonWeight i / ε)) := by
        intro i
        split_ifs with hgt
        · have hli_pos : 0 < H.commonWeight i / ε := by linarith
          have hli_le : H.commonWeight i / ε ≤ L := div_le_div_of_nonneg_right (H.commonWeight_le_lambdaH i) hε.le
          -- `x^2 * log(L / x) ≤ L * x` since `log(L / x) ≤ L / x - 1 ≤ L / x`!
          have hxlog : (H.commonWeight i / ε) ^ 2 * Real.log (L / (H.commonWeight i / ε)) ≤
              L * (H.commonWeight i / ε) := by
            have hl := Real.log_le_sub_one_of_pos (div_pos hL_pos hli_pos)
            have hmul := mul_le_mul_of_nonneg_left (show Real.log (L / (H.commonWeight i / ε)) ≤
                L / (H.commonWeight i / ε) by linarith) (sq_nonneg (H.commonWeight i / ε))
            have hsimp : (H.commonWeight i / ε) ^ 2 * (L / (H.commonWeight i / ε)) = L * (H.commonWeight i / ε) := by
              field_simp [hli_pos.ne']
            linarith only [hmul, hsimp]
          have hmul := mul_le_mul_of_nonneg_left
            (add_le_add_left hxlog ((H.commonWeight i / ε) ^ 2 * paperLog ((n : ℝ) / (L * δ))))
            (show (0 : ℝ) ≤ 5 * 10 ^ 10 * L ^ 2 by positivity)
          linarith [show 5 * 10 ^ 10 * L ^ 2 * (H.commonWeight i / ε) ^ 2 *
              (paperLog ((n : ℝ) / (L * δ)) + Real.log (L / (H.commonWeight i / ε))) =
              5 * 10 ^ 10 * L ^ 2 * ((H.commonWeight i / ε) ^ 2 * paperLog ((n : ℝ) / (L * δ)) +
                (H.commonWeight i / ε) ^ 2 * Real.log (L / (H.commonWeight i / ε))) by ring]
        · exact mul_nonneg (by positivity) (add_nonneg (mul_nonneg (sq_nonneg _) (paperLog_pos _).le)
            (mul_nonneg hL_pos.le (div_nonneg (H.commonWeight_nonneg i) hε.le)))
      have hsum_u : ∑ i : Fin (2 * n), (H.commonWeight i / ε) ≤ 4 * L := by
        rw [← Finset.sum_div]; calc (∑ i : Fin (2 * n), H.commonWeight i) / ε ≤ (4 * H.lambdaH) / ε :=
          div_le_div_of_nonneg_right H.sum_commonWeight_le hε.le
          _ = 4 * L := by dsimp [L]; ring
      have hsum_u2 : ∑ i : Fin (2 * n), (H.commonWeight i / ε) ^ 2 ≤ 4 * L ^ 2 := by
        simp_rw [div_pow, ← Finset.sum_div]
        calc (∑ i : Fin (2 * n), (H.commonWeight i) ^ 2) / ε ^ 2 ≤ (4 * H.lambdaH ^ 2) / ε ^ 2 :=
          div_le_div_of_nonneg_right H.sum_commonWeight_sq_le (sq_nonneg ε)
          _ = 4 * L ^ 2 := by dsimp [L]; rw [div_pow]; ring
      calc R1 ≤ ∑ i : Fin (2 * n), 5 * 10 ^ 10 * L ^ 2 *
              ((H.commonWeight i / ε) ^ 2 * paperLog ((n : ℝ) / (L * δ)) + L * (H.commonWeight i / ε)) :=
            Finset.sum_le_sum fun i _ => hterm i
        _ = 5 * 10 ^ 10 * L ^ 2 * ((∑ i : Fin (2 * n), (H.commonWeight i / ε) ^ 2) * paperLog ((n : ℝ) / (L * δ)) +
              L * ∑ i : Fin (2 * n), (H.commonWeight i / ε)) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
        _ ≤ 5 * 10 ^ 10 * L ^ 2 * ((4 * L ^ 2) * paperLog ((n : ℝ) / (L * δ)) + L * (4 * L)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact add_le_add (mul_le_mul_of_nonneg_right hsum_u2 (paperLog_pos _).le)
              (mul_le_mul_of_nonneg_left hsum_u hL_pos.le)
        _ ≤ 5 * 10 ^ 12 * L ^ 4 * paperLog ((n : ℝ) / (L * δ)) := by
            have hpl_ge1 : 1 ≤ paperLog ((n : ℝ) / (L * δ)) := paperLog_ge_one _
            have h4L2 : L * (4 * L) ≤ (4 * L ^ 2) * paperLog ((n : ℝ) / (L * δ)) := by nlinarith [sq_nonneg L]
            have hnn : 0 ≤ L ^ 4 * paperLog ((n : ℝ) / (L * δ)) :=
              mul_nonneg (pow_nonneg hL_pos.le 4) (paperLog_pos _).le
            linarith [mul_le_mul_of_nonneg_left (show (4 * L ^ 2) * paperLog ((n : ℝ) / (L * δ)) + L * (4 * L) ≤
                8 * L ^ 2 * paperLog ((n : ℝ) / (L * δ)) by linarith) (show (0 : ℝ) ≤ 5 * 10 ^ 10 * L ^ 2 by positivity),
              show 5 * 10 ^ 10 * L ^ 2 * (8 * L ^ 2 * paperLog ((n : ℝ) / (L * δ))) =
                (4 * 10 ^ 11 : ℝ) * (L ^ 4 * paperLog ((n : ℝ) / (L * δ))) by ring,
              show 5 * (10 : ℝ) ^ 12 * L ^ 4 * paperLog ((n : ℝ) / (L * δ)) =
                (50 * 10 ^ 11 : ℝ) * (L ^ 4 * paperLog ((n : ℝ) / (L * δ))) by ring]
    have hR2_le : R2 ≤ 10 ^ 13 * L ^ 4 * paperLog ((n : ℝ) / (L * δ)) := by
      have hsq : Real.sqrt ((n : ℝ) * (2 * h)) ≤ 2 * L ^ 2 := by
        have heq : (n : ℝ) * (2 * h) = 2 * L ^ 4 := by dsimp [h]; field_simp [hn_pos.ne']
        rw [heq]
        calc Real.sqrt (2 * L ^ 4) ≤ Real.sqrt (4 * L ^ 4) := Real.sqrt_le_sqrt (by nlinarith [pow_nonneg hL_pos.le 4])
          _ = 2 * L ^ 2 := by rw [show 4 * L ^ 4 = (2 * L ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
      have hpl : paperLog (1 / (δ / 2)) ≤ 2 * paperLog ((n : ℝ) / (L * δ)) := by
        have h1 : paperLog (1 / (δ / 2)) ≤ 2 * paperLog (1 / δ) := by
          have heq : 1 / (δ / 2) = 2 * (1 / δ) := by field_simp [hδ0.ne']
          rw [heq]; unfold paperLog
          refine max_le (by linarith [le_max_left 1 (Real.logb 2 (1 / δ))]) ?_
          rw [Real.logb_mul (by norm_num) (div_pos one_pos hδ0).ne', Real.logb_self_eq_one (by norm_num)]
          linarith [le_max_right 1 (Real.logb 2 (1 / δ)), le_max_left 1 (Real.logb 2 (1 / δ))]
        have h2 : paperLog (1 / δ) ≤ paperLog ((n : ℝ) / (L * δ)) := by
          unfold paperLog
          exact max_le_max_left 1 (Real.logb_le_logb_of_le (by norm_num) (div_pos one_pos hδ0)
            (by rw [div_le_div_iff₀ hδ0 (mul_pos hL_pos hδ0)]; nlinarith))
        linarith
      have hsum_u2 : ∑ i : Fin (2 * n), (H.commonWeight i / ε) ^ 2 ≤ 4 * L ^ 2 := by
        simp_rw [div_pow, ← Finset.sum_div]
        calc (∑ i : Fin (2 * n), (H.commonWeight i) ^ 2) / ε ^ 2 ≤ (4 * H.lambdaH ^ 2) / ε ^ 2 :=
          div_le_div_of_nonneg_right H.sum_commonWeight_sq_le (sq_nonneg ε)
          _ = 4 * L ^ 2 := by dsimp [L]; rw [div_pow]; ring
      dsimp only [R2]
      have hpl_nn : 0 ≤ paperLog ((n : ℝ) / (L * δ)) := (paperLog_pos _).le
      have hm1 := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 4 * 10 ^ 11)
      have hm2 := mul_le_mul hm1 hpl (paperLog_pos (1 / (δ / 2))).le (by positivity)
      have hm3 := mul_le_mul hm2 hsum_u2 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (mul_nonneg (by positivity) (mul_nonneg zero_le_two hpl_nn))
      have hnn : 0 ≤ L ^ 4 * paperLog ((n : ℝ) / (L * δ)) := mul_nonneg (pow_nonneg hL_pos.le 4) hpl_nn
      linarith [hm3,
        show 4 * 10 ^ 11 * (2 * L ^ 2) * (2 * paperLog ((n : ℝ) / (L * δ))) * (4 * L ^ 2) =
          (64 * 10 ^ 11 : ℝ) * (L ^ 4 * paperLog ((n : ℝ) / (L * δ))) by ring,
        show (10 : ℝ) ^ 13 * L ^ 4 * paperLog ((n : ℝ) / (L * δ)) =
          (100 * 10 ^ 11 : ℝ) * (L ^ 4 * paperLog ((n : ℝ) / (L * δ))) by ring]
    let Pfull : AdaptiveBatchProtocol (QubitVec n) (ExcitationCandidate n isOcc) 2 :=
      protocolBind Pstage1 P₂
    have hR2_nn : 0 ≤ R2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _)) (paperLog_pos _).le)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    refine ⟨N₁ + N₂Max, Pfull, ?_, ?_, ?_⟩
    · rw [hs, Nat.cast_add]
      have hfl1 : (N₁ : ℝ) ≤ R1 := Nat.floor_le (Finset.sum_nonneg fun i _ => by
        split_ifs with hgt
        · have hli_le := div_le_div_of_nonneg_right (H.commonWeight_le_lambdaH i) hε.le
          have hlog_nn := Real.log_nonneg ((one_le_div (by linarith : 0 < H.commonWeight i / ε)).mpr hli_le)
          have hpl_nn := (paperLog_pos ((n : ℝ) / (L * δ))).le
          exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (sq_nonneg _))
            (add_nonneg hpl_nn hlog_nn)
        · exact le_rfl)
      have hfl2 : (N₂Max : ℝ) ≤ R2 := Nat.floor_le hR2_nn
      have hnn : 0 ≤ L ^ 4 * paperLog ((n : ℝ) / (L * δ)) :=
        mul_nonneg (pow_nonneg hL_pos.le 4) (paperLog_pos _).le
      linarith [hfl1, hfl2, hR1_le, hR2_le,
        show (10 : ℝ) ^ 15 * L ^ 2 * L ^ 2 * paperLog ((n : ℝ) / (L * δ)) =
          (1000 * 10 ^ 12 : ℝ) * (L ^ 4 * paperLog ((n : ℝ) / (L * δ))) by ring,
        show 5 * (10 : ℝ) ^ 12 * L ^ 4 * paperLog ((n : ℝ) / (L * δ)) +
            10 ^ 13 * L ^ 4 * paperLog ((n : ℝ) / (L * δ)) =
          (15 * 10 ^ 12 : ℝ) * (L ^ 4 * paperLog ((n : ℝ) / (L * δ))) by ring]
    · intro t
      refine transcriptCopies_bind_le' Pstage1 P₂ (N₁ := N₁) (N₂ := N₂Max) ?_ ?_ t
      · intro t1
        have hr := transcriptCopies_seqFin_real_le (fun i => pairsSelIndexProtocol hn1 H i ε L δ)
          (fun i => if 1 / 32 < H.commonWeight i / ε then
            5 * 10 ^ 10 * L ^ 2 * (H.commonWeight i / ε) ^ 2 *
              (paperLog ((n : ℝ) / (L * δ)) + Real.log (L / (H.commonWeight i / ε))) else 0)
          (fun i => pairsSel_index_copies_le hn H hlam hε hL hLn hδ0 hδ1 i) t1
        exact Nat.le_floor hr
      · intro out t2
        refine (hcap₂ out t2).trans (Nat.le_floor ((hN₂ out).trans ?_))
        split_ifs
        · exact hR2_nn
        · exact le_rfl
    · -- Correctness: unified Markov on `B₀ + B₁ ≥ ⌊h⌋ + 1` (covers BOTH `h < 1` and `h ≥ 1`)
      -- + union bound on `≤ 32` components of a fixed global maximizer `c_opt`!
      intro ρ
      rw [ge_iff_le]
      obtain ⟨copt, _, hcopt_max⟩ := Finset.exists_max_image (Finset.univ : Finset (ExcitationCandidate n isOcc))
        (fun c => |c.grad H ρ|) hne
      let badStage1 : (Fin (2 * n) → (Finset (Fin (2 * n)) → ℝ) × (Finset (Fin (2 * n)) → ℝ)) → Prop :=
        fun out => ¬ ∃ c' ∈ shortlistOf out, |copt.grad H ρ| ≤ |c'.grad H ρ| + ε / 2
      let badFinal : ExcitationCandidate n isOcc → Prop := fun x =>
        ¬ ∀ c : ExcitationCandidate n isOcc, |c.grad H ρ| ≤ |x.grad H ρ| + ε
      have hcompl : 1 - probEvent (AdaptiveBatchProtocol.transcriptLaw Pfull (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => ∀ c : ExcitationCandidate n isOcc,
            |c.grad H ρ| ≤ |(AdaptiveBatchProtocol.transcriptOut t).grad H ρ| + ε) =
          probEvent (AdaptiveBatchProtocol.transcriptLaw Pfull (AdaptiveBatchProtocol.iidSupply ρ))
            (fun t => badFinal (AdaptiveBatchProtocol.transcriptOut t)) :=
        (probEvent_compl _ _).symm
      suffices hfail : probEvent (AdaptiveBatchProtocol.transcriptLaw Pfull (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => badFinal (AdaptiveBatchProtocol.transcriptOut t)) ≤ δ by linarith only [hcompl, hfail]
      have hS1_fail : probEvent (AdaptiveBatchProtocol.transcriptLaw Pstage1 (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => badStage1 (AdaptiveBatchProtocol.transcriptOut t)) ≤ δ / 2 := by
        convert pairsSel_stage1_fail_le hn H hε hL hLn hδ0 hδ1 ρ copt using 1
      -- Stage 2 given `¬ badStage1 out`: fails with prob `≤ δ / 2`!
      have hS2_fail : ∀ out, ¬ badStage1 out →
          probEvent (AdaptiveBatchProtocol.transcriptLaw (P₂ out) (AdaptiveBatchProtocol.iidSupply ρ))
            (fun t => badFinal (AdaptiveBatchProtocol.transcriptOut t)) ≤ δ / 2 := by
        intro out hgood1
        dsimp only [badStage1] at hgood1
        push Not at hgood1
        rcases hgood1 with ⟨c', hc'_short, hc'_le⟩
        have hmono : probEvent (AdaptiveBatchProtocol.transcriptLaw (P₂ out) (AdaptiveBatchProtocol.iidSupply ρ))
            (fun t => badFinal (AdaptiveBatchProtocol.transcriptOut t)) ≤
            probEvent (AdaptiveBatchProtocol.transcriptLaw (P₂ out) (AdaptiveBatchProtocol.iidSupply ρ))
            (fun t => ¬ (AdaptiveBatchProtocol.transcriptOut t ∈ shortlistOf out ∧
              ∀ c ∈ shortlistOf out, |c.grad H ρ| ≤ |(AdaptiveBatchProtocol.transcriptOut t).grad H ρ| + ε / 2)) :=
          probEvent_mono _ fun t hbad hok => hbad fun c => by
            have h1 := hcopt_max c (Finset.mem_univ c)
            have h2 := hok.2 c' hc'_short
            linarith only [h1, hc'_le, h2]
        have hfail_all : probEvent (AdaptiveBatchProtocol.transcriptLaw (P₂ out) (AdaptiveBatchProtocol.iidSupply ρ))
            (fun t => ¬ (AdaptiveBatchProtocol.transcriptOut t ∈ shortlistOf out ∧
              ∀ c ∈ shortlistOf out, |c.grad H ρ| ≤ |(AdaptiveBatchProtocol.transcriptOut t).grad H ρ| + ε / 2)) ≤ δ / 2 := by
          rw [probEvent_compl]
          have := hprob₂ out ρ
          linarith
        exact hmono.trans hfail_all
      have hcomb := probEvent_protocolBind_le Pstage1 P₂ (AdaptiveBatchProtocol.iidSupply ρ)
        badStage1 badFinal (div_nonneg hδ0.le zero_le_two) hS1_fail hS2_fail
      linarith only [hcomb]

end SelectionUB


end WUP.FermionicPool
