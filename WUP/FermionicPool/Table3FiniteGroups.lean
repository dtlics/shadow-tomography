import WUP.FermionicPool.UpperSelection

/-! Deterministic finite link coloring and vertex-matching partitions. -/
namespace WUP.FermionicPool

open BigOperators Finset Matrix WUP.Foundations
open scoped ComplexOrder Kronecker RealInnerProductSpace

abbrev finiteAssignVertexPartition {n : ℕ} := @assignVertexPartition n
abbrev finitePairCapPartition {n : ℕ} := @pairCapPartition n
abbrev finiteMarkedVertexPartition {n : ℕ} := @markedVertexPartition n

/-- Singleton partition: each triple in `S` forms its own 1-element commuting vertex matching. -/
def finiteSingletonTriplePartition {n : ℕ} (S : Finset (Finset (Fin (2 * n))))
    (h3 : ∀ e ∈ S, e.card = 3) :
    Σ' P : TriplePartition n S, P.numGroups = S.card := by
  let eS := @LinkTable.enumerate _ (LinkTable.edgeOrder n) S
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
def finiteSqrtPartition {n : ℕ} (hn : 1 ≤ n)
    (S : Finset (Finset (Fin (2 * n)))) (h3 : ∀ e ∈ S, e.card = 3) :
    Σ' P : TriplePartition n S,
      (P.numGroups : ℝ) ≤ 20 * Real.sqrt ((n : ℝ) * (S.card : ℝ)) := by
  set m := S.card
  by_cases hlt : m < n
  · obtain ⟨P, hPnum⟩ := finiteSingletonTriplePartition S h3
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
    let t : ℕ := Nat.sqrt (m / n) + 1
    have ht_pos : 0 < t := Nat.succ_pos _
    have ht_ge : Real.sqrt ((m : ℝ) / (n : ℝ)) ≤ (t : ℝ) := by
      have h : m < t * t * n := (Nat.div_lt_iff_lt_mul hn).mp (Nat.lt_succ_sqrt _)
      have h' : (m : ℝ) / n ≤ (t : ℝ)^2 := by
        rw [div_le_iff₀ hn_pos, sq]
        exact_mod_cast h.le
      simpa only [Real.sqrt_sq (Nat.cast_nonneg t)] using Real.sqrt_le_sqrt h'
    have ht_le : (t : ℝ) ≤ 2 * Real.sqrt ((m : ℝ) / (n : ℝ)) := by
      have h : Nat.sqrt (m/n) * Nat.sqrt (m/n) * n ≤ m :=
        (Nat.le_div_iff_mul_le hn).mp (Nat.sqrt_le _)
      have h' : (Nat.sqrt (m/n) : ℝ)^2 ≤ (m : ℝ) / n := by
        rw [le_div_iff₀ hn_pos, sq]
        exact_mod_cast h
      have h'' := Real.sqrt_le_sqrt h'
      rw [Real.sqrt_sq (Nat.cast_nonneg _)] at h''
      simp only [t, Nat.cast_add, Nat.cast_one]
      linarith
    -- Frequent pairs: unordered pairs contained in strictly more than `t` triples of `S`
    let Freq : Finset (Finset (Fin (2 * n))) :=
      (S.biUnion (fun e => e.powersetCard 2)).filter (fun p => t < (S.filter (fun e => p ⊆ e)).card)
    have hFreq_card2 : ∀ p ∈ Freq, p.card = 2 := fun p hp =>
      by
        obtain ⟨e, _, he⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hp).1
        exact (Finset.mem_powersetCard.mp he).2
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
    let elig₁ := fun (e : Finset (Fin (2 * n))) => e.filter (fun v => ∀ p ∈ Freq, p ⊆ e → v ∉ p)
    have helig₁ : ∀ e ∈ S₁, (elig₁ e).Nonempty := by
      intro e he
      rcases hex1 e he with ⟨v, hv, hp⟩
      exact ⟨v, Finset.mem_filter.mpr ⟨hv, hp⟩⟩
    let assign₁ : Finset (Fin (2 * n)) → Fin (2 * n) := fun e =>
      if h : e ∈ S₁ then (elig₁ e).min' (helig₁ e h) else ⟨0, by omega⟩
    have hassign₁_mem : ∀ e ∈ S₁, assign₁ e ∈ e := fun e he => by
      simp only [assign₁, he, ↓reduceDIte]; exact (Finset.mem_filter.mp (Finset.min'_mem (elig₁ e) (helig₁ e he))).1
    have hassign₁_nofreq : ∀ e ∈ S₁, ∀ p ∈ Freq, p ⊆ e → assign₁ e ∉ p := fun e he => by
      simp only [assign₁, he, ↓reduceDIte]; exact (Finset.mem_filter.mp (Finset.min'_mem (elig₁ e) (helig₁ e he))).2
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
              ⟨Finset.mem_biUnion.mpr ⟨e₀, (Finset.mem_filter.mp he₀1).1, Finset.mem_powersetCard.mpr ⟨hpvw_sub, hcard_pair⟩⟩, hgt⟩)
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
    let elig₂ := fun (e : Finset (Fin (2 * n))) => e.filter (fun v => ∀ u ∈ e.erase v, ({v, u} : Finset (Fin (2 * n))) ∈ Freq)
    have helig₂ : ∀ e ∈ S₂, (elig₂ e).Nonempty := by
      intro e he
      rcases hex2 e he with ⟨v, hv, hp⟩
      exact ⟨v, Finset.mem_filter.mpr ⟨hv, hp⟩⟩
    let assign₂ : Finset (Fin (2 * n)) → Fin (2 * n) := fun e =>
      if h : e ∈ S₂ then (elig₂ e).min' (helig₂ e h) else ⟨0, by omega⟩
    have hassign₂_mem : ∀ e ∈ S₂, assign₂ e ∈ e := fun e he => by
      simp only [assign₂, he, ↓reduceDIte]; exact (Finset.mem_filter.mp (Finset.min'_mem (elig₂ e) (helig₂ e he))).1
    have hassign₂_freq : ∀ e ∈ S₂, ∀ u ∈ e.erase (assign₂ e), ({assign₂ e, u} : Finset (Fin (2 * n))) ∈ Freq :=
      fun e he => by simp only [assign₂, he, ↓reduceDIte]; exact (Finset.mem_filter.mp (Finset.min'_mem (elig₂ e) (helig₂ e he))).2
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

end WUP.FermionicPool
