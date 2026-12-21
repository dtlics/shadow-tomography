import WUP.FermionicPool.Table3TournamentDecompDefs

namespace WUP.FermionicPool.Tournament
open LinkTable
variable {n : ℕ}
set_option maxHeartbeats 800000
set_option pp.proofs false

theorem data_small (hn : 1 ≤ n) (S : Finset (Edge n)) (h3 : ∀ e ∈ S, e.card = 3)
    (h : S.card < n) : singletonData hn S = data (finiteSqrtPartition hn S h3).1 := by
  rw [finiteSqrtPartition]
  simp only [dite_eq_left h]
  change singletonData hn S = data (finiteSingletonTriplePartition S h3).1
  unfold singletonData finiteSingletonTriplePartition data
  dsimp only
  congr 1
  funext g
  exact dite_eq_left (Finset.card_pos.mp (by rw [h3 _ ((@LinkTable.enumerate _ (edgeOrder n) S) g).property]; decide))

private theorem data_cast {A B : Finset (Edge n)} (h : A = B) (P : TriplePartition n A) :
    data P = data (h ▸ P : TriplePartition n B) := by subst B; rfl

private theorem enc_congr {S : Finset (Edge n)} {a b : Edge n → Fin (2*n)}
    (h : ∀ e ∈ S, a e = b e) (d : Fin (2*n) → ℕ) : encoded S a d = encoded S b d := by
  funext v p
  unfold encoded
  rw [Finset.filter_congr (s := S) (p := fun e => a e = v) (q := fun e => b e = v)
    (fun e he => by rw [h e he])]

private theorem size_le (S : Finset (Edge n)) (k : ℕ) (hk : ∀ e ∈ S, e.card = k) :
    S.card ≤ (2*n)^k := by
  have hs : S ⊆ (Finset.univ : Edge n).powersetCard k :=
    fun e he => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hk e he⟩
  have h := Finset.card_le_card hs
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at h
  exact h.trans (Nat.choose_le_pow _ _)

theorem splitData_spec (hn : 1 ≤ n) (S : Finset (Edge n)) (h3 : ∀ e ∈ S, e.card = 3)
    (h : n ≤ S.card) :
    let x := splitData hn S
    x.left ⊆ S ∧ x.right ⊆ S ∧ (∀ e ∈ x.left, x.a₁ e ∈ e) ∧
    (∀ e ∈ x.right, x.a₂ e ∈ e) ∧ (∀ v, x.d₁ v ≤ (2*n+2)^4) ∧
    (∀ v, x.d₂ v ≤ (2*n+2)^4) ∧
    appendData (readGroups x.left x.d₁ (encoded x.left x.a₁ x.d₁))
      (readGroups x.right x.d₂ (encoded x.right x.a₂ x.d₂)) =
      data (finiteSqrtPartition hn S h3).1 := by
  let m := S.card
  let t := tourT S
  let Freq := tourFreq S
  have hFreq_card2 : ∀ p ∈ Freq, p.card = 2 := fun p hp =>
    by
      obtain ⟨e, _, he⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hp).1
      exact (Finset.mem_powersetCard.mp he).2
  -- Split `S` into `S₁` (≤ 1 frequent pair) and `S₂` (≥ 2 frequent pairs)
  let S₁ := S.filter (fun e => (Freq.filter (fun p => p ⊆ e)).card ≤ 1)
  let S₂ := S.filter (fun e => 2 ≤ (Freq.filter (fun p => p ⊆ e)).card)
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

  have ha : ∀ e ∈ S₁, tourAssignLow (by omega) S e = assign₁ e := by
    intro e he
    simp only [assign₁, he, ↓reduceDIte]
    exact dite_eq_left (And.intro (helig₁ e he) (h3 e (Finset.mem_filter.mp he).1))
  have hb : ∀ e ∈ S₂, tourAssignHigh (by omega) S e = assign₂ e := by
    intro e he
    simp only [assign₂, he, ↓reduceDIte]
    exact dite_eq_left (And.intro (helig₂ e he) (h3 e (Finset.mem_filter.mp he).1))
  dsimp only [splitData]
  refine ⟨Finset.filter_subset _ _, Finset.filter_subset _ _, fun e he => (ha e he).symm ▸ hassign₁_mem e he,
    fun e he => (hb e he).symm ▸ hassign₂_mem e he, ?_, ?_, ?_⟩
  · intro v
    unfold tourT
    have hh := ((Nat.sqrt_le_self _).trans (Nat.div_le_self S.card n)).trans (size_le S 3 h3)
    nlinarith [Nat.zero_le (n^4),Nat.zero_le (n^3)]
  · intro v
    have hh := (Finset.card_filter_le Freq (fun p => v ∈ p)).trans (size_le Freq 2 hFreq_card2)
    change (Freq.filter (fun p => v ∈ p)).card ≤ _
    nlinarith [Nat.zero_le (n^4),Nat.zero_le (n^3)]
  · erw [enc_congr ha, enc_congr hb,
      readGroups_spec S₁ (fun e he => h3 e (Finset.mem_filter.mp he).1) assign₁ hassign₁_mem _ _ (fun _ _ _ => rfl),
      readGroups_spec S₂ (fun e he => h3 e (Finset.mem_filter.mp he).1) assign₂ hassign₂_mem _ _ (fun _ _ _ => rfl)]
    rw [finiteSqrtPartition]
    simp only [dite_eq_right (not_lt.mpr h)]
    refine Eq.trans ?_ (data_cast hS_union _)
    rfl

end WUP.FermionicPool.Tournament
