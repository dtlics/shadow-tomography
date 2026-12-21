import WUP.FermionicPool.Table3DetRAM

/-! Threshold and shortlist postprocessing for the elimination rounds of Table 3. -/

namespace WUP.FermionicPool
open WUP.Foundations

/-- Original positions carried into the first k output slots. -/
def table3Prefix {K k : ℕ} (π : Equiv.Perm (Fin K)) (hk : k ≤ K) : Finset (Fin K) :=
  Finset.univ.image (fun i : Fin k => π (i.castLE hk))

/-- The prefix satisfies the cardinality and dominance guarantees of keepTopK,
    allowing any choice among candidates of equal magnitude. -/
theorem table3Prefix_spec {K k : ℕ} (π : Equiv.Perm (Fin K)) (hk : k ≤ K)
    (score : Fin K → ℕ)
    (hs : ∀ a b : Fin K, a.val ≤ b.val → score (π b) ≤ score (π a)) :
    (table3Prefix π hk).card = k ∧
    ∀ x ∈ table3Prefix π hk, ∀ y ∉ table3Prefix π hk, score y ≤ score x := by
  constructor
  · unfold table3Prefix
    rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
    intro a b h
    exact Fin.ext (congrArg (fun i : Fin K => i.val) (π.injective h))
  · intro x hx y hy
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, rfl⟩ := π.surjective y
    apply hs
    change a.val ≤ b.val
    by_contra! h
    apply hy
    exact Finset.mem_image.mpr ⟨⟨b.val, h.trans a.isLt⟩, Finset.mem_univ _, rfl⟩

/-- A threshold pass with flags in input order followed by in-place sorting of
    magnitudes and their associated payloads. -/
def table3ThresholdSort (M W K d u v : ℕ) : SRamProg 11 M W :=
  .seq (sramThresholdFilter K 0 (2*K) d u v 0 1 2 3 4 5 6 7 8 9 10)
       (sramKeyValSortDesc K 0 K 0 1 2 3 4 5 6 7 8)

def table3ThresholdSortCost (M W K : ℕ) : ℕ :=
  (32 * K * (sramWordWidth W) ^ 2 + (32 * K + 24) * sramWordWidth W +
    2 * K * sramMemOpCost M W) +
  ((33 * K * K + 4 * K + 4) * sramWordWidth W + 8 * K * K * sramMemOpCost M W)

theorem table3ThresholdSort_cost (M W K d u v : ℕ) :
    sramMaxCoins (table3ThresholdSort M W K d u v) = 0 ∧
    sramWorstBitOps (table3ThresholdSort M W K d u v) ≤ table3ThresholdSortCost M W K := by
  constructor
  · simp only [table3ThresholdSort, sramMaxCoins, sramThresholdFilter_maxCoins,
      sramKeyValSortDesc_maxCoins, Nat.add_zero]
  · unfold table3ThresholdSort table3ThresholdSortCost
    rw [sramWorstBitOps]
    exact Nat.add_le_add (sramThresholdFilter_worstBitOps _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
      (sramKeyValSortDesc_worstBitOps _ _ _ _ _ _ _ _ _ _ _ _)

/-- A candidate's input magnitude in the first K cells. -/
def table3Mag {M W K : ℕ} (hfit : 3*K ≤ M) (s : SRamState 11 M W) (i : Fin K) : ℕ :=
  (s.mem ⟨0 + i.val, by omega⟩).val

/-- Flags refer to the original positions, while the first two slices are sorted together. -/
def Table3ThresholdResult {M W K : ℕ} (hfit : 3*K ≤ M) (d u v : ℕ)
    (s t : SRamState 11 M W) : Prop :=
  (∀ i : Fin K, (t.mem ⟨2*K + i.val, by omega⟩).val =
    if u*d ≤ table3Mag hfit s i * v then 1 else 0) ∧
  (∀ a : Fin M, 3*K ≤ a.val → t.mem a = s.mem a) ∧ t.coinIdx = s.coinIdx ∧
  ∃ π : Equiv.Perm (Fin K),
    (∀ i : Fin K, table3Mag hfit t i = table3Mag hfit s (π i) ∧
      t.mem ⟨K + i.val, by omega⟩ = s.mem ⟨K + (π i).val, by omega⟩) ∧
    (∀ a b : Fin K, a.val ≤ b.val → table3Mag hfit t b ≤ table3Mag hfit t a) ∧
    ∀ k (hk : k ≤ K), (table3Prefix π hk).card = k ∧
      ∀ x ∈ table3Prefix π hk, ∀ y ∉ table3Prefix π hk,
        table3Mag hfit s y ≤ table3Mag hfit s x

set_option maxHeartbeats 1200000 in
theorem table3ThresholdSort_spec {M W K d u v : ℕ}
    (hfit : 3*K ≤ M) (hW : 1 ≤ W) (hM : M < 2^W)
    (hd : d < 2^W) (hu : u < 2^W) (hv : v < 2^W) (hud : u*d < 2^W)
    (s : SRamState 11 M W) (hm : ∀ i : Fin K, table3Mag hfit s i * v < 2^W)
    (coins : ℕ → Bool) :
    Table3ThresholdResult hfit d u v s
      (sramFinalState (table3ThresholdSort M W K d u v) coins s) := by
  let t := sramFinalState (sramThresholdFilter K 0 (2*K) d u v 0 1 2 3 4 5 6 7 8 9 10) coins s
  let z := sramFinalState (sramKeyValSortDesc K 0 K 0 1 2 3 4 5 6 7 8) coins t
  change Table3ThresholdResult hfit d u v s z
  have hregs : ([0,1,2,3,4,5,6,7,8,9,10] : List (Fin 11)).Nodup := by decide
  have hsregs : ([0,1,2,3,4,5,6,7,8] : List (Fin 11)).Nodup := by decide
  obtain ⟨hf, ht, hc⟩ := sramThresholdFilter_spec (K := K) (magBase := 0)
    (activeBase := 2*K) hW (by omega) (by omega) hM (by omega) hd hu hv hud hregs coins s hm
  obtain ⟨⟨π, hp⟩, hs, hz, hcz⟩ := sramKeyValSortDesc_spec (len := K) (magBase := 0)
    (idBase := K) hW (by omega) (by omega) hM (by omega) hsregs coins t
  have he : ∀ i : Fin K, table3Mag hfit z i = table3Mag hfit s (π i) := by
    intro i
    exact congrArg Fin.val ((hp i).1.trans (ht _ (by dsimp; omega)))
  refine ⟨?_, ?_, hcz.trans hc, π, ?_, hs, ?_⟩
  · intro i
    exact (congrArg Fin.val (hz ⟨2*K+i.val, by omega⟩ (by dsimp; omega)
      (by dsimp; omega))).trans (hf i)
  · intro a ha
    exact (hz a (by omega) (by omega)).trans (ht a (by omega))
  · intro i
    exact ⟨he i, (hp i).2.trans (ht _ (by dsimp; omega))⟩
  · intro k hk
    apply table3Prefix_spec
    intro a b hab
    rw [← he, ← he]
    exact hs a b hab

/-- One fixed zero-copy program works on all input arrays whose threshold
    cross-products fit in a word. The costed output is exact, with no sampling. -/
theorem realizedThresholdAndTopK_exists (n B : ℕ) {M W K d u v : ℕ}
    (hfit : 3*K ≤ M) (hW : 1 ≤ W) (hM : M < 2^W)
    (hd : d < 2^W) (hu : u < 2^W) (hv : v < 2^W) (hud : u*d < 2^W) :
    ∃ P : RealizedProtocol n B 11 M W,
      isPureCliffordStatic P ∧ (∀ s, AllExecutedCircuitsPureClifford P s) ∧
      P.worstCopies = 0 ∧ P.worstPeakQubits = 0 ∧ P.worstGates = 0 ∧
      P.worstBitOps ≤ table3ThresholdSortCost M W K ∧
      ∀ s, (∀ i : Fin K, table3Mag hfit s i * v < 2^W) →
        ∃ t cost, P.toCosted s = .halt t cost 0 ∧ cost ≤ P.worstBitOps ∧
          Table3ThresholdResult hfit d u v s t := by
  let p := table3ThresholdSort M W K d u v
  obtain ⟨hc, hb⟩ := table3ThresholdSort_cost M W K d u v
  obtain ⟨hs, hdyn, hcop, hpeak, hg, he, hout⟩ := realizedDetRAM_spec n B p hc
  refine ⟨realizedDetRAM n B p, hs, hdyn, hcop, hpeak, hg, he.le.trans hb, ?_⟩
  intro s hm
  exact ⟨_, _, hout s, (sramBitOps_le_worst p _ s).trans he.ge,
    table3ThresholdSort_spec hfit hW hM hd hu hv hud s hm _⟩

/-- The retention guarantee in app_selection.tex, valid also with ties. A common
    scale converts the integer magnitudes back into absolute derivative estimates. -/
theorem Table3ThresholdResult.retention {M W K d u v : ℕ} {hfit : 3*K ≤ M}
    {s t : SRamState 11 M W} (h : Table3ThresholdResult hfit d u v s t)
    (est val : Fin K → ℝ) {scale τ : ℝ} (hscale : 0 ≤ scale)
    (hest : ∀ i, |est i| = scale * (table3Mag hfit s i : ℝ))
    {k : ℕ} (hk : k ≤ K) (star : Fin K)
    (hstar : |est star - val star| ≤ τ)
    (hbad : (Finset.univ.filter (fun i => τ < |est i - val i|)).card < k) :
    ∃ i : Fin K, i.val < k ∧ ∃ x : Fin K,
      t.mem ⟨K+i.val, by omega⟩ = s.mem ⟨K+x.val, by omega⟩ ∧
      |val star| ≤ |val x| + 2 * τ := by
  obtain ⟨_, _, _, π, hp, _, htop⟩ := h
  obtain ⟨hc, hdom⟩ := htop k hk
  suffices ∃ x ∈ table3Prefix π hk, |val star| ≤ |val x| + 2 * τ by
    obtain ⟨x, hx, he⟩ := this
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨i.castLE hk, i.isLt, _, (hp _).2, he⟩
  by_cases hm : star ∈ table3Prefix π hk
  · exact ⟨star, hm, by linarith [abs_nonneg (est star - val star)]⟩
  have hn : ¬ table3Prefix π hk ⊆ Finset.univ.filter (fun i => τ < |est i - val i|) := by
    intro hsub
    exact (not_lt_of_ge (Finset.card_le_card hsub)) (hc.symm ▸ hbad)
  obtain ⟨x, hx, hgood⟩ := Finset.not_subset.mp hn
  have hxerr : |est x - val x| ≤ τ :=
    le_of_not_gt (fun e => hgood (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e⟩))
  have hge : |est star| ≤ |est x| := by
    rw [hest, hest]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hdom x hx star hm)) hscale
  have ha := abs_sub_abs_le_abs_sub (val star) (est star)
  rw [abs_sub_comm] at ha
  exact ⟨x, hx, by linarith only [ha, hstar, hxerr, hge, abs_sub_abs_le_abs_sub (est x) (val x)]⟩

end WUP.FermionicPool

