import WUP.FermionicPool.UpperCore
import WUP.FermionicPool.Table3LinkTable

/-!
# Fermionic Excitation Pool Full-List Upper Bounds (WUP.FermionicPool.UpperFullList)

Imports WUP.FermionicPool.UpperCore and formalizes Appendix K.2–K.3 (app_pool.tex:124–249):
1. 
random_matching_full_list_ub (app_pool.tex:165–171)
2. pool_pairs_full_list_ub (app_pool.tex:124–162): two-copy O(s^2 L^2 paperLog(n/δ)) full-list UB
3. pool_single_full_list_ub (app_pool.tex:163–249): single-copy O(n^2 L^2 paperLog((2+s)/δ)) full-list UB
-/

noncomputable section

namespace WUP.FermionicPool

open BigOperators Finset Matrix WUP.Foundations
open scoped ComplexOrder Kronecker RealInnerProductSpace

section ProtocolCombinatorsAndPairsUB

/-! ### 3.5 Random Perfect Majorana Matching Shadow (`app_pool.tex:165–171`) -/

/-- Pair `k : Fin n` of permutation `π : Equiv.Perm (Fin (2 * n))`: `{π(2k), π(2k+1)}`. -/
def permPair {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) (k : Fin n) : Finset (Fin (2 * n)) :=
  {π ⟨2 * k.val, by omega⟩, π ⟨2 * k.val + 1, by omega⟩}

lemma permPair_card {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) (k : Fin n) :
    (permPair π k).card = 2 := by
  unfold permPair
  refine Finset.card_pair ?_
  intro h
  have := congrArg Fin.val (π.injective h)
  dsimp at this; omega

lemma permPair_disjoint {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) {k₁ k₂ : Fin n} (hne : k₁ ≠ k₂) :
    Disjoint (permPair π k₁) (permPair π k₂) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  simp only [permPair, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
  rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;>
    (have hv := congrArg Fin.val (π.injective h); dsimp at hv; exact hne (Fin.ext (by omega)))

lemma permPair_words_comm {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) (k₁ k₂ : Fin n) :
    majoranaWord n (permPair π k₁) * majoranaWord n (permPair π k₂) =
      majoranaWord n (permPair π k₂) * majoranaWord n (permPair π k₁) := by
  by_cases h : k₁ = k₂
  · subst h; rfl
  · refine majoranaWord_even_comm (Or.inl (by rw [permPair_card]; exact ⟨1, rfl⟩)) ?_
    have hd := Finset.disjoint_iff_inter_eq_empty.mp (permPair_disjoint π h)
    rw [hd, Finset.card_empty]; exact ⟨0, rfl⟩

/-- Genuine single-copy projective POVM jointly measuring the `n` quadratic pair words of `π`. -/
def matchingPOVM (n : ℕ) (π : Equiv.Perm (Fin (2 * n))) :
    POVM (Fin n → Bool) (QubitVec n) :=
  commutingInvolutionPOVM (fun k => majoranaWordHerm n (permPair π k))
    (fun k => majoranaWord_sq_one n (permPair π k))
    (fun k₁ k₂ => permPair_words_comm π k₁ k₂)

/-- Product of two commuting disjoint pair words `Q_{P_{k₁}} Q_{P_{k₂}}` equals `± Q_{P_{k₁} ∪ P_{k₂}}`. -/
lemma permPair_mul_sign {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) {k₁ k₂ : Fin n} (hne : k₁ ≠ k₂) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      majoranaWord n (permPair π k₁) * majoranaWord n (permPair π k₂) =
        (s : ℂ) • majoranaWord n (permPair π k₁ ∪ permPair π k₂) := by
  have hsym : symmDiff (permPair π k₁) (permPair π k₂) = permPair π k₁ ∪ permPair π k₂ := by
    ext x
    simp only [Finset.mem_symmDiff, Finset.mem_union]
    have hd := Finset.disjoint_left.mp (permPair_disjoint π hne)
    tauto
  rcases majoranaWord_mul_eq_smul_symmDiff n (permPair π k₁) (permPair π k₂) with ⟨c, hc, hmul⟩
  rw [hsym] at hmul
  -- Because `Q_{P_{k₁}}` and `Q_{P_{k₂}}` are commuting Hermitians, their product is Hermitian, so `c` is real!
  have hH : (majoranaWord n (permPair π k₁) * majoranaWord n (permPair π k₂)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, (majoranaWord_hermitian n _).eq,
      (majoranaWord_hermitian n _).eq, permPair_words_comm]
  have hstar : star c = c := by
    have h1 : (c • majoranaWord n (permPair π k₁ ∪ permPair π k₂))ᴴ =
        c • majoranaWord n (permPair π k₁ ∪ permPair π k₂) := by
      rw [← hmul]; exact hH.eq
    rw [Matrix.conjTranspose_smul, (majoranaWord_hermitian n _).eq] at h1
    -- Multiply on the right by `majoranaWord n (permPair π k₁ ∪ permPair π k₂)` to get `(star c) • 1 = c • 1`
    have h2 : (star c) • (1 : Matrix (QubitVec n) (QubitVec n) ℂ) = c • 1 := by
      calc (star c) • (1 : Matrix (QubitVec n) (QubitVec n) ℂ)
          = ((star c) • majoranaWord n (permPair π k₁ ∪ permPair π k₂)) *
            majoranaWord n (permPair π k₁ ∪ permPair π k₂) := by
              rw [Matrix.smul_mul, majoranaWord_sq_one]
        _ = (c • majoranaWord n (permPair π k₁ ∪ permPair π k₂)) *
            majoranaWord n (permPair π k₁ ∪ permPair π k₂) := by rw [h1]
        _ = c • 1 := by rw [Matrix.smul_mul, majoranaWord_sq_one]
    have h00 := congrFun₂ h2 (fun _ => 0) (fun _ => 0)
    simpa using h00
  rcases hc with rfl | rfl | rfl | rfl
  · exact ⟨1, Or.inl rfl, by simpa using hmul⟩
  · exact ⟨-1, Or.inr rfl, by simpa using hmul⟩
  · exfalso; have him := congrArg Complex.im hstar; norm_num at him
  · exfalso; have him := congrArg Complex.im hstar; norm_num at him

/-- Permutation `π` covers support `T` iff `T` is a pair `permPair π k` or a union of two pairs. -/
def permCovers {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) (T : Finset (Fin (2 * n))) : Prop :=
  (∃ k : Fin n, T = permPair π k) ∨
  (∃ k₁ k₂ : Fin n, k₁ < k₂ ∧ T = permPair π k₁ ∪ permPair π k₂)

instance instDecidablePermCovers {n : ℕ} (π : Equiv.Perm (Fin (2 * n)))
    (T : Finset (Fin (2 * n))) : Decidable (permCovers π T) := by
  unfold permCovers; infer_instance

/-- Classical readout of `majoranaWordHerm n T` from outcome `y : Fin n → Bool` of `matchingPOVM n π`
    whenever `permCovers π T` (returns `0` otherwise). -/
def matchingReadout {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) (T : Finset (Fin (2 * n)))
    (y : Fin n → Bool) : ℝ :=
  if h2 : ∃ k : Fin n, T = permPair π k then
    let k := Classical.choose h2
    if y k then 1 else -1
  else if h4 : ∃ k₁ k₂ : Fin n, k₁ < k₂ ∧ T = permPair π k₁ ∪ permPair π k₂ then
    let k₁ := Classical.choose h4
    let k₂ := Classical.choose (Classical.choose_spec h4)
    have hspec := Classical.choose_spec (Classical.choose_spec h4)
    let s := Classical.choose (permPair_mul_sign π (ne_of_lt hspec.1))
    s * (if y k₁ then 1 else -1) * (if y k₂ then 1 else -1)
  else 0

lemma matchingReadout_bounds {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) (T : Finset (Fin (2 * n)))
    (y : Fin n → Bool) :
    -1 ≤ matchingReadout π T y ∧ matchingReadout π T y ≤ 1 := by
  unfold matchingReadout
  split_ifs with h2 h4
  · dsimp only
    cases y (Classical.choose h2) <;> norm_num
  · dsimp only
    have hspec := Classical.choose_spec (Classical.choose_spec h4)
    have hs := (Classical.choose_spec (permPair_mul_sign π (ne_of_lt hspec.1))).1
    rcases hs with hs1 | hs1 <;> rw [hs1] <;>
      cases y (Classical.choose h4) <;> cases y (Classical.choose (Classical.choose_spec h4)) <;>
      norm_num
  · norm_num

lemma matchingReadout_expect {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) (T : Finset (Fin (2 * n)))
    (hcov : permCovers π T) (σ : MState (QubitVec n)) :
    probExpect ((matchingPOVM n π).measure σ) (matchingReadout π T) =
      σ.exp_val (majoranaWordHerm n T) := by
  unfold matchingReadout
  by_cases h2 : ∃ k : Fin n, T = permPair π k
  · simp only [h2, ↓reduceDIte]
    let k := Classical.choose h2
    have hk : T = permPair π k := Classical.choose_spec h2
    have hexp := commutingInvolutionPOVM_exp_single (fun r => majoranaWordHerm n (permPair π r))
      (fun r => majoranaWord_sq_one n (permPair π r))
      (fun r s => permPair_words_comm π r s) k σ
    change probExpect ((matchingPOVM n π).measure σ) (fun y => if y k then (1 : ℝ) else -1) =
      σ.exp_val (majoranaWordHerm n T)
    rw [hk]
    exact hexp
  · have h4 : ∃ k₁ k₂ : Fin n, k₁ < k₂ ∧ T = permPair π k₁ ∪ permPair π k₂ :=
      hcov.resolve_left h2
    simp only [h2, h4, ↓reduceDIte]
    let k₁ := Classical.choose h4
    let k₂ := Classical.choose (Classical.choose_spec h4)
    have hspec : k₁ < k₂ ∧ T = permPair π k₁ ∪ permPair π k₂ :=
      Classical.choose_spec (Classical.choose_spec h4)
    let s := Classical.choose (permPair_mul_sign π (ne_of_lt hspec.1))
    have hs_spec := Classical.choose_spec (permPair_mul_sign π (ne_of_lt hspec.1))
    have hrew : (fun y : Fin n → Bool => s * (if y k₁ then (1 : ℝ) else -1) * (if y k₂ then 1 else -1)) =
        (fun y => s * ∏ r ∈ ({k₁, k₂} : Finset (Fin n)), if y r then (1 : ℝ) else -1) := by
      funext y; rw [Finset.prod_pair (ne_of_lt hspec.1)]; ring
    rw [hrew, probExpect_smul]
    have hexp := commutingInvolutionPOVM_exp_prod (fun r => majoranaWordHerm n (permPair π r))
      (fun r => majoranaWord_sq_one n (permPair π r))
      (fun r s => permPair_words_comm π r s) {k₁, k₂} σ
    change s * probExpect ((commutingInvolutionPOVM (fun r => majoranaWordHerm n (permPair π r))
      (fun r => majoranaWord_sq_one n (permPair π r))
      (fun r s => permPair_words_comm π r s)).measure σ)
      (fun y => ∏ r ∈ ({k₁, k₂} : Finset (Fin n)), if y r then (1 : ℝ) else -1) = _
    rw [hexp]
    -- Compute `matListProd ((List.finRange n).map fun r => if r ∈ {k₁, k₂} then Q_{P_r} else 1)`
    have hprod_eq : matListProd ((List.finRange n).map fun r =>
        if r ∈ ({k₁, k₂} : Finset (Fin n)) then majoranaWord n (permPair π r) else 1) =
        majoranaWord n (permPair π k₁) * majoranaWord n (permPair π k₂) := by
      have hgen : ∀ (l : List (Fin n)), l.Pairwise (· < ·) →
          matListProd (l.map fun r =>
            if r ∈ ({k₁, k₂} : Finset (Fin n)) then majoranaWord n (permPair π r) else 1) =
          (if k₁ ∈ l then majoranaWord n (permPair π k₁) else 1) *
          (if k₂ ∈ l then majoranaWord n (permPair π k₂) else 1) := by
        intro l hl
        induction l with
        | nil => simp [matListProd]
        | cons a t ih =>
            rw [List.pairwise_cons] at hl
            simp only [List.map_cons, matListProd, ih hl.2, List.mem_cons]
            by_cases ha1 : a = k₁
            · subst ha1
              have hk1_not : k₁ ∉ t := fun h => lt_irrefl k₁ (hl.1 k₁ h)
              have hk2_ne : k₂ ≠ k₁ := ne_of_gt hspec.1
              simp [hk1_not, hk2_ne]
            · by_cases ha2 : a = k₂
              · subst ha2
                have hk1_not : k₁ ∉ t := fun h => lt_asymm hspec.1 (hl.1 k₁ h)
                have hk2_not : k₂ ∉ t := fun h => lt_irrefl k₂ (hl.1 k₂ h)
                have hk1_ne : k₁ ≠ k₂ := ne_of_lt hspec.1
                simp [ha1, hk1_ne, hk1_not, hk2_not]
              · simp [ha1, ha2, Ne.symm ha1, Ne.symm ha2]
      have hfin_pw : (List.finRange n).Pairwise (· < ·) := by
        rw [List.pairwise_iff_getElem]
        intro a b ha hb hab
        simp [hab]
      simpa [List.mem_finRange] using hgen (List.finRange n) hfin_pw
    simp only [majoranaWordHerm_mat]
    rw [hprod_eq, hs_spec.2, Matrix.mul_smul, Matrix.trace_smul]
    simp only [RCLike.re_to_complex, smul_eq_mul, Complex.re_ofReal_mul, ← mul_assoc]
    have hs2 : s * s = 1 := by dsimp only [s]; rcases hs_spec.1 with h | h <;> rw [h] <;> norm_num
    rw [hs2, one_mul, hspec.2]
    rfl

/-- Symmetry lemma for uniform permutations: for any `m`-subsets `S₀, T` of `α`,
    the number of `π : Equiv.Perm α` mapping `S₀` onto `T` is independent of `T`,
    hence equals `|α|! / |α|.choose m`. -/
lemma card_perm_image_eq {α : Type*} [Fintype α] [DecidableEq α]
    (S₀ T : Finset α) (hcard : S₀.card = T.card) :
    (Finset.univ.filter (fun π : Equiv.Perm α => S₀.image π = T)).card *
      (Fintype.card α).choose S₀.card = Fintype.card (Equiv.Perm α) := by
  -- First show any two subsets `T₁, T₂` of size `S₀.card` have equal fiber size
  have hfiber_eq : ∀ T₁ T₂ : Finset α, T₁.card = S₀.card → T₂.card = S₀.card →
      (Finset.univ.filter (fun π : Equiv.Perm α => S₀.image π = T₁)).card =
      (Finset.univ.filter (fun π : Equiv.Perm α => S₀.image π = T₂)).card := by
    intro T₁ T₂ h1 h2
    -- Construct a permutation `τ : Equiv.Perm α` with `T₁.image τ = T₂`
    have he1 : Fintype.card {x : α // x ∈ T₁} = Fintype.card {x : α // x ∈ T₂} := by
      simp [Fintype.card_coe, h1, h2]
    have he2 : Fintype.card {x : α // x ∉ T₁} = Fintype.card {x : α // x ∉ T₂} := by
      have hc1 : (Finset.univ.filter (fun x : α => x ∉ T₁)).card = Fintype.card α - T₁.card := by
        have := Finset.card_sdiff_of_subset (Finset.subset_univ T₁)
        simpa [Finset.sdiff_eq_filter] using this
      have hc2 : (Finset.univ.filter (fun x : α => x ∉ T₂)).card = Fintype.card α - T₂.card := by
        have := Finset.card_sdiff_of_subset (Finset.subset_univ T₂)
        simpa [Finset.sdiff_eq_filter] using this
      simp only [Fintype.card_subtype, hc1, hc2, h1, h2]
    let eIn : {x : α // x ∈ T₁} ≃ {x : α // x ∈ T₂} := Fintype.equivOfCardEq he1
    let eOut : {x : α // x ∉ T₁} ≃ {x : α // x ∉ T₂} := Fintype.equivOfCardEq he2
    let τ : Equiv.Perm α :=
      { toFun := fun x => if hx : x ∈ T₁ then (eIn ⟨x, hx⟩).1 else (eOut ⟨x, hx⟩).1
        invFun := fun y => if hy : y ∈ T₂ then (eIn.symm ⟨y, hy⟩).1 else (eOut.symm ⟨y, hy⟩).1
        left_inv := fun x => by
          by_cases hx : x ∈ T₁
          · simp only [hx, ↓reduceDIte, (eIn ⟨x, hx⟩).2]
            exact congrArg Subtype.val (eIn.symm_apply_apply ⟨x, hx⟩)
          · simp only [hx, ↓reduceDIte, (eOut ⟨x, hx⟩).2]
            exact congrArg Subtype.val (eOut.symm_apply_apply ⟨x, hx⟩)
        right_inv := fun y => by
          by_cases hy : y ∈ T₂
          · simp only [hy, ↓reduceDIte, (eIn.symm ⟨y, hy⟩).2]
            exact congrArg Subtype.val (eIn.apply_symm_apply ⟨y, hy⟩)
          · simp only [hy, ↓reduceDIte, (eOut.symm ⟨y, hy⟩).2]
            exact congrArg Subtype.val (eOut.apply_symm_apply ⟨y, hy⟩) }
    have hτT : T₁.image τ = T₂ := by
      ext y
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩; simp [τ, hx, (eIn ⟨x, hx⟩).2]
      · intro hy
        refine ⟨(eIn.symm ⟨y, hy⟩).1, (eIn.symm ⟨y, hy⟩).2, ?_⟩
        simp [τ, (eIn.symm ⟨y, hy⟩).2]
    refine Finset.card_bij (fun π _ => π.trans τ) ?_ ?_ ?_
    · intro π hπ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      have himg : S₀.image (π.trans τ) = (S₀.image π).image τ := by
        ext y; simp
      rw [himg, hπ, hτT]
    · intro π₁ _ π₂ _ h
      ext x
      exact τ.injective (Equiv.congr_fun h x)
    · intro π hπ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ
      refine ⟨π.trans τ.symm, ?_, by ext x; simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have himg : S₀.image (π.trans τ.symm) = (S₀.image π).image τ.symm := by
        ext y; simp
      rw [himg, hπ, ← hτT]
      ext x; simp [Finset.mem_image]
  -- Partition `Equiv.Perm α` by `π ↦ S₀.image π ∈ powersetCard S₀.card univ`
  have hsum : ∑ U ∈ Finset.powersetCard S₀.card (Finset.univ : Finset α),
      (Finset.univ.filter (fun π : Equiv.Perm α => S₀.image π = U)).card =
      Fintype.card (Equiv.Perm α) := by
    have hfw := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Equiv.Perm α)))
      (t := Finset.powersetCard S₀.card (Finset.univ : Finset α))
      (g := fun π : Equiv.Perm α => S₀.image π)
      (fun π _ => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        Finset.card_image_of_injective S₀ π.injective⟩)
      (fun _ => (1 : ℕ))
    simpa [Finset.sum_const, Finset.card_univ] using hfw
  have hconst : ∑ U ∈ Finset.powersetCard S₀.card (Finset.univ : Finset α),
      (Finset.univ.filter (fun π : Equiv.Perm α => S₀.image π = U)).card =
      (Finset.powersetCard S₀.card (Finset.univ : Finset α)).card *
        (Finset.univ.filter (fun π : Equiv.Perm α => S₀.image π = T)).card := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun U hU => ?_
    exact hfiber_eq U T (Finset.mem_powersetCard.mp hU).2 hcard.symm
  rw [hconst, Finset.card_powersetCard, Finset.card_univ, mul_comm] at hsum
  exact hsum

/-- Uniform distribution on `Equiv.Perm (Fin (2 * n))`. -/
def uniformPermDist (n : ℕ) : ProbDistribution (Equiv.Perm (Fin (2 * n))) :=
  ProbDistribution.mk'
    (fun _ => (Fintype.card (Equiv.Perm (Fin (2 * n))) : ℝ)⁻¹)
    (fun _ => by positivity)
    (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hpos : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin (2 * n))) := by positivity
      exact mul_inv_cancel₀ hpos.ne')

/-- Exact coverage probabilities under uniform random perfect Majorana matching (`app_pool.tex:166–168`):
    - `1 / (2n - 1)` for every quadratic support (`|T| = 2`);
    - `3 / ((2n - 1)(2n - 3))` for every quartic support (`|T| = 4`, `n ≥ 2`). -/
theorem uniformPerm_covers_prob {n : ℕ} (hn : 2 ≤ n) (T : Finset (Fin (2 * n))) :
    (T.card = 2 → probEvent (uniformPermDist n) (fun π => permCovers π T) =
      1 / (2 * (n : ℝ) - 1)) ∧
    (T.card = 4 → probEvent (uniformPermDist n) (fun π => permCovers π T) =
      3 / ((2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3))) := by
  have hperm_pos : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin (2 * n))) := by positivity
  constructor
  · intro hT2
    have hcov_iff : ∀ π : Equiv.Perm (Fin (2 * n)),
        permCovers π T ↔ ∃ k : Fin n, T = permPair π k := by
      intro π
      constructor
      · rintro (h | ⟨k₁, k₂, hlt, heq⟩)
        · exact h
        · exfalso
          have h4 : T.card = 4 := by
            rw [heq, Finset.card_union_of_disjoint (permPair_disjoint π (ne_of_lt hlt)),
              permPair_card, permPair_card]
          omega
      · exact Or.inl
    have hcard_cov : (Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * n)) => permCovers π T)).card =
        ∑ k : Fin n, (Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * n)) =>
          ({⟨2 * k.val, by omega⟩, ⟨2 * k.val + 1, by omega⟩} : Finset (Fin (2 * n))).image π = T)).card := by
      have heq_set : Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * n)) => permCovers π T) =
          Finset.univ.biUnion (fun k : Fin n =>
            Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * n)) =>
              ({⟨2 * k.val, by omega⟩, ⟨2 * k.val + 1, by omega⟩} : Finset (Fin (2 * n))).image π = T)) := by
        ext π
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, hcov_iff]
        refine exists_congr fun k => ?_
        have himg : ({⟨2 * k.val, by omega⟩, ⟨2 * k.val + 1, by omega⟩} : Finset (Fin (2 * n))).image π =
            permPair π k := by
          simp [permPair]
        rw [himg, eq_comm]
      rw [heq_set, Finset.card_biUnion]
      intro k₁ _ k₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro π h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      have himg1 : ({⟨2 * k₁.val, by omega⟩, ⟨2 * k₁.val + 1, by omega⟩} : Finset (Fin (2 * n))).image π =
          permPair π k₁ := by simp [permPair]
      have himg2 : ({⟨2 * k₂.val, by omega⟩, ⟨2 * k₂.val + 1, by omega⟩} : Finset (Fin (2 * n))).image π =
          permPair π k₂ := by simp [permPair]
      rw [himg1] at h1; rw [himg2] at h2
      have hmem : π ⟨2 * k₁.val, by omega⟩ ∈ permPair π k₁ := by simp [permPair]
      have hmem2 : π ⟨2 * k₁.val, by omega⟩ ∈ permPair π k₂ := by rw [h2, ← h1]; exact hmem
      exact Finset.disjoint_left.mp (permPair_disjoint π hne) hmem hmem2
    have hper : ∀ k : Fin n,
        ((Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * n)) =>
          ({⟨2 * k.val, by omega⟩, ⟨2 * k.val + 1, by omega⟩} : Finset (Fin (2 * n))).image π = T)).card : ℝ) *
        ((2 * n).choose 2 : ℝ) = (Fintype.card (Equiv.Perm (Fin (2 * n))) : ℝ) := by
      intro k
      let S₀ : Finset (Fin (2 * n)) := {⟨2 * k.val, by omega⟩, ⟨2 * k.val + 1, by omega⟩}
      have hS₀ : S₀.card = 2 := Finset.card_pair (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
      have h := card_perm_image_eq S₀ T (by omega)
      rw [Fintype.card_fin, hS₀] at h
      exact_mod_cast h
    have hch2 : ((2 * n).choose 2 : ℝ) = (n : ℝ) * (2 * (n : ℝ) - 1) := by
      have hnat : (2 * n).choose 2 = n * (2 * n - 1) := by
        rw [Nat.choose_two_right, mul_assoc, Nat.mul_div_cancel_left _ (by norm_num)]
      rw [hnat, Nat.cast_mul, Nat.cast_sub (by omega)]
      push_cast; ring
    have h2n1_pos : (0 : ℝ) < 2 * (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hprob : probEvent (uniformPermDist n) (fun π => permCovers π T) =
        ((Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * n)) => permCovers π T)).card : ℝ) /
          (Fintype.card (Equiv.Perm (Fin (2 * n))) : ℝ) := by
      unfold probEvent uniformPermDist
      simp [ProbDistribution.mk', Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    rw [hprob, hcard_cov, Nat.cast_sum]
    have hterm : ∀ k : Fin n,
        ((Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * n)) =>
          ({⟨2 * k.val, by omega⟩, ⟨2 * k.val + 1, by omega⟩} : Finset (Fin (2 * n))).image π = T)).card : ℝ) =
        (Fintype.card (Equiv.Perm (Fin (2 * n))) : ℝ) / ((n : ℝ) * (2 * (n : ℝ) - 1)) := by
      intro k
      have hk := hper k; rw [hch2] at hk
      have hden : (n : ℝ) * (2 * (n : ℝ) - 1) ≠ 0 := by positivity
      exact eq_div_of_mul_eq hden hk
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    field_simp [hperm_pos.ne', hn_ne, h2n1_pos.ne']
  · intro hT4
    have hcov_iff : ∀ π : Equiv.Perm (Fin (2 * n)),
        permCovers π T ↔ ∃ k₁ k₂ : Fin n, k₁ < k₂ ∧ T = permPair π k₁ ∪ permPair π k₂ := by
      intro π
      constructor
      · rintro (⟨k, heq⟩ | h)
        · exfalso
          have h2 : T.card = 2 := by rw [heq, permPair_card]
          omega
        · exact h
      · exact Or.inr
    let pairsN : Finset (Fin n × Fin n) := Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)
    have hcard_pairsN : pairsN.card = n.choose 2 := by
      have hbij : pairsN.card = (Finset.powersetCard 2 (Finset.univ : Finset (Fin n))).card := by
        refine Finset.card_bij (fun p _ => {p.1, p.2}) ?_ ?_ ?_
        · intro p hp
          have hlt := (Finset.mem_filter.mp hp).2
          exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair (ne_of_lt hlt)⟩
        · intro p₁ hp₁ p₂ hp₂ heq
          have h1 := (Finset.mem_filter.mp hp₁).2
          have h2 := (Finset.mem_filter.mp hp₂).2
          have hm1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) := heq ▸ Finset.mem_insert_self _ _
          have hm2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) := heq ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
          ext <;> rcases hm1 with h | h <;> rcases hm2 with h' | h' <;> omega
        · intro U hU
          obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hU).2
          rcases lt_or_gt_of_ne hab with hlt | hgt
          · exact ⟨(a, b), by simp [pairsN, hlt], rfl⟩
          · exact ⟨(b, a), by simp [pairsN, hgt], Finset.pair_comm b a⟩
      rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    let slot4 : Fin n × Fin n → Finset (Fin (2 * n)) := fun p =>
      ({⟨2 * p.1.val, by omega⟩, ⟨2 * p.1.val + 1, by omega⟩} : Finset (Fin (2 * n))) ∪
      ({⟨2 * p.2.val, by omega⟩, ⟨2 * p.2.val + 1, by omega⟩} : Finset (Fin (2 * n)))
    have hcard_cov : (Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * n)) => permCovers π T)).card =
        ∑ p ∈ pairsN, (Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * n)) =>
          (slot4 p).image π = T)).card := by
      have heq_set : Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * n)) => permCovers π T) =
          pairsN.biUnion (fun p =>
            Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * n)) => (slot4 p).image π = T)) := by
        ext π
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, hcov_iff,
          pairsN, Prod.exists]
        refine exists_congr fun k₁ => exists_congr fun k₂ => ?_
        have himg : (slot4 (k₁, k₂)).image π = permPair π k₁ ∪ permPair π k₂ := by
          simp [slot4, permPair]
        rw [himg, eq_comm]
      rw [heq_set, Finset.card_biUnion]
      intro p₁ hp₁ p₂ hp₂ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro π h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      have hlt1 := (Finset.mem_filter.mp hp₁).2
      have hlt2 := (Finset.mem_filter.mp hp₂).2
      have himg1 : (slot4 p₁).image π = permPair π p₁.1 ∪ permPair π p₁.2 := by
        simp [slot4, permPair]
      have himg2 : (slot4 p₂).image π = permPair π p₂.1 ∪ permPair π p₂.2 := by
        simp [slot4, permPair]
      rw [himg1] at h1; rw [himg2] at h2
      have heq_u : permPair π p₁.1 ∪ permPair π p₁.2 = permPair π p₂.1 ∪ permPair π p₂.2 :=
        h1.trans h2.symm
      -- Every element of `permPair π p₁.1` must lie in `permPair π p₂.1` or `permPair π p₂.2`, forcing `p₁.1 ∈ {p₂.1, p₂.2}`
      have hslot : ∀ k : Fin n, permPair π k ⊆ permPair π p₂.1 ∪ permPair π p₂.2 →
          k = p₂.1 ∨ k = p₂.2 := by
        intro k hk
        have hx : π ⟨2 * k.val, by omega⟩ ∈ permPair π p₂.1 ∪ permPair π p₂.2 :=
          hk (by simp [permPair])
        rcases Finset.mem_union.mp hx with h | h
        · left; by_contra hnk; exact Finset.disjoint_left.mp (permPair_disjoint π hnk) (by simp [permPair]) h
        · right; by_contra hnk; exact Finset.disjoint_left.mp (permPair_disjoint π hnk) (by simp [permPair]) h
      have h1_in := hslot p₁.1 (heq_u ▸ Finset.subset_union_left)
      have h2_in := hslot p₁.2 (heq_u ▸ Finset.subset_union_right)
      apply hne; ext <;> rcases h1_in with h | h <;> rcases h2_in with h' | h' <;> omega
    have hper : ∀ p ∈ pairsN,
        ((Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * n)) => (slot4 p).image π = T)).card : ℝ) *
        ((2 * n).choose 4 : ℝ) = (Fintype.card (Equiv.Perm (Fin (2 * n))) : ℝ) := by
      intro p hp
      have hlt := (Finset.mem_filter.mp hp).2
      have hS4 : (slot4 p).card = 4 := by
        have hdisj : Disjoint
            ({⟨2 * p.1.val, by omega⟩, ⟨2 * p.1.val + 1, by omega⟩} : Finset (Fin (2 * n)))
            ({⟨2 * p.2.val, by omega⟩, ⟨2 * p.2.val + 1, by omega⟩} : Finset (Fin (2 * n))) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
          rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;>
            (have hv := congrArg Fin.val h; dsimp at hv; omega)
        dsimp only [slot4]
        rw [Finset.card_union_of_disjoint hdisj,
          Finset.card_pair (by intro h; have := congrArg Fin.val h; dsimp at this; omega),
          Finset.card_pair (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
      have h := card_perm_image_eq (slot4 p) T (by omega)
      rw [Fintype.card_fin, hS4] at h
      exact_mod_cast h
    have hch4_nat : 24 * (2 * n).choose 4 = (2 * n) * (2 * n - 1) * (2 * n - 2) * (2 * n - 3) := by
      have hdesc := Nat.descFactorial_eq_factorial_mul_choose (2 * n) 4
      have h4 : Nat.factorial 4 = 24 := by decide
      rw [h4] at hdesc
      rw [← hdesc]
      simp [Nat.descFactorial_succ, mul_assoc, mul_comm, mul_left_comm]
    have hch4 : ((2 * n).choose 4 : ℝ) =
        (2 * (n : ℝ)) * (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 2) * (2 * (n : ℝ) - 3) / 24 := by
      have hcast : (24 : ℝ) * ((2 * n).choose 4 : ℝ) =
          (2 * (n : ℝ)) * (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 2) * (2 * (n : ℝ) - 3) := by
        have h := congrArg (Nat.cast (R := ℝ)) hch4_nat
        push_cast [Nat.cast_sub (show 1 ≤ 2 * n by omega),
          Nat.cast_sub (show 2 ≤ 2 * n by omega),
          Nat.cast_sub (show 3 ≤ 2 * n by omega)] at h
        exact h
      linarith
    have hchn2 : (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
      have hnat : 2 * n.choose 2 = n * (n - 1) := by
        have hdesc := Nat.descFactorial_eq_factorial_mul_choose n 2
        have h2 : Nat.factorial 2 = 2 := by decide
        rw [h2] at hdesc
        rw [← hdesc]
        simp [Nat.descFactorial_succ, mul_comm]
      have hcast : (2 : ℝ) * (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
        have h := congrArg (Nat.cast (R := ℝ)) hnat
        push_cast [Nat.cast_sub (show 1 ≤ n by omega)] at h
        exact h
      linarith
    have h2n1_pos : (0 : ℝ) < 2 * (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have h2n3_pos : (0 : ℝ) < 2 * (n : ℝ) - 3 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have h2n2_pos : (0 : ℝ) < 2 * (n : ℝ) - 2 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hn_pos : (0 : ℝ) < n := by positivity
    have hch4_pos : (0 : ℝ) < ((2 * n).choose 4 : ℝ) := by rw [hch4]; positivity
    have hprob : probEvent (uniformPermDist n) (fun π => permCovers π T) =
        ((Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * n)) => permCovers π T)).card : ℝ) /
          (Fintype.card (Equiv.Perm (Fin (2 * n))) : ℝ) := by
      unfold probEvent uniformPermDist
      simp [ProbDistribution.mk', Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    rw [hprob, hcard_cov, Nat.cast_sum]
    have hterm : ∀ p ∈ pairsN,
        ((Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * n)) => (slot4 p).image π = T)).card : ℝ) =
        (Fintype.card (Equiv.Perm (Fin (2 * n))) : ℝ) / ((2 * n).choose 4 : ℝ) := by
      intro p hp
      exact eq_div_of_mul_eq hch4_pos.ne' (hper p hp)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard_pairsN, nsmul_eq_mul, hchn2, hch4]
    have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    field_simp [hperm_pos.ne', hn_pos.ne', hn1_ne, h2n1_pos.ne', h2n2_pos.ne', h2n3_pos.ne']
    ring

/-- Distribution over objective terms `a : H.ι` proportional to `|c_a| / λ_H` (when `λ_H > 0`). -/
def objectiveTermDist {n : ℕ} (H : FermionicObjective n) (hlam : 0 < H.lambdaH) :
    ProbDistribution H.ι :=
  ProbDistribution.mk'
    (fun a => |H.coeff a| / H.lambdaH)
    (fun a => div_nonneg (abs_nonneg _) hlam.le)
    (by rw [← Finset.sum_div]; exact div_self hlam.ne')

/-- Uniform distribution on `Bool` (`1/2` each). -/
def fairBoolDist : ProbDistribution Bool :=
  ProbDistribution.mk' (fun _ => (1 / 2 : ℝ)) (fun _ => by norm_num) (by simp)

/-- Single-copy random perfect Majorana matching POVM with reversed shift and fair sign (`app_pool.tex:165–171`). -/
def randomMatchingPOVM {n : ℕ} (H : FermionicObjective n) (hlam : 0 < H.lambdaH) :
    POVM (Fin (Fintype.card ((Equiv.Perm (Fin (2 * n)) × (H.ι × Bool)) × (Fin n → Bool))))
      (Fin 1 → QubitVec n) :=
  let pJoint : ProbDistribution (Equiv.Perm (Fin (2 * n)) × (H.ι × Bool)) :=
    probBind (uniformPermDist n) (fun _ => probBind (objectiveTermDist H hlam) (fun _ => fairBoolDist))
  randomizedSinglePOVM pJoint
    (fun cfg =>
      let a := cfg.2.1
      let sgn : ℝ := if cfg.2.2 then FermionicObjective.coeffSign (H.coeff a)
        else -FermionicObjective.coeffSign (H.coeff a)
      ⟨reversedShiftUnitary (majoranaWordHerm n (H.supp a)) sgn, unitaryEvol_unitary _ _⟩)
    (fun cfg => matchingPOVM n cfg.1)

/-- Full random-matching shadow estimation protocol on `N` single copies (`B = 1`). -/
def randomMatchingProtocol {n : ℕ} (H : FermionicObjective n) (hlam : 0 < H.lambdaH) (N : ℕ) :
    AdaptiveBatchProtocol (QubitVec n) (Finset (Fin (2 * n)) → ℝ) 1 :=
  let m := Fintype.card ((Equiv.Perm (Fin (2 * n)) × (H.ι × Bool)) × (Fin n → Bool))
  haveI : Nonempty H.ι := (objectiveTermDist H hlam).nonempty
  have hm : 0 < m := Fintype.card_pos
  let eOut : Fin m ≃ (Equiv.Perm (Fin (2 * n)) × (H.ι × Bool)) × (Fin n → Bool) :=
    (Fintype.equivFin _).symm
  protocolMap
    (fun outcomes T =>
      let hits := Finset.univ.filter (fun t : Fin N => permCovers (eOut (outcomes t)).1.1 T)
      if hits.card = 0 then 0
      else H.lambdaH * (hits.card : ℝ)⁻¹ *
        ∑ t ∈ hits,
          (if (eOut (outcomes t)).1.2.2 then (1 : ℝ) else -1) *
          matchingReadout (eOut (outcomes t)).1.1 T (eOut (outcomes t)).2)
    (protocolSeqSteps (B := 1) 1 le_rfl (T := N) (fun _ => m) (fun _ => hm)
      (fun _ => randomMatchingPOVM H hlam))

/-- **Random perfect Majorana matching single-copy full-list upper bound (`app_pool.tex:165–171`):**
    There is an absolute constant `C_rm > 0` such that for all `n ≥ 2`, even ≤2-body objectives `H`
    (`λ_H > 0`), `ε > 0`, `L = λ_H / ε ≥ 1`, `0 < δ < 1`, there exists a genuine single-copy
    (`B = 1`) adaptive protocol `P` (independent of `ρ`) using at most
    `C_rm * n^2 * L^2 * paperLog (n / δ)` copies whose output estimates `g(Q_T)` for EVERY
    quadratic and quartic Majorana support `T` simultaneously to error `≤ ε / 2` with probability
    at least `1 - δ`. -/
theorem random_matching_full_list_ub {n : ℕ} (hn : 2 ≤ n)
    (H : FermionicObjective n) (hlam : 0 < H.lambdaH)
    {ε δ : ℝ} (hε : 0 < ε) (hL : 1 ≤ H.lambdaH / ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ (N : ℕ) (P : AdaptiveBatchProtocol (QubitVec n) (Finset (Fin (2 * n)) → ℝ) 1),
      (N : ℝ) ≤ 256 * (n : ℝ) ^ 2 * (H.lambdaH / ε) ^ 2 * paperLog ((n : ℝ) / δ) ∧
      (∀ t : AdaptiveBatchProtocol.Transcript P, AdaptiveBatchProtocol.transcriptCopies t ≤ N) ∧
      ∀ ρ : MState (QubitVec n),
        probEvent (AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => ∀ T : Finset (Fin (2 * n)), (T.card = 2 ∨ T.card = 4) →
            |(AdaptiveBatchProtocol.transcriptOut t) T -
              gradVal H.mat ρ (majoranaWordHerm n T)| ≤ ε / 2) ≥ 1 - δ := by
  set L : ℝ := H.lambdaH / ε
  have hn_pos : (0 : ℝ) < n := by positivity
  have h2n : (2 : ℝ) ≤ n := by exact_mod_cast hn
  -- Choose `N = Nat.ceil (160 * n^2 * L^2 * paperLog (n / δ))`
  let N : ℕ := Nat.ceil (160 * (n : ℝ) ^ 2 * L ^ 2 * paperLog ((n : ℝ) / δ))
  have hN_ge : 160 * (n : ℝ) ^ 2 * L ^ 2 * paperLog ((n : ℝ) / δ) ≤ (N : ℝ) := Nat.le_ceil _
  have hN_le : (N : ℝ) ≤ 256 * (n : ℝ) ^ 2 * L ^ 2 * paperLog ((n : ℝ) / δ) := by
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ 160 * (n : ℝ) ^ 2 * L ^ 2 * paperLog ((n : ℝ) / δ) by
      have := paperLog_pos ((n : ℝ) / δ); positivity)
    have h1 : 1 ≤ (n : ℝ) ^ 2 * L ^ 2 * paperLog ((n : ℝ) / δ) := by
      have hpl := paperLog_ge_one ((n : ℝ) / δ)
      have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      have hL2 : (1 : ℝ) ≤ L ^ 2 := by nlinarith
      have h12 : (1 : ℝ) ≤ (n : ℝ) ^ 2 * L ^ 2 := by nlinarith
      nlinarith
    linarith
  refine ⟨N, randomMatchingProtocol H hlam N, hN_le, ?_, ?_⟩
  · intro t
    unfold randomMatchingProtocol at t ⊢
    dsimp only at t ⊢
    have hcap := transcriptCopies_map_le _ _
      (transcriptCopies_seqSteps_le (B := 1) 1 le_rfl (T := N) _ _ _) t
    simpa using hcap
  · intro ρ
    -- Show failure probability `≤ δ` via union bound over `T` with `T.card = 2 ∨ T.card = 4`
    let allT : Finset (Finset (Fin (2 * n))) :=
      Finset.univ.filter (fun T : Finset (Fin (2 * n)) => T.card = 2 ∨ T.card = 4)
    have hallT_card : (allT.card : ℝ) ≤ (2 * (n : ℝ)) ^ 4 := by
      have hsub : allT ⊆ Finset.powersetCard 2 Finset.univ ∪ Finset.powersetCard 4 Finset.univ := by
        intro T hT
        simp only [allT, Finset.mem_filter, Finset.mem_univ, true_and] at hT
        rcases hT with h2 | h4
        · exact Finset.mem_union_left _ (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h2⟩)
        · exact Finset.mem_union_right _ (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h4⟩)
      have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      rw [Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at hle
      have hc2 : (2 * n).choose 2 ≤ (2 * n) ^ 2 := by
        calc (2 * n).choose 2 = n * (2 * n - 1) := by
              rw [Nat.choose_two_right, mul_assoc, Nat.mul_div_cancel_left _ (by norm_num)]
          _ ≤ (2 * n) * (2 * n) := Nat.mul_le_mul (by omega) (by omega)
          _ = (2 * n) ^ 2 := by ring
      have hc4 : 24 * (2 * n).choose 4 ≤ (2 * n) ^ 4 := by
        have hdesc := Nat.descFactorial_eq_factorial_mul_choose (2 * n) 4
        have h4f : Nat.factorial 4 = 24 := by decide
        rw [h4f] at hdesc
        rw [← hdesc]
        exact Nat.descFactorial_le_pow (2 * n) 4
      have hsum_le : (2 * n).choose 2 + (2 * n).choose 4 ≤ (2 * n) ^ 4 := by
        have h2le4 : (2 * n) ^ 2 * 16 ≤ (2 * n) ^ 4 := by
          have : 16 ≤ (2 * n) ^ 2 := by nlinarith
          nlinarith
        omega
      have htot : allT.card ≤ (2 * n) ^ 4 := hle.trans hsum_le
      exact_mod_cast htot
    -- Rewrite via complement and union bound over `T ∈ allT`
    rw [ge_iff_le]
    have hcompl : 1 - probEvent (AdaptiveBatchProtocol.transcriptLaw (randomMatchingProtocol H hlam N)
        (AdaptiveBatchProtocol.iidSupply ρ))
        (fun t => ∀ T : Finset (Fin (2 * n)), (T.card = 2 ∨ T.card = 4) →
          |(AdaptiveBatchProtocol.transcriptOut t) T - gradVal H.mat ρ (majoranaWordHerm n T)| ≤ ε / 2) =
        probEvent (AdaptiveBatchProtocol.transcriptLaw (randomMatchingProtocol H hlam N)
          (AdaptiveBatchProtocol.iidSupply ρ))
        (fun t => ∃ T ∈ allT, ε / 2 < |(AdaptiveBatchProtocol.transcriptOut t) T -
          gradVal H.mat ρ (majoranaWordHerm n T)|) := by
      rw [← probEvent_compl]
      congr 1; funext t; apply propext
      simp only [allT, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_le]
      exact exists_congr fun T => ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩
    suffices hbad : probEvent (AdaptiveBatchProtocol.transcriptLaw (randomMatchingProtocol H hlam N)
        (AdaptiveBatchProtocol.iidSupply ρ))
        (fun t => ∃ T ∈ allT, ε / 2 < |(AdaptiveBatchProtocol.transcriptOut t) T -
          gradVal H.mat ρ (majoranaWordHerm n T)|) ≤ δ by linarith
    refine (probEvent_biUnion_le _ allT _).trans ?_
    -- Show each single `T ∈ allT` has failure probability `≤ δ / (2 * n)^4`
    have hperT : ∀ T ∈ allT,
        probEvent (AdaptiveBatchProtocol.transcriptLaw (randomMatchingProtocol H hlam N)
          (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => ε / 2 < |(AdaptiveBatchProtocol.transcriptOut t) T -
            gradVal H.mat ρ (majoranaWordHerm n T)|) ≤ δ / (2 * (n : ℝ)) ^ 4 := by
      intro T hT
      have hTcard : T.card = 2 ∨ T.card = 4 := (Finset.mem_filter.mp hT).2
      have hTeven : Even T.card := by rcases hTcard with h | h <;> rw [h] <;> [exact ⟨1, rfl⟩; exact ⟨2, rfl⟩]
      -- Unpack `randomMatchingProtocol` as `probProdPi` over `N` i.i.d. draws of `randomMatchingPOVM`
      unfold randomMatchingProtocol
      dsimp only
      let m := Fintype.card ((Equiv.Perm (Fin (2 * n)) × (H.ι × Bool)) × (Fin n → Bool))
      let eOut : Fin m ≃ (Equiv.Perm (Fin (2 * n)) × (H.ι × Bool)) × (Fin n → Bool) :=
        (Fintype.equivFin _).symm
      rw [probEvent_protocolMap (E := fun est : Finset (Fin (2 * n)) → ℝ =>
          ε / 2 < |est T - gradVal H.mat ρ (majoranaWordHerm n T)|),
        probEvent_protocolSeqSteps (E := fun outcomes : Fin N → Fin m =>
          ε / 2 < |(let hits := Finset.univ.filter (fun t : Fin N => permCovers (eOut (outcomes t)).1.1 T)
            if hits.card = 0 then 0
            else H.lambdaH * (hits.card : ℝ)⁻¹ *
              ∑ t ∈ hits, (if (eOut (outcomes t)).1.2.2 then (1 : ℝ) else -1) *
                matchingReadout (eOut (outcomes t)).1.1 T (eOut (outcomes t)).2) -
            gradVal H.mat ρ (majoranaWordHerm n T)|)]
      -- Rewrite single-step law via `probBind (uniformPermDist n) (fun π => stepCondDist π)`
      let stepCondDist : Equiv.Perm (Fin (2 * n)) → ProbDistribution ((H.ι × Bool) × (Fin n → Bool)) :=
        fun π => probBind (probBind (objectiveTermDist H hlam) fun _ => fairBoolDist)
          (fun ab => (matchingPOVM n π).measure
            (reversedShiftState (majoranaWordHerm n (H.supp ab.1))
              (if ab.2 then FermionicObjective.coeffSign (H.coeff ab.1)
               else -FermionicObjective.coeffSign (H.coeff ab.1)) ρ))
      -- Conditional mean for any `π` covering `T` equals `gradVal H.mat ρ (majoranaWordHerm n T) / H.lambdaH`
      have hcond_mean : ∀ π : Equiv.Perm (Fin (2 * n)), permCovers π T →
          probExpect (stepCondDist π)
            (fun r => (if r.1.2 then (1 : ℝ) else -1) * matchingReadout π T r.2) =
            gradVal H.mat ρ (majoranaWordHerm n T) / H.lambdaH := by
        intro π hcov
        dsimp [stepCondDist]
        rw [probExpect_bind, probExpect_bind]
        have hinner : ∀ a : H.ι, ∀ b : Bool,
            probExpect ((matchingPOVM n π).measure
              (reversedShiftState (majoranaWordHerm n (H.supp a))
                (if b then FermionicObjective.coeffSign (H.coeff a)
                 else -FermionicObjective.coeffSign (H.coeff a)) ρ))
              (fun y => (if b then (1 : ℝ) else -1) * matchingReadout π T y) =
            (if b then (1 : ℝ) else -1) *
              (reversedShiftState (majoranaWordHerm n (H.supp a))
                (if b then FermionicObjective.coeffSign (H.coeff a)
                 else -FermionicObjective.coeffSign (H.coeff a)) ρ).exp_val (majoranaWordHerm n T) := by
          intro a b
          rw [probExpect_smul, matchingReadout_expect π T hcov]
        simp_rw [hinner]
        have hfair : ∀ a : H.ι,
            probExpect fairBoolDist (fun b =>
              (if b then (1 : ℝ) else -1) *
                (reversedShiftState (majoranaWordHerm n (H.supp a))
                  (if b then FermionicObjective.coeffSign (H.coeff a)
                   else -FermionicObjective.coeffSign (H.coeff a)) ρ).exp_val (majoranaWordHerm n T)) =
            FermionicObjective.coeffSign (H.coeff a) *
              gradVal (majoranaWordHerm n (H.supp a)) ρ (majoranaWordHerm n T) := by
          intro a
          have ht : (fairBoolDist true : ℝ) = 1 / 2 := rfl
          have hf : (fairBoolDist false : ℝ) = 1 / 2 := rfl
          simp only [probExpect, Fintype.sum_bool, ht, hf, ↓reduceIte, Bool.false_eq_true, one_mul, neg_mul]
          have hca : majoranaWord n (H.supp a) * majoranaWord n T =
              majoranaWord n T * majoranaWord n (H.supp a) ∨
              majoranaWord n (H.supp a) * majoranaWord n T =
              -(majoranaWord n T * majoranaWord n (H.supp a)) := by
            rcases Nat.even_or_odd (H.supp a ∩ T).card with hev | hodd
            · exact Or.inl (majoranaWord_even_comm (Or.inl (H.supp_even a)) hev)
            · exact Or.inr (majoranaWord_even_anticomm (Or.inl (H.supp_even a)) hodd)
          have hshift := gradVal_single_involution_shift (majoranaWordHerm n (H.supp a))
            (majoranaWordHerm n T) (majoranaWord_sq_one n (H.supp a))
            (FermionicObjective.coeffSign_cases (H.coeff a)) ρ hca
          linarith
        simp_rw [hfair]
        have hobj : ∀ a : H.ι, (objectiveTermDist H hlam a : ℝ) = |H.coeff a| / H.lambdaH := fun _ => rfl
        simp only [probExpect, hobj]
        -- `∑ a, (|c_a| / λ_H) * (sgn(c_a) * gradVal P_a ρ Q_T) = gradVal H.mat ρ Q_T / λ_H`
        have hsum_grad : ∑ a : H.ι, |H.coeff a| / H.lambdaH *
            (FermionicObjective.coeffSign (H.coeff a) *
              gradVal (majoranaWordHerm n (H.supp a)) ρ (majoranaWordHerm n T)) =
            (∑ a : H.ι, H.coeff a * gradVal (majoranaWordHerm n (H.supp a)) ρ (majoranaWordHerm n T)) /
              H.lambdaH := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun a _ => ?_
          have habs := FermionicObjective.abs_mul_coeffSign (H.coeff a)
          calc |H.coeff a| / H.lambdaH * (FermionicObjective.coeffSign (H.coeff a) *
                gradVal (majoranaWordHerm n (H.supp a)) ρ (majoranaWordHerm n T))
              = (|H.coeff a| * FermionicObjective.coeffSign (H.coeff a)) *
                gradVal (majoranaWordHerm n (H.supp a)) ρ (majoranaWordHerm n T) / H.lambdaH := by ring
            _ = H.coeff a * gradVal (majoranaWordHerm n (H.supp a)) ρ (majoranaWordHerm n T) /
                H.lambdaH := by rw [habs]
        rw [hsum_grad]
        congr 1
        unfold gradVal FermionicObjective.mat
        have hmat : (∑ a : H.ι, H.coeff a • majoranaWordHerm n (H.supp a)).mat =
            ∑ a : H.ι, (H.coeff a : ℂ) • majoranaWord n (H.supp a) := by
          simp [HermitianMat.mat_finset_sum]
        rw [hmat, majoranaWordHerm_mat, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
          Finset.mul_sum, Finset.smul_sum, Matrix.trace_sum, map_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, Matrix.mul_smul, smul_smul,
          mul_comm (Complex.I / 2 : ℂ) (H.coeff a : ℂ), ← smul_smul, Matrix.trace_smul]
        simp
      -- Re-index `probProdPi` via `eOut` to `(π : Fin N → Perm) × (r : ∀ t, (H.ι × Bool) × (Fin n → Bool))`
      let eProd : (Fin N → Fin m) ≃
          (Fin N → Equiv.Perm (Fin (2 * n))) × (Fin N → (H.ι × Bool) × (Fin n → Bool)) :=
        { toFun := fun x => (fun t => (eOut (x t)).1.1, fun t => ((eOut (x t)).1.2, (eOut (x t)).2))
          invFun := fun pr t => eOut.symm ((pr.1 t, (pr.2 t).1), (pr.2 t).2)
          left_inv := fun x => by funext t; simp
          right_inv := fun ⟨πs, rs⟩ => by ext t <;> simp }
      -- Show the joint probability matches `probBind (probProdPi (fun _ => uniformPermDist n)) (fun πs => probProdPi (fun t => stepCondDist (πs t)))`
      let pPerm : ProbDistribution (Fin N → Equiv.Perm (Fin (2 * n))) :=
        probProdPi (fun _ : Fin N => uniformPermDist n)
      let pJointN : ProbDistribution ((Fin N → Equiv.Perm (Fin (2 * n))) ×
          (Fin N → (H.ι × Bool) × (Fin n → Bool))) :=
        probBind pPerm (fun πs => probProdPi (fun t : Fin N => stepCondDist (πs t)))
      have hlaw_eq : ∀ x : Fin N → Fin m,
          (probProdPi (fun _ : Fin N => (randomMatchingPOVM H hlam).measure (ρ ⊗ᴹ^ 1)) x : ℝ) =
          (pJointN (eProd x) : ℝ) := by
        intro x
        have hpair : eProd x = ((eProd x).1, (eProd x).2) := rfl
        have hb : (pJointN (eProd x) : ℝ) =
            (pPerm (eProd x).1 : ℝ) * (probProdPi (fun t : Fin N => stepCondDist ((eProd x).1 t)) (eProd x).2 : ℝ) := by
          rw [hpair]; exact probBind_apply pPerm (fun πs => probProdPi fun t => stepCondDist (πs t)) _ _
        rw [hb, probProdPi_apply, probProdPi_apply, probProdPi_apply, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun t _ => ?_
        have hm1 := randomizedSinglePOVM_measure_eq
          (probBind (uniformPermDist n) fun _ => probBind (objectiveTermDist H hlam) fun _ => fairBoolDist)
          (fun cfg => ⟨reversedShiftUnitary (majoranaWordHerm n (H.supp cfg.2.1))
            (if cfg.2.2 then FermionicObjective.coeffSign (H.coeff cfg.2.1)
             else -FermionicObjective.coeffSign (H.coeff cfg.2.1)), unitaryEvol_unitary _ _⟩)
          (fun cfg => matchingPOVM n cfg.1) ρ (x t)
        change ((randomMatchingPOVM H hlam).measure (ρ ⊗ᴹ^ 1) (x t) : ℝ) = _
        rw [randomMatchingPOVM, hm1]
        set z := eOut (x t)
        have hLHS : ((probBind (probBind (uniformPermDist n) fun _ =>
            probBind (objectiveTermDist H hlam) fun _ => fairBoolDist)
            (fun a => (matchingPOVM n a.1).measure
              (ρ.uConj ⟨reversedShiftUnitary (majoranaWordHerm n (H.supp a.2.1))
                (if a.2.2 then FermionicObjective.coeffSign (H.coeff a.2.1)
                 else -FermionicObjective.coeffSign (H.coeff a.2.1)), unitaryEvol_unitary _ _⟩))) z : ℝ) =
            (uniformPermDist n z.1.1 : ℝ) *
              ((probBind (objectiveTermDist H hlam) fun _ => fairBoolDist) z.1.2 : ℝ) *
              ((matchingPOVM n z.1.1).measure
                (reversedShiftState (majoranaWordHerm n (H.supp z.1.2.1))
                  (if z.1.2.2 then FermionicObjective.coeffSign (H.coeff z.1.2.1)
                   else -FermionicObjective.coeffSign (H.coeff z.1.2.1)) ρ) z.2 : ℝ) := by
          have h1 : (z : (Equiv.Perm (Fin (2 * n)) × H.ι × Bool) × (Fin n → Bool)) = (z.1, z.2) := rfl
          have h2 : z.1 = (z.1.1, z.1.2) := rfl
          conv_lhs => rw [h1, probBind_apply, h2, probBind_apply]
          rfl
        have hRHS : (uniformPermDist n ((eProd x).1 t) : ℝ) * (stepCondDist ((eProd x).1 t) ((eProd x).2 t) : ℝ) =
            (uniformPermDist n z.1.1 : ℝ) *
              (((probBind (objectiveTermDist H hlam) fun _ => fairBoolDist) z.1.2 : ℝ) *
              ((matchingPOVM n z.1.1).measure
                (reversedShiftState (majoranaWordHerm n (H.supp z.1.2.1))
                  (if z.1.2.2 then FermionicObjective.coeffSign (H.coeff z.1.2.1)
                   else -FermionicObjective.coeffSign (H.coeff z.1.2.1)) ρ) z.2 : ℝ)) := by
          dsimp only [eProd, Equiv.coe_fn_mk, stepCondDist]
          change (uniformPermDist n z.1.1 : ℝ) * ((probBind _ _) (z.1.2, z.2) : ℝ) = _
          rw [probBind_apply]
        rw [hLHS, hRHS]; ring
      -- Rewrite the failure probability over `pJointN`
      have hev_eq : probEvent (probProdPi (fun _ : Fin N => (randomMatchingPOVM H hlam).measure (ρ ⊗ᴹ^ 1)))
          (fun outcomes => ε / 2 <
            |(let hits := Finset.univ.filter (fun t : Fin N => permCovers (eOut (outcomes t)).1.1 T)
              if hits.card = 0 then 0
              else H.lambdaH * (hits.card : ℝ)⁻¹ *
                ∑ t ∈ hits, (if (eOut (outcomes t)).1.2.2 then (1 : ℝ) else -1) *
                  matchingReadout (eOut (outcomes t)).1.1 T (eOut (outcomes t)).2) -
              gradVal H.mat ρ (majoranaWordHerm n T)|) =
          probExpect pPerm (fun πs =>
            let hits := Finset.univ.filter (fun t : Fin N => permCovers (πs t) T)
            probEvent (probProdPi (fun t : Fin N => stepCondDist (πs t)))
              (fun rs => ε / 2 <
                |(if hits.card = 0 then 0
                  else H.lambdaH * (hits.card : ℝ)⁻¹ *
                    ∑ t ∈ hits, (if (rs t).1.2 then (1 : ℝ) else -1) *
                      matchingReadout (πs t) T (rs t).2) -
                  gradVal H.mat ρ (majoranaWordHerm n T)|)) := by
        rw [probEvent_eq_expect]
        unfold probExpect
        simp_rw [hlaw_eq]
        let gJoint : ((Fin N → Equiv.Perm (Fin (2 * n))) × (Fin N → (H.ι × Bool) × (Fin n → Bool))) → ℝ :=
          fun pr =>
            (pJointN pr : ℝ) *
              (if ε / 2 <
                |(let hits := Finset.univ.filter (fun t : Fin N => permCovers (pr.1 t) T)
                  if hits.card = 0 then 0
                  else H.lambdaH * (hits.card : ℝ)⁻¹ *
                    ∑ t ∈ hits, (if (pr.2 t).1.2 then (1 : ℝ) else -1) *
                      matchingReadout (pr.1 t) T (pr.2 t).2) -
                  gradVal H.mat ρ (majoranaWordHerm n T)| then (1 : ℝ) else 0)
        have hcomp : (∑ x : Fin N → Fin m, gJoint (eProd x)) = ∑ pr, gJoint pr :=
          Equiv.sum_comp eProd gJoint
        change (∑ x : Fin N → Fin m, gJoint (eProd x)) = _
        rw [hcomp]
        change probExpect pJointN _ = _
        rw [probExpect_bind]
        refine congrArg _ (funext fun πs => ?_)
        rw [probEvent_eq_expect]
      change probEvent (probProdPi (fun _ : Fin N => (randomMatchingPOVM H hlam).measure (ρ ⊗ᴹ^ 1))) _ ≤ _
      rw [hev_eq]
      -- Compute coverage probability `p_T ≥ 3 / (4 * n^2)`
      set pT := probEvent (uniformPermDist n) (fun π => permCovers π T)
      have hpT_ge : 3 / (4 * (n : ℝ) ^ 2) ≤ pT := by
        rcases hTcard with h2 | h4
        · rw [show pT = 1 / (2 * (n : ℝ) - 1) from (uniformPerm_covers_prob hn T).1 h2]
          rw [div_le_div_iff₀ (by positivity) (by linarith)]
          nlinarith
        · rw [show pT = 3 / ((2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3)) from
            (uniformPerm_covers_prob hn T).2 h4]
          have hden : (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3) ≤ 4 * (n : ℝ) ^ 2 := by nlinarith
          have hpos1 : 0 < (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3) := by nlinarith
          exact div_le_div_of_nonneg_left (by norm_num) hpos1 hden
      -- Split on `hits.card ≤ (1 / 2) * (N * pT)` (Chernoff) vs `hits.card > (1 / 2) * (N * pT)` (Hoeffding)
      set μhits : ℝ := (N : ℝ) * pT
      have hμ_ge : 120 * L ^ 2 * paperLog ((n : ℝ) / δ) ≤ μhits := by
        dsimp [μhits]
        calc 120 * L ^ 2 * paperLog ((n : ℝ) / δ)
            = (160 * (n : ℝ) ^ 2 * L ^ 2 * paperLog ((n : ℝ) / δ)) * (3 / (4 * (n : ℝ) ^ 2)) := by
              field_simp [hn_pos.ne']; ring
          _ ≤ (N : ℝ) * pT := mul_le_mul hN_ge hpT_ge (by positivity) (by positivity)
      have hpl_ge : 1 ≤ paperLog ((n : ℝ) / δ) := paperLog_ge_one _
      have hlog7 : Real.log (4 * (2 * (n : ℝ)) ^ 4 / δ) ≤ 7 * paperLog ((n : ℝ) / δ) := by
        have h1 : 4 * (2 * (n : ℝ)) ^ 4 / δ ≤ ((n : ℝ) / δ) ^ 10 := by
          have hnd : (2 : ℝ) ≤ (n : ℝ) / δ := by
            rw [le_div_iff₀ hδ0]; nlinarith only [h2n, hδ0, hδ1]
          have h64 : (64 : ℝ) ≤ ((n : ℝ) / δ) ^ 6 := by
            calc (64 : ℝ) = 2 ^ 6 := by norm_num
              _ ≤ ((n : ℝ) / δ) ^ 6 := pow_le_pow_left₀ (by norm_num) hnd 6
          have h4 : (n : ℝ) ^ 4 / δ ≤ ((n : ℝ) / δ) ^ 4 := by
            rw [div_pow]
            apply div_le_div_of_nonneg_left (pow_nonneg hn_pos.le 4) (pow_pos hδ0 4)
            have hle1 : δ ^ 3 ≤ 1 := pow_le_one₀ hδ0.le hδ1.le
            nlinarith only [hle1, hδ0]
          calc 4 * (2 * (n : ℝ)) ^ 4 / δ = 64 * ((n : ℝ) ^ 4 / δ) := by ring
            _ ≤ ((n : ℝ) / δ) ^ 6 * ((n : ℝ) / δ) ^ 4 :=
                mul_le_mul h64 h4 (div_nonneg (pow_nonneg hn_pos.le 4) hδ0.le) (pow_nonneg (div_nonneg hn_pos.le hδ0.le) 6)
            _ = ((n : ℝ) / δ) ^ 10 := by ring
        have hln2 : Real.log 2 ≤ 7 / 10 := log_two_le_seven_tenths
        calc Real.log (4 * (2 * (n : ℝ)) ^ 4 / δ)
            ≤ Real.log (((n : ℝ) / δ) ^ 10) := Real.log_le_log (div_pos (mul_pos (by norm_num) (pow_pos (mul_pos (by norm_num) hn_pos) 4)) hδ0) h1
          _ = 10 * Real.log ((n : ℝ) / δ) := Real.log_pow _ 10
          _ ≤ 10 * (paperLog ((n : ℝ) / δ) * Real.log 2) :=
              mul_le_mul_of_nonneg_left log_le_paperLog_mul_log_two (by norm_num)
          _ ≤ 7 * paperLog ((n : ℝ) / δ) := by nlinarith only [hln2, paperLog_pos ((n : ℝ) / δ)]
      have hlog_bound : Real.log (4 * (2 * (n : ℝ)) ^ 4 / δ) ≤ 10 * paperLog ((n : ℝ) / δ) := by
        linarith only [hlog7, paperLog_pos ((n : ℝ) / δ)]
      have hLpos : 0 < L := div_pos hlam hε
      -- Conditional Hoeffding when `hits.card > (1 / 2) * μhits`
      have hhoeff_good : ∀ πs : Fin N → Equiv.Perm (Fin (2 * n)),
          (1 / 2 : ℝ) * μhits < ((Finset.univ.filter (fun t : Fin N => permCovers (πs t) T)).card : ℝ) →
          probEvent (probProdPi (fun t : Fin N => stepCondDist (πs t)))
            (fun rs => ε / 2 <
              |(if (Finset.univ.filter (fun t : Fin N => permCovers (πs t) T)).card = 0 then 0
                else H.lambdaH * ((Finset.univ.filter (fun t : Fin N => permCovers (πs t) T)).card : ℝ)⁻¹ *
                  ∑ t ∈ Finset.univ.filter (fun t : Fin N => permCovers (πs t) T),
                    (if (rs t).1.2 then (1 : ℝ) else -1) * matchingReadout (πs t) T (rs t).2) -
                gradVal H.mat ρ (majoranaWordHerm n T)|) ≤
            δ / (2 * (2 * (n : ℝ)) ^ 4) := by
        intro πs hhits
        set hits := Finset.univ.filter (fun t : Fin N => permCovers (πs t) T)
        have hhits_pos_real : (0 : ℝ) < hits.card := by
          have : 0 < (1 / 2 : ℝ) * μhits := by nlinarith only [hμ_ge, hL, hpl_ge]
          linarith only [this, hhits]
        have hhits_pos : 0 < hits.card := Nat.cast_pos.mp hhits_pos_real
        have hne0 : hits.card ≠ 0 := hhits_pos.ne'
        have hmono : probEvent (probProdPi (fun t : Fin N => stepCondDist (πs t)))
            (fun rs => ε / 2 <
              |(if hits.card = 0 then 0
                else H.lambdaH * (hits.card : ℝ)⁻¹ *
                  ∑ t ∈ hits, (if (rs t).1.2 then (1 : ℝ) else -1) * matchingReadout (πs t) T (rs t).2) -
                gradVal H.mat ρ (majoranaWordHerm n T)|) ≤
            probEvent (probProdPi (fun t : Fin N => stepCondDist (πs t)))
              (fun rs => 1 / (2 * L) ≤
                |(hits.card : ℝ)⁻¹ *
                  (∑ t ∈ hits, (if (rs t).1.2 then (1 : ℝ) else -1) * matchingReadout (πs t) T (rs t).2) -
                  gradVal H.mat ρ (majoranaWordHerm n T) / H.lambdaH|) := by
          apply probEvent_mono
          intro rs hrs
          simp only [hne0, ↓reduceIte] at hrs
          have hfac : H.lambdaH * (hits.card : ℝ)⁻¹ *
              (∑ t ∈ hits, (if (rs t).1.2 then (1 : ℝ) else -1) * matchingReadout (πs t) T (rs t).2) -
              gradVal H.mat ρ (majoranaWordHerm n T) =
              H.lambdaH * ((hits.card : ℝ)⁻¹ *
                (∑ t ∈ hits, (if (rs t).1.2 then (1 : ℝ) else -1) * matchingReadout (πs t) T (rs t).2) -
                gradVal H.mat ρ (majoranaWordHerm n T) / H.lambdaH) := by
            field_simp [hlam.ne']
          rw [hfac, abs_mul, abs_of_pos hlam] at hrs
          have hLdef : 1 / (2 * L) = (ε / 2) / H.lambdaH := by dsimp [L]; field_simp [hε.ne', hlam.ne']
          rw [hLdef, div_le_iff₀' hlam]
          exact hrs.le
        refine hmono.trans ?_
        have hτ0 : 0 ≤ 1 / (2 * L) := div_nonneg zero_le_one (mul_nonneg zero_le_two hLpos.le)
        have hh := hoeffding_subset_avg (fun t : Fin N => stepCondDist (πs t))
          (fun t r => (if r.1.2 then (1 : ℝ) else -1) * matchingReadout (πs t) T r.2)
          hits hhits_pos
          (fun t _ r => by
            have hb := matchingReadout_bounds (πs t) T r.2
            cases r.1.2 <;> simp only [↓reduceIte, Bool.false_eq_true, one_mul, neg_mul] <;>
              constructor <;> linarith only [hb.1, hb.2])
          (fun t ht => hcond_mean (πs t) (Finset.mem_filter.mp ht).2)
          (τ := 1 / (2 * L)) hτ0
        refine hh.trans ?_
        have hexp_arg : -((hits.card : ℝ) * (1 / (2 * L)) ^ 2 / 2) ≤
            -Real.log (4 * (2 * (n : ℝ)) ^ 4 / δ) := by
          have h1 : (1 / 2 : ℝ) * (120 * L ^ 2 * paperLog ((n : ℝ) / δ)) ≤ (hits.card : ℝ) := by
            linarith only [hhits, hμ_ge]
          have h2 : 7.5 * paperLog ((n : ℝ) / δ) ≤ (hits.card : ℝ) * (1 / (2 * L)) ^ 2 / 2 := by
            have hsimp : (1 / 2 : ℝ) * (120 * L ^ 2 * paperLog ((n : ℝ) / δ)) * ((1 / (2 * L)) ^ 2 / 2) =
                7.5 * paperLog ((n : ℝ) / δ) := by field_simp [hLpos.ne']; ring
            have hmul := mul_le_mul_of_nonneg_right h1 (div_nonneg (sq_nonneg (1 / (2 * L))) zero_le_two)
            linarith only [hmul, hsimp]
          linarith only [h2, hlog7, paperLog_pos ((n : ℝ) / δ)]
        calc 2 * Real.exp (-(hits.card : ℝ) * (1 / (2 * L)) ^ 2 / 2)
            ≤ 2 * Real.exp (-Real.log (4 * (2 * (n : ℝ)) ^ 4 / δ)) := by
              apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by norm_num)
              linarith only [hexp_arg]
          _ = 2 * (4 * (2 * (n : ℝ)) ^ 4 / δ)⁻¹ := by
              rw [Real.exp_neg, Real.exp_log (div_pos (mul_pos (by norm_num) (pow_pos (mul_pos (by norm_num) hn_pos) 4)) hδ0)]
          _ = δ / (2 * (2 * (n : ℝ)) ^ 4) := by field_simp [hδ0.ne', hn_pos.ne']; ring
      -- Chernoff lower tail on `hits.card ≤ (1 / 2) * μhits`
      have hchern : probEvent pPerm (fun πs =>
          ((Finset.univ.filter (fun t : Fin N => permCovers (πs t) T)).card : ℝ) ≤ (1 / 2 : ℝ) * μhits) ≤
          δ / (2 * (2 * (n : ℝ)) ^ 4) := by
        let X : ∀ _ : Fin N, Equiv.Perm (Fin (2 * n)) → ℝ := fun _ π => if permCovers π T then 1 else 0
        have hch := chernoff_lower_tail (fun _ : Fin N => uniformPermDist n) X
          (fun _ π => by dsimp [X]; split_ifs <;> simp) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
        have hμ_eq : ∑ _t : Fin N, probExpect (uniformPermDist n) (fun π => if permCovers π T then (1 : ℝ) else 0) =
            μhits := by
          simp_rw [← probEvent_eq_expect]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hsum_eq : ∀ πs : Fin N → Equiv.Perm (Fin (2 * n)),
            ∑ t : Fin N, X t (πs t) =
              ((Finset.univ.filter (fun t : Fin N => permCovers (πs t) T)).card : ℝ) := by
          intro πs
          dsimp only [X]
          rw [Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun t _ => by split_ifs <;> simp
        have hev_ch : probEvent pPerm (fun πs =>
            ((Finset.univ.filter (fun t : Fin N => permCovers (πs t) T)).card : ℝ) ≤ (1 / 2 : ℝ) * μhits) =
            probEvent (probProdPi (fun _ : Fin N => uniformPermDist n))
              (fun πs => ∑ t : Fin N, X t (πs t) ≤ (1 - 1 / 2) * ∑ t : Fin N, probExpect (uniformPermDist n) (X t)) := by
          congr 1; funext πs; rw [hsum_eq, hμ_eq]; norm_num
        rw [hev_ch]
        refine hch.trans ?_
        rw [hμ_eq]
        have hexp_le : -((1 / 2 : ℝ) ^ 2) * μhits / 2 ≤ -Real.log (2 * (2 * (n : ℝ)) ^ 4 / δ) := by
          have h1 : (1 / 8 : ℝ) * μhits ≥ 15 * paperLog ((n : ℝ) / δ) := by
            have hL1 : 1 ≤ L ^ 2 := by nlinarith
            nlinarith [paperLog_pos ((n : ℝ) / δ)]
          have harg2_pos : 0 < 2 * (2 * (n : ℝ)) ^ 4 / δ :=
            div_pos (mul_pos zero_lt_two (pow_pos (mul_pos zero_lt_two hn_pos) 4)) hδ0
          have h2 : Real.log (2 * (2 * (n : ℝ)) ^ 4 / δ) ≤ Real.log (4 * (2 * (n : ℝ)) ^ 4 / δ) :=
            Real.log_le_log harg2_pos (div_le_div_of_nonneg_right
              (by linarith only [pow_nonneg (mul_nonneg zero_le_two hn_pos.le) 4]) hδ0.le)
          linarith only [h1, h2, hlog_bound, hpl_ge]
        calc Real.exp (-((1 / 2 : ℝ) ^ 2) * μhits / 2)
            ≤ Real.exp (-Real.log (2 * (2 * (n : ℝ)) ^ 4 / δ)) := Real.exp_le_exp.mpr hexp_le
          _ = (2 * (2 * (n : ℝ)) ^ 4 / δ)⁻¹ := by
              rw [Real.exp_neg, Real.exp_log (div_pos (mul_pos zero_lt_two (pow_pos (mul_pos zero_lt_two hn_pos) 4)) hδ0)]
          _ = δ / (2 * (2 * (n : ℝ)) ^ 4) := by field_simp [hδ0.ne', hn_pos.ne']
      -- Combine Chernoff and conditional Hoeffding
      have hper_nonneg : (0 : ℝ) ≤ δ / (2 * (2 * (n : ℝ)) ^ 4) :=
        div_nonneg hδ0.le (mul_nonneg zero_le_two (pow_nonneg (mul_nonneg zero_le_two hn_pos.le) 4))
      calc probExpect pPerm (fun πs => _)
          ≤ probExpect pPerm (fun πs =>
              (if ((Finset.univ.filter (fun t : Fin N => permCovers (πs t) T)).card : ℝ) ≤ (1 / 2 : ℝ) * μhits
                then (1 : ℝ) else 0) + δ / (2 * (2 * (n : ℝ)) ^ 4)) := by
            apply probExpect_mono
            intro πs
            split_ifs with hlow
            · exact (probEvent_le_one _ _).trans (by linarith only [hper_nonneg])
            · push Not at hlow
              linarith only [hhoeff_good πs hlow]
        _ = probEvent pPerm (fun πs =>
              ((Finset.univ.filter (fun t : Fin N => permCovers (πs t) T)).card : ℝ) ≤ (1 / 2 : ℝ) * μhits) +
              δ / (2 * (2 * (n : ℝ)) ^ 4) := by
            rw [probExpect_add, probExpect_const, ← probEvent_eq_expect]
        _ ≤ δ / (2 * (2 * (n : ℝ)) ^ 4) + δ / (2 * (2 * (n : ℝ)) ^ 4) := by linarith only [hchern]
        _ = δ / (2 * (n : ℝ)) ^ 4 := by ring
    calc ∑ T ∈ allT, probEvent _ _
        ≤ ∑ _T ∈ allT, δ / (2 * (n : ℝ)) ^ 4 := Finset.sum_le_sum hperT
      _ = (allT.card : ℝ) * (δ / (2 * (n : ℝ)) ^ 4) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (n : ℝ)) ^ 4 * (δ / (2 * (n : ℝ)) ^ 4) :=
          mul_le_mul_of_nonneg_right hallT_card (div_nonneg hδ0.le (pow_nonneg (mul_nonneg zero_le_two hn_pos.le) 4))
      _ = δ := mul_div_cancel₀ δ (pow_ne_zero 4 (mul_ne_zero two_ne_zero hn_pos.ne'))

/-! ### 3.6 Two-Copy Full-List Estimation Upper Bound (`app_pool.tex:124–162`) -/

/-- All valid singleton supports `{i, j}` (`j ≠ i`) at fixed index `i`. -/
def singletonsAt (n : ℕ) (i : Fin (2 * n)) : Finset (Finset (Fin (2 * n))) :=
  (Finset.univ.erase i).image (fun j => {i, j})

/-- All valid triples `e` (`e.card = 3 ∧ i ∉ e`) at fixed index `i`. -/
def triplesAt (n : ℕ) (i : Fin (2 * n)) : Finset (Finset (Fin (2 * n))) :=
  Finset.powersetCard 3 (Finset.univ.erase i)

lemma triplesAt_mem_iff {n : ℕ} {i : Fin (2 * n)} {e : Finset (Fin (2 * n))} :
    e ∈ triplesAt n i ↔ e.card = 3 ∧ i ∉ e := by
  simp only [triplesAt, Finset.mem_powersetCard, Finset.subset_iff, Finset.mem_erase,
    Finset.mem_univ, and_true]
  constructor
  · rintro ⟨hsub, hc⟩; exact ⟨hc, fun hi => (hsub hi) rfl⟩
  · rintro ⟨hc, hni⟩; exact ⟨fun x hx hx' => hni (hx' ▸ hx), hc⟩

lemma card_singletonsAt_le (n : ℕ) (i : Fin (2 * n)) :
    (singletonsAt n i).card ≤ 2 * n := by
  calc (singletonsAt n i).card
      ≤ (Finset.univ.erase i).card := Finset.card_image_le
    _ ≤ (Finset.univ : Finset (Fin (2 * n))).card := Finset.card_le_card (Finset.erase_subset _ _)
    _ = 2 * n := by simp

lemma card_triplesAt_le (n : ℕ) (i : Fin (2 * n)) :
    (triplesAt n i).card ≤ (2 * n) ^ 3 := by
  rw [triplesAt, Finset.card_powersetCard]
  have h1 : (Finset.univ.erase i).card ≤ 2 * n := by
    calc (Finset.univ.erase i).card ≤ (Finset.univ : Finset (Fin (2 * n))).card :=
          Finset.card_le_card (Finset.erase_subset _ _)
      _ = 2 * n := by simp
  calc (Finset.univ.erase i).card.choose 3
      ≤ (2 * n).choose 3 := Nat.choose_le_choose 3 h1
    _ ≤ (2 * n) ^ 3 := by
        have hdesc := Nat.descFactorial_eq_factorial_mul_choose (2 * n) 3
        have hle := Nat.descFactorial_le_pow (2 * n) 3
        have h3 : 1 ≤ Nat.factorial 3 := by decide
        nlinarith

/-- Pick a heaviest greedy matching over all vertices `v` on survivor triples `Esurv`. -/
def pickHeavyMatching {n : ℕ} (hn1 : 1 ≤ n) (Esurv : Finset (Finset (Fin (2 * n))))
    (w : Finset (Fin (2 * n)) → ℝ) : Finset (Finset (Fin (2 * n))) :=
  let vstar : Fin (2 * n) :=
    Classical.choose (Finset.exists_mem_eq_sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
      (fun v : Fin (2 * n) => ∑ e ∈ greedyMatchingAt Esurv w v, w e))
  greedyMatchingAt Esurv w vstar

lemma pickHeavyMatching_subset {n : ℕ} (hn1 : 1 ≤ n) (Esurv : Finset (Finset (Fin (2 * n))))
    (w : Finset (Fin (2 * n)) → ℝ) :
    pickHeavyMatching hn1 Esurv w ⊆ Esurv :=
  (greedyMatchingAt_subset Esurv w _).trans (Finset.filter_subset _ _)

lemma pickHeavyMatching_weight_eq {n : ℕ} (hn1 : 1 ≤ n) (Esurv : Finset (Finset (Fin (2 * n))))
    (w : Finset (Fin (2 * n)) → ℝ) :
    ∑ e ∈ pickHeavyMatching hn1 Esurv w, w e = maxGreedyMatchingWeight hn1 Esurv w := by
  unfold pickHeavyMatching maxGreedyMatchingWeight
  exact (Classical.choose_spec (Finset.exists_mem_eq_sup'
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
    (fun v : Fin (2 * n) => ∑ e ∈ greedyMatchingAt Esurv w v, w e))).2.symm

lemma halvingGroup_pickHeavy_comm {n : ℕ} (hn1 : 1 ≤ n) (i : Fin (2 * n))
    (Strip : Finset (Finset (Fin (2 * n)))) (hStrip : Strip ⊆ triplesAt n i) (step : ℕ) :
    let G := halvingGroup (pickHeavyMatching hn1 Strip) step
    let eG := (Fintype.equivFinOfCardEq (Fintype.card_coe G)).symm
    ∀ r s : Fin G.card,
      majoranaWord n (insert i (eG r).1) * majoranaWord n (insert i (eG s).1) =
        majoranaWord n (insert i (eG s).1) * majoranaWord n (insert i (eG r).1) := by
  intro G eG r s
  by_cases hrs : r = s
  · subst hrs; rfl
  · let e₁ := (eG r).1; let e₂ := (eG s).1
    have hne : e₁ ≠ e₂ := fun h => hrs (eG.injective (Subtype.ext h))
    let w := halvingWeights (pickHeavyMatching hn1 Strip) step
    let vstar := Classical.choose (Finset.exists_mem_eq_sup'
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
      (fun v : Fin (2 * n) => ∑ e ∈ greedyMatchingAt Strip w v, w e))
    have hm1 : e₁ ∈ greedyMatchingAt Strip w vstar := (eG r).2
    have hm2 : e₂ ∈ greedyMatchingAt Strip w vstar := (eG s).2
    have hsub1 := Finset.mem_filter.mp (greedyMatchingAt_subset Strip w vstar hm1)
    have hsub2 := Finset.mem_filter.mp (greedyMatchingAt_subset Strip w vstar hm2)
    have ht1 := triplesAt_mem_iff.mp (hStrip hsub1.1)
    have ht2 := triplesAt_mem_iff.mp (hStrip hsub2.1)
    have hdisj := greedyMatchingAt_disjoint Strip w vstar e₁ hm1 e₂ hm2 hne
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

/-- Stage-2 non-aborting measurement protocol for Bell-screened survivors (`Ssing`, `Strip`):
    measures each surviving singleton `sShots` times, then runs `Tcap` steps of the halving-weight
    greedy-matching schedule on `Strip` (1 shot per scheduled commuting group). -/
def poolPairsStage2Pos {n : ℕ} (hn1 : 1 ≤ n) (H : FermionicObjective n) (i : Fin (2 * n))
    (hi : 0 < H.commonWeight i)
    (Ssing Strip : Finset (Finset (Fin (2 * n)))) (hStrip : Strip ⊆ triplesAt n i)
    (sShots Tcap : ℕ) :
    AdaptiveBatchProtocol (QubitVec n) (Finset (Fin (2 * n)) → ℝ) 2 :=
  let pick := pickHeavyMatching hn1 Strip
  let eSing : Fin Ssing.card ≃ Ssing := (Fintype.equivFinOfCardEq (Fintype.card_coe Ssing)).symm
  let Psing : AdaptiveBatchProtocol (QubitVec n) (Fin Ssing.card → ℝ) 2 :=
    protocolLiftBatch (by omega : 1 ≤ 2)
      (protocolSeqFin (fun idx : Fin Ssing.card =>
        let T := (eSing idx).1
        let G1 : Fin 1 → Finset (Fin (2 * n)) := fun _ => T
        let mG1 := Fintype.card (H.ι × (Fin 1 → Bool))
        protocolMap
          (fun outs => (sShots : ℝ)⁻¹ * ∑ t : Fin sShots, shiftedGroupSample H i G1 0 (outs t))
          (protocolSeqSteps (B := 1) 1 le_rfl (T := sShots) (fun _ => mG1)
            (fun _ => card_shiftedGroup_pos H i hi)
            (fun _ => shiftedGroupPOVM H i hi G1 (fun _ _ => rfl)))))
  let grpFn (step : Fin Tcap) : Fin (halvingGroup pick step.val).card → Finset (Fin (2 * n)) :=
    fun r => insert i (((Fintype.equivFinOfCardEq
      (Fintype.card_coe (halvingGroup pick step.val))).symm r).1)
  let Ptrip : AdaptiveBatchProtocol (QubitVec n) (Finset (Fin (2 * n)) → ℝ) 2 :=
    protocolLiftBatch (by omega : 1 ≤ 2)
      (protocolMap
        (fun outcomes e =>
          if e ∈ Strip then
            let hits := Finset.univ.filter (fun s : Fin Tcap => e ∈ halvingGroup pick s.val)
            (hits.card : ℝ)⁻¹ * ∑ s ∈ hits,
              if hm : e ∈ halvingGroup pick s.val then
                let eG := (Fintype.equivFinOfCardEq
                  (Fintype.card_coe (halvingGroup pick s.val))).symm
                shiftedGroupSample H i (grpFn s) (eG.symm ⟨e, hm⟩) (outcomes s)
              else 0
          else 0)
        (protocolSeqSteps (B := 1) 1 le_rfl (T := Tcap)
          (fun s => Fintype.card (H.ι × (Fin (halvingGroup pick s.val).card → Bool)))
          (fun _ => card_shiftedGroup_pos H i hi)
          (fun s => shiftedGroupPOVM H i hi (grpFn s)
            (halvingGroup_pickHeavy_comm hn1 i Strip hStrip s.val))))
  protocolBind Psing fun singEst =>
    protocolMap
      (fun tripEst T =>
        if hS : T ∈ Ssing then singEst (eSing.symm ⟨T, hS⟩)
        else if (T.erase i) ∈ Strip ∧ T = insert i (T.erase i) then tripEst (T.erase i)
        else 0)
      Ptrip

lemma poolPairsStage2Pos_copies_le {n : ℕ} (hn1 : 1 ≤ n) (H : FermionicObjective n)
    (i : Fin (2 * n)) (hi : 0 < H.commonWeight i)
    (Ssing Strip : Finset (Finset (Fin (2 * n)))) (hStrip : Strip ⊆ triplesAt n i)
    (sShots Tcap : ℕ)
    (t : AdaptiveBatchProtocol.Transcript (poolPairsStage2Pos hn1 H i hi Ssing Strip hStrip sShots Tcap)) :
    AdaptiveBatchProtocol.transcriptCopies t ≤ Ssing.card * sShots + Tcap := by
  unfold poolPairsStage2Pos at t ⊢
  dsimp only at t ⊢
  refine transcriptCopies_bind_le' _ _ (N₁ := Ssing.card * sShots) (N₂ := Tcap) ?_ ?_ t
  · intro t1
    have h1 := transcriptCopies_liftBatch_le (by omega : 1 ≤ 2) _
      (transcriptCopies_seqFin_le _ (fun _ => sShots) fun idx =>
        transcriptCopies_map_le _ _ (by
          intro ts; simpa using transcriptCopies_seqSteps_le (B := 1) 1 le_rfl (T := sShots) _ _ _ ts)) t1
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
    exact h1
  · intro _ t2
    exact transcriptCopies_map_le _ _
      (transcriptCopies_liftBatch_le (by omega : 1 ≤ 2) _
        (transcriptCopies_map_le _ _ (by
          intro ts; simpa using transcriptCopies_seqSteps_le (B := 1) 1 le_rfl (T := Tcap) _ _ _ ts))) t2

lemma poolPairsStage2Pos_fail_singleton {n : ℕ} (hn1 : 1 ≤ n) (H : FermionicObjective n)
    (i : Fin (2 * n)) (hi : 0 < H.commonWeight i)
    (Ssing Strip : Finset (Finset (Fin (2 * n)))) (hStrip : Strip ⊆ triplesAt n i)
    {sShots Tcap : ℕ} (hsShots : 0 < sShots)
    (ρ : MState (QubitVec n)) {T : Finset (Fin (2 * n))} (hTS : T ∈ Ssing)
    {η : ℝ} (hη0 : 0 ≤ η) :
    probEvent (AdaptiveBatchProtocol.transcriptLaw
        (poolPairsStage2Pos hn1 H i hi Ssing Strip hStrip sShots Tcap)
        (AdaptiveBatchProtocol.iidSupply ρ))
      (fun t => η < |(AdaptiveBatchProtocol.transcriptOut t) T - H.componentZ ρ i T|) ≤
      2 * Real.exp (-(sShots : ℝ) * η ^ 2 / 2) := by
  unfold poolPairsStage2Pos
  dsimp only
  let eSing : Fin Ssing.card ≃ Ssing := (Fintype.equivFinOfCardEq (Fintype.card_coe Ssing)).symm
  rw [probEvent_protocolBind (E := fun est : Finset (Fin (2 * n)) → ℝ => η < |est T - H.componentZ ρ i T|)]
  conv_lhs =>
    arg 2
    ext t₁
    rw [probEvent_protocolMap (E := fun est : Finset (Fin (2 * n)) → ℝ => η < |est T - H.componentZ ρ i T|)]
    simp only [hTS, ↓reduceDIte]
    rw [probEvent_eq_expect, probExpect_const]
  rw [← probEvent_eq_expect]
  rw [probEvent_protocolLiftBatch (E := fun v : Fin Ssing.card → ℝ =>
      η < |v (eSing.symm ⟨T, hTS⟩) - H.componentZ ρ i T|),
    probEvent_seqFin_coord (E := fun x : ℝ => η < |x - H.componentZ ρ i T|),
    probEvent_protocolMap (E := fun x : ℝ => η < |x - H.componentZ ρ i T|)]
  set T' := ((Fintype.equivFinOfCardEq (Fintype.card_coe Ssing)).symm (eSing.symm ⟨T, hTS⟩)).1
  have hT' : T' = T := congrArg Subtype.val (Equiv.apply_symm_apply eSing ⟨T, hTS⟩)
  rw [probEvent_protocolSeqSteps (E := fun outs : Fin sShots → Fin (Fintype.card (H.ι × (Fin 1 → Bool))) =>
      η < |(sShots : ℝ)⁻¹ * ∑ t : Fin sShots, shiftedGroupSample H i (fun _ : Fin 1 => T') 0 (outs t) -
        H.componentZ ρ i T|)]
  have hmono : probEvent (probProdPi (fun _ : Fin sShots =>
      (shiftedGroupPOVM H i hi (fun _ : Fin 1 => T') (fun _ _ => rfl)).measure (ρ ⊗ᴹ^ 1)))
      (fun outs => η < |(sShots : ℝ)⁻¹ * ∑ t : Fin sShots,
        shiftedGroupSample H i (fun _ : Fin 1 => T') 0 (outs t) - H.componentZ ρ i T|) ≤
      probEvent (probProdPi (fun _ : Fin sShots =>
        (shiftedGroupPOVM H i hi (fun _ : Fin 1 => T') (fun _ _ => rfl)).measure (ρ ⊗ᴹ^ 1)))
      (fun outs => η ≤ |(sShots : ℝ)⁻¹ * ∑ t : Fin sShots,
        shiftedGroupSample H i (fun _ : Fin 1 => T') 0 (outs t) - H.componentZ ρ i T|) :=
    probEvent_mono _ fun _ h => h.le
  refine hmono.trans ?_
  have hh := hoeffding_subset_avg
    (fun _ : Fin sShots => (shiftedGroupPOVM H i hi (fun _ : Fin 1 => T') (fun _ _ => rfl)).measure (ρ ⊗ᴹ^ 1))
    (fun _ y => shiftedGroupSample H i (fun _ : Fin 1 => T') 0 y)
    Finset.univ (by simpa using hsShots)
    (fun _ _ y => shiftedGroupSample_bounds H i (fun _ : Fin 1 => T') 0 y)
    (μ := H.componentZ ρ i T)
    (fun _ _ => by rw [shiftedGroupPOVM_expect, hT'])
    (τ := η) hη0
  simpa [Finset.card_univ, Fintype.card_fin] using hh

lemma poolPairsStage2Pos_fail_triple {n : ℕ} (hn1 : 1 ≤ n) (H : FermionicObjective n)
    (i : Fin (2 * n)) (hi : 0 < H.commonWeight i)
    (Ssing Strip : Finset (Finset (Fin (2 * n)))) (hStrip : Strip ⊆ triplesAt n i)
    {sShots Tcap : ℕ} (hsShots : 0 < sShots)
    (ρ : MState (QubitVec n)) {T : Finset (Fin (2 * n))} (hTS : T ∉ Ssing)
    (hTT : (T.erase i) ∈ Strip ∧ T = insert i (T.erase i))
    (hcov : sShots ≤ (Finset.univ.filter (fun s : Fin Tcap =>
      T.erase i ∈ halvingGroup (pickHeavyMatching hn1 Strip) s.val)).card)
    {η : ℝ} (hη0 : 0 ≤ η) :
    probEvent (AdaptiveBatchProtocol.transcriptLaw
        (poolPairsStage2Pos hn1 H i hi Ssing Strip hStrip sShots Tcap)
        (AdaptiveBatchProtocol.iidSupply ρ))
      (fun t => η < |(AdaptiveBatchProtocol.transcriptOut t) T - H.componentZ ρ i T|) ≤
      2 * Real.exp (-(sShots : ℝ) * η ^ 2 / 2) := by
  unfold poolPairsStage2Pos
  dsimp only
  set pick := pickHeavyMatching hn1 Strip
  set e := T.erase i
  set hits := Finset.univ.filter (fun s : Fin Tcap => e ∈ halvingGroup pick s.val)
  have hhits_pos : 0 < hits.card := lt_of_lt_of_le hsShots hcov
  rw [probEvent_protocolBind (E := fun est : Finset (Fin (2 * n)) → ℝ => η < |est T - H.componentZ ρ i T|)]
  refine (probExpect_mono _ fun t₁ => ?_).trans (le_of_eq (probExpect_const _ (2 * Real.exp (-(sShots : ℝ) * η ^ 2 / 2))))
  rw [probEvent_protocolMap (E := fun est : Finset (Fin (2 * n)) → ℝ => η < |est T - H.componentZ ρ i T|)]
  have hcond : (T.erase i ∈ Strip ∧ T = insert i (T.erase i)) = True := eq_true hTT
  simp only [hTS, ↓reduceDIte, hcond, ↓reduceIte]
  rw [probEvent_protocolLiftBatch (E := fun est : Finset (Fin (2 * n)) → ℝ => η < |est e - H.componentZ ρ i T|),
    probEvent_protocolMap (E := fun est : Finset (Fin (2 * n)) → ℝ => η < |est e - H.componentZ ρ i T|)]
  have heStrip : e ∈ Strip := hTT.1
  rw [probEvent_protocolSeqSteps (E := fun outs : ∀ s : Fin Tcap,
      Fin (Fintype.card (H.ι × (Fin (halvingGroup (pickHeavyMatching hn1 Strip) s.val).card → Bool))) =>
      η < |(if e ∈ Strip then
          ((Finset.univ.filter (fun s : Fin Tcap => e ∈ halvingGroup (pickHeavyMatching hn1 Strip) s.val)).card : ℝ)⁻¹ *
            ∑ s ∈ Finset.univ.filter (fun s : Fin Tcap => e ∈ halvingGroup (pickHeavyMatching hn1 Strip) s.val),
            if hm : e ∈ halvingGroup (pickHeavyMatching hn1 Strip) s.val then
              shiftedGroupSample H i
                (fun r => insert i (((Fintype.equivFinOfCardEq
                  (Fintype.card_coe (halvingGroup (pickHeavyMatching hn1 Strip) s.val))).symm r).1))
                ((Fintype.equivFinOfCardEq (Fintype.card_coe (halvingGroup (pickHeavyMatching hn1 Strip) s.val))).symm.symm ⟨e, hm⟩)
                (outs s)
            else 0
        else 0) - H.componentZ ρ i T|)]
  let Lgrp (s : Fin Tcap) : Fin (halvingGroup (pickHeavyMatching hn1 Strip) s.val).card → Finset (Fin (2 * n)) :=
    fun r => insert i (((Fintype.equivFinOfCardEq
      (Fintype.card_coe (halvingGroup (pickHeavyMatching hn1 Strip) s.val))).symm r).1)
  have hmono : probEvent (probProdPi (fun s : Fin Tcap =>
        (shiftedGroupPOVM H i hi (Lgrp s) (halvingGroup_pickHeavy_comm hn1 i Strip hStrip s.val)).measure (ρ ⊗ᴹ^ 1)))
      (fun outs => η < |(if e ∈ Strip then
          (hits.card : ℝ)⁻¹ * ∑ s ∈ hits,
            if hm : e ∈ halvingGroup pick s.val then
              shiftedGroupSample H i (Lgrp s)
                ((Fintype.equivFinOfCardEq (Fintype.card_coe (halvingGroup pick s.val))).symm.symm ⟨e, hm⟩)
                (outs s)
            else 0
        else 0) - H.componentZ ρ i T|) ≤
      probEvent (probProdPi (fun s : Fin Tcap =>
        (shiftedGroupPOVM H i hi (Lgrp s) (halvingGroup_pickHeavy_comm hn1 i Strip hStrip s.val)).measure (ρ ⊗ᴹ^ 1)))
        (fun outs => η ≤ |(hits.card : ℝ)⁻¹ * (∑ s ∈ hits,
          if hm : e ∈ halvingGroup pick s.val then
            shiftedGroupSample H i (Lgrp s)
              ((Fintype.equivFinOfCardEq (Fintype.card_coe (halvingGroup pick s.val))).symm.symm ⟨e, hm⟩)
              (outs s)
          else 0) - H.componentZ ρ i T|) := by
    apply probEvent_mono; intro outs h
    simp only [heStrip, ↓reduceIte] at h
    exact h.le
  refine hmono.trans ?_
  have hh := hoeffding_subset_avg
    (fun s : Fin Tcap =>
      (shiftedGroupPOVM H i hi (Lgrp s) (halvingGroup_pickHeavy_comm hn1 i Strip hStrip s.val)).measure (ρ ⊗ᴹ^ 1))
    (fun s y => if hm : e ∈ halvingGroup pick s.val then
      shiftedGroupSample H i (Lgrp s)
        ((Fintype.equivFinOfCardEq (Fintype.card_coe (halvingGroup pick s.val))).symm.symm ⟨e, hm⟩) y
      else 0)
    hits hhits_pos
    (fun s hs y => by
      have hm : e ∈ halvingGroup pick s.val := (Finset.mem_filter.mp hs).2
      simp only [hm, ↓reduceDIte]
      exact shiftedGroupSample_bounds H i (Lgrp s) _ y)
    (μ := H.componentZ ρ i T)
    (fun s hs => by
      have hm : e ∈ halvingGroup pick s.val := (Finset.mem_filter.mp hs).2
      simp only [hm, ↓reduceDIte]
      rw [shiftedGroupPOVM_expect]
      congr 1
      dsimp only [Lgrp]
      simp [e, ← hTT.2])
    (τ := η) hη0
  refine hh.trans ?_
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by norm_num)
  have hhits_real : (sShots : ℝ) ≤ (hits.card : ℝ) := by exact_mod_cast hcov
  have hmul := mul_le_mul_of_nonneg_right hhits_real (show 0 ≤ η ^ 2 / 2 by positivity)
  linarith

lemma poolPairsStage2Pos_fail_omitted {n : ℕ} (hn1 : 1 ≤ n) (H : FermionicObjective n)
    (i : Fin (2 * n)) (hi : 0 < H.commonWeight i)
    (Ssing Strip : Finset (Finset (Fin (2 * n)))) (hStrip : Strip ⊆ triplesAt n i)
    (sShots Tcap : ℕ) (ρ : MState (QubitVec n)) {T : Finset (Fin (2 * n))}
    (hTS : T ∉ Ssing) (hTT : ¬ ((T.erase i) ∈ Strip ∧ T = insert i (T.erase i)))
    {η : ℝ} (hz_le : |H.componentZ ρ i T| ≤ η) :
    probEvent (AdaptiveBatchProtocol.transcriptLaw
        (poolPairsStage2Pos hn1 H i hi Ssing Strip hStrip sShots Tcap)
        (AdaptiveBatchProtocol.iidSupply ρ))
      (fun t => η < |(AdaptiveBatchProtocol.transcriptOut t) T - H.componentZ ρ i T|) = 0 := by
  unfold poolPairsStage2Pos
  dsimp only
  rw [probEvent_protocolBind (E := fun est : Finset (Fin (2 * n)) → ℝ => η < |est T - H.componentZ ρ i T|)]
  refine (congrArg (probExpect _) (funext fun t₁ => ?_)).trans (probExpect_const _ 0)
  rw [probEvent_protocolMap (E := fun est : Finset (Fin (2 * n)) → ℝ => η < |est T - H.componentZ ρ i T|)]
  simp only [hTS, hTT, ↓reduceDIte, ↓reduceIte, zero_sub, abs_neg]
  have hf : ¬ (η < |H.componentZ ρ i T|) := not_lt.mpr hz_le
  simp [probEvent, hf]

/-- Helper: union bound over `allSupps` for Stage 2 of `pool_pairs_fixed_index`, factored out so
    `pool_pairs_fixed_index` stays fast and well within heartbeat limits. -/
private lemma poolPairsStage2Pos_fail_allSupps {n : ℕ} (hn1 : 1 ≤ n) (H : FermionicObjective n)
    (i : Fin (2 * n)) (hi : 0 < H.commonWeight i)
    (bEst : Finset (Fin (2 * n)) → ℝ) {η : ℝ} (hη0 : 0 < η)
    {sShots Tcap : ℕ} (hsShots : 0 < sShots) (ρ : MState (QubitVec n))
    (hbell_ok : ∀ T ∈ singletonsAt n i ∪ (triplesAt n i).image (insert i),
      |bEst T - (H.componentZ ρ i T) ^ 2| ≤ η ^ 2 / 4)
    (htrip_cov : ∀ e ∈ (triplesAt n i).filter (fun e => η ^ 2 / 2 < bEst (insert i e)),
      sShots ≤ (Finset.univ.filter (fun s : Fin Tcap =>
        e ∈ halvingGroup (pickHeavyMatching hn1
          ((triplesAt n i).filter (fun e => η ^ 2 / 2 < bEst (insert i e)))) s.val)).card) :
    let allSupps := singletonsAt n i ∪ (triplesAt n i).image (insert i)
    let Ssing := (singletonsAt n i).filter (fun T => η ^ 2 / 2 < bEst T)
    let Strip := (triplesAt n i).filter (fun e => η ^ 2 / 2 < bEst (insert i e))
    probEvent (AdaptiveBatchProtocol.transcriptLaw
        (poolPairsStage2Pos hn1 H i hi Ssing Strip (Finset.filter_subset _ _) sShots Tcap)
        (AdaptiveBatchProtocol.iidSupply ρ))
      (fun t => ∃ T ∈ allSupps, η < |(AdaptiveBatchProtocol.transcriptOut t) T - H.componentZ ρ i T|) ≤
      (allSupps.card : ℝ) * (2 * Real.exp (-(sShots : ℝ) * η ^ 2 / 2)) := by
  intro allSupps Ssing Strip
  refine (probEvent_biUnion_le _ allSupps _).trans ?_
  have hper : ∀ T ∈ allSupps,
      probEvent (AdaptiveBatchProtocol.transcriptLaw
          (poolPairsStage2Pos hn1 H i hi Ssing Strip (Finset.filter_subset _ _) sShots Tcap)
          (AdaptiveBatchProtocol.iidSupply ρ))
        (fun t => η < |(AdaptiveBatchProtocol.transcriptOut t) T - H.componentZ ρ i T|) ≤
        2 * Real.exp (-(sShots : ℝ) * η ^ 2 / 2) := by
    intro T hT
    by_cases hTS : T ∈ Ssing
    · exact poolPairsStage2Pos_fail_singleton hn1 H i hi Ssing Strip (Finset.filter_subset _ _)
        hsShots ρ hTS hη0.le
    · by_cases hTT : (T.erase i) ∈ Strip ∧ T = insert i (T.erase i)
      · exact poolPairsStage2Pos_fail_triple hn1 H i hi Ssing Strip (Finset.filter_subset _ _)
          hsShots ρ hTS hTT (htrip_cov (T.erase i) hTT.1) hη0.le
      · have hnot_big : ¬ (η ^ 2 / 2 < bEst T) := by
          intro hbig
          rcases Finset.mem_union.mp hT with hS | hImg
          · exact hTS (Finset.mem_filter.mpr ⟨hS, hbig⟩)
          · rcases Finset.mem_image.mp hImg with ⟨e, he, rfl⟩
            have hni : i ∉ e := (triplesAt_mem_iff.mp he).2
            have herase : (insert i e).erase i = e := Finset.erase_insert hni
            exact hTT ⟨by rw [herase]; exact Finset.mem_filter.mpr ⟨he, hbig⟩, by rw [herase]⟩
        have hz_le : |H.componentZ ρ i T| ≤ η := by
          have h1 := abs_sub_le_iff.mp (hbell_ok T hT)
          have hle : bEst T ≤ η ^ 2 / 2 := not_lt.mp hnot_big
          have hsq : (H.componentZ ρ i T) ^ 2 ≤ η ^ 2 := by linarith only [h1.2, hle, sq_nonneg η]
          have hsq' : |H.componentZ ρ i T| ^ 2 ≤ η ^ 2 := by rwa [sq_abs]
          nlinarith only [hsq', abs_nonneg (H.componentZ ρ i T), hη0]
        exact (poolPairsStage2Pos_fail_omitted hn1 H i hi Ssing Strip (Finset.filter_subset _ _)
          sShots Tcap ρ hTS hTT hz_le).le.trans (by positivity)
  calc ∑ T ∈ allSupps, _ ≤ ∑ _T ∈ allSupps, 2 * Real.exp (-(sShots : ℝ) * η ^ 2 / 2) :=
        Finset.sum_le_sum hper
    _ = (allSupps.card : ℝ) * (2 * Real.exp (-(sShots : ℝ) * η ^ 2 / 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-- Fixed-index two-copy Bell + halving-weight greedy-matching protocol (`app_pool.tex:124–151`). -/
theorem pool_pairs_fixed_index {n : ℕ} (hn : 2 ≤ n)
    (H : FermionicObjective n) (i : Fin (2 * n)) (hi : 0 < H.commonWeight i)
    {η ξ : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hξ0 : 0 < ξ) (hξ1 : ξ < 1) :
    ∃ (N : ℕ) (P : AdaptiveBatchProtocol (QubitVec n) (Finset (Fin (2 * n)) → ℝ) 2),
      (N : ℝ) ≤ 2500 * η ^ (-4 : ℤ) * paperLog ((n : ℝ) / ξ) ∧
      (∀ t : AdaptiveBatchProtocol.Transcript P, AdaptiveBatchProtocol.transcriptCopies t ≤ N) ∧
      ∀ ρ : MState (QubitVec n),
        probEvent (AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => ∀ T : Finset (Fin (2 * n)),
            (T ∈ singletonsAt n i ∨ ∃ e ∈ triplesAt n i, T = insert i e) →
            |(AdaptiveBatchProtocol.transcriptOut t) T - H.componentZ ρ i T| ≤ η) ≥ 1 - ξ := by
  have hn1 : 1 ≤ n := by omega
  have h2n_ge4 : (4 : ℝ) ≤ 2 * (n : ℝ) := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hn_pos : (0 : ℝ) < n := by positivity
  -- Enumerate all targets `allSupps = singletonsAt n i ∪ (triplesAt n i).image (insert i)`
  let allSupps : Finset (Finset (Fin (2 * n))) :=
    singletonsAt n i ∪ (triplesAt n i).image (insert i)
  have hallSupps_card : (allSupps.card : ℝ) ≤ 2 * (2 * (n : ℝ)) ^ 3 := by
    have h1 : allSupps.card ≤ (singletonsAt n i).card + (triplesAt n i).card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
    have h2 : (singletonsAt n i).card + (triplesAt n i).card ≤ 2 * (2 * n) ^ 3 := by
      have hs := card_singletonsAt_le n i
      have ht := card_triplesAt_le n i
      have hpow : 2 * n ≤ (2 * n) ^ 3 := by
        calc 2 * n = (2 * n) * 1 := by ring
          _ ≤ (2 * n) * (2 * n) ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)
          _ = (2 * n) ^ 3 := by ring
      omega
    exact_mod_cast (h1.trans h2)
  have hlog_all : Real.log (4 * (2 * (2 * (n : ℝ)) ^ 3) / ξ) ≤ 7 * paperLog ((n : ℝ) / ξ) := by
    have hnd : (2 : ℝ) ≤ (n : ℝ) / ξ := by
      rw [le_div_iff₀ hξ0]
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    have hpow : 4 * (2 * (2 * (n : ℝ)) ^ 3) / ξ ≤ ((n : ℝ) / ξ) ^ 10 := by
      have h64 : (64 : ℝ) ≤ ((n : ℝ) / ξ) ^ 6 := by
        calc (64 : ℝ) = 2 ^ 6 := by norm_num
          _ ≤ ((n : ℝ) / ξ) ^ 6 := pow_le_pow_left₀ (by norm_num) hnd 6
      have h3 : (n : ℝ) ^ 3 / ξ ≤ ((n : ℝ) / ξ) ^ 4 := by
        rw [div_pow]
        have h1 : (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 4 := by
          have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
          nlinarith [sq_nonneg (n : ℝ)]
        have h2 : ξ ^ 4 ≤ ξ := by
          have : ξ ^ 3 ≤ 1 := pow_le_one₀ hξ0.le hξ1.le; nlinarith
        calc (n : ℝ) ^ 3 / ξ ≤ (n : ℝ) ^ 4 / ξ := div_le_div_of_nonneg_right h1 hξ0.le
          _ ≤ (n : ℝ) ^ 4 / ξ ^ 4 := div_le_div_of_nonneg_left (by positivity) (by positivity) h2
      calc 4 * (2 * (2 * (n : ℝ)) ^ 3) / ξ = 64 * ((n : ℝ) ^ 3 / ξ) := by ring
        _ ≤ ((n : ℝ) / ξ) ^ 6 * ((n : ℝ) / ξ) ^ 4 := mul_le_mul h64 h3 (by positivity) (by positivity)
        _ = ((n : ℝ) / ξ) ^ 10 := by ring
    have hln2 : Real.log 2 ≤ 7 / 10 := log_two_le_seven_tenths
    calc Real.log (4 * (2 * (2 * (n : ℝ)) ^ 3) / ξ)
        ≤ Real.log (((n : ℝ) / ξ) ^ 10) := Real.log_le_log (by positivity) hpow
      _ = 10 * Real.log ((n : ℝ) / ξ) := Real.log_pow _ 10
      _ ≤ 10 * (paperLog ((n : ℝ) / ξ) * Real.log 2) :=
          mul_le_mul_of_nonneg_left log_le_paperLog_mul_log_two (by norm_num)
      _ ≤ 7 * paperLog ((n : ℝ) / ξ) := by nlinarith [paperLog_pos ((n : ℝ) / ξ)]
  -- Concrete integer budgets
  let mBell : ℕ := Nat.ceil (32 * η ^ (-4 : ℤ) * (7 * paperLog ((n : ℝ) / ξ)))
  let sShots : ℕ := Nat.ceil (2 * η ^ (-2 : ℤ) * (7 * paperLog ((n : ℝ) / ξ)))
  let singCap : ℕ := Nat.floor (4 / η ^ 2)
  let Tcap : ℕ := Nat.ceil ((48 / η ^ 2) * ((sShots : ℝ) * Real.log 2 + 3 * Real.log (2 * (n : ℝ)) + 1))
  let Ntot : ℕ := 2 * mBell + singCap * sShots + Tcap
  -- Enumerate `allSupps` by `Fin allSupps.card`
  let eAll : Fin allSupps.card ≃ allSupps := (Fintype.equivFinOfCardEq (Fintype.card_coe allSupps)).symm
  let Lbell : Fin allSupps.card → Finset (Fin (2 * n)) := fun r => (eAll r).1
  -- Stage 1: Bell screening protocol (`mBell` pairs)
  let mBOut := Fintype.card ((H.ι × H.ι) × (Fin allSupps.card → Bool))
  have hmBOut : 0 < mBOut := card_shiftedBell_pos H i hi
  let Pbell : AdaptiveBatchProtocol (QubitVec n) (Finset (Fin (2 * n)) → ℝ) 2 :=
    protocolMap
      (fun outcomes T =>
        if hT : T ∈ allSupps then
          let r := eAll.symm ⟨T, hT⟩
          (mBell : ℝ)⁻¹ * ∑ t : Fin mBell, shiftedBellSample H i Lbell r (outcomes t)
        else 0)
      (protocolSeqSteps (B := 2) 2 le_rfl (T := mBell) (fun _ => mBOut) (fun _ => hmBOut)
        (fun _ => shiftedBellPOVM H i hi Lbell))
  -- Stage 2 continuation given Bell estimates `bEst : Finset (Fin (2 * n)) → ℝ`
  let Pstage2 (bEst : Finset (Fin (2 * n)) → ℝ) :
      AdaptiveBatchProtocol (QubitVec n) (Finset (Fin (2 * n)) → ℝ) 2 :=
    let Ssing : Finset (Finset (Fin (2 * n))) :=
      (singletonsAt n i).filter (fun T => η ^ 2 / 2 < bEst T)
    let Strip : Finset (Finset (Fin (2 * n))) :=
      (triplesAt n i).filter (fun e => η ^ 2 / 2 < bEst (insert i e))
    let pick := pickHeavyMatching hn1 Strip
    if _hcap : Ssing.card ≤ singCap ∧
        ∀ e ∈ Strip, sShots ≤ (Finset.univ.filter (fun s : Fin Tcap => e ∈ halvingGroup pick s.val)).card then
      poolPairsStage2Pos hn1 H i hi Ssing Strip (Finset.filter_subset _ _) sShots Tcap
    else
      .halt (fun _ => 0)
  let Pfull : AdaptiveBatchProtocol (QubitVec n) (Finset (Fin (2 * n)) → ℝ) 2 :=
    protocolBind Pbell Pstage2
  -- Copy count arithmetic: `Ntot ≤ 2500 * η^(-4) * paperLog(n / ξ)`
  have hη_pos : 0 < η := hη0
  have hη_le1 : η ≤ 1 := hη1.le
  have hpl_ge1 : 1 ≤ paperLog ((n : ℝ) / ξ) := paperLog_ge_one _
  have hη4_ge1 : 1 ≤ η ^ (-4 : ℤ) := by
    rw [_root_.zpow_neg, zpow_ofNat, one_le_inv₀ (pow_pos hη0 4)]
    exact pow_le_one₀ hη0.le hη_le1
  have hη2_ge1 : 1 ≤ η ^ (-2 : ℤ) := by
    rw [_root_.zpow_neg, zpow_ofNat, one_le_inv₀ (pow_pos hη0 2)]
    exact pow_le_one₀ hη0.le hη_le1
  have hη2_eq : η ^ (-2 : ℤ) = 1 / η ^ 2 := by rw [_root_.zpow_neg, zpow_ofNat, one_div]
  have hη4_eq : η ^ (-4 : ℤ) = 1 / η ^ 4 := by rw [_root_.zpow_neg, zpow_ofNat, one_div]
  have hmBell_le : (mBell : ℝ) ≤ 225 * η ^ (-4 : ℤ) * paperLog ((n : ℝ) / ξ) := by
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ 32 * η ^ (-4 : ℤ) * (7 * paperLog ((n : ℝ) / ξ)) by positivity)
    have h1 : 1 ≤ η ^ (-4 : ℤ) * paperLog ((n : ℝ) / ξ) := by nlinarith
    linarith
  have hsShots_le : (sShots : ℝ) ≤ 15 * η ^ (-2 : ℤ) * paperLog ((n : ℝ) / ξ) := by
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ 2 * η ^ (-2 : ℤ) * (7 * paperLog ((n : ℝ) / ξ)) by positivity)
    have h1 : 1 ≤ η ^ (-2 : ℤ) * paperLog ((n : ℝ) / ξ) := by nlinarith
    linarith
  have hsing_le : (singCap : ℝ) ≤ 4 * η ^ (-2 : ℤ) := by
    rw [hη2_eq, mul_one_div]
    exact Nat.floor_le (by positivity)
  have hlog2n : 3 * Real.log (2 * (n : ℝ)) + 1 ≤ 6 * paperLog ((n : ℝ) / ξ) := by
    have h2n_le : 2 * (n : ℝ) ≤ ((n : ℝ) / ξ) ^ 2 := by
      have hnd : (2 : ℝ) ≤ (n : ℝ) / ξ := by rw [le_div_iff₀ hξ0]; linarith
      have hn_le : (n : ℝ) ≤ (n : ℝ) / ξ := by rw [le_div_iff₀ hξ0]; nlinarith
      nlinarith
    have hln2 : Real.log 2 ≤ 7 / 10 := log_two_le_seven_tenths
    calc 3 * Real.log (2 * (n : ℝ)) + 1
        ≤ 3 * Real.log (((n : ℝ) / ξ) ^ 2) + 1 := by
          linarith [Real.log_le_log (by positivity) h2n_le]
      _ = 6 * Real.log ((n : ℝ) / ξ) + 1 := by rw [Real.log_pow]; push_cast; ring
      _ ≤ 6 * (paperLog ((n : ℝ) / ξ) * Real.log 2) + 1 := by
          linarith [log_le_paperLog_mul_log_two (x := (n : ℝ) / ξ)]
      _ ≤ 6 * paperLog ((n : ℝ) / ξ) := by nlinarith
  have hTcap_le : (Tcap : ℝ) ≤ 1000 * η ^ (-4 : ℤ) * paperLog ((n : ℝ) / ξ) := by
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ (48 / η ^ 2) * ((sShots : ℝ) * Real.log 2 +
        3 * Real.log (2 * (n : ℝ)) + 1) by
      have : 0 ≤ Real.log (2 * (n : ℝ)) := Real.log_nonneg (by linarith)
      have : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
      positivity)
    have hln2 : Real.log 2 ≤ 7 / 10 := log_two_le_seven_tenths
    have hinside : (sShots : ℝ) * Real.log 2 + 3 * Real.log (2 * (n : ℝ)) + 1 ≤
        17 * η ^ (-2 : ℤ) * paperLog ((n : ℝ) / ξ) := by
      have h6 : 6 * paperLog ((n : ℝ) / ξ) ≤ 6 * η ^ (-2 : ℤ) * paperLog ((n : ℝ) / ξ) := by
        nlinarith [paperLog_pos ((n : ℝ) / ξ)]
      have hprod : (sShots : ℝ) * Real.log 2 ≤ 15 * η ^ (-2 : ℤ) * paperLog ((n : ℝ) / ξ) * (7 / 10) := by
        exact mul_le_mul hsShots_le hln2 (Real.log_pos one_lt_two).le (by positivity)
      linarith
    have hmul : (48 / η ^ 2) * ((sShots : ℝ) * Real.log 2 + 3 * Real.log (2 * (n : ℝ)) + 1) ≤
        48 * 17 * η ^ (-4 : ℤ) * paperLog ((n : ℝ) / ξ) := by
      have hsq : (48 / η ^ 2) * (17 * η ^ (-2 : ℤ) * paperLog ((n : ℝ) / ξ)) =
          48 * 17 * η ^ (-4 : ℤ) * paperLog ((n : ℝ) / ξ) := by
        rw [hη2_eq, hη4_eq]; field_simp [hη0.ne']
      calc _ ≤ (48 / η ^ 2) * (17 * η ^ (-2 : ℤ) * paperLog ((n : ℝ) / ξ)) :=
            mul_le_mul_of_nonneg_left hinside (by positivity)
        _ = _ := hsq
    have h1 : 1 ≤ η ^ (-4 : ℤ) * paperLog ((n : ℝ) / ξ) := by nlinarith
    linarith
  have hNtot_le : (Ntot : ℝ) ≤ 2500 * η ^ (-4 : ℤ) * paperLog ((n : ℝ) / ξ) := by
    dsimp [Ntot]; push_cast
    have hprod_sing : (singCap : ℝ) * (sShots : ℝ) ≤ 60 * η ^ (-4 : ℤ) * paperLog ((n : ℝ) / ξ) := by
      have hmul := mul_le_mul hsing_le hsShots_le (by positivity) (by positivity)
      have heq : 4 * η ^ (-2 : ℤ) * (15 * η ^ (-2 : ℤ) * paperLog ((n : ℝ) / ξ)) =
          60 * η ^ (-4 : ℤ) * paperLog ((n : ℝ) / ξ) := by
        rw [hη2_eq, hη4_eq]; field_simp [hη0.ne']; ring
      linarith
    linarith
  refine ⟨Ntot, Pfull, hNtot_le, ?_, ?_⟩
  · -- Copy cap `∀ t, transcriptCopies t ≤ Ntot`
    intro t
    have hcap_all := transcriptCopies_bind_le' Pbell Pstage2 (N₁ := 2 * mBell) (N₂ := singCap * sShots + Tcap)
      (fun t => by
        have h := transcriptCopies_map_le _ _ (transcriptCopies_seqSteps_le (B := 2) 2 le_rfl (T := mBell) _ _ _) t
        omega)
      (fun bEst t =>
        transcriptCopies_dite_le
          (fun _ => poolPairsStage2Pos hn1 H i hi
            ((singletonsAt n i).filter (fun T => η ^ 2 / 2 < bEst T))
            ((triplesAt n i).filter (fun e => η ^ 2 / 2 < bEst (insert i e)))
            (Finset.filter_subset _ _) sShots Tcap)
          (fun _ => .halt (fun _ => 0))
          (fun hcap t' => (poolPairsStage2Pos_copies_le hn1 H i hi _ _ _ sShots Tcap t').trans
            (Nat.add_le_add_right (Nat.mul_le_mul_right sShots hcap.1) Tcap))
          (fun _ _ => Nat.zero_le _)
          t) t
    dsimp only [Ntot]; omega
  · -- Correctness: failure probability `≤ ξ` for every `ρ : MState (QubitVec n)`
    intro ρ
    rw [ge_iff_le]
    let badFinal : (Finset (Fin (2 * n)) → ℝ) → Prop := fun est =>
      ∃ T ∈ allSupps, η < |est T - H.componentZ ρ i T|
    have hcompl : 1 - probEvent (AdaptiveBatchProtocol.transcriptLaw Pfull (AdaptiveBatchProtocol.iidSupply ρ))
        (fun t => ∀ T : Finset (Fin (2 * n)),
          (T ∈ singletonsAt n i ∨ ∃ e ∈ triplesAt n i, T = insert i e) →
          |(AdaptiveBatchProtocol.transcriptOut t) T - H.componentZ ρ i T| ≤ η) =
        probEvent (AdaptiveBatchProtocol.transcriptLaw Pfull (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => badFinal (AdaptiveBatchProtocol.transcriptOut t)) := by
      rw [← probEvent_compl]
      congr 1; funext t; apply propext
      simp only [badFinal, allSupps, Finset.mem_union, Finset.mem_image, not_forall, not_le]
      refine exists_congr fun T => ?_
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨?_, h2⟩
        rcases h1 with hS | ⟨e, he, rfl⟩
        · exact Or.inl hS
        · exact Or.inr ⟨e, he, rfl⟩
      · rintro ⟨h1, h2⟩
        refine ⟨?_, h2⟩
        rcases h1 with hS | ⟨e, he, rfl⟩
        · exact Or.inl hS
        · exact Or.inr ⟨e, he, rfl⟩
    suffices hbad : probEvent (AdaptiveBatchProtocol.transcriptLaw Pfull (AdaptiveBatchProtocol.iidSupply ρ))
        (fun t => badFinal (AdaptiveBatchProtocol.transcriptOut t)) ≤ ξ by linarith
    -- Split via `probEvent_protocolBind_le` into Bell failure (`≤ ξ/2`) + conditional Stage 2 failure (`≤ ξ/2`)
    let badBell : (Finset (Fin (2 * n)) → ℝ) → Prop := fun bEst =>
      ∃ T ∈ allSupps, η ^ 2 / 4 < |bEst T - (H.componentZ ρ i T) ^ 2|
    have hBell_fail : probEvent (AdaptiveBatchProtocol.transcriptLaw Pbell (AdaptiveBatchProtocol.iidSupply ρ))
        (fun t => badBell (AdaptiveBatchProtocol.transcriptOut t)) ≤ ξ / 2 := by
      refine (probEvent_biUnion_le _ allSupps _).trans ?_
      have hper : ∀ T ∈ allSupps,
          probEvent (AdaptiveBatchProtocol.transcriptLaw Pbell (AdaptiveBatchProtocol.iidSupply ρ))
            (fun t => η ^ 2 / 4 < |(AdaptiveBatchProtocol.transcriptOut t) T - (H.componentZ ρ i T) ^ 2|) ≤
            ξ / (2 * (2 * (2 * (n : ℝ)) ^ 3)) := by
        intro T hT
        dsimp only [Pbell]
        rw [probEvent_protocolMap (E := fun bEst : Finset (Fin (2 * n)) → ℝ =>
            η ^ 2 / 4 < |bEst T - (H.componentZ ρ i T) ^ 2|),
          probEvent_protocolSeqSteps (E := fun outcomes : Fin mBell → Fin mBOut =>
            η ^ 2 / 4 < |(if hT' : T ∈ allSupps then
                (mBell : ℝ)⁻¹ * ∑ t : Fin mBell, shiftedBellSample H i Lbell (eAll.symm ⟨T, hT'⟩) (outcomes t)
              else 0) - (H.componentZ ρ i T) ^ 2|)]
        let r := eAll.symm ⟨T, hT⟩
        have hLr : Lbell r = T := by simp [Lbell, r]
        have hmBell_pos : 0 < mBell := Nat.ceil_pos.mpr (by positivity)
        have hmono : probEvent (probProdPi (fun _ : Fin mBell => (shiftedBellPOVM H i hi Lbell).measure (ρ ⊗ᴹ^ 2)))
            (fun outcomes => η ^ 2 / 4 <
              |(if hT' : T ∈ allSupps then
                  (mBell : ℝ)⁻¹ * ∑ t : Fin mBell, shiftedBellSample H i Lbell (eAll.symm ⟨T, hT'⟩) (outcomes t)
                else 0) - (H.componentZ ρ i T) ^ 2|) ≤
            probEvent (probProdPi (fun _ : Fin mBell => (shiftedBellPOVM H i hi Lbell).measure (ρ ⊗ᴹ^ 2)))
              (fun outcomes => η ^ 2 / 4 ≤
                |(mBell : ℝ)⁻¹ * ∑ t : Fin mBell, shiftedBellSample H i Lbell r (outcomes t) -
                  (H.componentZ ρ i (Lbell r)) ^ 2|) := by
          apply probEvent_mono; intro outcomes h
          simp only [hT, ↓reduceDIte] at h
          rw [hLr]; exact h.le
        refine hmono.trans ?_
        have hh := hoeffding_subset_avg
          (fun _ : Fin mBell => (shiftedBellPOVM H i hi Lbell).measure (ρ ⊗ᴹ^ 2))
          (fun _ y => shiftedBellSample H i Lbell r y)
          Finset.univ (by simpa using hmBell_pos)
          (fun _ _ y => shiftedBellSample_bounds H i Lbell r y)
          (fun _ _ => shiftedBellPOVM_expect H i hi Lbell r ρ)
          (τ := η ^ 2 / 4) (by positivity)
        simp only [Finset.card_univ, Fintype.card_fin] at hh
        refine hh.trans ?_
        have hmBell_ge : 32 * η ^ (-4 : ℤ) * (7 * paperLog ((n : ℝ) / ξ)) ≤ (mBell : ℝ) := Nat.le_ceil _
        have hexp_arg : -((mBell : ℝ) * (η ^ 2 / 4) ^ 2 / 2) ≤
            -Real.log (4 * (2 * (2 * (n : ℝ)) ^ 3) / ξ) := by
          have h1 : 7 * paperLog ((n : ℝ) / ξ) ≤ (mBell : ℝ) * (η ^ 2 / 4) ^ 2 / 2 := by
            have hmul := mul_le_mul_of_nonneg_right hmBell_ge (show 0 ≤ (η ^ 2 / 4) ^ 2 / 2 by positivity)
            have hsimp : 32 * η ^ (-4 : ℤ) * (7 * paperLog ((n : ℝ) / ξ)) * ((η ^ 2 / 4) ^ 2 / 2) =
                7 * paperLog ((n : ℝ) / ξ) := by
              rw [hη4_eq]; field_simp [hη0.ne']; ring
            linarith
          linarith
        calc 2 * Real.exp (-(mBell : ℝ) * (η ^ 2 / 4) ^ 2 / 2)
            ≤ 2 * Real.exp (-Real.log (4 * (2 * (2 * (n : ℝ)) ^ 3) / ξ)) := by
              apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by norm_num)
              linarith
          _ = 2 * (4 * (2 * (2 * (n : ℝ)) ^ 3) / ξ)⁻¹ := by
              rw [Real.exp_neg, Real.exp_log (by positivity)]
          _ = ξ / (2 * (2 * (2 * (n : ℝ)) ^ 3)) := by field_simp [hξ0.ne', hn_pos.ne']; ring
      calc ∑ T ∈ allSupps, _ ≤ ∑ _T ∈ allSupps, ξ / (2 * (2 * (2 * (n : ℝ)) ^ 3)) := Finset.sum_le_sum hper
        _ = (allSupps.card : ℝ) * (ξ / (2 * (2 * (2 * (n : ℝ)) ^ 3))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * (2 * (n : ℝ)) ^ 3) * (ξ / (2 * (2 * (2 * (n : ℝ)) ^ 3))) :=
            mul_le_mul_of_nonneg_right hallSupps_card (by positivity)
        _ = ξ / 2 := by field_simp [hn_pos.ne']
    -- Stage 2 conditional failure given `¬ badBell bEst`
    have hStage2_fail : ∀ bEst, ¬ badBell bEst →
        probEvent (AdaptiveBatchProtocol.transcriptLaw (Pstage2 bEst) (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => badFinal (AdaptiveBatchProtocol.transcriptOut t)) ≤ ξ / 2 := by
      intro bEst hgood
      have hbell_ok : ∀ T ∈ allSupps, |bEst T - (H.componentZ ρ i T) ^ 2| ≤ η ^ 2 / 4 := by
        intro T hT
        by_contra hlt; push Not at hlt
        exact hgood ⟨T, hT, hlt⟩
      let Ssing : Finset (Finset (Fin (2 * n))) :=
        (singletonsAt n i).filter (fun T => η ^ 2 / 2 < bEst T)
      let Strip : Finset (Finset (Fin (2 * n))) :=
        (triplesAt n i).filter (fun e => η ^ 2 / 2 < bEst (insert i e))
      let pick := pickHeavyMatching hn1 Strip
      -- Every survivor has `z^2 > η^2 / 4`; every omitted word has `|z| ≤ η`
      have hsing_large : ∀ T ∈ Ssing, η ^ 2 / 4 < (H.componentZ ρ i T) ^ 2 := by
        intro T hT
        have h1 := Finset.mem_filter.mp hT
        have h2 := abs_sub_le_iff.mp (hbell_ok T (Finset.mem_union_left _ h1.1))
        linarith only [h1.2, h2.1]
      have htrip_large : ∀ e ∈ Strip, η ^ 2 / 4 < (H.componentZ ρ i (insert i e)) ^ 2 := by
        intro e he
        have h1 := Finset.mem_filter.mp he
        have h2 := abs_sub_le_iff.mp (hbell_ok (insert i e)
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ h1.1)))
        linarith only [h1.2, h2.1]
      -- Verify `Ssing.card ≤ singCap` via anticommutation of singletons sharing `i`
      have hsing_cap : Ssing.card ≤ singCap := by
        have hanti : ∀ T₁ ∈ Ssing, ∀ T₂ ∈ Ssing, T₁ ≠ T₂ →
            majoranaWord n T₁ * majoranaWord n T₂ = -(majoranaWord n T₂ * majoranaWord n T₁) := by
          intro T₁ h1 T₂ h2 hne
          rcases Finset.mem_image.mp (Finset.mem_filter.mp h1).1 with ⟨j₁, hj₁, rfl⟩
          rcases Finset.mem_image.mp (Finset.mem_filter.mp h2).1 with ⟨j₂, hj₂, rfl⟩
          have hne_i1 : j₁ ≠ i := (Finset.mem_erase.mp hj₁).1
          have hne_i2 : j₂ ≠ i := (Finset.mem_erase.mp hj₂).1
          have hne_j : j₁ ≠ j₂ := fun h => hne (by rw [h])
          have hinter : ({i, j₁} ∩ {i, j₂} : Finset (Fin (2 * n))) = {i} := by
            ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨h1 | h1, h2 | h2⟩ <;> simp_all
            · rintro rfl; exact ⟨Or.inl rfl, Or.inl rfl⟩
          refine majoranaWord_even_anticomm (Or.inl ?_) ?_
          · rw [Finset.card_pair hne_i1.symm]; exact ⟨1, rfl⟩
          · rw [hinter, Finset.card_singleton]; exact ⟨0, rfl⟩
        have hsum := H.componentZ_anticomm_sum_sq_le_one ρ i Ssing hanti
        have hlow : (Ssing.card : ℝ) * (η ^ 2 / 4) ≤ ∑ T ∈ Ssing, (H.componentZ ρ i T) ^ 2 := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_le_sum fun T hT => (hsing_large T hT).le
        have hle : (Ssing.card : ℝ) ≤ 4 / η ^ 2 := by
          rw [le_div_iff₀ (pow_pos hη0 2)]; linarith only [hlow, hsum]
        exact Nat.le_floor hle
      -- Verify halving schedule covers every `e ∈ Strip` at least `sShots` times via `lem_triple`!
      have htrip_cov : ∀ e ∈ Strip, sShots ≤
          (Finset.univ.filter (fun s : Fin Tcap => e ∈ halvingGroup pick s.val)).card := by
        refine halving_schedule_coverage Strip pick (α_frac := η ^ 2 / 24)
          (div_pos (pow_pos hη0 2) (show (0 : ℝ) < 24 by norm_num)) ?_ ?_ Tcap sShots ?_
        · intro w
          exact pickHeavyMatching_subset hn1 Strip w
        · intro w hw
          have hlem := (lem_triple hn1 i Strip
            (fun e he => triplesAt_mem_iff.mp (Finset.mem_filter.mp he).1)
            (fun _ => 1) (fun _ _ => Or.inl rfl) w hw).2 H ρ
          have hlow : (η ^ 2 / 4) * ∑ e ∈ Strip, w e ≤
              ∑ e ∈ Strip, w e * (H.componentZ ρ i (insert i e)) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun e he => ?_
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_left (htrip_large e he).le (hw e he)
          have hmax_eq : ∑ e ∈ pick w, w e = maxGreedyMatchingWeight hn1 Strip w :=
            pickHeavyMatching_weight_eq hn1 Strip w
          linarith only [hlem, hlow, hmax_eq]
        · have hStrip_card : (Strip.card : ℝ) ≤ (2 * (n : ℝ)) ^ 3 := by
            have h1 : Strip.card ≤ (triplesAt n i).card := Finset.card_le_card (Finset.filter_subset _ _)
            exact_mod_cast (h1.trans (card_triplesAt_le n i))
          have hTge : (48 / η ^ 2) * ((sShots : ℝ) * Real.log 2 + 3 * Real.log (2 * (n : ℝ)) + 1) ≤ (Tcap : ℝ) :=
            Nat.le_ceil _
          have hexp_lt : (2 * (n : ℝ)) ^ 3 * Real.exp (-(Tcap : ℝ) * (η ^ 2 / 24) / 2) < (1 / 2 : ℝ) ^ sShots := by
            have h1 : (sShots : ℝ) * Real.log 2 + 3 * Real.log (2 * (n : ℝ)) + 1 ≤
                (Tcap : ℝ) * (η ^ 2 / 24) / 2 := by
              have hmul := mul_le_mul_of_nonneg_right hTge
                (show (0 : ℝ) ≤ (η ^ 2 / 24) / 2 from div_nonneg (div_nonneg (sq_nonneg η) (by norm_num)) zero_le_two)
              have hsimp : (48 / η ^ 2) * ((sShots : ℝ) * Real.log 2 + 3 * Real.log (2 * (n : ℝ)) + 1) *
                  ((η ^ 2 / 24) / 2) = (sShots : ℝ) * Real.log 2 + 3 * Real.log (2 * (n : ℝ)) + 1 := by
                field_simp [hη0.ne']; ring
              linarith only [hmul, hsimp]
            have hpow_eq : (2 * (n : ℝ)) ^ 3 = Real.exp (3 * Real.log (2 * (n : ℝ))) := by
              rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, ← Real.log_pow,
                Real.exp_log (pow_pos (mul_pos zero_lt_two hn_pos) 3)]
            have hrhs_eq : (1 / 2 : ℝ) ^ sShots = Real.exp (-((sShots : ℝ) * Real.log 2)) := by
              rw [one_div, inv_pow, ← Real.log_pow, Real.exp_neg, Real.exp_log (pow_pos zero_lt_two sShots)]
            rw [hpow_eq, hrhs_eq, ← Real.exp_add]
            exact Real.exp_lt_exp.mpr (by linarith only [h1])
          exact (mul_le_mul_of_nonneg_right hStrip_card (Real.exp_pos _).le).trans_lt hexp_lt
      -- So `Pstage2 bEst` takes the non-aborting branch `⟨hsing_cap, htrip_cov⟩`!
      have hcap_ok : Ssing.card ≤ singCap ∧
          ∀ e ∈ Strip, sShots ≤ (Finset.univ.filter (fun s : Fin Tcap => e ∈ halvingGroup pick s.val)).card :=
        ⟨hsing_cap, htrip_cov⟩
      have hpos_eq : probEvent (AdaptiveBatchProtocol.transcriptLaw (Pstage2 bEst)
            (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => badFinal (AdaptiveBatchProtocol.transcriptOut t)) =
          probEvent (AdaptiveBatchProtocol.transcriptLaw
            (poolPairsStage2Pos hn1 H i hi Ssing Strip (Finset.filter_subset _ _) sShots Tcap)
            (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => badFinal (AdaptiveBatchProtocol.transcriptOut t)) :=
        probEvent_dite_pos hcap_ok
          (fun _ => poolPairsStage2Pos hn1 H i hi Ssing Strip (Finset.filter_subset _ _) sShots Tcap)
          (fun _ => .halt (fun _ => 0))
          (AdaptiveBatchProtocol.iidSupply ρ) badFinal
      rw [hpos_eq]
      have hsShots_pos : 0 < sShots :=
        Nat.ceil_pos.mpr (mul_pos (mul_pos zero_lt_two (by rw [hη2_eq]; exact div_pos zero_lt_one (pow_pos hη0 2)))
          (mul_pos (by norm_num) (paperLog_pos _)))
      have hstage2_ub := poolPairsStage2Pos_fail_allSupps hn1 H i hi bEst hη0 hsShots_pos ρ
        hbell_ok htrip_cov
      have hexp_bound : 2 * Real.exp (-(sShots : ℝ) * η ^ 2 / 2) ≤
          ξ / (2 * (2 * (2 * (n : ℝ)) ^ 3)) := by
        have hs_ge : 2 * η ^ (-2 : ℤ) * (7 * paperLog ((n : ℝ) / ξ)) ≤ (sShots : ℝ) := Nat.le_ceil _
        have hexp : -(sShots : ℝ) * η ^ 2 / 2 ≤ -Real.log (4 * (2 * (2 * (n : ℝ)) ^ 3) / ξ) := by
          have h1 : 7 * paperLog ((n : ℝ) / ξ) ≤ (sShots : ℝ) * η ^ 2 / 2 := by
            have hmul := mul_le_mul_of_nonneg_right hs_ge (div_nonneg (sq_nonneg η) zero_le_two)
            have hsimp : 2 * η ^ (-2 : ℤ) * (7 * paperLog ((n : ℝ) / ξ)) * (η ^ 2 / 2) =
                7 * paperLog ((n : ℝ) / ξ) := by rw [hη2_eq]; field_simp [hη0.ne']
            linarith only [hmul, hsimp]
          linarith only [h1, hlog_all]
        have harg_pos : 0 < 4 * (2 * (2 * (n : ℝ)) ^ 3) / ξ :=
          div_pos (mul_pos (by norm_num) (mul_pos zero_lt_two (pow_pos (mul_pos zero_lt_two hn_pos) 3))) hξ0
        calc 2 * Real.exp (-(sShots : ℝ) * η ^ 2 / 2)
            ≤ 2 * Real.exp (-Real.log (4 * (2 * (2 * (n : ℝ)) ^ 3) / ξ)) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) zero_le_two
          _ = 2 * (4 * (2 * (2 * (n : ℝ)) ^ 3) / ξ)⁻¹ := by
              rw [Real.exp_neg, Real.exp_log harg_pos]
          _ = ξ / (2 * (2 * (2 * (n : ℝ)) ^ 3)) := by field_simp [hξ0.ne', hn_pos.ne']; ring
      calc _ ≤ (allSupps.card : ℝ) * (2 * Real.exp (-(sShots : ℝ) * η ^ 2 / 2)) := hstage2_ub
        _ ≤ (2 * (2 * (n : ℝ)) ^ 3) * (ξ / (2 * (2 * (2 * (n : ℝ)) ^ 3))) :=
            mul_le_mul hallSupps_card hexp_bound (mul_nonneg zero_le_two (Real.exp_pos _).le)
              (mul_nonneg zero_le_two (pow_nonneg (mul_nonneg zero_le_two hn_pos.le) 3))
        _ = ξ / 2 := by field_simp [hn_pos.ne']
    have hcomb := probEvent_protocolBind_le Pbell Pstage2 (AdaptiveBatchProtocol.iidSupply ρ)
      badBell badFinal (by positivity) hBell_fail hStage2_fail
    linarith

/-- **Item 3 (`pool_pairs_full_list_ub`, `app_pool.tex:124–162`):**
    Two-copy full-list gradient estimation in `O(s^2 L^2 paperLog(n / δ))` copies (`s = min(n, L)`,
    batch size `B = 2`) for any even ≤2-body fermionic objective `H` (`λ_H > 0`, `n ≥ 2`,
    `L = λ_H / ε ≥ 1`, `0 < δ < 1`):
    constructs a genuine adaptive batch-2 protocol `P` (independent of `ρ`) achieving
    `|est T - g(Q_T)| ≤ ε / 2` simultaneously for every quadratic and quartic Majorana word `Q_T`
    (hence error `≤ ε` for every single and double excitation `F - F†`, since `β = 2`)
    with probability at least `1 - δ`. -/
theorem pool_pairs_full_list_ub {n : ℕ} (hn : 2 ≤ n)
    (H : FermionicObjective n) (hlam : 0 < H.lambdaH)
    {ε δ : ℝ} (hε : 0 < ε) (hL : 1 ≤ H.lambdaH / ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let L := H.lambdaH / ε
    let s := min (n : ℝ) L
    ∃ (N : ℕ) (P : AdaptiveBatchProtocol (QubitVec n) (Finset (Fin (2 * n)) → ℝ) 2),
      (N : ℝ) ≤ 3 * 10 ^ 8 * s ^ 2 * L ^ 2 * paperLog ((n : ℝ) / δ) ∧
      (∀ t : AdaptiveBatchProtocol.Transcript P, AdaptiveBatchProtocol.transcriptCopies t ≤ N) ∧
      ∀ ρ : MState (QubitVec n),
        probEvent (AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => ∀ T : Finset (Fin (2 * n)), (T.card = 2 ∨ T.card = 4) →
            |(AdaptiveBatchProtocol.transcriptOut t) T -
              gradVal H.mat ρ (majoranaWordHerm n T)| ≤ ε / 2) ≥ 1 - δ := by
  intro L s
  by_cases hLn : (n : ℝ) ≤ L
  · -- Regime `L ≥ n`: `s = n`; use single-copy random perfect Majorana matching (`B = 1 ≤ 2`)
    have hs : s = (n : ℝ) := min_eq_left hLn
    obtain ⟨N, P₁, hN, hcap, hprob⟩ := random_matching_full_list_ub hn H hlam hε hL hδ0 hδ1
    refine ⟨N, protocolLiftBatch (by omega : 1 ≤ 2) P₁, ?_,
      transcriptCopies_liftBatch_le (by omega) P₁ hcap, fun ρ => ?_⟩
    · rw [hs]
      have hpl := paperLog_pos ((n : ℝ) / δ)
      nlinarith [sq_nonneg (n : ℝ), sq_nonneg L]
    · rw [probEvent_protocolLiftBatch (E := fun est : Finset (Fin (2 * n)) → ℝ =>
        ∀ T : Finset (Fin (2 * n)), (T.card = 2 ∨ T.card = 4) →
        |est T - gradVal H.mat ρ (majoranaWordHerm n T)| ≤ ε / 2)]; exact hprob ρ
  · -- Regime `L < n`: `s = L`; run `pool_pairs_fixed_index` for each active `i` with `u_i > 0` and `η_i < 1`
    push Not at hLn
    have hs : s = L := min_eq_right hLn.le
    have hn_pos : (0 : ℝ) < n := by positivity
    have hchoice : ∀ i : Fin (2 * n),
        ∃ (Ni : ℕ) (Pi : AdaptiveBatchProtocol (QubitVec n) (Finset (Fin (2 * n)) → ℝ) 2),
          (Ni : ℝ) ≤ (if 0 < H.commonWeight i ∧ H.poolTol ε i < 1 then
            2500 * (H.poolTol ε i) ^ (-4 : ℤ) * paperLog ((n : ℝ) / H.poolFail δ i) else 0) ∧
          (∀ t, AdaptiveBatchProtocol.transcriptCopies (P := Pi) t ≤ Ni) ∧
          ∀ ρ : MState (QubitVec n),
            probEvent (AdaptiveBatchProtocol.transcriptLaw Pi (AdaptiveBatchProtocol.iidSupply ρ))
              (fun t => ∀ T : Finset (Fin (2 * n)),
                (T ∈ singletonsAt n i ∨ ∃ e ∈ triplesAt n i, T = insert i e) →
                |(AdaptiveBatchProtocol.transcriptOut t) T - H.componentZ ρ i T| ≤
                  if 0 < H.commonWeight i then H.poolTol ε i else 0) ≥
              1 - H.poolFail δ i := by
      intro i
      by_cases hact : 0 < H.commonWeight i ∧ H.poolTol ε i < 1
      · have hξ0 : 0 < H.poolFail δ i := by
          unfold FermionicObjective.poolFail
          have h1 : 0 < δ / (4 * (n : ℝ)) := by positivity
          have h2 : 0 ≤ δ * H.commonWeight i / (8 * H.lambdaH) := by
            have := H.commonWeight_nonneg i; positivity
          linarith
        have hξ1 : H.poolFail δ i < 1 := by
          unfold FermionicObjective.poolFail
          have h2n : (2 : ℝ) ≤ n := by exact_mod_cast hn
          have hu_le : H.commonWeight i ≤ H.lambdaH := H.commonWeight_le_lambdaH i
          have h1 : δ / (4 * (n : ℝ)) ≤ δ / 8 := by
            apply div_le_div_of_nonneg_left hδ0.le (by norm_num); linarith
          have h2 : δ * H.commonWeight i / (8 * H.lambdaH) ≤ δ / 8 := by
            calc δ * H.commonWeight i / (8 * H.lambdaH)
                ≤ δ * H.lambdaH / (8 * H.lambdaH) := by gcongr
              _ = δ / 8 := by field_simp [hlam.ne']
          linarith
        have hη0 : 0 < H.poolTol ε i := by
          unfold FermionicObjective.poolTol; exact div_pos hε (by linarith [hact.1])
        obtain ⟨Ni, Pi, hNi, hcap, hprob⟩ :=
          pool_pairs_fixed_index hn H i hact.1 hη0 hact.2 hξ0 hξ1
        refine ⟨Ni, Pi, by simp only [hact, and_self, ↓reduceIte]; exact hNi, hcap, fun ρ => ?_⟩
        simpa [hact.1] using hprob ρ
      · -- Inactive index (`u_i = 0` or `η_i ≥ 1`): return `0` deterministically at cost `0`!
        refine ⟨0, .halt (fun _ => 0), by simp [hact], fun _ => le_rfl, fun ρ => ?_⟩
        have hξ0 : 0 ≤ H.poolFail δ i := by
          unfold FermionicObjective.poolFail
          have := H.commonWeight_nonneg i; positivity
        have hdet : ∀ T : Finset (Fin (2 * n)),
            (T ∈ singletonsAt n i ∨ ∃ e ∈ triplesAt n i, T = insert i e) →
            |(0 : ℝ) - H.componentZ ρ i T| ≤ if 0 < H.commonWeight i then H.poolTol ε i else 0 := by
          intro T _
          by_cases hui : 0 < H.commonWeight i
          · simp only [hui, ↓reduceIte, zero_sub, abs_neg]
            have hge1 : 1 ≤ H.poolTol ε i := by
              by_contra hlt; push Not at hlt; exact hact ⟨hui, hlt⟩
            have hz_le1 : |H.componentZ ρ i T| ≤ 1 := by
              have h1 := H.componentZ_anticomm_sum_sq_le_one ρ i {T} (fun _ h1 _ h2 hne =>
                False.elim (hne ((Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm)))
              simp only [Finset.sum_singleton] at h1
              have hsq : |H.componentZ ρ i T| ^ 2 ≤ 1 ^ 2 := by rw [sq_abs]; linarith
              nlinarith [abs_nonneg (H.componentZ ρ i T)]
            exact hz_le1.trans hge1
          · have hu0 : H.commonWeight i = 0 :=
              le_antisymm (not_lt.mp hui) (H.commonWeight_nonneg i)
            simp [FermionicObjective.componentZ, hu0]
        have hdet' : ∀ T : Finset (Fin (2 * n)),
            (T ∈ singletonsAt n i ∨ ∃ e ∈ triplesAt n i, T = insert i e) →
            |H.componentZ ρ i T| ≤ if 0 < H.commonWeight i then H.poolTol ε i else 0 := by
          simpa using hdet
        have hev1 : probEvent (AdaptiveBatchProtocol.transcriptLaw
            (.halt (B := 2) (fun _ : Finset (Fin (2 * n)) => (0 : ℝ)))
            (AdaptiveBatchProtocol.iidSupply ρ))
            (fun t => ∀ T : Finset (Fin (2 * n)),
              (T ∈ singletonsAt n i ∨ ∃ e ∈ triplesAt n i, T = insert i e) →
              |(AdaptiveBatchProtocol.transcriptOut t) T - H.componentZ ρ i T| ≤
                if 0 < H.commonWeight i then H.poolTol ε i else 0) = 1 := by
          rw [probEvent_eq_expect]
          have h1 := probExpect_halt (B := 2) (fun _ : Finset (Fin (2 * n)) => (0 : ℝ))
            (AdaptiveBatchProtocol.iidSupply ρ)
            (fun est : Finset (Fin (2 * n)) → ℝ =>
              if ∀ T : Finset (Fin (2 * n)),
                (T ∈ singletonsAt n i ∨ ∃ e ∈ triplesAt n i, T = insert i e) →
                |est T - H.componentZ ρ i T| ≤ if 0 < H.commonWeight i then H.poolTol ε i else 0
              then (1 : ℝ) else 0)
          rw [h1]
          exact ite_eq_left_iff.mpr fun h => False.elim (h hdet)
        rw [hev1]; linarith
    choose Ni Pi hNi hcap_i hprob_i using hchoice
    let Pcomb : AdaptiveBatchProtocol (QubitVec n) (Finset (Fin (2 * n)) → ℝ) 2 :=
      protocolMap (fun zEst T => ∑ i ∈ T, H.commonWeight i * zEst i T) (protocolSeqFin Pi)
    refine ⟨∑ i : Fin (2 * n), Ni i, Pcomb, ?_, ?_, ?_⟩
    · -- Total copies `∑ Ni ≤ 10^8 * L^4 * paperLog (n / δ)`
      rw [hs, Nat.cast_sum]
      have hlog_xi : ∀ i : Fin (2 * n), paperLog ((n : ℝ) / H.poolFail δ i) ≤ 5 * paperLog ((n : ℝ) / δ) := by
        intro i
        have hxi_ge : δ / (4 * (n : ℝ)) ≤ H.poolFail δ i := by
          unfold FermionicObjective.poolFail
          have := H.commonWeight_nonneg i
          linarith [show 0 ≤ δ * H.commonWeight i / (8 * H.lambdaH) by positivity]
        have hxi_pos : 0 < H.poolFail δ i := lt_of_lt_of_le (by positivity) hxi_ge
        have hratio : (n : ℝ) / H.poolFail δ i ≤ 4 * (n : ℝ) ^ 2 / δ := by
          calc (n : ℝ) / H.poolFail δ i
              ≤ (n : ℝ) / (δ / (4 * (n : ℝ))) := div_le_div_of_nonneg_left hn_pos.le (by positivity) hxi_ge
            _ = 4 * (n : ℝ) ^ 2 / δ := by field_simp [hn_pos.ne', hδ0.ne']
        have h4n2 : 4 * (n : ℝ) ^ 2 / δ ≤ ((n : ℝ) / δ) ^ 4 := by
          have hnd : (2 : ℝ) ≤ (n : ℝ) / δ := by
            rw [le_div_iff₀ hδ0]
            have : (2 : ℝ) ≤ n := by exact_mod_cast hn
            nlinarith
          have h4 : (4 : ℝ) ≤ ((n : ℝ) / δ) ^ 2 := by nlinarith
          have h2 : (n : ℝ) ^ 2 / δ ≤ ((n : ℝ) / δ) ^ 2 := by
            rw [div_pow]
            apply div_le_div_of_nonneg_left (by positivity) (by positivity)
            nlinarith
          calc 4 * (n : ℝ) ^ 2 / δ = 4 * ((n : ℝ) ^ 2 / δ) := by ring
            _ ≤ ((n : ℝ) / δ) ^ 2 * ((n : ℝ) / δ) ^ 2 := mul_le_mul h4 h2 (by positivity) (by positivity)
            _ = ((n : ℝ) / δ) ^ 4 := by ring
        calc paperLog ((n : ℝ) / H.poolFail δ i)
            ≤ paperLog (((n : ℝ) / δ) ^ 4) := paperLog_mono (by positivity) (hratio.trans h4n2)
          _ ≤ 5 * paperLog ((n : ℝ) / δ) := by
              unfold paperLog
              have hlog_pow : Real.logb 2 (((n : ℝ) / δ) ^ 4) = 4 * Real.logb 2 ((n : ℝ) / δ) := by
                rw [Real.logb, Real.log_pow]; push_cast; rw [mul_div_assoc]; rfl
              rw [hlog_pow]
              have h1 : (1 : ℝ) ≤ max 1 (Real.logb 2 ((n : ℝ) / δ)) := le_max_left _ _
              have h2 : Real.logb 2 ((n : ℝ) / δ) ≤ max 1 (Real.logb 2 ((n : ℝ) / δ)) := le_max_right _ _
              exact max_le (by linarith) (by linarith)
      have hterm : ∀ i : Fin (2 * n), (Ni i : ℝ) ≤
          2500 * 5 * 4096 * (H.commonWeight i / ε) ^ 4 * paperLog ((n : ℝ) / δ) := by
        intro i
        refine (hNi i).trans ?_
        split_ifs with hact
        · have htol_inv : (H.poolTol ε i) ^ (-4 : ℤ) = 4096 * (H.commonWeight i / ε) ^ 4 := by
            unfold FermionicObjective.poolTol
            rw [_root_.zpow_neg, zpow_ofNat, div_pow, inv_div]
            have h8 : (8 : ℝ) ^ 4 = 4096 := by norm_num
            field_simp [hε.ne', hact.1.ne']; ring
          rw [htol_inv]
          have hlg := hlog_xi i
          have hpos : 0 ≤ 2500 * (4096 * (H.commonWeight i / ε) ^ 4) := by
            have := H.commonWeight_nonneg i; positivity
          calc 2500 * (4096 * (H.commonWeight i / ε) ^ 4) * paperLog ((n : ℝ) / H.poolFail δ i)
              ≤ 2500 * (4096 * (H.commonWeight i / ε) ^ 4) * (5 * paperLog ((n : ℝ) / δ)) :=
                mul_le_mul_of_nonneg_left hlg hpos
            _ = 2500 * 5 * 4096 * (H.commonWeight i / ε) ^ 4 * paperLog ((n : ℝ) / δ) := by ring
        · have := H.commonWeight_nonneg i; have := paperLog_pos ((n : ℝ) / δ); positivity
      calc ∑ i : Fin (2 * n), (Ni i : ℝ)
          ≤ ∑ i : Fin (2 * n), 2500 * 5 * 4096 * (H.commonWeight i / ε) ^ 4 * paperLog ((n : ℝ) / δ) :=
            Finset.sum_le_sum fun i _ => hterm i
        _ = 2500 * 5 * 4096 * paperLog ((n : ℝ) / δ) / ε ^ 4 * ∑ i : Fin (2 * n), (H.commonWeight i) ^ 4 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by rw [div_pow]; ring
        _ ≤ 2500 * 5 * 4096 * paperLog ((n : ℝ) / δ) / ε ^ 4 * (4 * H.lambdaH ^ 4) := by
            apply mul_le_mul_of_nonneg_left H.sum_commonWeight_pow_four_le
            have := paperLog_pos ((n : ℝ) / δ); positivity
        _ = 204800000 * L ^ 2 * L ^ 2 * paperLog ((n : ℝ) / δ) := by
            dsimp [L]; rw [div_pow]; field_simp [hε.ne']; ring
        _ ≤ 3 * 10 ^ 8 * L ^ 2 * L ^ 2 * paperLog ((n : ℝ) / δ) := by
            nlinarith [show (0 : ℝ) ≤ L ^ 2 * L ^ 2 * paperLog ((n : ℝ) / δ) by
              have := paperLog_pos ((n : ℝ) / δ); positivity]
    · exact transcriptCopies_map_le _ _ (transcriptCopies_seqFin_le Pi Ni hcap_i)
    · -- Correctness via union bound over `i : Fin (2 * n)` and `∑ ξ_i ≤ δ`
      intro ρ
      rw [ge_iff_le]
      let failI : Fin (2 * n) → (Finset (Fin (2 * n)) → ℝ) → Prop := fun i zEst =>
        ∃ T : Finset (Fin (2 * n)),
          (T ∈ singletonsAt n i ∨ ∃ e ∈ triplesAt n i, T = insert i e) ∧
          (if 0 < H.commonWeight i then H.poolTol ε i else 0) < |zEst T - H.componentZ ρ i T|
      have hfail_sub : probEvent (AdaptiveBatchProtocol.transcriptLaw Pcomb (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => ¬ ∀ T : Finset (Fin (2 * n)), (T.card = 2 ∨ T.card = 4) →
            |(AdaptiveBatchProtocol.transcriptOut t) T - gradVal H.mat ρ (majoranaWordHerm n T)| ≤ ε / 2) ≤
          probEvent (AdaptiveBatchProtocol.transcriptLaw (protocolSeqFin Pi) (AdaptiveBatchProtocol.iidSupply ρ))
            (fun t => ∃ i : Fin (2 * n), failI i ((AdaptiveBatchProtocol.transcriptOut t) i)) := by
        dsimp only [Pcomb]
        rw [probEvent_protocolMap (E := fun est : Finset (Fin (2 * n)) → ℝ =>
          ¬ ∀ T : Finset (Fin (2 * n)), (T.card = 2 ∨ T.card = 4) →
          |est T - gradVal H.mat ρ (majoranaWordHerm n T)| ≤ ε / 2)]
        apply probEvent_mono
        intro t hbad
        by_contra hnone
        push Not at hnone
        apply hbad
        intro T hTcard
        rw [H.gradVal_eq_sum_commonIndex ρ T]
        -- Bound `|∑_{i ∈ T} u_i * (zEst i T - z_{i, T})| ≤ ∑_{i ∈ T} ε / 8 ≤ 4 * (ε / 8) = ε / 2`
        have hsum_diff : ∑ i ∈ T, H.commonWeight i * (AdaptiveBatchProtocol.transcriptOut t) i T -
            ∑ i ∈ T, H.commonWeight i * H.componentZ ρ i T =
            ∑ i ∈ T, H.commonWeight i * ((AdaptiveBatchProtocol.transcriptOut t) i T - H.componentZ ρ i T) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hsum_diff]
        have hterm_le : ∀ i ∈ T,
            |H.commonWeight i * ((AdaptiveBatchProtocol.transcriptOut t) i T - H.componentZ ρ i T)| ≤ ε / 8 := by
          intro i hiT
          have hmem : T ∈ singletonsAt n i ∨ ∃ e ∈ triplesAt n i, T = insert i e := by
            rcases hTcard with h2 | h4
            · left
              have hcard_er : (T.erase i).card = 1 := by rw [Finset.card_erase_of_mem hiT, h2]
              obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcard_er
              have hj_mem : j ∈ T.erase i := hj.symm ▸ Finset.mem_singleton_self j
              have hji : j ≠ i := (Finset.mem_erase.mp hj_mem).1
              have hTeq : T = {i, j} := by
                rw [← Finset.insert_erase hiT, hj]
              exact Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩, hTeq.symm⟩
            · right
              refine ⟨T.erase i, triplesAt_mem_iff.mpr ⟨?_, Finset.notMem_erase i T⟩,
                (Finset.insert_erase hiT).symm⟩
              rw [Finset.card_erase_of_mem hiT, h4]
          have hok : |(AdaptiveBatchProtocol.transcriptOut t) i T - H.componentZ ρ i T| ≤
              if 0 < H.commonWeight i then H.poolTol ε i else 0 := by
            by_contra hlt; push Not at hlt
            exact hnone i ⟨T, hmem, hlt⟩
          rw [abs_mul, abs_of_nonneg (H.commonWeight_nonneg i)]
          by_cases hui : 0 < H.commonWeight i
          · simp only [hui, ↓reduceIte] at hok
            calc H.commonWeight i * |(AdaptiveBatchProtocol.transcriptOut t) i T - H.componentZ ρ i T|
                ≤ H.commonWeight i * H.poolTol ε i := mul_le_mul_of_nonneg_left hok hui.le
              _ = ε / 8 := by unfold FermionicObjective.poolTol; field_simp [hui.ne']
          · have hu0 : H.commonWeight i = 0 :=
              le_antisymm (not_lt.mp hui) (H.commonWeight_nonneg i)
            rw [hu0, zero_mul]; linarith
        have hTle4 : (T.card : ℝ) ≤ 4 := by
          rcases hTcard with h2 | h4
          · rw [h2]; norm_num
          · rw [h4]; norm_num
        calc |∑ i ∈ T, H.commonWeight i * ((AdaptiveBatchProtocol.transcriptOut t) i T - H.componentZ ρ i T)|
            ≤ ∑ i ∈ T, |H.commonWeight i * ((AdaptiveBatchProtocol.transcriptOut t) i T - H.componentZ ρ i T)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i ∈ T, (ε / 8) := Finset.sum_le_sum hterm_le
          _ = (T.card : ℝ) * (ε / 8) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 4 * (ε / 8) := by nlinarith
          _ = ε / 2 := by ring
      have hunion := probEvent_seqFin_union_le (AdaptiveBatchProtocol.iidSupply ρ) Pi failI
      have hfail_i : ∀ i : Fin (2 * n),
          probEvent (AdaptiveBatchProtocol.transcriptLaw (Pi i) (AdaptiveBatchProtocol.iidSupply ρ))
            (fun t => failI i (AdaptiveBatchProtocol.transcriptOut t)) ≤ H.poolFail δ i := by
        intro i
        have hcompl_i : probEvent (AdaptiveBatchProtocol.transcriptLaw (Pi i) (AdaptiveBatchProtocol.iidSupply ρ))
            (fun t => failI i (AdaptiveBatchProtocol.transcriptOut t)) =
            1 - probEvent (AdaptiveBatchProtocol.transcriptLaw (Pi i) (AdaptiveBatchProtocol.iidSupply ρ))
              (fun t => ∀ T : Finset (Fin (2 * n)),
                (T ∈ singletonsAt n i ∨ ∃ e ∈ triplesAt n i, T = insert i e) →
                |(AdaptiveBatchProtocol.transcriptOut t) T - H.componentZ ρ i T| ≤
                  if 0 < H.commonWeight i then H.poolTol ε i else 0) := by
          rw [← probEvent_compl]
          congr 1; funext t; apply propext
          simp only [failI, not_forall, not_le]
          exact exists_congr fun T => ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩
        rw [hcompl_i]
        linarith [hprob_i i ρ]
      have htot_fail : probEvent (AdaptiveBatchProtocol.transcriptLaw Pcomb (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => ¬ ∀ T : Finset (Fin (2 * n)), (T.card = 2 ∨ T.card = 4) →
            |(AdaptiveBatchProtocol.transcriptOut t) T - gradVal H.mat ρ (majoranaWordHerm n T)| ≤ ε / 2) ≤ δ := by
        calc _ ≤ ∑ i : Fin (2 * n), probEvent (AdaptiveBatchProtocol.transcriptLaw (Pi i)
              (AdaptiveBatchProtocol.iidSupply ρ))
              (fun t => failI i (AdaptiveBatchProtocol.transcriptOut t)) := hfail_sub.trans hunion
          _ ≤ ∑ i : Fin (2 * n), H.poolFail δ i := Finset.sum_le_sum fun i _ => hfail_i i
          _ ≤ δ := H.sum_poolFail_le (by omega) hδ0.le hlam
      rw [probEvent_compl] at htot_fail
      linarith

end ProtocolCombinatorsAndPairsUB

/-! ## Section 4: Single-Copy Full-List Estimation Upper Bound (`app_pool.tex:163–249`) -/

section SingleCopyFullListUB

/-! ### 4.1 Elementary Combinatorial, Geometric-Sum & Edge-Coloring Helpers -/

lemma probEvent_protocol_eq {d : Type} [Fintype d] [DecidableEq d] {Out : Type} {B : ℕ}
    {P Q : AdaptiveBatchProtocol d Out B} (h : P = Q)
    (s : AdaptiveBatchProtocol.BatchSupply d B)
    (E : Out → Prop) [DecidablePred E] :
    probEvent (AdaptiveBatchProtocol.transcriptLaw P s)
      (fun t => E (AdaptiveBatchProtocol.transcriptOut t)) =
      probEvent (AdaptiveBatchProtocol.transcriptLaw Q s)
        (fun t => E (AdaptiveBatchProtocol.transcriptOut t)) := by
  subst h; rfl

lemma probEvent_halt {d : Type} [Fintype d] [DecidableEq d] {Out : Type} {B : ℕ}
    (out : Out) (s : AdaptiveBatchProtocol.BatchSupply d B)
    (E : Out → Prop) [DecidablePred E] :
    probEvent (AdaptiveBatchProtocol.transcriptLaw (.halt (B := B) out) s)
      (fun t => E (AdaptiveBatchProtocol.transcriptOut t)) =
      if E out then 1 else 0 := by
  rw [probEvent_eq_expect]
  exact probExpect_halt out s (fun o => if E o then (1 : ℝ) else 0)

lemma probEvent_dite_neg {d : Type} [Fintype d] [DecidableEq d] {Out : Type} {B : ℕ}
    {p : Prop} [Decidable p] (h : ¬ p)
    (P₁ : p → AdaptiveBatchProtocol d Out B)
    (P₂ : ¬ p → AdaptiveBatchProtocol d Out B)
    (s : AdaptiveBatchProtocol.BatchSupply d B)
    (E : Out → Prop) [DecidablePred E] :
    probEvent (AdaptiveBatchProtocol.transcriptLaw (dite p P₁ P₂) s)
      (fun t => E (AdaptiveBatchProtocol.transcriptOut t)) =
      probEvent (AdaptiveBatchProtocol.transcriptLaw (P₂ h) s)
        (fun t => E (AdaptiveBatchProtocol.transcriptOut t)) :=
  probEvent_protocol_eq (dite_eq_right h) s E

lemma probEvent_ite_pos {d : Type} [Fintype d] [DecidableEq d] {Out : Type} {B : ℕ}
    {p : Prop} [Decidable p] (h : p)
    (P₁ P₂ : AdaptiveBatchProtocol d Out B)
    (s : AdaptiveBatchProtocol.BatchSupply d B)
    (E : Out → Prop) [DecidablePred E] :
    probEvent (AdaptiveBatchProtocol.transcriptLaw (if p then P₁ else P₂) s)
      (fun t => E (AdaptiveBatchProtocol.transcriptOut t)) =
      probEvent (AdaptiveBatchProtocol.transcriptLaw P₁ s)
        (fun t => E (AdaptiveBatchProtocol.transcriptOut t)) :=
  probEvent_protocol_eq (ite_eq_left h) s E

lemma probEvent_ite_neg {d : Type} [Fintype d] [DecidableEq d] {Out : Type} {B : ℕ}
    {p : Prop} [Decidable p] (h : ¬ p)
    (P₁ P₂ : AdaptiveBatchProtocol d Out B)
    (s : AdaptiveBatchProtocol.BatchSupply d B)
    (E : Out → Prop) [DecidablePred E] :
    probEvent (AdaptiveBatchProtocol.transcriptLaw (if p then P₁ else P₂) s)
      (fun t => E (AdaptiveBatchProtocol.transcriptOut t)) =
      probEvent (AdaptiveBatchProtocol.transcriptLaw P₂ s)
        (fun t => E (AdaptiveBatchProtocol.transcriptOut t)) :=
  probEvent_protocol_eq (ite_eq_right h) s E

private lemma finset_prod_le_prod_nonneg {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

lemma probEvent_seqFin_forall_subset {d : Type} [Fintype d] [DecidableEq d]
    {Out : Type} {B r : ℕ}
    (s : AdaptiveBatchProtocol.BatchSupply d B)
    (P : Fin r → AdaptiveBatchProtocol d Out B)
    (S : Finset (Fin r)) (E : Fin r → Out → Prop) [∀ j, DecidablePred (E j)] :
    probEvent (AdaptiveBatchProtocol.transcriptLaw (protocolSeqFin P) s)
      (fun t => ∀ j ∈ S, E j ((AdaptiveBatchProtocol.transcriptOut t) j)) =
      ∏ j ∈ S, probEvent (AdaptiveBatchProtocol.transcriptLaw (P j) s)
        (fun t => E j (AdaptiveBatchProtocol.transcriptOut t)) := by
  classical
  rw [probEvent_eq_expect]
  have hind : ∀ v : Fin r → Out,
      (if ∀ j ∈ S, E j (v j) then (1 : ℝ) else 0) =
      ∏ j : Fin r, (if j ∈ S then (if E j (v j) then (1 : ℝ) else 0) else 1) := by
    intro v
    by_cases hall : ∀ j ∈ S, E j (v j)
    · rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn hall))]
      symm
      refine Finset.prod_eq_one fun j _ => ?_
      by_cases hj : j ∈ S
      · simp [hj, hall j hj]
      · simp [hj]
    · rw [ite_eq_right_iff.mpr (fun hp => False.elim (hall hp))]
      push Not at hall
      rcases hall with ⟨j, hjS, hjE⟩
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      simp [hjS, hjE]
  simp_rw [hind]
  rw [probExpect_seqFin_prod s P (fun j x => if j ∈ S then (if E j x then (1 : ℝ) else 0) else 1)]
  have hfac : ∀ j : Fin r,
      probExpect (AdaptiveBatchProtocol.transcriptLaw (P j) s)
        (fun t => if j ∈ S then (if E j (AdaptiveBatchProtocol.transcriptOut t) then (1 : ℝ) else 0) else 1) =
      if j ∈ S then probEvent (AdaptiveBatchProtocol.transcriptLaw (P j) s)
        (fun t => E j (AdaptiveBatchProtocol.transcriptOut t)) else 1 := by
    intro j
    by_cases hj : j ∈ S
    · simp only [hj, ↓reduceIte, probEvent_eq_expect]
    · simp only [hj, ↓reduceIte, probExpect_const]
  simp_rw [hfac]
  rw [Finset.prod_ite_mem, Finset.univ_inter]

lemma geom_sum_half_le (J : ℕ) :
    ∑ s ∈ Finset.range J, (1 / 2 : ℝ) ^ s ≤ 2 := by
  have hid : ∀ k : ℕ, ∑ s ∈ Finset.range k, (1 / 2 : ℝ) ^ s + 2 * (1 / 2 : ℝ) ^ k = 2 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Finset.sum_range_succ]
        have hpow : (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) := pow_succ _ k
        linarith
  have hpos : 0 ≤ 2 * (1 / 2 : ℝ) ^ J := by positivity
  linarith [hid J]

lemma weighted_geom_sum_half_le (J : ℕ) :
    ∑ s ∈ Finset.range J, (s : ℝ) * (1 / 2 : ℝ) ^ s ≤ 2 := by
  cases J with
  | zero => simp
  | succ m =>
      have hid : ∀ k : ℕ,
          ∑ s ∈ Finset.range (k + 1), (s : ℝ) * (1 / 2 : ℝ) ^ s +
            ((k : ℝ) + 2) * (1 / 2 : ℝ) ^ k = 2 := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
            rw [Finset.sum_range_succ]
            push_cast
            have hpow : (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) := pow_succ _ k
            rw [hpow]; linarith
      have hpos : 0 ≤ ((m : ℝ) + 2) * (1 / 2 : ℝ) ^ m := by positivity
      linarith [hid m]

lemma real_exp_one_le_four : Real.exp 1 ≤ 4 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    have := Real.add_one_le_exp (-(1 / 2 : ℝ))
    linarith
  have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) h1
    rw [← Real.exp_neg, neg_neg] at hinv
    linarith
  have hsq : Real.exp 1 = (Real.exp (1 / 2 : ℝ)) ^ 2 := by
    rw [sq, ← Real.exp_add]; norm_num
  rw [hsq]
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

lemma choose_le_exp_pow {N k : ℕ} (hk : 1 ≤ k) :
    (N.choose k : ℝ) ≤ (Real.exp 1 * (N : ℝ) / (k : ℝ)) ^ k := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hdesc : Nat.factorial k * N.choose k ≤ N ^ k := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow N k
  have hdesc_r : (Nat.factorial k : ℝ) * (N.choose k : ℝ) ≤ (N : ℝ) ^ k := by
    exact_mod_cast hdesc
  have hch_le : (N.choose k : ℝ) ≤ (N : ℝ) ^ k / (Nat.factorial k : ℝ) := by
    rw [le_div_iff₀ hfac_pos, mul_comm]; exact hdesc_r
  have hexp : (k : ℝ) ^ k / (Nat.factorial k : ℝ) ≤ Real.exp (k : ℝ) :=
    Real.pow_div_factorial_le_exp (k : ℝ) hk_pos.le k
  have hexp_pow : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
    rw [← Real.exp_nat_mul, mul_one]
  calc (N.choose k : ℝ)
      ≤ (N : ℝ) ^ k / (Nat.factorial k : ℝ) := hch_le
    _ = ((N : ℝ) / (k : ℝ)) ^ k * ((k : ℝ) ^ k / (Nat.factorial k : ℝ)) := by
        rw [div_pow]; field_simp [hk_pos.ne']
    _ ≤ ((N : ℝ) / (k : ℝ)) ^ k * (Real.exp 1) ^ k := by
        rw [← hexp_pow]
        exact mul_le_mul_of_nonneg_left hexp (pow_nonneg (div_nonneg (Nat.cast_nonneg N) hk_pos.le) k)
    _ = (Real.exp 1 * (N : ℝ) / (k : ℝ)) ^ k := by
        rw [← mul_pow]; congr 1; ring

/-- Pair degree of `{u, v}` inside a triple family `S`. -/
def pairDegree {n : ℕ} (S : Finset (Finset (Fin (2 * n)))) (u v : Fin (2 * n)) : ℕ :=
  (S.filter (fun e => u ∈ e ∧ v ∈ e)).card

/-- Pair-cap predicate: every unordered pair of distinct vertices occurs in at most `Δ` triples of `S`. -/
def pairCapOk {n : ℕ} (S : Finset (Finset (Fin (2 * n)))) (Δ : ℕ) : Prop :=
  ∀ u v : Fin (2 * n), u ≠ v → pairDegree S u v ≤ Δ

instance instDecidablePairCapOk {n : ℕ} (S : Finset (Finset (Fin (2 * n)))) (Δ : ℕ) :
    Decidable (pairCapOk S Δ) := by
  unfold pairCapOk
  infer_instance

/-- A family `G` of triples is a vertex matching at `v` if every triple contains `v` and any two
    distinct triples intersect solely at `{v}`. -/
def IsVertexMatching {n : ℕ} (v : Fin (2 * n)) (G : Finset (Finset (Fin (2 * n)))) : Prop :=
  ∀ e₁ ∈ G, ∀ e₂ ∈ G, v ∈ e₁ ∧ v ∈ e₂ ∧ (e₁ ≠ e₂ → e₁ ∩ e₂ = {v})

lemma isVertexMatching_comm {n : ℕ} (i v : Fin (2 * n))
    (G : Finset (Finset (Fin (2 * n)))) (hG : G ⊆ triplesAt n i)
    (hm : IsVertexMatching v G) :
    ∀ e₁ ∈ G, ∀ e₂ ∈ G,
      majoranaWord n (insert i e₁) * majoranaWord n (insert i e₂) =
        majoranaWord n (insert i e₂) * majoranaWord n (insert i e₁) := by
  intro e₁ h1 e₂ h2
  by_cases heq : e₁ = e₂
  · rw [heq]
  · have ht1 := triplesAt_mem_iff.mp (hG h1)
    have ht2 := triplesAt_mem_iff.mp (hG h2)
    have hinter : e₁ ∩ e₂ = {v} := (hm e₁ h1 e₂ h2).2.2 heq
    have hcard : (insert i e₁ ∩ insert i e₂).card = 2 := by
      have hsub : insert i e₁ ∩ insert i e₂ = insert i (e₁ ∩ e₂) := by
        ext x; simp [Finset.mem_inter, Finset.mem_insert]; tauto
      rw [hsub, hinter, Finset.card_insert_of_notMem]
      · simp
      · intro hvi
        have hv1 : v ∈ e₁ := (hm e₁ h1 e₂ h2).1
        rw [← Finset.mem_singleton.mp hvi] at hv1
        exact ht1.2 hv1
    refine majoranaWord_even_comm (Or.inl ?_) ?_
    · rw [Finset.card_insert_of_notMem ht1.2, ht1.1]; exact ⟨2, rfl⟩
    · rw [hcard]; exact ⟨1, rfl⟩

/-- Proper greedy edge coloring of any 2-uniform graph on `Fin (2 * n)` with max degree `≤ Δ`
    into at most `2 * Δ` matchings (`app_pool.tex:179–180`, reused in `app_selection.tex`). -/
lemma link_proper_edge_coloring {n : ℕ} (E : Finset (Finset (Fin (2 * n)))) (Δ : ℕ)
    (h2 : ∀ p ∈ E, p.card = 2)
    (hdeg : ∀ w : Fin (2 * n), (E.filter (fun p => w ∈ p)).card ≤ Δ) :
    ∃ col : Finset (Fin (2 * n)) → ℕ,
      (∀ p ∈ E, col p < 2 * Δ) ∧
      (∀ p₁ ∈ E, ∀ p₂ ∈ E, p₁ ≠ p₂ → col p₁ = col p₂ → Disjoint p₁ p₂) := by
  classical
  induction E using Finset.induction_on with
  | empty =>
      exact ⟨fun _ => 0, by simp, by simp⟩
  | @insert p E' hpE ih =>
      have h2' : ∀ q ∈ E', q.card = 2 := fun q hq => h2 q (Finset.mem_insert_of_mem hq)
      have hdeg' : ∀ w : Fin (2 * n), (E'.filter (fun q => w ∈ q)).card ≤ Δ := fun w =>
        (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert p E'))).trans (hdeg w)
      obtain ⟨c, hc_lt, hc_prop⟩ := ih h2' hdeg'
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
      have hex_col : ∃ k ∈ Finset.range (2 * Δ), k ∉ used := by
        by_contra hall
        push Not at hall
        have hsub : Finset.range (2 * Δ) ⊆ used := fun k hk => hall k hk
        have hle := Finset.card_le_card hsub
        rw [Finset.card_range] at hle
        omega
      rcases hex_col with ⟨k, hk_range, hk_not⟩
      have hk_lt : k < 2 * Δ := Finset.mem_range.mp hk_range
      refine ⟨fun q => if q = {a, b} then k else c q, ?_, ?_⟩
      · intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq'
        · simp [hk_lt]
        · have hne : q ≠ {a, b} := fun h => hpE (h ▸ hq')
          simp [hne, hc_lt q hq']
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

/-- A partition of a triple family `S` into vertex-matching groups. -/
structure TriplePartition (n : ℕ) (S : Finset (Finset (Fin (2 * n)))) where
  numGroups : ℕ
  group : Fin numGroups → Finset (Finset (Fin (2 * n)))
  vertex : Fin numGroups → Fin (2 * n)
  group_sub : ∀ g, group g ⊆ S
  group_matching : ∀ g, IsVertexMatching (vertex g) (group g)
  covers : ∀ e ∈ S, ∃! g, e ∈ group g

lemma TriplePartition.pair_sep {n : ℕ} {S : Finset (Finset (Fin (2 * n)))}
    (P : TriplePartition n S) {e₁ e₂ : Finset (Fin (2 * n))}
    (hne : e₁ ≠ e₂) {u w : Fin (2 * n)} (huw : u ≠ w)
    (hu1 : u ∈ e₁) (hw1 : w ∈ e₁) (hu2 : u ∈ e₂) (hw2 : w ∈ e₂)
    {g₁ g₂ : Fin P.numGroups} (h1 : e₁ ∈ P.group g₁) (h2 : e₂ ∈ P.group g₂) :
    g₁ ≠ g₂ := by
  intro hg
  subst hg
  have hinter := (P.group_matching g₁ e₁ h1 e₂ h2).2.2 hne
  have hu : u ∈ ({P.vertex g₁} : Finset (Fin (2 * n))) := hinter ▸ Finset.mem_inter.mpr ⟨hu1, hu2⟩
  have hw : w ∈ ({P.vertex g₁} : Finset (Fin (2 * n))) := hinter ▸ Finset.mem_inter.mpr ⟨hw1, hw2⟩
  exact huw ((Finset.mem_singleton.mp hu).trans (Finset.mem_singleton.mp hw).symm)

lemma TriplePartition.group_comm {n : ℕ} {i : Fin (2 * n)}
    {S : Finset (Finset (Fin (2 * n)))} (hS : S ⊆ triplesAt n i)
    (P : TriplePartition n S) (g : Fin P.numGroups) :
    ∀ r₁ r₂ : Fin (P.group g).card,
      majoranaWord n (insert i (((Fintype.equivFinOfCardEq (Fintype.card_coe (P.group g))).symm r₁).1)) *
      majoranaWord n (insert i (((Fintype.equivFinOfCardEq (Fintype.card_coe (P.group g))).symm r₂).1)) =
      majoranaWord n (insert i (((Fintype.equivFinOfCardEq (Fintype.card_coe (P.group g))).symm r₂).1)) *
      majoranaWord n (insert i (((Fintype.equivFinOfCardEq (Fintype.card_coe (P.group g))).symm r₁).1)) := by
  intro r₁ r₂
  exact isVertexMatching_comm i (P.vertex g) (P.group g) ((P.group_sub g).trans hS)
    (P.group_matching g) _ ((Fintype.equivFinOfCardEq (Fintype.card_coe (P.group g))).symm r₁).2
    _ ((Fintype.equivFinOfCardEq (Fintype.card_coe (P.group g))).symm r₂).2

/-- Canonical vertex-assignment edge-coloring partition of any family `S` of 3-element subsets:
    given an assignment `assign : Finset (Fin (2 * n)) → Fin (2 * n)` with `assign e ∈ e` for all
    `e ∈ S` and per-vertex link degree bound `degBound v`, produces a `TriplePartition n S` with
    `∑ v : Fin (2 * n), 2 * degBound v` vertex matchings (used for pair-cap, marked-vertex
    recovery, AND Section 5's `O(√(nm))` partition!). -/
def assignVertexPartition {n : ℕ} (S : Finset (Finset (Fin (2 * n))))
    (h3 : ∀ e ∈ S, e.card = 3)
    (assign : Finset (Fin (2 * n)) → Fin (2 * n))
    (hassign : ∀ e ∈ S, assign e ∈ e)
    (degBound : Fin (2 * n) → ℕ)
    (hdeg : ∀ v w : Fin (2 * n),
      (((S.filter (fun e => assign e = v)).image (fun e => e.erase v)).filter (fun p => w ∈ p)).card ≤
        degBound v) :
    Σ' P : TriplePartition n S, P.numGroups = ∑ v : Fin (2 * n), 2 * degBound v := by
  have hlink2 : ∀ v : Fin (2 * n),
      ∀ p ∈ (S.filter (fun e => assign e = v)).image (fun e => e.erase v), p.card = 2 := by
    intro v p hp
    rcases Finset.mem_image.mp hp with ⟨e, he, rfl⟩
    have heS : e ∈ S := (Finset.mem_filter.mp he).1
    have hve : v ∈ e := (Finset.mem_filter.mp he).2 ▸ hassign e heS
    rw [Finset.card_erase_of_mem hve, h3 e heS]
  let col := fun v => LinkTable.color
    ((S.filter (fun e => assign e = v)).image (fun e => e.erase v)) (degBound v)
  have hcol_ex := fun v => LinkTable.color_spec _ (degBound v) (hlink2 v) (hdeg v)
  have hcol_lt : ∀ v p, p ∈ (S.filter (fun e => assign e = v)).image (fun e => e.erase v) →
      col v p < 2 * degBound v :=
    fun v => (hcol_ex v).1
  have hcol_disj : ∀ v p₁, p₁ ∈ (S.filter (fun e => assign e = v)).image (fun e => e.erase v) →
      ∀ p₂, p₂ ∈ (S.filter (fun e => assign e = v)).image (fun e => e.erase v) →
      p₁ ≠ p₂ → col v p₁ = col v p₂ → Disjoint p₁ p₂ :=
    fun v => (hcol_ex v).2
  let Idx := Σ v : Fin (2 * n), Fin (2 * degBound v)
  let eIdx : Fin (∑ v : Fin (2 * n), 2 * degBound v) ≃ Idx := LinkTable.flatEnum degBound
  refine ⟨{
    numGroups := ∑ v : Fin (2 * n), 2 * degBound v
    group := fun g =>
      let vk := eIdx g
      S.filter (fun e => assign e = vk.1 ∧ col vk.1 (e.erase vk.1) = vk.2.val)
    vertex := fun g => (eIdx g).1
    group_sub := fun _ => Finset.filter_subset _ _
    group_matching := fun g e₁ h1 e₂ h2 => by
      set v := (eIdx g).1
      set k := (eIdx g).2
      have h1' := Finset.mem_filter.mp h1
      have h2' := Finset.mem_filter.mp h2
      have hv1 : v ∈ e₁ := by
        have h : assign e₁ = v := h1'.2.1
        exact h ▸ hassign e₁ h1'.1
      have hv2 : v ∈ e₂ := by
        have h : assign e₂ = v := h2'.2.1
        exact h ▸ hassign e₂ h2'.1
      refine ⟨hv1, hv2, fun hne => ?_⟩
      have hp1 : e₁.erase v ∈ (S.filter (fun e => assign e = v)).image (fun e => e.erase v) :=
        Finset.mem_image.mpr ⟨e₁, Finset.mem_filter.mpr ⟨h1'.1, h1'.2.1⟩, rfl⟩
      have hp2 : e₂.erase v ∈ (S.filter (fun e => assign e = v)).image (fun e => e.erase v) :=
        Finset.mem_image.mpr ⟨e₂, Finset.mem_filter.mpr ⟨h2'.1, h2'.2.1⟩, rfl⟩
      have hpne : e₁.erase v ≠ e₂.erase v := by
        intro heq
        apply hne
        rw [← Finset.insert_erase hv1, ← Finset.insert_erase hv2, heq]
      have hdisj := hcol_disj v _ hp1 _ hp2 hpne (h1'.2.2.trans h2'.2.2.symm)
      ext x
      simp only [Finset.mem_inter, Finset.mem_singleton]
      constructor
      · rintro ⟨hx1, hx2⟩
        by_contra hxv
        exact Finset.disjoint_left.mp hdisj (Finset.mem_erase.mpr ⟨hxv, hx1⟩)
          (Finset.mem_erase.mpr ⟨hxv, hx2⟩)
      · rintro rfl; exact ⟨hv1, hv2⟩
    covers := fun e he => by
      let v := assign e
      have he_img : e.erase v ∈ (S.filter (fun e' => assign e' = v)).image (fun e' => e'.erase v) :=
        Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨he, rfl⟩, rfl⟩
      let k : Fin (2 * degBound v) := ⟨col v (e.erase v), hcol_lt v _ he_img⟩
      let g₀ := eIdx.symm ⟨v, k⟩
      refine ⟨g₀, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨he, by dsimp only [g₀]; rw [Equiv.apply_symm_apply]; exact ⟨rfl, rfl⟩⟩
      · intro g hg
        have hg' := (Finset.mem_filter.mp hg).2
        apply eIdx.injective
        rw [Equiv.apply_symm_apply]
        have h1 : (eIdx g).1 = v := hg'.1.symm
        cases hpair : eIdx g with
        | mk v' k' =>
            have hv' : v' = v := by simpa [hpair] using h1
            have hk' : k'.val = col v' (e.erase v') := by
              have h2 := hg'.2.symm
              rw [hpair] at h2
              exact h2
            subst hv'
            congr 1
            exact Fin.ext hk'
  }, rfl⟩

/-- Pair-cap partition (`app_pool.tex:177–180`): any `S ⊆ triplesAt n i` with `pairCapOk S Δ`
    partitions into `4 * n * Δ` commuting vertex matchings. -/
def pairCapPartition {n : ℕ} (S : Finset (Finset (Fin (2 * n))))
    (h3 : ∀ e ∈ S, e.card = 3) (Δ : ℕ) (hcap : pairCapOk S Δ) :
    Σ' P : TriplePartition n S, P.numGroups = 4 * n * Δ := by
  classical
  by_cases hn0 : n = 0
  · subst hn0
    have hS0 : S = ∅ := by
      ext e; simp only [Finset.notMem_empty, iff_false]
      intro he; have hc := h3 e he; have hle := Finset.card_le_univ e
      simp only [Fintype.card_fin, mul_zero] at hle; omega
    refine ⟨{
      numGroups := 0
      group := Fin.elim0
      vertex := Fin.elim0
      group_sub := fun g => Fin.elim0 g
      group_matching := fun g => Fin.elim0 g
      covers := fun e he => by rw [hS0] at he; simp at he
    }, by simp⟩
  · have hn_pos : 0 < 2 * n := by omega
    let assign' : Finset (Fin (2 * n)) → Fin (2 * n) := fun e =>
      if h : e.Nonempty then e.min' h else ⟨0, hn_pos⟩
    have hassign' : ∀ e ∈ S, assign' e ∈ e := by
      intro e he
      have hne : e.Nonempty := Finset.card_pos.mp (by rw [h3 e he]; omega)
      simp only [assign', hne, ↓reduceDIte]
      exact Finset.min'_mem e hne
    have hdeg : ∀ v w : Fin (2 * n),
        (((S.filter (fun e => assign' e = v)).image (fun e => e.erase v)).filter (fun p => w ∈ p)).card ≤ Δ := by
      intro v w
      by_cases hwv : w = v
      · subst hwv
        have hemp : (((S.filter (fun e => assign' e = w)).image (fun e => e.erase w)).filter (fun p => w ∈ p)) = ∅ := by
          ext p; simp only [Finset.mem_filter, Finset.mem_image, Finset.notMem_empty, iff_false, not_and]
          rintro ⟨e, _, rfl⟩ hmem
          exact (Finset.mem_erase.mp hmem).1 rfl
        rw [hemp, Finset.card_empty]; exact Nat.zero_le _
      · have hcard_le :
            (((S.filter (fun e => assign' e = v)).image (fun e => e.erase v)).filter (fun p => w ∈ p)).card ≤
            (S.filter (fun e => v ∈ e ∧ w ∈ e)).card := by
          refine Finset.card_le_card_of_injOn (fun p => insert v p) ?_ ?_
          · intro p hp
            rcases Finset.mem_filter.mp hp with ⟨hpimg, hwp⟩
            rcases Finset.mem_image.mp hpimg with ⟨e, he, rfl⟩
            have heS : e ∈ S := (Finset.mem_filter.mp he).1
            have hve : v ∈ e := (Finset.mem_filter.mp he).2 ▸ hassign' e heS
            change insert v (e.erase v) ∈ S.filter (fun e => v ∈ e ∧ w ∈ e)
            rw [Finset.insert_erase hve]
            exact Finset.mem_filter.mpr ⟨heS, hve, (Finset.mem_erase.mp hwp).2⟩
          · intro p₁ hp₁ p₂ hp₂ heq
            have hv1 : v ∉ p₁ := by
              rcases Finset.mem_image.mp (Finset.mem_filter.mp hp₁).1 with ⟨e, _, rfl⟩
              exact Finset.notMem_erase v e
            have hv2 : v ∉ p₂ := by
              rcases Finset.mem_image.mp (Finset.mem_filter.mp hp₂).1 with ⟨e, _, rfl⟩
              exact Finset.notMem_erase v e
            have := congrArg (fun s => s.erase v) heq
            simpa [Finset.erase_insert hv1, Finset.erase_insert hv2] using this
        exact hcard_le.trans (hcap v w (Ne.symm hwv))
    obtain ⟨P, hP⟩ := assignVertexPartition S h3 assign' hassign' (fun _ => Δ) hdeg
    refine ⟨P, ?_⟩
    rw [hP, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring

/-- Marked-vertex partition (`app_pool.tex:238–239`): all triples in `S` touching at least one
    marked vertex `v ∈ M` partition into `4 * n * M.card` commuting vertex matchings. -/
def markedVertexPartition {n : ℕ} (M : Finset (Fin (2 * n)))
    (S : Finset (Finset (Fin (2 * n)))) (h3 : ∀ e ∈ S, e.card = 3)
    (hM : ∀ e ∈ S, (e ∩ M).Nonempty) :
    Σ' P : TriplePartition n S, P.numGroups = 4 * n * M.card := by
  classical
  by_cases hn0 : n = 0
  · subst hn0
    have hS0 : S = ∅ := by
      ext e; simp only [Finset.notMem_empty, iff_false]
      intro he; have hc := h3 e he; have hle := Finset.card_le_univ e
      simp only [Fintype.card_fin, mul_zero] at hle; omega
    refine ⟨{
      numGroups := 0
      group := Fin.elim0
      vertex := Fin.elim0
      group_sub := fun g => Fin.elim0 g
      group_matching := fun g => Fin.elim0 g
      covers := fun e he => by rw [hS0] at he; simp at he
    }, by simp⟩
  · have hn_pos : 0 < 2 * n := by omega
    let assign : Finset (Fin (2 * n)) → Fin (2 * n) := fun e =>
      if h : (e ∩ M).Nonempty then (e ∩ M).min' h else ⟨0, hn_pos⟩
    have hassign : ∀ e ∈ S, assign e ∈ e := by
      intro e he
      have hne := hM e he
      simp only [assign, hne, ↓reduceDIte]
      exact (Finset.mem_inter.mp (Finset.min'_mem _ hne)).1
    have hassignM : ∀ e ∈ S, assign e ∈ M := by
      intro e he
      have hne := hM e he
      simp only [assign, hne, ↓reduceDIte]
      exact (Finset.mem_inter.mp (Finset.min'_mem _ hne)).2
    let degBound : Fin (2 * n) → ℕ := fun v => if v ∈ M then 2 * n else 0
    have hdeg : ∀ v w : Fin (2 * n),
        (((S.filter (fun e => assign e = v)).image (fun e => e.erase v)).filter (fun p => w ∈ p)).card ≤
          degBound v := by
      intro v w
      by_cases hvM : v ∈ M
      · simp only [degBound, hvM, ↓reduceIte]
        by_cases hwv : w = v
        · subst hwv
          have hemp : (((S.filter (fun e => assign e = w)).image (fun e => e.erase w)).filter (fun p => w ∈ p)) = ∅ := by
            ext p; simp only [Finset.mem_filter, Finset.mem_image, Finset.notMem_empty, iff_false, not_and]
            rintro ⟨e, _, rfl⟩ hmem; exact (Finset.mem_erase.mp hmem).1 rfl
          rw [hemp, Finset.card_empty]; exact Nat.zero_le _
        · have hle :
              (((S.filter (fun e => assign e = v)).image (fun e => e.erase v)).filter (fun p => w ∈ p)).card ≤
              (Finset.univ : Finset (Fin (2 * n))).card := by
            refine Finset.card_le_card_of_injOn
              (fun p => if h : (p.erase w).Nonempty then (p.erase w).min' h else ⟨0, hn_pos⟩)
              (fun _ _ => Finset.mem_univ _) ?_
            intro p₁ hp₁ p₂ hp₂ heq
            rcases Finset.mem_filter.mp hp₁ with ⟨himg1, hw1⟩
            rcases Finset.mem_image.mp himg1 with ⟨e₁, he₁, rfl⟩
            rcases Finset.mem_filter.mp hp₂ with ⟨himg2, hw2⟩
            rcases Finset.mem_image.mp himg2 with ⟨e₂, he₂, rfl⟩
            have hc1 : (e₁.erase v).card = 2 := by
              rw [Finset.card_erase_of_mem ((Finset.mem_filter.mp he₁).2 ▸ hassign e₁ (Finset.mem_filter.mp he₁).1),
                h3 e₁ (Finset.mem_filter.mp he₁).1]
            have hc2 : (e₂.erase v).card = 2 := by
              rw [Finset.card_erase_of_mem ((Finset.mem_filter.mp he₂).2 ▸ hassign e₂ (Finset.mem_filter.mp he₂).1),
                h3 e₂ (Finset.mem_filter.mp he₂).1]
            have h1c : ((e₁.erase v).erase w).card = 1 := by rw [Finset.card_erase_of_mem hw1, hc1]
            have h2c : ((e₂.erase v).erase w).card = 1 := by rw [Finset.card_erase_of_mem hw2, hc2]
            rcases Finset.card_eq_one.mp h1c with ⟨z₁, hz₁⟩
            rcases Finset.card_eq_one.mp h2c with ⟨z₂, hz₂⟩
            have hne1 : ((e₁.erase v).erase w).Nonempty := by rw [hz₁]; simp
            have hne2 : ((e₂.erase v).erase w).Nonempty := by rw [hz₂]; simp
            simp only [hne1, hne2, ↓reduceDIte] at heq
            have hz1_eq : ((e₁.erase v).erase w).min' hne1 = z₁ :=
              Finset.mem_singleton.mp (hz₁.subset (Finset.min'_mem _ hne1))
            have hz2_eq : ((e₂.erase v).erase w).min' hne2 = z₂ :=
              Finset.mem_singleton.mp (hz₂.subset (Finset.min'_mem _ hne2))
            have hzeq : z₁ = z₂ := hz1_eq.symm.trans (heq.trans hz2_eq)
            rw [← Finset.insert_erase hw1, ← Finset.insert_erase hw2, hz₁, hz₂, hzeq]
          simpa using hle
      · simp only [degBound, hvM, ↓reduceIte]
        have hemp : S.filter (fun e => assign e = v) = ∅ := by
          ext e; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro he hav; exact hvM (hav ▸ hassignM e he)
        simp [hemp]
    obtain ⟨P, hP⟩ := assignVertexPartition S h3 assign hassign degBound hdeg
    refine ⟨P, ?_⟩
    rw [hP]
    have hsum : ∑ v : Fin (2 * n), 2 * degBound v = 4 * n * M.card := by
      simp only [degBound, mul_ite, mul_zero, Finset.sum_ite_mem, Finset.univ_inter,
        Finset.sum_const, smul_eq_mul]
      ring
    exact hsum

/-! ### 4.2 Witness Structure for Fixed-Index Single-Copy Pruning (`app_pool.tex:184–203`) -/

/-- Structural witness lemma (`app_pool.tex:184–203`):
    for `B = {e ∈ triplesAt n i | η/4 ≤ |z_{i, insert i e}|}`, `Hset = {e | η < |z|}`, and
    `m = ⌈16 / η^2⌉₊`, `B` has pair degree `≤ m`, a vertex cover `C` of size `≤ 3m`, and a
    witness set `W ⊆ Hset` of size `≤ 10 m^3` guaranteeing that any survivor family `S ⊆ B`
    containing `W` marks ONLY vertices inside `C` and captures every `e ∈ Hset` either directly
    or via a marked vertex. -/
lemma single_witness_structure {n : ℕ} (H : FermionicObjective n) (i : Fin (2 * n))
    (ρ : MState (QubitVec n)) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    let m : ℕ := Nat.ceil (16 / η ^ 2)
    let Bset : Finset (Finset (Fin (2 * n))) :=
      (triplesAt n i).filter (fun e => η / 4 ≤ |H.componentZ ρ i (insert i e)|)
    let Hset : Finset (Finset (Fin (2 * n))) :=
      (triplesAt n i).filter (fun e => η < |H.componentZ ρ i (insert i e)|)
    17 ≤ m ∧
    pairCapOk Bset m ∧
    ∃ (C : Finset (Fin (2 * n))) (W : Finset (Finset (Fin (2 * n)))),
      C.card ≤ 3 * m ∧
      W ⊆ Hset ∧
      W.card ≤ 10 * m ^ 3 ∧
      ∀ S : Finset (Finset (Fin (2 * n))), S ⊆ Bset → W ⊆ S →
        let M := Finset.univ.filter (fun v : Fin (2 * n) => 3 * m ^ 2 < (S.filter (fun e => v ∈ e)).card)
        M ⊆ C ∧ ∀ e ∈ Hset, e ∈ S ∨ ∃ v ∈ M, v ∈ e := by
  classical
  intro m Bset Hset
  have hm_ge17 : 17 ≤ m := by
    have hlt : (16 : ℝ) < 16 / η ^ 2 := by
      rw [lt_div_iff₀ (pow_pos hη0 2)]
      have hsq : η ^ 2 < 1 := by nlinarith
      linarith
    have h16 : (16 : ℝ) < (m : ℝ) := lt_of_lt_of_le hlt (Nat.le_ceil _)
    have : (16 : ℕ) < m := by exact_mod_cast h16
    omega
  -- (a) Pair degree in `Bset` is `≤ m` via anticommutation of triples sharing `{u, v}`
  have hBpair : pairCapOk Bset m := by
    intro u v huv
    let S_uv := Bset.filter (fun e => u ∈ e ∧ v ∈ e)
    let img_uv := S_uv.image (insert i)
    have hinj : Set.InjOn (insert i) (S_uv : Set (Finset (Fin (2 * n)))) := by
      intro e₁ h1 e₂ h2 heq
      have hi1 : i ∉ e₁ := (triplesAt_mem_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1).2
      have hi2 : i ∉ e₂ := (triplesAt_mem_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1).2
      have := congrArg (fun s => s.erase i) heq
      simpa [Finset.erase_insert hi1, Finset.erase_insert hi2] using this
    have hanti : ∀ T₁ ∈ img_uv, ∀ T₂ ∈ img_uv, T₁ ≠ T₂ →
        majoranaWord n T₁ * majoranaWord n T₂ = -(majoranaWord n T₂ * majoranaWord n T₁) := by
      intro T₁ h1 T₂ h2 hne
      rcases Finset.mem_image.mp h1 with ⟨e₁, he₁, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨e₂, he₂, rfl⟩
      have hene : e₁ ≠ e₂ := fun h => hne (by rw [h])
      have ht1 := triplesAt_mem_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp he₁).1).1
      have ht2 := triplesAt_mem_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp he₂).1).1
      have huv1 := (Finset.mem_filter.mp he₁).2
      have huv2 := (Finset.mem_filter.mp he₂).2
      have hsub : ({u, v} : Finset (Fin (2 * n))) ⊆ e₁ ∩ e₂ := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Finset.mem_inter.mpr ⟨huv1.1, huv2.1⟩
        · rw [Finset.mem_singleton.mp hx']; exact Finset.mem_inter.mpr ⟨huv1.2, huv2.2⟩
      have hcard_inter : (e₁ ∩ e₂).card = 2 := by
        have hge2 : 2 ≤ (e₁ ∩ e₂).card := (Finset.card_pair huv).symm.le.trans (Finset.card_le_card hsub)
        have hlt3 : (e₁ ∩ e₂).card < 3 := by
          by_contra hge3; push Not at hge3
          have h1e : e₁ ∩ e₂ = e₁ := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
          have h2e : e₁ ∩ e₂ = e₂ := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
          exact hene (h1e.symm.trans h2e)
        omega
      have hcard_ins : (insert i e₁ ∩ insert i e₂).card = 3 := by
        have heq_ins : insert i e₁ ∩ insert i e₂ = insert i (e₁ ∩ e₂) := by
          ext x; simp [Finset.mem_inter, Finset.mem_insert]; tauto
        rw [heq_ins, Finset.card_insert_of_notMem (fun h => ht1.2 (Finset.mem_inter.mp h).1), hcard_inter]
      refine majoranaWord_even_anticomm (Or.inl ?_) ?_
      · rw [Finset.card_insert_of_notMem ht1.2, ht1.1]; exact ⟨2, rfl⟩
      · rw [hcard_ins]; exact ⟨1, rfl⟩
    have hsum := H.componentZ_anticomm_sum_sq_le_one ρ i img_uv hanti
    have hlow : (S_uv.card : ℝ) * (η ^ 2 / 16) ≤ ∑ T ∈ img_uv, (H.componentZ ρ i T) ^ 2 := by
      rw [Finset.sum_image hinj]
      calc (S_uv.card : ℝ) * (η ^ 2 / 16) = ∑ _e ∈ S_uv, (η ^ 2 / 16) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ e ∈ S_uv, (H.componentZ ρ i (insert i e)) ^ 2 := by
              refine Finset.sum_le_sum fun e he => ?_
              have hge := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
              have hsq : (η / 4) ^ 2 ≤ |H.componentZ ρ i (insert i e)| ^ 2 :=
                pow_le_pow_left₀ (by positivity) hge 2
              rw [sq_abs] at hsq
              linarith
    have hle_r : (S_uv.card : ℝ) ≤ 16 / η ^ 2 := by
      rw [le_div_iff₀ (pow_pos hη0 2)]; linarith
    exact Nat.le_ceil _ |> fun hc => by
      have : (S_uv.card : ℝ) ≤ (m : ℝ) := hle_r.trans hc
      exact_mod_cast this
  -- (b) Any pairwise-disjoint subfamily `D ⊆ Bset` has `D.card ≤ m`
  have hBdisj_le : ∀ D : Finset (Finset (Fin (2 * n))), D ⊆ Bset →
      (∀ e₁ ∈ D, ∀ e₂ ∈ D, e₁ ≠ e₂ → Disjoint e₁ e₂) → D.card ≤ m := by
    intro D hDB hdisj
    let imgD := D.image (insert i)
    have hinj : Set.InjOn (insert i) (D : Set (Finset (Fin (2 * n)))) := by
      intro e₁ h1 e₂ h2 heq
      have hi1 : i ∉ e₁ := (triplesAt_mem_iff.mp (Finset.mem_filter.mp (hDB h1)).1).2
      have hi2 : i ∉ e₂ := (triplesAt_mem_iff.mp (Finset.mem_filter.mp (hDB h2)).1).2
      have := congrArg (fun s => s.erase i) heq
      simpa [Finset.erase_insert hi1, Finset.erase_insert hi2] using this
    have hanti : ∀ T₁ ∈ imgD, ∀ T₂ ∈ imgD, T₁ ≠ T₂ →
        majoranaWord n T₁ * majoranaWord n T₂ = -(majoranaWord n T₂ * majoranaWord n T₁) := by
      intro T₁ h1 T₂ h2 hne
      rcases Finset.mem_image.mp h1 with ⟨e₁, he₁, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨e₂, he₂, rfl⟩
      have hene : e₁ ≠ e₂ := fun h => hne (by rw [h])
      have ht1 := triplesAt_mem_iff.mp (Finset.mem_filter.mp (hDB he₁)).1
      have hinter : e₁ ∩ e₂ = ∅ := Finset.disjoint_iff_inter_eq_empty.mp (hdisj e₁ he₁ e₂ he₂ hene)
      have hcard_ins : (insert i e₁ ∩ insert i e₂).card = 1 := by
        have heq_ins : insert i e₁ ∩ insert i e₂ = insert i (e₁ ∩ e₂) := by
          ext x; simp [Finset.mem_inter, Finset.mem_insert]; tauto
        rw [heq_ins, hinter, Finset.card_insert_of_notMem (Finset.notMem_empty i), Finset.card_empty]
      refine majoranaWord_even_anticomm (Or.inl ?_) ?_
      · rw [Finset.card_insert_of_notMem ht1.2, ht1.1]; exact ⟨2, rfl⟩
      · rw [hcard_ins]; exact ⟨0, rfl⟩
    have hsum := H.componentZ_anticomm_sum_sq_le_one ρ i imgD hanti
    have hlow : (D.card : ℝ) * (η ^ 2 / 16) ≤ ∑ T ∈ imgD, (H.componentZ ρ i T) ^ 2 := by
      rw [Finset.sum_image hinj]
      calc (D.card : ℝ) * (η ^ 2 / 16) = ∑ _e ∈ D, (η ^ 2 / 16) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ e ∈ D, (H.componentZ ρ i (insert i e)) ^ 2 := by
              refine Finset.sum_le_sum fun e he => ?_
              have hge := (Finset.mem_filter.mp (hDB he)).2
              have hsq : (η / 4) ^ 2 ≤ |H.componentZ ρ i (insert i e)| ^ 2 :=
                pow_le_pow_left₀ (by positivity) hge 2
              rw [sq_abs] at hsq
              linarith
    have hle_r : (D.card : ℝ) ≤ (m : ℝ) := by
      have : (D.card : ℝ) ≤ 16 / η ^ 2 := by rw [le_div_iff₀ (pow_pos hη0 2)]; linarith
      exact this.trans (Nat.le_ceil _)
    exact_mod_cast hle_r
  -- (c) Maximal pairwise-disjoint `D ⊆ Bset` gives vertex cover `C = D.biUnion id` with `C.card ≤ 3m`
  let disjFams := Bset.powerset.filter (fun D => ∀ e₁ ∈ D, ∀ e₂ ∈ D, e₁ ≠ e₂ → Disjoint e₁ e₂)
  have hdisj_ne : disjFams.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simp⟩⟩
  obtain ⟨D, hDmem, hDmax⟩ := Finset.exists_max_image disjFams Finset.card hdisj_ne
  have hDB : D ⊆ Bset := Finset.mem_powerset.mp (Finset.mem_filter.mp hDmem).1
  have hDdisj : ∀ e₁ ∈ D, ∀ e₂ ∈ D, e₁ ≠ e₂ → Disjoint e₁ e₂ := (Finset.mem_filter.mp hDmem).2
  let C : Finset (Fin (2 * n)) := D.biUnion id
  have hC_card : C.card ≤ 3 * m := by
    have h1 : C.card ≤ ∑ e ∈ D, e.card := Finset.card_biUnion_le
    have h2 : ∑ e ∈ D, e.card = 3 * D.card := by
      have heq : ∑ e ∈ D, e.card = ∑ _e ∈ D, 3 :=
        Finset.sum_congr rfl fun e he => (triplesAt_mem_iff.mp (Finset.mem_filter.mp (hDB he)).1).1
      rw [heq, Finset.sum_const, smul_eq_mul]; ring
    have hDm := hBdisj_le D hDB hDdisj
    omega
  have hC_hits : ∀ e ∈ Bset, ∃ c ∈ C, c ∈ e := by
    intro e heB
    by_contra hno
    push Not at hno
    have hdisj_e : ∀ e' ∈ D, Disjoint e e' := by
      intro e' he'
      rw [Finset.disjoint_left]
      intro x hxe hxe'
      exact hno x (Finset.mem_biUnion.mpr ⟨e', he', hxe'⟩) hxe
    have he_notD : e ∉ D := by
      intro heD
      have h3e : e.card = 3 := (triplesAt_mem_iff.mp (Finset.mem_filter.mp heB).1).1
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < e.card)
      exact hno x (Finset.mem_biUnion.mpr ⟨e, heD, hx⟩) hx
    have hins_mem : insert e D ∈ disjFams := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset heB hDB), ?_⟩
      intro e₁ h1 e₂ h2 hne
      rcases Finset.mem_insert.mp h1 with rfl | h1'
      · rcases Finset.mem_insert.mp h2 with rfl | h2'
        · exact False.elim (hne rfl)
        · exact hdisj_e e₂ h2'
      · rcases Finset.mem_insert.mp h2 with rfl | h2'
        · exact (hdisj_e e₁ h1').symm
        · exact hDdisj e₁ h1' e₂ h2' hne
    have hle := hDmax (insert e D) hins_mem
    rw [Finset.card_insert_of_notMem he_notD] at hle
    omega
  -- (d) Any `v ∉ C` has degree `≤ 3 * m ^ 2` in `Bset`
  have houtC_deg : ∀ v : Fin (2 * n), v ∉ C → (Bset.filter (fun e => v ∈ e)).card ≤ 3 * m ^ 2 := by
    intro v hvC
    have hsub : Bset.filter (fun e => v ∈ e) ⊆ C.biUnion (fun c => Bset.filter (fun e => v ∈ e ∧ c ∈ e)) := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨heB, hve⟩
      rcases hC_hits e heB with ⟨c, hcC, hce⟩
      exact Finset.mem_biUnion.mpr ⟨c, hcC, Finset.mem_filter.mpr ⟨heB, hve, hce⟩⟩
    calc (Bset.filter (fun e => v ∈ e)).card
        ≤ (C.biUnion (fun c => Bset.filter (fun e => v ∈ e ∧ c ∈ e))).card := Finset.card_le_card hsub
      _ ≤ ∑ c ∈ C, (Bset.filter (fun e => v ∈ e ∧ c ∈ e)).card := Finset.card_biUnion_le
      _ ≤ ∑ _c ∈ C, m := Finset.sum_le_sum fun c hcC => hBpair v c (fun h => hvC (h ▸ hcC))
      _ = C.card * m := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (3 * m) * m := Nat.mul_le_mul_right m hC_card
      _ = 3 * m ^ 2 := by ring
  -- (e) Witness set `W ⊆ Hset`
  have hWc_ex : ∀ c : Fin (2 * n), ∃ Wc : Finset (Finset (Fin (2 * n))),
      Wc ⊆ Hset.filter (fun e => c ∈ e) ∧
      Wc.card = min (3 * m ^ 2 + 1) (Hset.filter (fun e => c ∈ e)).card := by
    intro c
    exact Finset.exists_subset_card_eq (Nat.min_le_right _ _)
  let Wc : Fin (2 * n) → Finset (Finset (Fin (2 * n))) := fun c => Classical.choose (hWc_ex c)
  have hWc_sub : ∀ c, Wc c ⊆ Hset.filter (fun e => c ∈ e) := fun c => (Classical.choose_spec (hWc_ex c)).1
  have hWc_card : ∀ c, (Wc c).card = min (3 * m ^ 2 + 1) (Hset.filter (fun e => c ∈ e)).card :=
    fun c => (Classical.choose_spec (hWc_ex c)).2
  let W : Finset (Finset (Fin (2 * n))) := C.biUnion Wc
  have hW_sub : W ⊆ Hset := by
    intro e he
    rcases Finset.mem_biUnion.mp he with ⟨c, _, hec⟩
    exact (Finset.mem_filter.mp (hWc_sub c hec)).1
  have hW_card : W.card ≤ 10 * m ^ 3 := by
    have h1 : W.card ≤ ∑ c ∈ C, (Wc c).card := Finset.card_biUnion_le
    have h2 : ∑ c ∈ C, (Wc c).card ≤ C.card * (3 * m ^ 2 + 1) := by
      calc ∑ c ∈ C, (Wc c).card ≤ ∑ _c ∈ C, (3 * m ^ 2 + 1) :=
            Finset.sum_le_sum fun c _ => (hWc_card c).le.trans (Nat.min_le_left _ _)
        _ = C.card * (3 * m ^ 2 + 1) := by rw [Finset.sum_const, smul_eq_mul]
    have h3 : C.card * (3 * m ^ 2 + 1) ≤ 3 * m * (3 * m ^ 2 + 1) := Nat.mul_le_mul_right _ hC_card
    have h4 : 3 * m * (3 * m ^ 2 + 1) ≤ 10 * m ^ 3 := by
      have hm2 : 3 ≤ m ^ 2 := by nlinarith
      nlinarith
    omega
  refine ⟨hm_ge17, hBpair, C, W, hC_card, hW_sub, hW_card, ?_⟩
  intro S hSB hWS M
  have hMC : M ⊆ C := by
    intro v hvM
    by_contra hvC
    have hlt := (Finset.mem_filter.mp hvM).2
    have hle : (S.filter (fun e => v ∈ e)).card ≤ (Bset.filter (fun e => v ∈ e)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ hSB)
    have hdeg := houtC_deg v hvC
    omega
  refine ⟨hMC, ?_⟩
  intro e heH
  have heB : e ∈ Bset := by
    rcases Finset.mem_filter.mp heH with ⟨het, hz⟩
    exact Finset.mem_filter.mpr ⟨het, by linarith⟩
  rcases hC_hits e heB with ⟨c, hcC, hce⟩
  by_cases heWc : e ∈ Wc c
  · exact Or.inl (hWS (Finset.mem_biUnion.mpr ⟨c, hcC, heWc⟩))
  · right
    refine ⟨c, ?_, hce⟩
    have hlt_all : (Wc c).card < (Hset.filter (fun e' => c ∈ e')).card := by
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hWc_sub c, ?_⟩)
      intro heq
      exact heWc (heq ▸ Finset.mem_filter.mpr ⟨heH, hce⟩)
    have hcard_eq : (Wc c).card = 3 * m ^ 2 + 1 := by
      have := hWc_card c
      omega
    have hWc_sub_S : Wc c ⊆ S.filter (fun e' => c ∈ e') := by
      intro e' he'
      exact Finset.mem_filter.mpr ⟨hWS (Finset.mem_biUnion.mpr ⟨c, hcC, he'⟩),
        (Finset.mem_filter.mp (hWc_sub c he')).2⟩
    have hleS := Finset.card_le_card hWc_sub_S
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ c, by omega⟩

/-! ### 4.3 Commuting-Partition Measurement & Multi-Round Pair-Cap Pruning Protocol -/

/-- Single-copy (`B = 1`) protocol measuring every commuting vertex-matching group of a
    `TriplePartition n S` with `shots` fresh copies per group (`shots > 0`), returning the
    empirical estimate `est : Finset (Fin (2 * n)) → ℝ` on `S` (`0` outside `S`). -/
def measurePartitionProtocol {n : ℕ} (H : FermionicObjective n)
    (i : Fin (2 * n)) (hi : 0 < H.commonWeight i)
    {S : Finset (Finset (Fin (2 * n)))} (hS : S ⊆ triplesAt n i)
    (P : TriplePartition n S) (shots : ℕ) (_hshots : 0 < shots) :
    AdaptiveBatchProtocol (QubitVec n) (Finset (Fin (2 * n)) → ℝ) 1 :=
  protocolMap
    (fun (grpEst : Fin P.numGroups → Finset (Fin (2 * n)) → ℝ) e =>
      if h : ∃ g : Fin P.numGroups, e ∈ P.group g then
        grpEst (Classical.choose h) e
      else 0)
    (protocolSeqFin fun g : Fin P.numGroups =>
      let G := P.group g
      let eG : Fin G.card ≃ G := (Fintype.equivFinOfCardEq (Fintype.card_coe G)).symm
      let L : Fin G.card → Finset (Fin (2 * n)) := fun r => insert i (eG r).1
      protocolMap
        (fun outcomes e =>
          if hm : e ∈ G then
            (shots : ℝ)⁻¹ * ∑ t : Fin shots, shiftedGroupSample H i L (eG.symm ⟨e, hm⟩) (outcomes t)
          else 0)
        (protocolSeqSteps (B := 1) 1 le_rfl (T := shots)
          (fun _ => Fintype.card (H.ι × (Fin G.card → Bool)))
          (fun _ => card_shiftedGroup_pos H i hi)
          (fun _ => shiftedGroupPOVM H i hi L (P.group_comm hS g))))

lemma measurePartitionProtocol_copies_le {n : ℕ} (H : FermionicObjective n)
    (i : Fin (2 * n)) (hi : 0 < H.commonWeight i)
    {S : Finset (Finset (Fin (2 * n)))} (hS : S ⊆ triplesAt n i)
    (P : TriplePartition n S) (shots : ℕ) (hshots : 0 < shots) :
    ∀ t : AdaptiveBatchProtocol.Transcript (measurePartitionProtocol H i hi hS P shots hshots),
      AdaptiveBatchProtocol.transcriptCopies t ≤ P.numGroups * shots := by
  intro t
  unfold measurePartitionProtocol
  have h1 := transcriptCopies_map_le _ _ (transcriptCopies_seqFin_le _ (fun _ => shots) (fun g =>
    transcriptCopies_map_le _ _ (fun t' => by
      have h := transcriptCopies_seqSteps_le (B := 1) 1 le_rfl (T := shots) _ _ _ t'
      simpa using h))) t
  simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using h1

/-- Joint independence across distinct groups of `measurePartitionProtocol`:
    if `F ⊆ S` is a set of triples lying in pairwise distinct groups of `P`, then the probability
    that EVERY `e ∈ F` deviates by `≥ τ` from `H.componentZ ρ i (insert i e)` is at most
    `(2 * exp (-shots * τ^2 / 2)) ^ F.card`! -/
lemma measurePartitionProtocol_joint_dev_le {n : ℕ} (H : FermionicObjective n)
    (i : Fin (2 * n)) (hi : 0 < H.commonWeight i)
    {S : Finset (Finset (Fin (2 * n)))} (hS : S ⊆ triplesAt n i)
    (P : TriplePartition n S) (shots : ℕ) (hshots : 0 < shots)
    (ρ : MState (QubitVec n)) (F : Finset (Finset (Fin (2 * n)))) (hFS : F ⊆ S)
    (hdist : ∀ e₁ ∈ F, ∀ e₂ ∈ F, e₁ ≠ e₂ →
      ∀ g₁ g₂, e₁ ∈ P.group g₁ → e₂ ∈ P.group g₂ → g₁ ≠ g₂)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    probEvent (AdaptiveBatchProtocol.transcriptLaw
        (measurePartitionProtocol H i hi hS P shots hshots) (AdaptiveBatchProtocol.iidSupply ρ))
      (fun t => ∀ e ∈ F, τ ≤ |(AdaptiveBatchProtocol.transcriptOut t) e - H.componentZ ρ i (insert i e)|) ≤
      (2 * Real.exp (-(shots : ℝ) * τ ^ 2 / 2)) ^ F.card := by
  classical
  by_cases hFe : F = ∅
  · subst hFe; simp [probEvent_le_one]
  · obtain ⟨e₀, he₀F⟩ := Finset.nonempty_iff_ne_empty.mpr hFe
    obtain ⟨g₀, _, _⟩ := P.covers e₀ (hFS he₀F)
    let gMap : Finset (Fin (2 * n)) → Fin P.numGroups := fun e =>
      if h : ∃ g : Fin P.numGroups, e ∈ P.group g then Classical.choose h else g₀
    have hgMap_mem : ∀ e ∈ F, e ∈ P.group (gMap e) := by
      intro e heF
      obtain ⟨g, hg, _⟩ := P.covers e (hFS heF)
      have hex : ∃ g' : Fin P.numGroups, e ∈ P.group g' := ⟨g, hg⟩
      simp only [gMap, hex, ↓reduceDIte]
      exact Classical.choose_spec hex
    have hgMap_inj : Set.InjOn gMap (F : Set (Finset (Fin (2 * n)))) := by
      intro e₁ h1 e₂ h2 heq
      by_contra hne
      exact hdist e₁ h1 e₂ h2 hne (gMap e₁) (gMap e₂) (hgMap_mem e₁ h1) (hgMap_mem e₂ h2) heq
    let Gset : Finset (Fin P.numGroups) := F.image gMap
    have hGset_card : Gset.card = F.card := Finset.card_image_of_injOn hgMap_inj
    -- Inverse lookup on `Gset`: for `g ∈ Gset`, pick the unique `e ∈ F` with `gMap e = g`
    let eOfG : Fin P.numGroups → Finset (Fin (2 * n)) := fun g =>
      if h : ∃ e ∈ F, gMap e = g then Classical.choose h else e₀
    have heOfG_spec : ∀ g ∈ Gset, eOfG g ∈ F ∧ gMap (eOfG g) = g := by
      intro g hg
      rcases Finset.mem_image.mp hg with ⟨e, heF, rfl⟩
      have hex : ∃ e' ∈ F, gMap e' = gMap e := ⟨e, heF, rfl⟩
      simp only [eOfG, hex, ↓reduceDIte]
      exact Classical.choose_spec hex
    unfold measurePartitionProtocol
    let Pgrp : Fin P.numGroups → AdaptiveBatchProtocol (QubitVec n) (Finset (Fin (2 * n)) → ℝ) 1 :=
      fun g =>
        let G := P.group g
        let eG : Fin G.card ≃ G := (Fintype.equivFinOfCardEq (Fintype.card_coe G)).symm
        let L : Fin G.card → Finset (Fin (2 * n)) := fun r => insert i (eG r).1
        protocolMap
          (fun outcomes e =>
            if hm : e ∈ G then
              (shots : ℝ)⁻¹ * ∑ t : Fin shots, shiftedGroupSample H i L (eG.symm ⟨e, hm⟩) (outcomes t)
            else 0)
          (protocolSeqSteps (B := 1) 1 le_rfl (T := shots)
            (fun _ => Fintype.card (H.ι × (Fin G.card → Bool)))
            (fun _ => card_shiftedGroup_pos H i hi)
            (fun _ => shiftedGroupPOVM H i hi L (P.group_comm hS g)))
    rw [probEvent_protocolMap (E := fun est : Finset (Fin (2 * n)) → ℝ =>
        ∀ e ∈ F, τ ≤ |est e - H.componentZ ρ i (insert i e)|)]
    have hev_eq : probEvent (AdaptiveBatchProtocol.transcriptLaw (protocolSeqFin Pgrp) (AdaptiveBatchProtocol.iidSupply ρ))
        (fun t => ∀ e ∈ F, τ ≤ |(if h : ∃ g, e ∈ P.group g then (AdaptiveBatchProtocol.transcriptOut t) (Classical.choose h) e else 0) -
          H.componentZ ρ i (insert i e)|) =
        probEvent (AdaptiveBatchProtocol.transcriptLaw (protocolSeqFin Pgrp) (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => ∀ g ∈ Gset, τ ≤ |((AdaptiveBatchProtocol.transcriptOut t) g) (eOfG g) -
            H.componentZ ρ i (insert i (eOfG g))|) := by
      congr 1; funext t; apply propext
      constructor
      · intro h g hg
        rcases heOfG_spec g hg with ⟨heF, hge⟩
        have h1 := h (eOfG g) heF
        obtain ⟨g', hg', _⟩ := P.covers (eOfG g) (hFS heF)
        have hex : ∃ g'' : Fin P.numGroups, eOfG g ∈ P.group g'' := ⟨g', hg'⟩
        simp only [hex, ↓reduceDIte] at h1
        have hch : Classical.choose hex = g := by
          have := hge; simp only [gMap, hex, ↓reduceDIte] at this; exact this
        rwa [hch] at h1
      · intro h e heF
        have hgM : gMap e ∈ Gset := Finset.mem_image_of_mem gMap heF
        have h1 := h (gMap e) hgM
        rcases heOfG_spec (gMap e) hgM with ⟨he'F, hge'⟩
        have heq_e : eOfG (gMap e) = e := hgMap_inj he'F heF hge'
        rw [heq_e] at h1
        obtain ⟨g', hg', _⟩ := P.covers e (hFS heF)
        have hex : ∃ g'' : Fin P.numGroups, e ∈ P.group g'' := ⟨g', hg'⟩
        simp only [hex, ↓reduceDIte]
        have hch : Classical.choose hex = gMap e := by simp only [gMap, hex, ↓reduceDIte]
        rwa [hch]
    rw [hev_eq]
    rw [probEvent_seqFin_forall_subset (E := fun g (est : Finset (Fin (2 * n)) → ℝ) =>
        τ ≤ |est (eOfG g) - H.componentZ ρ i (insert i (eOfG g))|)]
    have hper : ∀ g ∈ Gset,
        probEvent (AdaptiveBatchProtocol.transcriptLaw (Pgrp g) (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => τ ≤ |(AdaptiveBatchProtocol.transcriptOut t) (eOfG g) -
            H.componentZ ρ i (insert i (eOfG g))|) ≤
          2 * Real.exp (-(shots : ℝ) * τ ^ 2 / 2) := by
      intro g hg
      rcases heOfG_spec g hg with ⟨heF, hge⟩
      have hmem : eOfG g ∈ P.group g := by
        have h := hgMap_mem (eOfG g) heF
        rwa [hge] at h
      let G := P.group g
      let eG : Fin G.card ≃ G := (Fintype.equivFinOfCardEq (Fintype.card_coe G)).symm
      let L : Fin G.card → Finset (Fin (2 * n)) := fun r => insert i (eG r).1
      rw [probEvent_protocolMap (E := fun est : Finset (Fin (2 * n)) → ℝ =>
          τ ≤ |est (eOfG g) - H.componentZ ρ i (insert i (eOfG g))|)]
      simp only [hmem, ↓reduceDIte]
      rw [probEvent_protocolSeqSteps (E := fun outcomes : Fin shots → Fin (Fintype.card (H.ι × (Fin G.card → Bool))) =>
          τ ≤ |(shots : ℝ)⁻¹ * ∑ t : Fin shots, shiftedGroupSample H i L (eG.symm ⟨eOfG g, hmem⟩) (outcomes t) -
            H.componentZ ρ i (insert i (eOfG g))|)]
      have hLeq : L (eG.symm ⟨eOfG g, hmem⟩) = insert i (eOfG g) := by simp [L]
      have hh := hoeffding_subset_avg
        (fun _ : Fin shots => (shiftedGroupPOVM H i hi L (P.group_comm hS g)).measure (ρ ⊗ᴹ^ 1))
        (fun _ y => shiftedGroupSample H i L (eG.symm ⟨eOfG g, hmem⟩) y)
        Finset.univ (by simpa using hshots)
        (fun _ _ y => shiftedGroupSample_bounds H i L (eG.symm ⟨eOfG g, hmem⟩) y)
        (μ := H.componentZ ρ i (insert i (eOfG g)))
        (fun _ _ => by rw [shiftedGroupPOVM_expect, hLeq])
        (τ := τ) hτ
      rw [Finset.card_univ, Fintype.card_fin] at hh
      exact hh
    calc ∏ g ∈ Gset, _
        ≤ ∏ _g ∈ Gset, (2 * Real.exp (-(shots : ℝ) * τ ^ 2 / 2)) :=
          finset_prod_le_prod_nonneg (fun g _ => probEvent_nonneg _ _) hper
      _ = (2 * Real.exp (-(shots : ℝ) * τ ^ 2 / 2)) ^ Gset.card := by
          rw [Finset.prod_const]
      _ = (2 * Real.exp (-(shots : ℝ) * τ ^ 2 / 2)) ^ F.card := by rw [hGset_card]

/-- Single pruning step (`app_pool.tex:205–213`):
    if `S ⊆ triplesAt n i` satisfies `pairCapOk S Δ`, partition `S` into `4 * n * Δ` commuting
    groups, measure each with `shots` fresh single copies, and keep `{e ∈ S | η/2 < |est e|}`;
    otherwise abort and return `(∅, true)`. -/
def pruneStepProtocol {n : ℕ} (H : FermionicObjective n)
    (i : Fin (2 * n)) (hi : 0 < H.commonWeight i)
    (S : Finset (Finset (Fin (2 * n)))) (Δ shots : ℕ) (hshots : 0 < shots) (η : ℝ) :
    AdaptiveBatchProtocol (QubitVec n) (Finset (Finset (Fin (2 * n))) × Bool) 1 :=
  if h : S ⊆ triplesAt n i ∧ pairCapOk S Δ then
    let P := (pairCapPartition S (fun _e he => (triplesAt_mem_iff.mp (h.1 he)).1) Δ h.2).1
    protocolMap (fun est => (S.filter (fun e => η / 2 < |est e|), false))
      (measurePartitionProtocol H i hi h.1 P shots hshots)
  else
    .halt (∅, true)

lemma pruneStepProtocol_copies_le {n : ℕ} (H : FermionicObjective n)
    (i : Fin (2 * n)) (hi : 0 < H.commonWeight i)
    (S : Finset (Finset (Fin (2 * n)))) (Δ shots : ℕ) (hshots : 0 < shots) (η : ℝ) :
    ∀ t : AdaptiveBatchProtocol.Transcript (pruneStepProtocol H i hi S Δ shots hshots η),
      AdaptiveBatchProtocol.transcriptCopies t ≤ 4 * n * Δ * shots := by
  unfold pruneStepProtocol
  refine transcriptCopies_dite_le _ _ ?_ (fun _ _ => Nat.zero_le _)
  intro h t
  have h1 := transcriptCopies_map_le _ _ (measurePartitionProtocol_copies_le H i hi h.1 _ shots hshots) t
  have hnum := (pairCapPartition S (fun e he => (triplesAt_mem_iff.mp (h.1 he)).1) Δ h.2).2
  simpa [hnum] using h1

lemma pruneStepProtocol_subset_out {n : ℕ} (H : FermionicObjective n)
    (i : Fin (2 * n)) (hi : 0 < H.commonWeight i)
    (S : Finset (Finset (Fin (2 * n)))) (Δ shots : ℕ) (hshots : 0 < shots) (η : ℝ)
    (ρ : MState (QubitVec n)) :
    probEvent (AdaptiveBatchProtocol.transcriptLaw (pruneStepProtocol H i hi S Δ shots hshots η)
        (AdaptiveBatchProtocol.iidSupply ρ))
      (fun t => ¬ ((AdaptiveBatchProtocol.transcriptOut t).1 ⊆ S)) = 0 := by
  unfold pruneStepProtocol
  by_cases h : S ⊆ triplesAt n i ∧ pairCapOk S Δ
  · rw [probEvent_dite_pos h (E := fun p : Finset (Finset (Fin (2 * n))) × Bool => ¬ (p.1 ⊆ S))]
    rw [probEvent_protocolMap (E := fun p : Finset (Finset (Fin (2 * n))) × Bool => ¬ (p.1 ⊆ S))]
    simp [probEvent, Finset.filter_subset]
  · rw [probEvent_dite_neg h (E := fun p : Finset (Finset (Fin (2 * n))) × Bool => ¬ (p.1 ⊆ S))]
    rw [probEvent_halt (E := fun p : Finset (Finset (Fin (2 * n))) × Bool => ¬ (p.1 ⊆ S))]
    simp

/-- Conditional false-tuple survival in one pruning step:
    for ANY nonempty `F` of false triples (`|z_e| < η/4`) either of size `1` or all sharing a
    common pair `{u, w}` (`u ≠ w`), `Pr(F ⊆ S_next) ≤ (if F ⊆ S then 1 else 0) * (2 exp(-shots (η/4)^2 / 2))^|F|`. -/
lemma pruneStepProtocol_joint_false_le {n : ℕ} (H : FermionicObjective n)
    (i : Fin (2 * n)) (hi : 0 < H.commonWeight i)
    (S : Finset (Finset (Fin (2 * n)))) (Δ shots : ℕ) (hshots : 0 < shots)
    {η : ℝ} (hη0 : 0 < η) (ρ : MState (QubitVec n))
    (F : Finset (Finset (Fin (2 * n)))) (hFne : F.Nonempty)
    (hFfalse : ∀ e ∈ F, |H.componentZ ρ i (insert i e)| < η / 4)
    (hFsep : F.card = 1 ∨ ∃ u w : Fin (2 * n), u ≠ w ∧ ∀ e ∈ F, u ∈ e ∧ w ∈ e) :
    probEvent (AdaptiveBatchProtocol.transcriptLaw (pruneStepProtocol H i hi S Δ shots hshots η)
        (AdaptiveBatchProtocol.iidSupply ρ))
      (fun t => F ⊆ (AdaptiveBatchProtocol.transcriptOut t).1) ≤
      (if F ⊆ S then (1 : ℝ) else 0) * (2 * Real.exp (-(shots : ℝ) * (η / 4) ^ 2 / 2)) ^ F.card := by
  unfold pruneStepProtocol
  by_cases hcap : S ⊆ triplesAt n i ∧ pairCapOk S Δ
  · rw [probEvent_dite_pos hcap (E := fun p : Finset (Finset (Fin (2 * n))) × Bool => F ⊆ p.1)]
    rw [probEvent_protocolMap (E := fun p : Finset (Finset (Fin (2 * n))) × Bool => F ⊆ p.1)]
    let P := (pairCapPartition S (fun e he => (triplesAt_mem_iff.mp (hcap.1 he)).1) Δ hcap.2).1
    by_cases hFS : F ⊆ S
    · simp only [hFS, ↓reduceIte, one_mul]
      have hdist : ∀ e₁ ∈ F, ∀ e₂ ∈ F, e₁ ≠ e₂ →
          ∀ g₁ g₂, e₁ ∈ P.group g₁ → e₂ ∈ P.group g₂ → g₁ ≠ g₂ := by
        intro e₁ h1 e₂ h2 hne g₁ g₂ hg1 hg2
        rcases hFsep with h1c | ⟨u, w, huw, huv⟩
        · rcases Finset.card_eq_one.mp h1c with ⟨e₀, he₀⟩
          rw [he₀] at h1 h2
          exact False.elim (hne ((Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm))
        · exact P.pair_sep hne huw (huv e₁ h1).1 (huv e₁ h1).2 (huv e₂ h2).1 (huv e₂ h2).2 hg1 hg2
      have hmono : probEvent (AdaptiveBatchProtocol.transcriptLaw
            (measurePartitionProtocol H i hi hcap.1 P shots hshots) (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => F ⊆ S.filter (fun e => η / 2 < |(AdaptiveBatchProtocol.transcriptOut t) e|)) ≤
          probEvent (AdaptiveBatchProtocol.transcriptLaw
            (measurePartitionProtocol H i hi hcap.1 P shots hshots) (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => ∀ e ∈ F, η / 4 ≤ |(AdaptiveBatchProtocol.transcriptOut t) e - H.componentZ ρ i (insert i e)|) := by
        apply probEvent_mono
        intro t ht e heF
        have hkeep : η / 2 < |(AdaptiveBatchProtocol.transcriptOut t) e| := (Finset.mem_filter.mp (ht heF)).2
        have hfz := hFfalse e heF
        have htri := abs_sub_abs_le_abs_sub ((AdaptiveBatchProtocol.transcriptOut t) e) (H.componentZ ρ i (insert i e))
        linarith only [hkeep, hfz, htri]
      exact hmono.trans (measurePartitionProtocol_joint_dev_le H i hi hcap.1 P shots hshots ρ F hFS hdist
        (τ := η / 4) (div_nonneg hη0.le (by norm_num)))
    · simp only [hFS, ↓reduceIte, zero_mul]
      have hzero : probEvent (AdaptiveBatchProtocol.transcriptLaw
            (measurePartitionProtocol H i hi hcap.1 P shots hshots) (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => F ⊆ S.filter (fun e => η / 2 < |(AdaptiveBatchProtocol.transcriptOut t) e|)) = 0 := by
        have hff : ∀ t : AdaptiveBatchProtocol.Transcript (measurePartitionProtocol H i hi hcap.1 P shots hshots),
            ¬ (F ⊆ S.filter (fun e => η / 2 < |(AdaptiveBatchProtocol.transcriptOut t) e|)) :=
          fun t h => hFS (h.trans (Finset.filter_subset _ _))
        simp [probEvent, hff]
      exact hzero.le
  · rw [probEvent_dite_neg hcap (E := fun p : Finset (Finset (Fin (2 * n))) × Bool => F ⊆ p.1)]
    rw [probEvent_halt (E := fun p : Finset (Finset (Fin (2 * n))) × Bool => F ⊆ p.1)]
    have hnot : ¬ (F ⊆ ∅) := fun h => by rcases hFne with ⟨e, he⟩; exact Finset.notMem_empty e (h he)
    simp only [hnot, ↓reduceIte]
    exact mul_nonneg (by split_ifs <;> norm_num) (pow_nonneg (mul_nonneg zero_le_two (Real.exp_pos _).le) F.card)

/-- Witness retention in one non-aborting pruning step:
    if `e ∈ S` and `|z_e| > η`, then `Pr(not aborted ∧ e ∉ S_next) ≤ 2 exp(-shots * (η/4)^2 / 2)`. -/
lemma pruneStepProtocol_witness_drop_le {n : ℕ} (H : FermionicObjective n)
    (i : Fin (2 * n)) (hi : 0 < H.commonWeight i)
    (S : Finset (Finset (Fin (2 * n)))) (Δ shots : ℕ) (hshots : 0 < shots)
    {η : ℝ} (hη0 : 0 < η) (ρ : MState (QubitVec n))
    {e : Finset (Fin (2 * n))} (heS : e ∈ S) (hHz : η < |H.componentZ ρ i (insert i e)|) :
    probEvent (AdaptiveBatchProtocol.transcriptLaw (pruneStepProtocol H i hi S Δ shots hshots η)
        (AdaptiveBatchProtocol.iidSupply ρ))
      (fun t => (AdaptiveBatchProtocol.transcriptOut t).2 = false ∧ e ∉ (AdaptiveBatchProtocol.transcriptOut t).1) ≤
      2 * Real.exp (-(shots : ℝ) * (η / 4) ^ 2 / 2) := by
  unfold pruneStepProtocol
  by_cases hcap : S ⊆ triplesAt n i ∧ pairCapOk S Δ
  · rw [probEvent_dite_pos hcap (E := fun p : Finset (Finset (Fin (2 * n))) × Bool => p.2 = false ∧ e ∉ p.1)]
    rw [probEvent_protocolMap (E := fun p : Finset (Finset (Fin (2 * n))) × Bool => p.2 = false ∧ e ∉ p.1)]
    let P := (pairCapPartition S (fun e' he' => (triplesAt_mem_iff.mp (hcap.1 he')).1) Δ hcap.2).1
    have hmono : probEvent (AdaptiveBatchProtocol.transcriptLaw
          (measurePartitionProtocol H i hi hcap.1 P shots hshots) (AdaptiveBatchProtocol.iidSupply ρ))
        (fun t => false = false ∧ e ∉ S.filter (fun e' => η / 2 < |(AdaptiveBatchProtocol.transcriptOut t) e'|)) ≤
        probEvent (AdaptiveBatchProtocol.transcriptLaw
          (measurePartitionProtocol H i hi hcap.1 P shots hshots) (AdaptiveBatchProtocol.iidSupply ρ))
        (fun t => ∀ e' ∈ ({e} : Finset _), η / 4 ≤ |(AdaptiveBatchProtocol.transcriptOut t) e' - H.componentZ ρ i (insert i e')|) := by
      apply probEvent_mono
      intro t ht e' he'
      rw [Finset.mem_singleton.mp he']
      have hnot : ¬ (η / 2 < |(AdaptiveBatchProtocol.transcriptOut t) e|) := fun hlt =>
        ht.2 (Finset.mem_filter.mpr ⟨heS, hlt⟩)
      have hle : |(AdaptiveBatchProtocol.transcriptOut t) e| ≤ η / 2 := not_lt.mp hnot
      have htri := abs_sub_abs_le_abs_sub (H.componentZ ρ i (insert i e)) ((AdaptiveBatchProtocol.transcriptOut t) e)
      rw [abs_sub_comm] at htri
      linarith only [hle, hHz, htri, hη0]
    have hj := measurePartitionProtocol_joint_dev_le H i hi hcap.1 P shots hshots ρ {e}
      (Finset.singleton_subset_iff.mpr heS)
      (fun e₁ h1 e₂ h2 hne => False.elim (hne ((Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm)))
      (τ := η / 4) (div_nonneg hη0.le (by norm_num))
    simpa only [Finset.card_singleton, pow_one] using hmono.trans hj
  · rw [probEvent_dite_neg hcap (E := fun p : Finset (Finset (Fin (2 * n))) × Bool => p.2 = false ∧ e ∉ p.1)]
    rw [probEvent_halt (E := fun p : Finset (Finset (Fin (2 * n))) × Bool => p.2 = false ∧ e ∉ p.1)]
    simp only [Bool.true_eq_false, false_and, ↓reduceIte]
    exact mul_nonneg zero_le_two (Real.exp_pos _).le

/-- Multi-round adaptive pair-cap pruning protocol (`app_pool.tex:204–235`):
    starts with `(triplesAt n i, false)` and runs `r` adaptive rounds with pair caps `Δ 0, ..., Δ (r-1)`
    and fresh per-group shot counts `shots 0, ..., shots (r-1)`. -/
def pruneRoundsProtocol {n : ℕ} (H : FermionicObjective n)
    (i : Fin (2 * n)) (hi : 0 < H.commonWeight i)
    (Δ shots : ℕ → ℕ) (hshots : ∀ s, 0 < shots s) (η : ℝ) :
    ℕ → AdaptiveBatchProtocol (QubitVec n) (Finset (Finset (Fin (2 * n))) × Bool) 1
  | 0 => .halt (triplesAt n i, false)
  | r + 1 =>
      protocolBind (pruneRoundsProtocol H i hi Δ shots hshots η r) fun state =>
        if state.2 then .halt (∅, true)
        else pruneStepProtocol H i hi state.1 (Δ r) (shots r) (hshots r) η

lemma pruneRoundsProtocol_copies_le {n : ℕ} (H : FermionicObjective n)
    (i : Fin (2 * n)) (hi : 0 < H.commonWeight i)
    (Δ shots : ℕ → ℕ) (hshots : ∀ s, 0 < shots s) (η : ℝ) :
    ∀ (r : ℕ) (t : AdaptiveBatchProtocol.Transcript (pruneRoundsProtocol H i hi Δ shots hshots η r)),
      AdaptiveBatchProtocol.transcriptCopies t ≤ ∑ s ∈ Finset.range r, 4 * n * Δ s * shots s
  | 0, t => by
      change AdaptiveBatchProtocol.transcriptCopies (P := .halt _) t ≤ _
      simp [AdaptiveBatchProtocol.transcriptCopies]
  | r + 1, t => by
      rw [Finset.sum_range_succ]
      exact transcriptCopies_bind_le' (pruneRoundsProtocol H i hi Δ shots hshots η r)
        (fun state => if state.2 then .halt (∅, true)
          else pruneStepProtocol H i hi state.1 (Δ r) (shots r) (hshots r) η)
        (pruneRoundsProtocol_copies_le H i hi Δ shots hshots η r)
        (fun state => by
          rcases state with ⟨S, _ | _⟩
          · exact pruneStepProtocol_copies_le H i hi S (Δ r) (shots r) (hshots r) η
          · intro _; exact Nat.zero_le _) t

/-- Every round preserves `state.1 ⊆ triplesAt n i`. -/
lemma pruneRoundsProtocol_sub_triplesAt {n : ℕ} (H : FermionicObjective n)
    (i : Fin (2 * n)) (hi : 0 < H.commonWeight i)
    (Δ shots : ℕ → ℕ) (hshots : ∀ s, 0 < shots s) (η : ℝ) (ρ : MState (QubitVec n)) :
    ∀ r : ℕ,
      probEvent (AdaptiveBatchProtocol.transcriptLaw (pruneRoundsProtocol H i hi Δ shots hshots η r)
          (AdaptiveBatchProtocol.iidSupply ρ))
        (fun t => ¬ ((AdaptiveBatchProtocol.transcriptOut t).1 ⊆ triplesAt n i)) = 0
  | 0 => by
      rw [probEvent_protocol_eq (show pruneRoundsProtocol H i hi Δ shots hshots η 0 = .halt (triplesAt n i, false) from rfl) _
            (fun p : Finset (Finset (Fin (2 * n))) × Bool => ¬ (p.1 ⊆ triplesAt n i)),
          probEvent_halt (E := fun p : Finset (Finset (Fin (2 * n))) × Bool => ¬ (p.1 ⊆ triplesAt n i))]
      simp
  | r + 1 => by
      rw [probEvent_protocol_eq
            (show pruneRoundsProtocol H i hi Δ shots hshots η (r + 1) =
              protocolBind (pruneRoundsProtocol H i hi Δ shots hshots η r) fun state =>
                if state.2 then .halt (∅, true)
                else pruneStepProtocol H i hi state.1 (Δ r) (shots r) (hshots r) η from rfl)
            _ (fun p : Finset (Finset (Fin (2 * n))) × Bool => ¬ (p.1 ⊆ triplesAt n i)),
          probEvent_protocolBind (E := fun p : Finset (Finset (Fin (2 * n))) × Bool => ¬ (p.1 ⊆ triplesAt n i))]
      have hle : probExpect (AdaptiveBatchProtocol.transcriptLaw (pruneRoundsProtocol H i hi Δ shots hshots η r)
            (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t₁ => probEvent (AdaptiveBatchProtocol.transcriptLaw
            (if (AdaptiveBatchProtocol.transcriptOut t₁).2 then .halt (∅, true)
             else pruneStepProtocol H i hi (AdaptiveBatchProtocol.transcriptOut t₁).1 (Δ r) (shots r) (hshots r) η)
            (AdaptiveBatchProtocol.iidSupply ρ))
            (fun t₂ => ¬ ((AdaptiveBatchProtocol.transcriptOut t₂).1 ⊆ triplesAt n i))) ≤
          probExpect (AdaptiveBatchProtocol.transcriptLaw (pruneRoundsProtocol H i hi Δ shots hshots η r)
            (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t₁ => if ¬ ((AdaptiveBatchProtocol.transcriptOut t₁).1 ⊆ triplesAt n i) then (1 : ℝ) else 0) := by
        apply probExpect_mono
        intro t₁
        by_cases hsub : (AdaptiveBatchProtocol.transcriptOut t₁).1 ⊆ triplesAt n i
        · simp only [hsub, not_true_eq_false, ↓reduceIte]
          by_cases hab : (AdaptiveBatchProtocol.transcriptOut t₁).2 = true
          · rw [probEvent_ite_pos hab (E := fun p : Finset (Finset (Fin (2 * n))) × Bool => ¬ (p.1 ⊆ triplesAt n i)),
                probEvent_halt (E := fun p : Finset (Finset (Fin (2 * n))) × Bool => ¬ (p.1 ⊆ triplesAt n i))]
            simp
          · rw [probEvent_ite_neg hab (E := fun p : Finset (Finset (Fin (2 * n))) × Bool => ¬ (p.1 ⊆ triplesAt n i))]
            have h0 := pruneStepProtocol_subset_out H i hi (AdaptiveBatchProtocol.transcriptOut t₁).1
              (Δ r) (shots r) (hshots r) η ρ
            have hmono := probEvent_mono
              (AdaptiveBatchProtocol.transcriptLaw
                (pruneStepProtocol H i hi (AdaptiveBatchProtocol.transcriptOut t₁).1 (Δ r) (shots r) (hshots r) η)
                (AdaptiveBatchProtocol.iidSupply ρ))
              (E := fun t₂ => ¬ ((AdaptiveBatchProtocol.transcriptOut t₂).1 ⊆ triplesAt n i))
              (F := fun t₂ => ¬ ((AdaptiveBatchProtocol.transcriptOut t₂).1 ⊆ (AdaptiveBatchProtocol.transcriptOut t₁).1))
              (fun t₂ ht₂ hsub₂ => ht₂ (hsub₂.trans hsub))
            exact hmono.trans h0.le
        · simp only [hsub, not_false_eq_true, ↓reduceIte]
          exact probEvent_le_one _ _
      have h0 := pruneRoundsProtocol_sub_triplesAt H i hi Δ shots hshots η ρ r
      rw [probEvent_eq_expect] at h0
      exact le_antisymm (hle.trans h0.le) (probExpect_nonneg _ fun _ => probEvent_nonneg _ _)

/-- Iterated-conditioning product bound on false triples surviving `r` rounds (`app_pool.tex:222–227`). -/
lemma pruneRoundsProtocol_joint_false_le {n : ℕ} (H : FermionicObjective n)
    (i : Fin (2 * n)) (hi : 0 < H.commonWeight i)
    (Δ shots : ℕ → ℕ) (hshots : ∀ s, 0 < shots s)
    {η : ℝ} (hη0 : 0 < η) (ρ : MState (QubitVec n))
    (F : Finset (Finset (Fin (2 * n)))) (hFne : F.Nonempty)
    (hFfalse : ∀ e ∈ F, |H.componentZ ρ i (insert i e)| < η / 4)
    (hFsep : F.card = 1 ∨ ∃ u w : Fin (2 * n), u ≠ w ∧ ∀ e ∈ F, u ∈ e ∧ w ∈ e) :
    ∀ r : ℕ,
      probEvent (AdaptiveBatchProtocol.transcriptLaw (pruneRoundsProtocol H i hi Δ shots hshots η r)
          (AdaptiveBatchProtocol.iidSupply ρ))
        (fun t => F ⊆ (AdaptiveBatchProtocol.transcriptOut t).1) ≤
        ∏ s ∈ Finset.range r, (2 * Real.exp (-(shots s : ℝ) * (η / 4) ^ 2 / 2)) ^ F.card
  | 0 => by
      simp only [Finset.range_zero, Finset.prod_empty]
      exact probEvent_le_one _ _
  | r + 1 => by
      rw [Finset.prod_range_succ]
      rw [probEvent_protocol_eq
            (show pruneRoundsProtocol H i hi Δ shots hshots η (r + 1) =
              protocolBind (pruneRoundsProtocol H i hi Δ shots hshots η r) fun state =>
                if state.2 then .halt (∅, true)
                else pruneStepProtocol H i hi state.1 (Δ r) (shots r) (hshots r) η from rfl)
            _ (fun p : Finset (Finset (Fin (2 * n))) × Bool => F ⊆ p.1),
          probEvent_protocolBind (E := fun p : Finset (Finset (Fin (2 * n))) × Bool => F ⊆ p.1)]
      set p_r := (2 * Real.exp (-(shots r : ℝ) * (η / 4) ^ 2 / 2)) ^ F.card
      have hp_r_nn : 0 ≤ p_r := pow_nonneg (mul_nonneg zero_le_two (Real.exp_pos _).le) F.card
      have hstep : ∀ t₁ : AdaptiveBatchProtocol.Transcript (pruneRoundsProtocol H i hi Δ shots hshots η r),
          probEvent (AdaptiveBatchProtocol.transcriptLaw
            (if (AdaptiveBatchProtocol.transcriptOut t₁).2 then .halt (∅, true)
             else pruneStepProtocol H i hi (AdaptiveBatchProtocol.transcriptOut t₁).1 (Δ r) (shots r) (hshots r) η)
            (AdaptiveBatchProtocol.iidSupply ρ))
            (fun t₂ => F ⊆ (AdaptiveBatchProtocol.transcriptOut t₂).1) ≤
            (if F ⊆ (AdaptiveBatchProtocol.transcriptOut t₁).1 then (1 : ℝ) else 0) * p_r := by
        intro t₁
        by_cases hab : (AdaptiveBatchProtocol.transcriptOut t₁).2 = true
        · rw [probEvent_ite_pos hab (E := fun p : Finset (Finset (Fin (2 * n))) × Bool => F ⊆ p.1),
              probEvent_halt (E := fun p : Finset (Finset (Fin (2 * n))) × Bool => F ⊆ p.1)]
          have hnot : ¬ (F ⊆ ∅) := fun h => by rcases hFne with ⟨e, he⟩; exact Finset.notMem_empty e (h he)
          simp only [hnot, ↓reduceIte]
          exact mul_nonneg (by split_ifs <;> norm_num) hp_r_nn
        · rw [probEvent_ite_neg hab (E := fun p : Finset (Finset (Fin (2 * n))) × Bool => F ⊆ p.1)]
          exact pruneStepProtocol_joint_false_le H i hi (AdaptiveBatchProtocol.transcriptOut t₁).1
            (Δ r) (shots r) (hshots r) hη0 ρ F hFne hFfalse hFsep
      have h1 := probExpect_mono (AdaptiveBatchProtocol.transcriptLaw (pruneRoundsProtocol H i hi Δ shots hshots η r)
          (AdaptiveBatchProtocol.iidSupply ρ)) hstep
      have h2 : probExpect (AdaptiveBatchProtocol.transcriptLaw (pruneRoundsProtocol H i hi Δ shots hshots η r)
            (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t₁ => (if F ⊆ (AdaptiveBatchProtocol.transcriptOut t₁).1 then (1 : ℝ) else 0) * p_r) =
          probEvent (AdaptiveBatchProtocol.transcriptLaw (pruneRoundsProtocol H i hi Δ shots hshots η r)
            (AdaptiveBatchProtocol.iidSupply ρ))
            (fun t₁ => F ⊆ (AdaptiveBatchProtocol.transcriptOut t₁).1) * p_r := by
        rw [probEvent_eq_expect]
        simp_rw [mul_comm _ p_r]
        rw [probExpect_smul]
      rw [h2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right
        (pruneRoundsProtocol_joint_false_le H i hi Δ shots hshots hη0 ρ F hFne hFfalse hFsep r) hp_r_nn)

/-- Witness drop probability across `r` rounds (on non-aborted transcripts). -/
lemma pruneRoundsProtocol_witness_drop_le {n : ℕ} (H : FermionicObjective n)
    (i : Fin (2 * n)) (hi : 0 < H.commonWeight i)
    (Δ shots : ℕ → ℕ) (hshots : ∀ s, 0 < shots s)
    {η : ℝ} (hη0 : 0 < η) (ρ : MState (QubitVec n))
    {e : Finset (Fin (2 * n))} (heT : e ∈ triplesAt n i) (hHz : η < |H.componentZ ρ i (insert i e)|) :
    ∀ r : ℕ,
      probEvent (AdaptiveBatchProtocol.transcriptLaw (pruneRoundsProtocol H i hi Δ shots hshots η r)
          (AdaptiveBatchProtocol.iidSupply ρ))
        (fun t => (AdaptiveBatchProtocol.transcriptOut t).2 = false ∧ e ∉ (AdaptiveBatchProtocol.transcriptOut t).1) ≤
        ∑ s ∈ Finset.range r, 2 * Real.exp (-(shots s : ℝ) * (η / 4) ^ 2 / 2)
  | 0 => by
      rw [probEvent_protocol_eq (show pruneRoundsProtocol H i hi Δ shots hshots η 0 = .halt (triplesAt n i, false) from rfl) _
            (fun p : Finset (Finset (Fin (2 * n))) × Bool => p.2 = false ∧ e ∉ p.1),
          probEvent_halt (E := fun p : Finset (Finset (Fin (2 * n))) × Bool => p.2 = false ∧ e ∉ p.1)]
      simp [heT]
  | r + 1 => by
      rw [Finset.sum_range_succ]
      rw [probEvent_protocol_eq
            (show pruneRoundsProtocol H i hi Δ shots hshots η (r + 1) =
              protocolBind (pruneRoundsProtocol H i hi Δ shots hshots η r) fun state =>
                if state.2 then .halt (∅, true)
                else pruneStepProtocol H i hi state.1 (Δ r) (shots r) (hshots r) η from rfl)
            _ (fun p : Finset (Finset (Fin (2 * n))) × Bool => p.2 = false ∧ e ∉ p.1),
          probEvent_protocolBind (E := fun p : Finset (Finset (Fin (2 * n))) × Bool => p.2 = false ∧ e ∉ p.1)]
      set p_r := 2 * Real.exp (-(shots r : ℝ) * (η / 4) ^ 2 / 2)
      have hp_r_nn : 0 ≤ p_r := mul_nonneg zero_le_two (Real.exp_pos _).le
      have hstep : ∀ t₁ : AdaptiveBatchProtocol.Transcript (pruneRoundsProtocol H i hi Δ shots hshots η r),
          probEvent (AdaptiveBatchProtocol.transcriptLaw
            (if (AdaptiveBatchProtocol.transcriptOut t₁).2 then .halt (∅, true)
             else pruneStepProtocol H i hi (AdaptiveBatchProtocol.transcriptOut t₁).1 (Δ r) (shots r) (hshots r) η)
            (AdaptiveBatchProtocol.iidSupply ρ))
            (fun t₂ => (AdaptiveBatchProtocol.transcriptOut t₂).2 = false ∧ e ∉ (AdaptiveBatchProtocol.transcriptOut t₂).1) ≤
            (if (AdaptiveBatchProtocol.transcriptOut t₁).2 = false ∧ e ∉ (AdaptiveBatchProtocol.transcriptOut t₁).1
             then (1 : ℝ) else 0) + p_r := by
        intro t₁
        by_cases hab : (AdaptiveBatchProtocol.transcriptOut t₁).2 = true
        · rw [probEvent_ite_pos hab (E := fun p : Finset (Finset (Fin (2 * n))) × Bool => p.2 = false ∧ e ∉ p.1),
              probEvent_halt (E := fun p : Finset (Finset (Fin (2 * n))) × Bool => p.2 = false ∧ e ∉ p.1)]
          simp only [hab, Bool.true_eq_false, false_and, ↓reduceIte, zero_add]
          exact hp_r_nn
        · rw [probEvent_ite_neg hab (E := fun p : Finset (Finset (Fin (2 * n))) × Bool => p.2 = false ∧ e ∉ p.1)]
          have hfalse : (AdaptiveBatchProtocol.transcriptOut t₁).2 = false := Bool.eq_false_iff.mpr hab
          by_cases he1 : e ∈ (AdaptiveBatchProtocol.transcriptOut t₁).1
          · simp only [hfalse, he1, not_true_eq_false, and_false, ↓reduceIte, zero_add]
            exact pruneStepProtocol_witness_drop_le H i hi (AdaptiveBatchProtocol.transcriptOut t₁).1
              (Δ r) (shots r) (hshots r) hη0 ρ he1 hHz
          · simp only [hfalse, he1, not_false_eq_true, and_self, ↓reduceIte]
            linarith only [probEvent_le_one (AdaptiveBatchProtocol.transcriptLaw
              (pruneStepProtocol H i hi (AdaptiveBatchProtocol.transcriptOut t₁).1 (Δ r) (shots r) (hshots r) η)
              (AdaptiveBatchProtocol.iidSupply ρ))
              (fun t₂ => (AdaptiveBatchProtocol.transcriptOut t₂).2 = false ∧ e ∉ (AdaptiveBatchProtocol.transcriptOut t₂).1),
              hp_r_nn]
      have h1 := probExpect_mono (AdaptiveBatchProtocol.transcriptLaw (pruneRoundsProtocol H i hi Δ shots hshots η r)
          (AdaptiveBatchProtocol.iidSupply ρ)) hstep
      rw [probExpect_add, probExpect_const, ← probEvent_eq_expect] at h1
      linarith only [h1, pruneRoundsProtocol_witness_drop_le H i hi Δ shots hshots hη0 ρ heT hHz r]

/-- Abort probability across `r` rounds: bounded by the sum over rounds `0 ≤ s < r` of the
    probability that `state_s` fails `pairCapOk _ (Δ s)`. -/
lemma pruneRoundsProtocol_abort_le {n : ℕ} (H : FermionicObjective n)
    (i : Fin (2 * n)) (hi : 0 < H.commonWeight i)
    (Δ shots : ℕ → ℕ) (hshots : ∀ s, 0 < shots s) (η : ℝ) (ρ : MState (QubitVec n)) :
    ∀ r : ℕ,
      probEvent (AdaptiveBatchProtocol.transcriptLaw (pruneRoundsProtocol H i hi Δ shots hshots η r)
          (AdaptiveBatchProtocol.iidSupply ρ))
        (fun t => (AdaptiveBatchProtocol.transcriptOut t).2 = true) ≤
        ∑ s ∈ Finset.range r,
          probEvent (AdaptiveBatchProtocol.transcriptLaw (pruneRoundsProtocol H i hi Δ shots hshots η s)
              (AdaptiveBatchProtocol.iidSupply ρ))
            (fun t => (AdaptiveBatchProtocol.transcriptOut t).2 = false ∧
              ¬ pairCapOk (AdaptiveBatchProtocol.transcriptOut t).1 (Δ s))
  | 0 => by
      rw [probEvent_protocol_eq (show pruneRoundsProtocol H i hi Δ shots hshots η 0 = .halt (triplesAt n i, false) from rfl) _
            (fun p : Finset (Finset (Fin (2 * n))) × Bool => p.2 = true),
          probEvent_halt (E := fun p : Finset (Finset (Fin (2 * n))) × Bool => p.2 = true)]
      simp
  | r + 1 => by
      rw [Finset.sum_range_succ]
      rw [probEvent_protocol_eq
            (show pruneRoundsProtocol H i hi Δ shots hshots η (r + 1) =
              protocolBind (pruneRoundsProtocol H i hi Δ shots hshots η r) fun state =>
                if state.2 then .halt (∅, true)
                else pruneStepProtocol H i hi state.1 (Δ r) (shots r) (hshots r) η from rfl)
            _ (fun p : Finset (Finset (Fin (2 * n))) × Bool => p.2 = true),
          probEvent_protocolBind (E := fun p : Finset (Finset (Fin (2 * n))) × Bool => p.2 = true)]
      have hstep : ∀ t₁ : AdaptiveBatchProtocol.Transcript (pruneRoundsProtocol H i hi Δ shots hshots η r),
          probEvent (AdaptiveBatchProtocol.transcriptLaw
            (if (AdaptiveBatchProtocol.transcriptOut t₁).2 then .halt (∅, true)
             else pruneStepProtocol H i hi (AdaptiveBatchProtocol.transcriptOut t₁).1 (Δ r) (shots r) (hshots r) η)
            (AdaptiveBatchProtocol.iidSupply ρ))
            (fun t₂ => (AdaptiveBatchProtocol.transcriptOut t₂).2 = true) ≤
            (if (AdaptiveBatchProtocol.transcriptOut t₁).2 = true then (1 : ℝ) else 0) +
            (if (AdaptiveBatchProtocol.transcriptOut t₁).2 = false ∧
              ¬ pairCapOk (AdaptiveBatchProtocol.transcriptOut t₁).1 (Δ r) then (1 : ℝ) else 0) +
            (if ¬ ((AdaptiveBatchProtocol.transcriptOut t₁).1 ⊆ triplesAt n i) then (1 : ℝ) else 0) := by
        intro t₁
        by_cases hab : (AdaptiveBatchProtocol.transcriptOut t₁).2 = true
        · rw [probEvent_ite_pos hab (E := fun p : Finset (Finset (Fin (2 * n))) × Bool => p.2 = true),
              probEvent_halt (E := fun p : Finset (Finset (Fin (2 * n))) × Bool => p.2 = true)]
          simp only [hab, ↓reduceIte, Bool.true_eq_false, false_and, add_zero]
          split_ifs <;> norm_num
        · rw [probEvent_ite_neg hab (E := fun p : Finset (Finset (Fin (2 * n))) × Bool => p.2 = true)]
          have hfalse : (AdaptiveBatchProtocol.transcriptOut t₁).2 = false := Bool.eq_false_iff.mpr hab
          unfold pruneStepProtocol
          by_cases hcap : (AdaptiveBatchProtocol.transcriptOut t₁).1 ⊆ triplesAt n i ∧
              pairCapOk (AdaptiveBatchProtocol.transcriptOut t₁).1 (Δ r)
          · rw [probEvent_dite_pos hcap (E := fun p : Finset (Finset (Fin (2 * n))) × Bool => p.2 = true)]
            rw [probEvent_protocolMap (E := fun p : Finset (Finset (Fin (2 * n))) × Bool => p.2 = true)]
            simp only [Bool.false_eq_true, probEvent, Finset.filter_false, Finset.sum_empty]
            split_ifs <;> norm_num
          · rw [probEvent_dite_neg hcap (E := fun p : Finset (Finset (Fin (2 * n))) × Bool => p.2 = true),
                probEvent_halt (E := fun p : Finset (Finset (Fin (2 * n))) × Bool => p.2 = true)]
            simp only [hab, ↓reduceIte]
            by_cases hsub : (AdaptiveBatchProtocol.transcriptOut t₁).1 ⊆ triplesAt n i
            · have hnotp : ¬ pairCapOk (AdaptiveBatchProtocol.transcriptOut t₁).1 (Δ r) := fun hp => hcap ⟨hsub, hp⟩
              simp [hsub, hnotp]
            · simp [hsub]
              split_ifs <;> norm_num
      have h1 := probExpect_mono (AdaptiveBatchProtocol.transcriptLaw (pruneRoundsProtocol H i hi Δ shots hshots η r)
          (AdaptiveBatchProtocol.iidSupply ρ)) hstep
      rw [probExpect_add, probExpect_add, ← probEvent_eq_expect, ← probEvent_eq_expect, ← probEvent_eq_expect] at h1
      have hsub0 := pruneRoundsProtocol_sub_triplesAt H i hi Δ shots hshots η ρ r
      rw [hsub0, add_zero] at h1
      linarith only [h1, pruneRoundsProtocol_abort_le H i hi Δ shots hshots η ρ r]

/-- Single-copy (`B = 1`) singleton estimation protocol measuring all `T ∈ singletonsAt n i` with
    `shots` fresh copies per singleton. -/
def measureSingletonsProtocol {n : ℕ} (H : FermionicObjective n)
    (i : Fin (2 * n)) (hi : 0 < H.commonWeight i) (shots : ℕ) (_hshots : 0 < shots) :
    AdaptiveBatchProtocol (QubitVec n) (Finset (Fin (2 * n)) → ℝ) 1 :=
  let Ssing := singletonsAt n i
  let eSing : Fin Ssing.card ≃ Ssing := (Fintype.equivFinOfCardEq (Fintype.card_coe Ssing)).symm
  protocolMap
    (fun (v : Fin Ssing.card → ℝ) T =>
      if h : T ∈ Ssing then v (eSing.symm ⟨T, h⟩) else 0)
    (protocolSeqFin fun idx : Fin Ssing.card =>
      protocolMap
        (fun outs => (shots : ℝ)⁻¹ * ∑ t : Fin shots,
          shiftedGroupSample H i (fun _ : Fin 1 => (eSing idx).1) 0 (outs t))
        (protocolSeqSteps (B := 1) 1 le_rfl (T := shots)
          (fun _ => Fintype.card (H.ι × (Fin 1 → Bool)))
          (fun _ => card_shiftedGroup_pos H i hi)
          (fun _ => shiftedGroupPOVM H i hi (fun _ : Fin 1 => (eSing idx).1) (fun _ _ => rfl))))

lemma measureSingletonsProtocol_copies_le {n : ℕ} (H : FermionicObjective n)
    (i : Fin (2 * n)) (hi : 0 < H.commonWeight i) (shots : ℕ) (hshots : 0 < shots) :
    ∀ t : AdaptiveBatchProtocol.Transcript (measureSingletonsProtocol H i hi shots hshots),
      AdaptiveBatchProtocol.transcriptCopies t ≤ 2 * n * shots := by
  intro t
  have h1 := transcriptCopies_map_le _ _ (transcriptCopies_seqFin_le _ (fun _ => shots) (fun idx =>
    transcriptCopies_map_le _ _ (fun t' => by
      have h := transcriptCopies_seqSteps_le (B := 1) 1 le_rfl (T := shots) _ _ _ t'
      simpa using h))) t
  have hsum : ∑ _idx : Fin (singletonsAt n i).card, shots = (singletonsAt n i).card * shots := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [hsum] at h1
  exact h1.trans (Nat.mul_le_mul_right shots (card_singletonsAt_le n i))

lemma measureSingletonsProtocol_fail_le {n : ℕ} (H : FermionicObjective n)
    (i : Fin (2 * n)) (hi : 0 < H.commonWeight i) (shots : ℕ) (hshots : 0 < shots)
    (ρ : MState (QubitVec n)) {η : ℝ} (hη0 : 0 ≤ η) :
    probEvent (AdaptiveBatchProtocol.transcriptLaw (measureSingletonsProtocol H i hi shots hshots)
        (AdaptiveBatchProtocol.iidSupply ρ))
      (fun t => ∃ T ∈ singletonsAt n i, η < |(AdaptiveBatchProtocol.transcriptOut t) T - H.componentZ ρ i T|) ≤
      (2 * (n : ℝ)) * (2 * Real.exp (-(shots : ℝ) * η ^ 2 / 2)) := by
  refine (probEvent_biUnion_le _ (singletonsAt n i) _).trans ?_
  have hper : ∀ T ∈ singletonsAt n i,
      probEvent (AdaptiveBatchProtocol.transcriptLaw (measureSingletonsProtocol H i hi shots hshots)
          (AdaptiveBatchProtocol.iidSupply ρ))
        (fun t => η < |(AdaptiveBatchProtocol.transcriptOut t) T - H.componentZ ρ i T|) ≤
        2 * Real.exp (-(shots : ℝ) * η ^ 2 / 2) := by
    intro T hT
    unfold measureSingletonsProtocol
    dsimp only
    let eSing : Fin (singletonsAt n i).card ≃ singletonsAt n i :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe (singletonsAt n i))).symm
    rw [probEvent_protocolMap (E := fun est : Finset (Fin (2 * n)) → ℝ => η < |est T - H.componentZ ρ i T|)]
    simp only [hT, ↓reduceDIte]
    rw [probEvent_seqFin_coord (E := fun x : ℝ => η < |x - H.componentZ ρ i T|),
      probEvent_protocolMap (E := fun x : ℝ => η < |x - H.componentZ ρ i T|)]
    set T' := ((Fintype.equivFinOfCardEq (Fintype.card_coe (singletonsAt n i))).symm (eSing.symm ⟨T, hT⟩)).1
    have hT' : T' = T := congrArg Subtype.val (Equiv.apply_symm_apply eSing ⟨T, hT⟩)
    rw [probEvent_protocolSeqSteps (E := fun outs : Fin shots → Fin (Fintype.card (H.ι × (Fin 1 → Bool))) =>
        η < |(shots : ℝ)⁻¹ * ∑ t : Fin shots, shiftedGroupSample H i (fun _ : Fin 1 => T') 0 (outs t) -
          H.componentZ ρ i T|)]
    have hmono := probEvent_mono (probProdPi (fun _ : Fin shots =>
        (shiftedGroupPOVM H i hi (fun _ : Fin 1 => T') (fun _ _ => rfl)).measure (ρ ⊗ᴹ^ 1)))
      (E := fun outs => η < |(shots : ℝ)⁻¹ * ∑ t : Fin shots,
        shiftedGroupSample H i (fun _ : Fin 1 => T') 0 (outs t) - H.componentZ ρ i T|)
      (F := fun outs => η ≤ |(shots : ℝ)⁻¹ * ∑ t : Fin shots,
        shiftedGroupSample H i (fun _ : Fin 1 => T') 0 (outs t) - H.componentZ ρ i T|)
      (fun _ h => h.le)
    refine hmono.trans ?_
    have hh := hoeffding_subset_avg
      (fun _ : Fin shots => (shiftedGroupPOVM H i hi (fun _ : Fin 1 => T') (fun _ _ => rfl)).measure (ρ ⊗ᴹ^ 1))
      (fun _ y => shiftedGroupSample H i (fun _ : Fin 1 => T') 0 y)
      Finset.univ (by simpa using hshots)
      (fun _ _ y => shiftedGroupSample_bounds H i (fun _ : Fin 1 => T') 0 y)
      (μ := H.componentZ ρ i T)
      (fun _ _ => by rw [shiftedGroupPOVM_expect, hT'])
      (τ := η) hη0
    simpa [Finset.card_univ, Fintype.card_fin] using hh
  calc ∑ T ∈ singletonsAt n i, _ ≤ ∑ _T ∈ singletonsAt n i, (2 * Real.exp (-(shots : ℝ) * η ^ 2 / 2)) :=
        Finset.sum_le_sum hper
    _ = ((singletonsAt n i).card : ℝ) * (2 * Real.exp (-(shots : ℝ) * η ^ 2 / 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (n : ℝ)) * (2 * Real.exp (-(shots : ℝ) * η ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast card_singletonsAt_le n i)
          (mul_nonneg zero_le_two (Real.exp_pos _).le)

/-- Single-copy (`B = 1`) recovery stage (`app_pool.tex:236–243`):
    given survivors `S` with `S ⊆ triplesAt n i`, `pairCapOk S m`, and `M.card ≤ 3 * m`,
    remeasures all `S` (`4 * n * m` groups) and all triples in `triplesAt n i` touching `M`
    (`≤ 12 * n * m` groups) with `sRec` fresh copies per group, returning fresh estimates on
    `S ∪ {triples touching M}` and `0` elsewhere. -/
def recoveryTriplesProtocol {n : ℕ} (H : FermionicObjective n)
    (i : Fin (2 * n)) (hi : 0 < H.commonWeight i)
    (S : Finset (Finset (Fin (2 * n)))) (m sRec : ℕ) (hsRec : 0 < sRec) :
    AdaptiveBatchProtocol (QubitVec n) (Finset (Fin (2 * n)) → ℝ) 1 :=
  let M : Finset (Fin (2 * n)) :=
    Finset.univ.filter (fun v : Fin (2 * n) => 3 * m ^ 2 < (S.filter (fun e => v ∈ e)).card)
  if h : S ⊆ triplesAt n i ∧ pairCapOk S m ∧ M.card ≤ 3 * m then
    let P1 := (pairCapPartition S (fun _e he => (triplesAt_mem_iff.mp (h.1 he)).1) m h.2.1).1
    let Sm := (triplesAt n i).filter (fun e => (e ∩ M).Nonempty)
    have hSm_sub : Sm ⊆ triplesAt n i := Finset.filter_subset _ _
    let P2 := (markedVertexPartition M Sm (fun _e he => (triplesAt_mem_iff.mp (hSm_sub he)).1)
      (fun _e he => (Finset.mem_filter.mp he).2)).1
    protocolBind (measurePartitionProtocol H i hi h.1 P1 sRec hsRec) fun est1 =>
      protocolMap
        (fun est2 T =>
          let e := T.erase i
          if T = insert i e then
            if e ∈ S then est1 e
            else if e ∈ Sm then est2 e
            else 0
          else 0)
        (measurePartitionProtocol H i hi hSm_sub P2 sRec hsRec)
  else
    .halt (fun _ => 0)

lemma recoveryTriplesProtocol_copies_le {n : ℕ} (H : FermionicObjective n)
    (i : Fin (2 * n)) (hi : 0 < H.commonWeight i)
    (S : Finset (Finset (Fin (2 * n)))) (m sRec : ℕ) (hsRec : 0 < sRec) :
    ∀ t : AdaptiveBatchProtocol.Transcript (recoveryTriplesProtocol H i hi S m sRec hsRec),
      AdaptiveBatchProtocol.transcriptCopies t ≤ 16 * n * m * sRec := by
  unfold recoveryTriplesProtocol
  dsimp only
  refine transcriptCopies_dite_le _ _ ?_ (fun _ _ => Nat.zero_le _)
  intro h t
  have h1 := transcriptCopies_bind_le'
    (measurePartitionProtocol H i hi h.1 _ sRec hsRec)
    (fun est1 => protocolMap _ (measurePartitionProtocol H i hi (Finset.filter_subset _ _) _ sRec hsRec))
    (N₁ := 4 * n * m * sRec) (N₂ := 12 * n * m * sRec)
    (fun t₁ => by
      have hc := measurePartitionProtocol_copies_le H i hi h.1 _ sRec hsRec t₁
      have hn := (pairCapPartition S (fun e he => (triplesAt_mem_iff.mp (h.1 he)).1) m h.2.1).2
      simpa [hn] using hc)
    (fun _ t₂ => by
      let M := Finset.univ.filter (fun v : Fin (2 * n) => 3 * m ^ 2 < (S.filter (fun e => v ∈ e)).card)
      let Sm := (triplesAt n i).filter (fun e => (e ∩ M).Nonempty)
      have hSm_sub : Sm ⊆ triplesAt n i := Finset.filter_subset _ _
      have hc := transcriptCopies_map_le _ _
        (measurePartitionProtocol_copies_le H i hi hSm_sub
          (markedVertexPartition M Sm (fun e he => (triplesAt_mem_iff.mp (hSm_sub he)).1)
            (fun e he => (Finset.mem_filter.mp he).2)).1 sRec hsRec) t₂
      have hn := (markedVertexPartition M Sm (fun e he => (triplesAt_mem_iff.mp (hSm_sub he)).1)
        (fun e he => (Finset.mem_filter.mp he).2)).2
      have hMle := h.2.2
      rw [hn] at hc
      calc AdaptiveBatchProtocol.transcriptCopies t₂
          ≤ 4 * n * M.card * sRec := hc
        _ ≤ 4 * n * (3 * m) * sRec := Nat.mul_le_mul_right sRec (Nat.mul_le_mul_left (4 * n) hMle)
        _ = 12 * n * m * sRec := by ring) t
  calc AdaptiveBatchProtocol.transcriptCopies t ≤ 4 * n * m * sRec + 12 * n * m * sRec := h1
    _ = 16 * n * m * sRec := by ring

lemma recoveryTriplesProtocol_fail_le {n : ℕ} (H : FermionicObjective n)
    (i : Fin (2 * n)) (hi : 0 < H.commonWeight i)
    (S : Finset (Finset (Fin (2 * n)))) (m sRec : ℕ) (hsRec : 0 < sRec)
    (ρ : MState (QubitVec n)) {η : ℝ} (hη0 : 0 ≤ η)
    (hsub : S ⊆ triplesAt n i) (hcap : pairCapOk S m)
    (hMle : (Finset.univ.filter (fun v : Fin (2 * n) => 3 * m ^ 2 < (S.filter (fun e => v ∈ e)).card)).card ≤ 3 * m)
    (hcoverH : ∀ e ∈ triplesAt n i, η < |H.componentZ ρ i (insert i e)| →
      e ∈ S ∨ ∃ v ∈ Finset.univ.filter (fun v : Fin (2 * n) => 3 * m ^ 2 < (S.filter (fun e => v ∈ e)).card), v ∈ e) :
    probEvent (AdaptiveBatchProtocol.transcriptLaw (recoveryTriplesProtocol H i hi S m sRec hsRec)
        (AdaptiveBatchProtocol.iidSupply ρ))
      (fun t => ∃ e ∈ triplesAt n i, η < |(AdaptiveBatchProtocol.transcriptOut t) (insert i e) -
        H.componentZ ρ i (insert i e)|) ≤
      (2 * (n : ℝ)) ^ 3 * (2 * Real.exp (-(sRec : ℝ) * η ^ 2 / 2)) := by
  unfold recoveryTriplesProtocol
  dsimp only
  let M : Finset (Fin (2 * n)) :=
    Finset.univ.filter (fun v : Fin (2 * n) => 3 * m ^ 2 < (S.filter (fun e => v ∈ e)).card)
  have hcond : S ⊆ triplesAt n i ∧ pairCapOk S m ∧ M.card ≤ 3 * m := ⟨hsub, hcap, hMle⟩
  rw [probEvent_dite_pos hcond (E := fun est : Finset (Fin (2 * n)) → ℝ =>
    ∃ e ∈ triplesAt n i, η < |est (insert i e) - H.componentZ ρ i (insert i e)|)]
  refine (probEvent_biUnion_le _ (triplesAt n i) _).trans ?_
  let Sm := (triplesAt n i).filter (fun e => (e ∩ M).Nonempty)
  have hSm_sub : Sm ⊆ triplesAt n i := Finset.filter_subset _ _
  let P1 := (pairCapPartition S (fun e he => (triplesAt_mem_iff.mp (hcond.1 he)).1) m hcond.2.1).1
  let P2 := (markedVertexPartition M Sm (fun e he => (triplesAt_mem_iff.mp (hSm_sub he)).1)
    (fun e he => (Finset.mem_filter.mp he).2)).1
  have hper : ∀ e ∈ triplesAt n i,
      probEvent (AdaptiveBatchProtocol.transcriptLaw
          (protocolBind (measurePartitionProtocol H i hi hcond.1 P1 sRec hsRec) fun est1 =>
            protocolMap (fun est2 T =>
              let e' := T.erase i
              if T = insert i e' then if e' ∈ S then est1 e' else if e' ∈ Sm then est2 e' else 0 else 0)
              (measurePartitionProtocol H i hi hSm_sub P2 sRec hsRec))
          (AdaptiveBatchProtocol.iidSupply ρ))
        (fun t => η < |(AdaptiveBatchProtocol.transcriptOut t) (insert i e) - H.componentZ ρ i (insert i e)|) ≤
        2 * Real.exp (-(sRec : ℝ) * η ^ 2 / 2) := by
    intro e heT
    have hni : i ∉ e := (triplesAt_mem_iff.mp heT).2
    have herase : (insert i e).erase i = e := Finset.erase_insert hni
    rw [probEvent_protocolBind (E := fun est : Finset (Fin (2 * n)) → ℝ =>
        η < |est (insert i e) - H.componentZ ρ i (insert i e)|)]
    by_cases heS : e ∈ S
    · conv_lhs =>
        arg 2; ext t₁
        rw [probEvent_protocolMap (E := fun est : Finset (Fin (2 * n)) → ℝ =>
          η < |est (insert i e) - H.componentZ ρ i (insert i e)|)]
        simp only [herase, ↓reduceIte, heS]
        rw [probEvent_eq_expect, probExpect_const]
      rw [← probEvent_eq_expect]
      have hmono := probEvent_mono (AdaptiveBatchProtocol.transcriptLaw
          (measurePartitionProtocol H i hi hcond.1 P1 sRec hsRec) (AdaptiveBatchProtocol.iidSupply ρ))
        (E := fun t₁ => η < |(AdaptiveBatchProtocol.transcriptOut t₁) e - H.componentZ ρ i (insert i e)|)
        (F := fun t₁ => ∀ e' ∈ ({e} : Finset _), η ≤ |(AdaptiveBatchProtocol.transcriptOut t₁) e' - H.componentZ ρ i (insert i e')|)
        (fun t₁ ht₁ e' he' => by rw [Finset.mem_singleton.mp he']; exact ht₁.le)
      have hj := measurePartitionProtocol_joint_dev_le H i hi hcond.1 P1 sRec hsRec ρ {e}
        (Finset.singleton_subset_iff.mpr heS)
        (fun e₁ h1 e₂ h2 hne => False.elim (hne ((Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm)))
        hη0
      simpa only [Finset.card_singleton, pow_one] using hmono.trans hj
    · by_cases heSm : e ∈ Sm
      · refine (probExpect_mono _ fun t₁ => ?_).trans (le_of_eq (probExpect_const _ _))
        rw [probEvent_protocolMap (E := fun est : Finset (Fin (2 * n)) → ℝ =>
          η < |est (insert i e) - H.componentZ ρ i (insert i e)|)]
        simp only [herase, ↓reduceIte, heS, heSm]
        have hmono := probEvent_mono (AdaptiveBatchProtocol.transcriptLaw
            (measurePartitionProtocol H i hi hSm_sub P2 sRec hsRec) (AdaptiveBatchProtocol.iidSupply ρ))
          (E := fun t₂ => η < |(AdaptiveBatchProtocol.transcriptOut t₂) e - H.componentZ ρ i (insert i e)|)
          (F := fun t₂ => ∀ e' ∈ ({e} : Finset _), η ≤ |(AdaptiveBatchProtocol.transcriptOut t₂) e' - H.componentZ ρ i (insert i e')|)
          (fun t₂ ht₂ e' he' => by rw [Finset.mem_singleton.mp he']; exact ht₂.le)
        have hj := measurePartitionProtocol_joint_dev_le H i hi hSm_sub P2 sRec hsRec ρ {e}
          (Finset.singleton_subset_iff.mpr heSm)
          (fun e₁ h1 e₂ h2 hne => False.elim (hne ((Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm)))
          hη0
        simpa only [Finset.card_singleton, pow_one] using hmono.trans hj
      · -- Omitted triple `e ∉ S` and `e ∉ Sm`: by `hcoverH`, `|z_e| ≤ η`, so returning `0` has error `≤ η`!
        have hz_le : |H.componentZ ρ i (insert i e)| ≤ η := by
          by_contra hlt; push Not at hlt
          rcases hcoverH e heT hlt with h1 | ⟨v, hvM, hve⟩
          · exact heS h1
          · exact heSm (Finset.mem_filter.mpr ⟨heT, ⟨v, Finset.mem_inter.mpr ⟨hve, hvM⟩⟩⟩)
        refine (probExpect_mono _ fun t₁ => ?_).trans (le_of_eq (probExpect_const _ _))
        rw [probEvent_protocolMap (E := fun est : Finset (Fin (2 * n)) → ℝ =>
          η < |est (insert i e) - H.componentZ ρ i (insert i e)|)]
        simp only [herase, ↓reduceIte, heS, heSm, zero_sub, abs_neg]
        have hnot : ¬ (η < |H.componentZ ρ i (insert i e)|) := not_lt.mpr hz_le
        simp only [hnot, probEvent, Finset.filter_false, Finset.sum_empty]
        exact mul_nonneg zero_le_two (Real.exp_pos _).le
  calc ∑ e ∈ triplesAt n i, _
      ≤ ∑ _e ∈ triplesAt n i, (2 * Real.exp (-(sRec : ℝ) * η ^ 2 / 2)) := Finset.sum_le_sum hper
    _ = ((triplesAt n i).card : ℝ) * (2 * Real.exp (-(sRec : ℝ) * η ^ 2 / 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (n : ℝ)) ^ 3 * (2 * Real.exp (-(sRec : ℝ) * η ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast card_triplesAt_le n i)
          (mul_nonneg zero_le_two (Real.exp_pos _).le)

/-! ### 4.4 Fixed-Index & Full-List Single-Copy Upper Bound (`pool_single_full_list_ub`) -/

/-- Helper arithmetic bound for the pair-cap pruning schedule (`m^2 < 2*n`). -/
private lemma single_pruning_cap_union_bound {n m J : ℕ} {ξ : ℝ}
    (hm17 : 17 ≤ m) (hmn : m ^ 2 < 2 * n)
    (hJ_eq : J = (Nat.clog 2 (2 * n) + 1) / 2)
    (hξ0 : 0 < ξ) (hξ1 : ξ < 1) :
    let d := 2 * n
    let p0 : ℝ := ξ / (1024 * (m : ℝ) ^ 3)
    (∑ s ∈ Finset.Ico 1 J,
      (d : ℝ) ^ 2 * ((d.choose (Nat.ceil ((d : ℝ) / (2 : ℝ) ^ s)) : ℝ) *
        p0 ^ (s * Nat.ceil ((d : ℝ) / (2 : ℝ) ^ s)))) ≤ ξ / 8 ∧
    (d : ℝ) ^ 3 * p0 ^ J ≤ ξ / 8 := by
  intro d p0
  have hd_gt : 289 < d := by
    dsimp [d]; have : 289 ≤ m ^ 2 := by nlinarith
    omega
  have hd_ge2 : 2 ≤ d := by omega
  have hd_pos : (0 : ℝ) < d := by positivity
  have hm_pos : (0 : ℝ) < m := by positivity
  have hp0_pos : 0 < p0 := by dsimp [p0]; positivity
  have hp0_le : p0 ≤ ξ / (2 : ℝ) ^ 22 := by
    dsimp [p0]
    apply div_le_div_of_nonneg_left hξ0.le (by positivity)
    have h17 : (17 : ℝ) ≤ m := by exact_mod_cast hm17
    have h17_3 : (4096 : ℝ) ≤ (m : ℝ) ^ 3 := by
      calc (4096 : ℝ) ≤ 17 ^ 3 := by norm_num
        _ ≤ (m : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) h17 3
    nlinarith
  have hclog_ge1 : 1 ≤ Nat.clog 2 d := by
    by_contra h0; push Not at h0
    have hcz : Nat.clog 2 d = 0 := by omega
    have := Nat.le_pow_clog (by norm_num : 1 < 2) d
    rw [hcz] at this; omega
  have hpow_le_d : 2 ^ (Nat.clog 2 d - 1) < d := by
    have h := (Nat.lt_clog_iff_pow_lt (by norm_num : 1 < 2)).mp (show Nat.clog 2 d - 1 < Nat.clog 2 d by omega)
    exact h
  have hJ_d : J = (Nat.clog 2 d + 1) / 2 := hJ_eq
  have hd_le_pow2J : d ≤ 2 ^ (2 * J) := by
    have h1 : d ≤ 2 ^ (Nat.clog 2 d) := Nat.le_pow_clog (by norm_num : 1 < 2) d
    have h2 : Nat.clog 2 d ≤ 2 * J := by rw [hJ_d]; omega
    exact h1.trans (Nat.pow_le_pow_right (by norm_num) h2)
  have hJ_pos : 1 ≤ J := by rw [hJ_d]; omega
  have hJ_le_d : J ≤ d := by
    have hclog_le : Nat.clog 2 d ≤ d := by
      refine (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr ?_
      exact le_of_lt Nat.lt_two_pow_self
    rw [hJ_d]; omega
  constructor
  · -- Pair-cap failure sum over `1 ≤ s < J`
    have hper_s : ∀ s ∈ Finset.Ico 1 J,
        (d : ℝ) ^ 2 * ((d.choose (Nat.ceil ((d : ℝ) / (2 : ℝ) ^ s)) : ℝ) *
          p0 ^ (s * Nat.ceil ((d : ℝ) / (2 : ℝ) ^ s))) ≤ ξ / (8 * (d : ℝ)) := by
      intro s hs
      have hs1 : 1 ≤ s := (Finset.mem_Ico.mp hs).1
      have hsJ : s < J := (Finset.mem_Ico.mp hs).2
      set t := Nat.ceil ((d : ℝ) / (2 : ℝ) ^ s)
      have h2s_lt : 2 ^ (2 * s) < d := by
        have hle : 2 * s ≤ Nat.clog 2 d - 1 := by rw [hJ_d] at hsJ; omega
        exact (Nat.pow_le_pow_right (by norm_num) hle).trans_lt hpow_le_d
      have h2s_r : ((2 : ℝ) ^ s) ^ 2 < (d : ℝ) := by
        have hcast : ((2 ^ (2 * s) : ℕ) : ℝ) < (d : ℝ) := by exact_mod_cast h2s_lt
        have heq : ((2 : ℝ) ^ s) ^ 2 = ((2 ^ (2 * s) : ℕ) : ℝ) := by
          rw [← pow_mul, mul_comm s 2]; push_cast; rfl
        linarith
      have ht_ge_div : (d : ℝ) / (2 : ℝ) ^ s ≤ (t : ℝ) := Nat.le_ceil _
      have hd_le_tsq : (d : ℝ) ≤ (t : ℝ) ^ 2 := by
        have h1 : (d : ℝ) < ((d : ℝ) / (2 : ℝ) ^ s) ^ 2 := by
          rw [div_pow, lt_div_iff₀ (by positivity)]
          nlinarith
        have h2 : ((d : ℝ) / (2 : ℝ) ^ s) ^ 2 ≤ (t : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by positivity) ht_ge_div 2
        linarith
      have ht_ge1 : 1 ≤ t := by
        have hd1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
        have : (1 : ℝ) < (t : ℝ) ^ 2 := by linarith
        have : (0 : ℝ) < (t : ℝ) := by nlinarith
        exact Nat.cast_pos.mp this
      have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht_ge1
      have hch := choose_le_exp_pow (N := d) ht_ge1
      have hratio : (d : ℝ) / (t : ℝ) ≤ (2 : ℝ) ^ s := by
        rw [div_le_iff₀ ht_pos]
        have hmul := mul_le_mul_of_nonneg_left ht_ge_div (show (0 : ℝ) ≤ (2 : ℝ) ^ s by positivity)
        rwa [mul_div_cancel₀ _ (by positivity)] at hmul
      have h2p0_le1 : 2 * p0 ≤ 1 := by
        have : ξ / (2 : ℝ) ^ 22 ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        linarith
      have hp0_s : (2 : ℝ) ^ s * p0 ^ s ≤ 2 * p0 := by
        rw [← mul_pow]
        have hpow_le : (2 * p0) ^ s ≤ (2 * p0) ^ 1 :=
          pow_le_pow_of_le_one (by positivity) h2p0_le1 hs1
        simpa using hpow_le
      have hbase : Real.exp 1 * ((d : ℝ) / (t : ℝ)) * p0 ^ s ≤ ξ / (2 : ℝ) ^ 19 := by
        have he4 := real_exp_one_le_four
        calc Real.exp 1 * ((d : ℝ) / (t : ℝ)) * p0 ^ s
            ≤ 4 * ((2 : ℝ) ^ s * p0 ^ s) := by
              rw [mul_assoc]
              exact mul_le_mul he4 (mul_le_mul_of_nonneg_right hratio (pow_nonneg hp0_pos.le s))
                (by positivity) (by norm_num)
          _ ≤ 4 * (2 * p0) := mul_le_mul_of_nonneg_left hp0_s (by norm_num)
          _ ≤ 4 * (2 * (ξ / (2 : ℝ) ^ 22)) := by linarith
          _ = ξ / (2 : ℝ) ^ 19 := by ring
      have hterm_le : (d.choose t : ℝ) * p0 ^ (s * t) ≤ ξ / (2 : ℝ) ^ (19 * t) := by
        have hbase_nn : 0 ≤ Real.exp 1 * ((d : ℝ) / (t : ℝ)) * p0 ^ s := by positivity
        calc (d.choose t : ℝ) * p0 ^ (s * t)
            ≤ (Real.exp 1 * (d : ℝ) / (t : ℝ)) ^ t * (p0 ^ s) ^ t := by
              rw [pow_mul]
              exact mul_le_mul_of_nonneg_right hch (by positivity)
          _ = (Real.exp 1 * ((d : ℝ) / (t : ℝ)) * p0 ^ s) ^ t := by
              rw [← mul_pow]; congr 1; ring
          _ ≤ (ξ / (2 : ℝ) ^ 19) ^ t := pow_le_pow_left₀ hbase_nn hbase t
          _ = ξ ^ t / (2 : ℝ) ^ (19 * t) := by rw [div_pow, ← pow_mul]
          _ ≤ ξ / (2 : ℝ) ^ (19 * t) := by
              apply div_le_div_of_nonneg_right _ (by positivity)
              simpa using pow_le_pow_of_le_one hξ0.le hξ1.le ht_ge1
      have hdom : 8 * (d : ℝ) ^ 3 ≤ (2 : ℝ) ^ (19 * t) := by
        have ht_lt2 : (t : ℝ) < (2 : ℝ) ^ t := by exact_mod_cast Nat.lt_two_pow_self (n := t)
        have hd3 : (d : ℝ) ^ 3 ≤ (t : ℝ) ^ 6 := by
          calc (d : ℝ) ^ 3 ≤ ((t : ℝ) ^ 2) ^ 3 := pow_le_pow_left₀ hd_pos.le hd_le_tsq 3
            _ = (t : ℝ) ^ 6 := by ring
        have ht6 : (t : ℝ) ^ 6 ≤ ((2 : ℝ) ^ t) ^ 6 := pow_le_pow_left₀ ht_pos.le ht_lt2.le 6
        have h6t : 6 * t + 3 ≤ 19 * t := by omega
        calc 8 * (d : ℝ) ^ 3 ≤ 8 * ((2 : ℝ) ^ t) ^ 6 := by linarith
          _ = (2 : ℝ) ^ (6 * t + 3) := by rw [← pow_mul, pow_add]; ring
          _ ≤ (2 : ℝ) ^ (19 * t) := pow_le_pow_right₀ (by norm_num) h6t
      calc (d : ℝ) ^ 2 * ((d.choose t : ℝ) * p0 ^ (s * t))
          ≤ (d : ℝ) ^ 2 * (ξ / (2 : ℝ) ^ (19 * t)) :=
            mul_le_mul_of_nonneg_left hterm_le (by positivity)
        _ ≤ ξ / (8 * (d : ℝ)) := by
            rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
            have hmul := mul_le_mul_of_nonneg_left hdom hξ0.le
            linarith
    calc ∑ s ∈ Finset.Ico 1 J, _
        ≤ ∑ _s ∈ Finset.Ico 1 J, (ξ / (8 * (d : ℝ))) := Finset.sum_le_sum hper_s
      _ = ((Finset.Ico 1 J).card : ℝ) * (ξ / (8 * (d : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (d : ℝ) * (ξ / (8 * (d : ℝ))) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have hcard : (Finset.Ico 1 J).card ≤ d := by rw [Nat.card_Ico]; omega
          exact_mod_cast hcard
      _ = ξ / 8 := by field_simp [hd_pos.ne']
  · -- False survivor bound at round `J`: `d^3 * p0^J ≤ ξ / 8`
    have hpow_d : (d : ℝ) ^ 11 ≤ ((2 : ℝ) ^ 22) ^ J := by
      have hd2J : (d : ℝ) ≤ (2 : ℝ) ^ (2 * J) := by exact_mod_cast hd_le_pow2J
      calc (d : ℝ) ^ 11 ≤ ((2 : ℝ) ^ (2 * J)) ^ 11 := pow_le_pow_left₀ hd_pos.le hd2J 11
        _ = ((2 : ℝ) ^ 22) ^ J := by rw [← pow_mul, ← pow_mul]; congr 1; ring
    have hp0J : p0 ^ J ≤ ξ / (d : ℝ) ^ 11 := by
      calc p0 ^ J ≤ (ξ / (2 : ℝ) ^ 22) ^ J := pow_le_pow_left₀ hp0_pos.le hp0_le J
        _ = ξ ^ J / ((2 : ℝ) ^ 22) ^ J := div_pow _ _ _
        _ ≤ ξ / (d : ℝ) ^ 11 := by
            have hξJ : ξ ^ J ≤ ξ := by simpa using pow_le_pow_of_le_one hξ0.le hξ1.le hJ_pos
            exact (div_le_div_of_nonneg_right hξJ (by positivity)).trans
              (div_le_div_of_nonneg_left hξ0.le (by positivity) hpow_d)
    calc (d : ℝ) ^ 3 * p0 ^ J ≤ (d : ℝ) ^ 3 * (ξ / (d : ℝ) ^ 11) :=
          mul_le_mul_of_nonneg_left hp0J (by positivity)
      _ = ξ / (d : ℝ) ^ 8 := by field_simp [hd_pos.ne']
      _ ≤ ξ / 8 := by
          apply div_le_div_of_nonneg_left hξ0.le (by norm_num)
          have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge2
          calc (8 : ℝ) ≤ 2 ^ 8 := by norm_num
            _ ≤ (d : ℝ) ^ 8 := pow_le_pow_left₀ (by norm_num) this 8

/-- Fixed-index single-copy component estimation (`app_pool.tex:175–245`):
    for a fixed active Majorana index `i` (`u_i > 0`), tolerance `0 < η < 1`, and failure budget
    `0 < ξ < 1`, constructs a genuine single-copy adaptive protocol (`B = 1`) using at most
    `200000 * n^2 * η^(-2) * paperLog (m / ξ)` copies (with `m = ⌈16 / η^2⌉₊`) that estimates
    `z_{i, T}` to additive error `≤ η` simultaneously for all singletons `{i, j}` and quartics
    `insert i e` (`e ∈ triplesAt n i`) with probability at least `1 - ξ`. -/
private lemma pairCapOk_triplesAt {n : ℕ} (i : Fin (2 * n)) :
    pairCapOk (triplesAt n i) (2 * n) := by
  intro u v huv
  unfold pairDegree
  have hcard : ((triplesAt n i).filter (fun e => u ∈ e ∧ v ∈ e)).card ≤
      (Finset.univ : Finset (Fin (2 * n))).card := by
    refine Finset.card_le_card_of_injOn
      (fun e => if h : ((e.erase u).erase v).Nonempty then ((e.erase u).erase v).min' h else i)
      (fun _ _ => Finset.mem_univ _) ?_
    intro e₁ h1 e₂ h2 heq
    rcases Finset.mem_filter.mp h1 with ⟨ht1, hu1, hv1⟩
    rcases Finset.mem_filter.mp h2 with ⟨ht2, hu2, hv2⟩
    have hc1 : ((e₁.erase u).erase v).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, hv1⟩),
        Finset.card_erase_of_mem hu1, (triplesAt_mem_iff.mp ht1).1]
    have hc2 : ((e₂.erase u).erase v).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, hv2⟩),
        Finset.card_erase_of_mem hu2, (triplesAt_mem_iff.mp ht2).1]
    rcases Finset.card_eq_one.mp hc1 with ⟨z₁, hz₁⟩
    rcases Finset.card_eq_one.mp hc2 with ⟨z₂, hz₂⟩
    have hne1 : ((e₁.erase u).erase v).Nonempty := by rw [hz₁]; simp
    have hne2 : ((e₂.erase u).erase v).Nonempty := by rw [hz₂]; simp
    simp only [hne1, hne2, ↓reduceDIte] at heq
    have hz1_eq : ((e₁.erase u).erase v).min' hne1 = z₁ :=
      Finset.mem_singleton.mp (hz₁.subset (Finset.min'_mem _ hne1))
    have hz2_eq : ((e₂.erase u).erase v).min' hne2 = z₂ :=
      Finset.mem_singleton.mp (hz₂.subset (Finset.min'_mem _ hne2))
    have hzeq : z₁ = z₂ := hz1_eq.symm.trans (heq.trans hz2_eq)
    have hr1 : e₁ = insert u (insert v {z₁}) := by
      rw [← hz₁, Finset.insert_erase (Finset.mem_erase.mpr ⟨huv.symm, hv1⟩), Finset.insert_erase hu1]
    have hr2 : e₂ = insert u (insert v {z₂}) := by
      rw [← hz₂, Finset.insert_erase (Finset.mem_erase.mpr ⟨huv.symm, hv2⟩), Finset.insert_erase hu2]
    rw [hr1, hr2, hzeq]
  simpa using hcard

private theorem pool_single_fixed_index_small {n : ℕ} (hn : 2 ≤ n)
    (H : FermionicObjective n) (i : Fin (2 * n)) (hi : 0 < H.commonWeight i)
    {η ξ : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    (hsmall : 2 * n ≤ (Nat.ceil (16 / η ^ 2)) ^ 2) :
    let m : ℕ := Nat.ceil (16 / η ^ 2)
    ∃ (N : ℕ) (P : AdaptiveBatchProtocol (QubitVec n) (Finset (Fin (2 * n)) → ℝ) 1),
      (N : ℝ) ≤ 200000 * (n : ℝ) ^ 2 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ) ∧
      (∀ t : AdaptiveBatchProtocol.Transcript P, AdaptiveBatchProtocol.transcriptCopies t ≤ N) ∧
      ∀ ρ : MState (QubitVec n),
        probEvent (AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => ∀ T : Finset (Fin (2 * n)),
            (T ∈ singletonsAt n i ∨ ∃ e ∈ triplesAt n i, T = insert i e) →
            |(AdaptiveBatchProtocol.transcriptOut t) T - H.componentZ ρ i T| ≤ η) ≥ 1 - ξ := by
  classical
  intro m
  have hn_pos : (0 : ℝ) < n := by positivity
  have h2n_ge4 : (4 : ℝ) ≤ 2 * (n : ℝ) := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hη2_eq : η ^ (-2 : ℤ) = 1 / η ^ 2 := by rw [_root_.zpow_neg, zpow_ofNat, one_div]
  have hη2_ge1 : 1 ≤ η ^ (-2 : ℤ) := by
    rw [hη2_eq, one_le_div (pow_pos hη0 2)]; exact pow_le_one₀ hη0.le hη1.le
  have hm_ge17 : 17 ≤ m := by
    have hlt : (16 : ℝ) < 16 / η ^ 2 := by
      rw [lt_div_iff₀ (pow_pos hη0 2)]; nlinarith
    have : (16 : ℝ) < (m : ℝ) := lt_of_lt_of_le hlt (Nat.le_ceil _)
    have : (16 : ℕ) < m := by exact_mod_cast this
    omega
  have hm_pos : (0 : ℝ) < m := by positivity
  have hpl_ge1 : 1 ≤ paperLog ((m : ℝ) / ξ) := paperLog_ge_one _
  have hmξ_ge17 : (17 : ℝ) ≤ (m : ℝ) / ξ := by
    rw [le_div_iff₀ hξ0]
    have : (17 : ℝ) ≤ m := by exact_mod_cast hm_ge17
    nlinarith
  have hln2 : Real.log 2 ≤ 7 / 10 := log_two_le_seven_tenths
  have hpair_all' : pairCapOk (triplesAt n i) (2 * n) := pairCapOk_triplesAt i
  have hlog_small : Real.log (4 * (2 * (n : ℝ)) ^ 3 / ξ) ≤ 7 * paperLog ((m : ℝ) / ξ) := by
    have h2n_le : 2 * (n : ℝ) ≤ (m : ℝ) ^ 2 := by exact_mod_cast hsmall
    have hpow : 4 * (2 * (n : ℝ)) ^ 3 / ξ ≤ ((m : ℝ) / ξ) ^ 8 := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by linarith [show (17 : ℝ) ≤ m by exact_mod_cast hm_ge17]
      have h4 : (4 : ℝ) ≤ ((m : ℝ) / ξ) ^ 2 := by nlinarith
      have h6 : (2 * (n : ℝ)) ^ 3 / ξ ≤ ((m : ℝ) / ξ) ^ 6 := by
        rw [div_pow]
        have hnum : (2 * (n : ℝ)) ^ 3 ≤ (m : ℝ) ^ 6 := by
          calc (2 * (n : ℝ)) ^ 3 ≤ ((m : ℝ) ^ 2) ^ 3 := pow_le_pow_left₀ (by positivity) h2n_le 3
            _ = (m : ℝ) ^ 6 := by ring
        have hden : ξ ^ 6 ≤ ξ := by
          have : ξ ^ 5 ≤ 1 := pow_le_one₀ hξ0.le hξ1.le; nlinarith
        exact (div_le_div_of_nonneg_right hnum hξ0.le).trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
      calc 4 * (2 * (n : ℝ)) ^ 3 / ξ = 4 * ((2 * (n : ℝ)) ^ 3 / ξ) := by ring
        _ ≤ ((m : ℝ) / ξ) ^ 2 * ((m : ℝ) / ξ) ^ 6 := mul_le_mul h4 h6 (by positivity) (by positivity)
        _ = ((m : ℝ) / ξ) ^ 8 := by ring
    calc Real.log (4 * (2 * (n : ℝ)) ^ 3 / ξ)
        ≤ Real.log (((m : ℝ) / ξ) ^ 8) := Real.log_le_log (by positivity) hpow
      _ = 8 * Real.log ((m : ℝ) / ξ) := Real.log_pow _ 8
      _ ≤ 8 * (paperLog ((m : ℝ) / ξ) * Real.log 2) :=
          mul_le_mul_of_nonneg_left log_le_paperLog_mul_log_two (by norm_num)
      _ ≤ 7 * paperLog ((m : ℝ) / ξ) := by nlinarith [paperLog_pos ((m : ℝ) / ξ)]
  let shots : ℕ := Nat.ceil (2 * η ^ (-2 : ℤ) * (7 * paperLog ((m : ℝ) / ξ)))
  have hshots_pos : 0 < shots := Nat.ceil_pos.mpr (by positivity)
  have hshots_le : (shots : ℝ) ≤ 15 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ) := by
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ 2 * η ^ (-2 : ℤ) * (7 * paperLog ((m : ℝ) / ξ)) by positivity)
    have h1 : 1 ≤ η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ) := by nlinarith
    linarith
  have hexp_dir : 2 * Real.exp (-(shots : ℝ) * η ^ 2 / 2) ≤ ξ / (2 * (2 * (n : ℝ)) ^ 3) := by
    have hge : 2 * η ^ (-2 : ℤ) * (7 * paperLog ((m : ℝ) / ξ)) ≤ (shots : ℝ) := Nat.le_ceil _
    have harg : -(shots : ℝ) * η ^ 2 / 2 ≤ -Real.log (4 * (2 * (n : ℝ)) ^ 3 / ξ) := by
      have h1 : 7 * paperLog ((m : ℝ) / ξ) ≤ (shots : ℝ) * η ^ 2 / 2 := by
        have hmul := mul_le_mul_of_nonneg_right hge (div_nonneg (sq_nonneg η) zero_le_two)
        have hsimp : 2 * η ^ (-2 : ℤ) * (7 * paperLog ((m : ℝ) / ξ)) * (η ^ 2 / 2) =
            7 * paperLog ((m : ℝ) / ξ) := by rw [hη2_eq]; field_simp [hη0.ne']
        linarith only [hmul, hsimp]
      linarith only [h1, hlog_small]
    calc 2 * Real.exp (-(shots : ℝ) * η ^ 2 / 2)
        ≤ 2 * Real.exp (-Real.log (4 * (2 * (n : ℝ)) ^ 3 / ξ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) zero_le_two
      _ = 2 * (4 * (2 * (n : ℝ)) ^ 3 / ξ)⁻¹ := by
          rw [Real.exp_neg, Real.exp_log (div_pos (mul_pos (by norm_num) (pow_pos (mul_pos zero_lt_two hn_pos) 3)) hξ0)]
      _ = ξ / (2 * (2 * (n : ℝ)) ^ 3) := by field_simp [hξ0.ne', hn_pos.ne']; ring
  have hcopies_bound : ((2 * n * shots + 4 * n * (2 * n) * shots : ℕ) : ℝ) ≤
      200000 * (n : ℝ) ^ 2 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ) := by
    push_cast
    have h2n_le_n2 : (2 : ℝ) * (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    have hrew : 2 * (n : ℝ) * (shots : ℝ) + 4 * (n : ℝ) * (2 * (n : ℝ)) * (shots : ℝ) =
        (2 * (n : ℝ) + 8 * (n : ℝ) ^ 2) * (shots : ℝ) := by ring
    rw [hrew]
    calc (2 * (n : ℝ) + 8 * (n : ℝ) ^ 2) * (shots : ℝ)
        ≤ (9 * (n : ℝ) ^ 2) * (15 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ)) :=
          mul_le_mul (by linarith) hshots_le (Nat.cast_nonneg shots) (by positivity)
      _ = 135 * ((n : ℝ) ^ 2 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ)) := by ring
      _ ≤ 200000 * ((n : ℝ) ^ 2 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ)) := by
          have : 0 ≤ (n : ℝ) ^ 2 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ) := by positivity
          linarith
      _ = 200000 * (n : ℝ) ^ 2 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ) := by ring
  let Ppart := (pairCapPartition (triplesAt n i) (fun e he => (triplesAt_mem_iff.mp he).1) (2 * n) hpair_all').1
  let Pdir : AdaptiveBatchProtocol (QubitVec n) (Finset (Fin (2 * n)) → ℝ) 1 :=
    protocolBind (measureSingletonsProtocol H i hi shots hshots_pos) fun estSing =>
      protocolMap
        (fun estTrip T =>
          if T ∈ singletonsAt n i then estSing T
          else if (T.erase i) ∈ triplesAt n i ∧ T = insert i (T.erase i) then estTrip (T.erase i)
          else 0)
        (measurePartitionProtocol H i hi Subset.rfl Ppart shots hshots_pos)
  refine ⟨2 * n * shots + 4 * n * (2 * n) * shots, Pdir, hcopies_bound, ?_, ?_⟩
  · intro t
    refine transcriptCopies_bind_le' _ _
      (measureSingletonsProtocol_copies_le H i hi shots hshots_pos)
      (fun _ t₂ => by
        have hc := transcriptCopies_map_le _ _
          (measurePartitionProtocol_copies_le H i hi Subset.rfl Ppart shots hshots_pos) t₂
        have hn := (pairCapPartition (triplesAt n i) (fun e he => (triplesAt_mem_iff.mp he).1) (2 * n) hpair_all').2
        dsimp only [Ppart] at hc
        rw [hn] at hc
        exact hc) t
  · intro ρ
    rw [ge_iff_le]
    let badSing : (Finset (Fin (2 * n)) → ℝ) → Prop := fun est =>
      ∃ T ∈ singletonsAt n i, η < |est T - H.componentZ ρ i T|
    let badAll : (Finset (Fin (2 * n)) → ℝ) → Prop := fun est =>
      ∃ T, (T ∈ singletonsAt n i ∨ ∃ e ∈ triplesAt n i, T = insert i e) ∧
        η < |est T - H.componentZ ρ i T|
    have hcompl : 1 - probEvent (AdaptiveBatchProtocol.transcriptLaw Pdir (AdaptiveBatchProtocol.iidSupply ρ))
        (fun t => ∀ T, (T ∈ singletonsAt n i ∨ ∃ e ∈ triplesAt n i, T = insert i e) →
          |(AdaptiveBatchProtocol.transcriptOut t) T - H.componentZ ρ i T| ≤ η) =
        probEvent (AdaptiveBatchProtocol.transcriptLaw Pdir (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => badAll (AdaptiveBatchProtocol.transcriptOut t)) := by
      rw [← probEvent_compl]; congr 1; funext t; apply propext
      simp only [badAll, not_forall, not_le]
      exact exists_congr fun T => ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩
    suffices hfail : probEvent (AdaptiveBatchProtocol.transcriptLaw Pdir (AdaptiveBatchProtocol.iidSupply ρ))
        (fun t => badAll (AdaptiveBatchProtocol.transcriptOut t)) ≤ ξ by linarith only [hcompl, hfail]
    have hSing_le : probEvent (AdaptiveBatchProtocol.transcriptLaw
          (measureSingletonsProtocol H i hi shots hshots_pos) (AdaptiveBatchProtocol.iidSupply ρ))
        (fun t => badSing (AdaptiveBatchProtocol.transcriptOut t)) ≤ ξ / 2 := by
      calc _ ≤ (2 * (n : ℝ)) * (2 * Real.exp (-(shots : ℝ) * η ^ 2 / 2)) :=
            measureSingletonsProtocol_fail_le H i hi shots hshots_pos ρ hη0.le
        _ ≤ (2 * (n : ℝ)) * (ξ / (2 * (2 * (n : ℝ)) ^ 3)) :=
            mul_le_mul_of_nonneg_left hexp_dir (mul_nonneg zero_le_two hn_pos.le)
        _ ≤ ξ / 2 := by
            have h1 : (2 * (n : ℝ)) ≤ (2 * (n : ℝ)) ^ 3 := by
              nlinarith [h2n_ge4, sq_nonneg (2 * (n : ℝ))]
            rw [mul_div_assoc', div_le_div_iff₀ (mul_pos zero_lt_two (pow_pos (mul_pos zero_lt_two hn_pos) 3)) zero_lt_two]
            nlinarith only [h1, hξ0]
    have hTrip_le : ∀ estSing, ¬ badSing estSing →
        probEvent (AdaptiveBatchProtocol.transcriptLaw
          (protocolMap
            (fun estTrip T =>
              if T ∈ singletonsAt n i then estSing T
              else if (T.erase i) ∈ triplesAt n i ∧ T = insert i (T.erase i) then estTrip (T.erase i)
              else 0)
            (measurePartitionProtocol H i hi Subset.rfl Ppart shots hshots_pos))
          (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => badAll (AdaptiveBatchProtocol.transcriptOut t)) ≤ ξ / 2 := by
      intro estSing hgood
      rw [probEvent_protocolMap (E := badAll)]
      refine (probEvent_mono
          (AdaptiveBatchProtocol.transcriptLaw
            (measurePartitionProtocol H i hi Subset.rfl Ppart shots hshots_pos)
            (AdaptiveBatchProtocol.iidSupply ρ))
          (F := fun t => ∃ e ∈ triplesAt n i, η < |(AdaptiveBatchProtocol.transcriptOut t) e -
            H.componentZ ρ i (insert i e)|) ?_).trans ((probEvent_biUnion_le _ (triplesAt n i) _).trans ?_)
      · rintro t ⟨T, hT1 | ⟨e, heT, rfl⟩, hTbad⟩
        · exfalso
          simp only [hT1, ↓reduceIte] at hTbad
          exact hgood ⟨T, hT1, hTbad⟩
        · have hnotS : insert i e ∉ singletonsAt n i := by
            intro hS
            rcases Finset.mem_image.mp hS with ⟨j, hj, heq⟩
            have hcard1 : (insert i e).card = 4 := by
              rw [Finset.card_insert_of_notMem (triplesAt_mem_iff.mp heT).2, (triplesAt_mem_iff.mp heT).1]
            have hcard2 : ({i, j} : Finset (Fin (2 * n))).card = 2 :=
              Finset.card_pair (Finset.mem_erase.mp hj).1.symm
            rw [← heq] at hcard1; omega
          have herase : (insert i e).erase i = e := Finset.erase_insert (triplesAt_mem_iff.mp heT).2
          have hcond : (insert i e).erase i ∈ triplesAt n i ∧ insert i e = insert i ((insert i e).erase i) :=
            ⟨by rw [herase]; exact heT, by rw [herase]⟩
          dsimp only at hTbad
          split_ifs at hTbad
          rw [herase] at hTbad
          exact ⟨e, heT, hTbad⟩
      · have hper : ∀ e ∈ triplesAt n i,
            probEvent (AdaptiveBatchProtocol.transcriptLaw
                (measurePartitionProtocol H i hi Subset.rfl Ppart shots hshots_pos)
                (AdaptiveBatchProtocol.iidSupply ρ))
              (fun t => η < |(AdaptiveBatchProtocol.transcriptOut t) e - H.componentZ ρ i (insert i e)|) ≤
              2 * Real.exp (-(shots : ℝ) * η ^ 2 / 2) := by
          intro e heT
          have hm := probEvent_mono (AdaptiveBatchProtocol.transcriptLaw
              (measurePartitionProtocol H i hi Subset.rfl Ppart shots hshots_pos)
              (AdaptiveBatchProtocol.iidSupply ρ))
            (E := fun t => η < |(AdaptiveBatchProtocol.transcriptOut t) e - H.componentZ ρ i (insert i e)|)
            (F := fun t => ∀ e' ∈ ({e} : Finset _), η ≤ |(AdaptiveBatchProtocol.transcriptOut t) e' - H.componentZ ρ i (insert i e')|)
            (fun t ht e' he' => by rw [Finset.mem_singleton.mp he']; exact ht.le)
          have hj := measurePartitionProtocol_joint_dev_le H i hi Subset.rfl Ppart shots hshots_pos ρ {e}
            (Finset.singleton_subset_iff.mpr heT)
            (fun e₁ h1 e₂ h2 hne => False.elim (hne ((Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm)))
            hη0.le
          simpa only [Finset.card_singleton, pow_one] using hm.trans hj
        calc ∑ e ∈ triplesAt n i, _
            ≤ ∑ _e ∈ triplesAt n i, (2 * Real.exp (-(shots : ℝ) * η ^ 2 / 2)) := Finset.sum_le_sum hper
          _ = ((triplesAt n i).card : ℝ) * (2 * Real.exp (-(shots : ℝ) * η ^ 2 / 2)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (2 * (n : ℝ)) ^ 3 * (ξ / (2 * (2 * (n : ℝ)) ^ 3)) :=
              mul_le_mul (by exact_mod_cast card_triplesAt_le n i) hexp_dir
                (mul_nonneg zero_le_two (Real.exp_pos _).le) (pow_nonneg (mul_nonneg zero_le_two hn_pos.le) 3)
          _ = ξ / 2 := by field_simp [hn_pos.ne']
    have hcomb := probEvent_protocolBind_le _ _ (AdaptiveBatchProtocol.iidSupply ρ)
      badSing badAll (div_nonneg hξ0.le zero_le_two) hSing_le hTrip_le
    linarith only [hcomb]

private lemma pool_single_prune_part1_copies {n : ℕ} (hn : 2 ≤ n)
    {η ξ : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    (hsmall : (Nat.ceil (16 / η ^ 2)) ^ 2 < 2 * n) :
    let m : ℕ := Nat.ceil (16 / η ^ 2)
    let d : ℕ := 2 * n
    let J : ℕ := (Nat.clog 2 d + 1) / 2
    let t_s : ℕ → ℕ := fun s => Nat.ceil ((d : ℝ) / (2 : ℝ) ^ s)
    let Δ : ℕ → ℕ := fun s => if s = 0 then d else m + t_s s
    let p_s : ℕ → ℝ := fun s => ξ / ((2 : ℝ) ^ (10 + s) * (m : ℝ) ^ 3)
    let shots : ℕ → ℕ := fun s => Nat.ceil (32 * η ^ (-2 : ℤ) * Real.log (2 / p_s s))
    ((∑ s ∈ Finset.range J, 4 * n * Δ s * shots s : ℕ) : ℝ) ≤
      50000 * (n : ℝ) ^ 2 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ) := by
  intro m d J t_s Δ p_s shots
  have hn_pos : (0 : ℝ) < n := by positivity
  have hη2_eq : η ^ (-2 : ℤ) = 1 / η ^ 2 := by rw [_root_.zpow_neg, zpow_ofNat, one_div]
  have hη2_ge1 : 1 ≤ η ^ (-2 : ℤ) := by
    rw [hη2_eq, one_le_div (pow_pos hη0 2)]; exact pow_le_one₀ hη0.le hη1.le
  have hm_ge17 : 17 ≤ m := by
    have hlt : (16 : ℝ) < 16 / η ^ 2 := by
      rw [lt_div_iff₀ (pow_pos hη0 2)]; nlinarith
    have : (16 : ℝ) < (m : ℝ) := lt_of_lt_of_le hlt (Nat.le_ceil _)
    have : (16 : ℕ) < m := by exact_mod_cast this
    omega
  have hm_pos : (0 : ℝ) < m := by positivity
  have hpl_ge1 : 1 ≤ paperLog ((m : ℝ) / ξ) := paperLog_ge_one _
  have hmξ_ge17 : (17 : ℝ) ≤ (m : ℝ) / ξ := by
    rw [le_div_iff₀ hξ0]
    have : (17 : ℝ) ≤ m := by exact_mod_cast hm_ge17
    nlinarith
  have hln2 : Real.log 2 ≤ 7 / 10 := log_two_le_seven_tenths
  have hd_gt289 : 289 < d := by
    have h289 : 289 ≤ m ^ 2 := by simpa using Nat.pow_le_pow_left hm_ge17 2
    have hlt : m ^ 2 < d := hsmall
    omega
  have hd_pos : (0 : ℝ) < d := by positivity
  have hps_pos : ∀ s, 0 < p_s s := fun s => by dsimp [p_s]; positivity
  have hps_lt1 : ∀ s, p_s s < 1 := fun s => by
    dsimp [p_s]
    rw [div_lt_one (by positivity)]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (10 + s) := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ (m : ℝ) ^ 3 := one_le_pow₀ (by linarith [show (17 : ℝ) ≤ m by exact_mod_cast hm_ge17])
    nlinarith
  have hlog_ps : ∀ s, Real.log (2 / p_s s) ≤ 6 * paperLog ((m : ℝ) / ξ) + (s : ℝ) := by
    intro s
    have hrew : 2 / p_s s = (2 : ℝ) ^ s * (2048 * (m : ℝ) ^ 3 / ξ) := by
      dsimp [p_s]; rw [pow_add]; field_simp [hξ0.ne', hm_pos.ne']; ring
    rw [hrew, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have h2048 : 2048 * (m : ℝ) ^ 3 / ξ ≤ ((m : ℝ) / ξ) ^ 6 := by
      have h3 : (2048 : ℝ) ≤ ((m : ℝ) / ξ) ^ 3 := by
        calc (2048 : ℝ) ≤ 17 ^ 3 := by norm_num
          _ ≤ ((m : ℝ) / ξ) ^ 3 := pow_le_pow_left₀ (by norm_num) hmξ_ge17 3
      have hm3 : (m : ℝ) ^ 3 / ξ ≤ ((m : ℝ) / ξ) ^ 3 := by
        rw [div_pow]
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        have : ξ ^ 2 ≤ 1 := pow_le_one₀ hξ0.le hξ1.le; nlinarith
      calc 2048 * (m : ℝ) ^ 3 / ξ = 2048 * ((m : ℝ) ^ 3 / ξ) := by ring
        _ ≤ ((m : ℝ) / ξ) ^ 3 * ((m : ℝ) / ξ) ^ 3 := mul_le_mul h3 hm3 (by positivity) (by positivity)
        _ = ((m : ℝ) / ξ) ^ 6 := by ring
    have hlog1 : Real.log (2048 * (m : ℝ) ^ 3 / ξ) ≤ 6 * paperLog ((m : ℝ) / ξ) := by
      calc Real.log (2048 * (m : ℝ) ^ 3 / ξ)
          ≤ Real.log (((m : ℝ) / ξ) ^ 6) := Real.log_le_log (by positivity) h2048
        _ = 6 * Real.log ((m : ℝ) / ξ) := Real.log_pow _ 6
        _ ≤ 6 * (paperLog ((m : ℝ) / ξ) * Real.log 2) :=
            mul_le_mul_of_nonneg_left log_le_paperLog_mul_log_two (by norm_num)
        _ ≤ 6 * paperLog ((m : ℝ) / ξ) := by nlinarith [paperLog_pos ((m : ℝ) / ξ)]
    have hlog2s : (s : ℝ) * Real.log 2 ≤ (s : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) s]
    linarith
  have hshots_le : ∀ s, (shots s : ℝ) ≤ 193 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ) + 32 * η ^ (-2 : ℤ) * (s : ℝ) := by
    intro s
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ 32 * η ^ (-2 : ℤ) * Real.log (2 / p_s s) by
      exact mul_nonneg (by positivity) (Real.log_nonneg (by rw [one_le_div (hps_pos s)]; linarith [hps_lt1 s])))
    have h1 : 1 ≤ η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ) := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left (hlog_ps s) (show 0 ≤ 32 * η ^ (-2 : ℤ) by positivity)
    linarith
  have hΔ_le : ∀ s ∈ Finset.range J, (Δ s : ℝ) ≤ 3 * (d : ℝ) * (1 / 2 : ℝ) ^ s := by
    intro s hs
    have hsJ : s < J := Finset.mem_range.mp hs
    by_cases hs0 : s = 0
    · subst hs0; simp [Δ]; linarith
    · simp only [Δ, hs0, ↓reduceIte, Nat.cast_add]
      have hclog_ge1 : 1 ≤ Nat.clog 2 d := by
        by_contra h0; push Not at h0
        have hcz : Nat.clog 2 d = 0 := by omega
        have := Nat.le_pow_clog (by norm_num : 1 < 2) d; rw [hcz] at this; omega
      have hpow_lt : 2 ^ (Nat.clog 2 d - 1) < d :=
        (Nat.lt_clog_iff_pow_lt (by norm_num : 1 < 2)).mp (by omega)
      have h2s_lt : 2 ^ (2 * s) < d :=
        (Nat.pow_le_pow_right (by norm_num) (by omega : 2 * s ≤ Nat.clog 2 d - 1)).trans_lt hpow_lt
      have hm_lt_div : (m : ℝ) ≤ (d : ℝ) / (2 : ℝ) ^ s := by
        rw [le_div_iff₀ (by positivity)]
        have h1 : (m : ℝ) ^ 2 < (d : ℝ) := by exact_mod_cast hsmall
        have h2 : ((2 : ℝ) ^ s) ^ 2 < (d : ℝ) := by
          have hcast : ((2 ^ (2 * s) : ℕ) : ℝ) < (d : ℝ) := by exact_mod_cast h2s_lt
          have heq : ((2 : ℝ) ^ s) ^ 2 = ((2 ^ (2 * s) : ℕ) : ℝ) := by
            rw [← pow_mul, mul_comm s 2]; push_cast; rfl
          linarith
        nlinarith [mul_nonneg hm_pos.le (show (0 : ℝ) ≤ (2 : ℝ) ^ s by positivity)]
      have ht_le : (t_s s : ℝ) ≤ (d : ℝ) / (2 : ℝ) ^ s + 1 :=
        le_of_lt (Nat.ceil_lt_add_one (by positivity))
      have h1_le : (1 : ℝ) ≤ (d : ℝ) / (2 : ℝ) ^ s := by
        linarith [show (1 : ℝ) ≤ m by exact_mod_cast (by omega : 1 ≤ m)]
      have hdiv_eq : (d : ℝ) / (2 : ℝ) ^ s = (d : ℝ) * (1 / 2 : ℝ) ^ s := by
        rw [one_div, inv_pow, div_eq_mul_inv]
      linarith
  rw [Nat.cast_sum]
  have hterm : ∀ s ∈ Finset.range J,
      ((4 * n * Δ s * shots s : ℕ) : ℝ) ≤
      (24 * (n : ℝ) ^ 2) * (193 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ) * (1 / 2 : ℝ) ^ s +
        32 * η ^ (-2 : ℤ) * ((s : ℝ) * (1 / 2 : ℝ) ^ s)) := by
    intro s hs
    push_cast
    have hΔs := hΔ_le s hs
    have hshs := hshots_le s
    have h4nd : 4 * (n : ℝ) * (3 * (d : ℝ) * (1 / 2 : ℝ) ^ s) = 24 * (n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ s := by
      dsimp [d]; push_cast; ring
    calc 4 * (n : ℝ) * (Δ s : ℝ) * (shots s : ℝ)
        ≤ (4 * (n : ℝ) * (3 * (d : ℝ) * (1 / 2 : ℝ) ^ s)) *
            (193 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ) + 32 * η ^ (-2 : ℤ) * (s : ℝ)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hΔs (by positivity)) hshs (Nat.cast_nonneg _) (by positivity)
      _ = _ := by rw [h4nd]; ring
  calc ∑ s ∈ Finset.range J, ((4 * n * Δ s * shots s : ℕ) : ℝ)
      ≤ ∑ s ∈ Finset.range J, (24 * (n : ℝ) ^ 2) *
          (193 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ) * (1 / 2 : ℝ) ^ s +
            32 * η ^ (-2 : ℤ) * ((s : ℝ) * (1 / 2 : ℝ) ^ s)) := Finset.sum_le_sum hterm
    _ = (24 * (n : ℝ) ^ 2) *
          (193 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ) * (∑ s ∈ Finset.range J, (1 / 2 : ℝ) ^ s) +
            32 * η ^ (-2 : ℤ) * (∑ s ∈ Finset.range J, (s : ℝ) * (1 / 2 : ℝ) ^ s)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ (24 * (n : ℝ) ^ 2) *
          (193 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ) * 2 + 32 * η ^ (-2 : ℤ) * 2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact add_le_add (mul_le_mul_of_nonneg_left (geom_sum_half_le J) (by positivity))
            (mul_le_mul_of_nonneg_left (weighted_geom_sum_half_le J) (by positivity))
    _ ≤ (24 * (n : ℝ) ^ 2) * (450 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have : 32 * η ^ (-2 : ℤ) * 2 ≤ 64 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ) := by nlinarith
          linarith
    _ ≤ 50000 * (n : ℝ) ^ 2 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ) := by
          have hnn : 0 ≤ (n : ℝ) ^ 2 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ) := by positivity
          linarith [show (24 * (n : ℝ) ^ 2) * (450 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ)) =
              10800 * ((n : ℝ) ^ 2 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ)) by ring,
            show 50000 * (n : ℝ) ^ 2 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ) =
              50000 * ((n : ℝ) ^ 2 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ)) by ring]

private lemma pool_single_prune_part2_copies {n : ℕ} (hn : 2 ≤ n)
    {η ξ : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    (hsmall : (Nat.ceil (16 / η ^ 2)) ^ 2 < 2 * n) :
    let m : ℕ := Nat.ceil (16 / η ^ 2)
    let d : ℕ := 2 * n
    let sRec : ℕ := Nat.ceil (2 * η ^ (-2 : ℤ) * Real.log (8 * (d : ℝ) ^ 3 / ξ))
    ((16 * n * m * sRec + 2 * n * sRec : ℕ) : ℝ) ≤
      150000 * (n : ℝ) ^ 2 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ) := by
  intro m d sRec
  have hn_pos : (0 : ℝ) < n := by positivity
  have hη2_eq : η ^ (-2 : ℤ) = 1 / η ^ 2 := by rw [_root_.zpow_neg, zpow_ofNat, one_div]
  have hη2_ge1 : 1 ≤ η ^ (-2 : ℤ) := by
    rw [hη2_eq, one_le_div (pow_pos hη0 2)]; exact pow_le_one₀ hη0.le hη1.le
  have hm_ge17 : 17 ≤ m := by
    have hlt : (16 : ℝ) < 16 / η ^ 2 := by
      rw [lt_div_iff₀ (pow_pos hη0 2)]; nlinarith
    have : (16 : ℝ) < (m : ℝ) := lt_of_lt_of_le hlt (Nat.le_ceil _)
    have : (16 : ℕ) < m := by exact_mod_cast this
    omega
  have hm_pos : (0 : ℝ) < m := by positivity
  have hpl_ge1 : 1 ≤ paperLog ((m : ℝ) / ξ) := paperLog_ge_one _
  have hln2 : Real.log 2 ≤ 7 / 10 := log_two_le_seven_tenths
  have hd_gt289 : 289 < d := by
    have h289 : 289 ≤ m ^ 2 := by simpa using Nat.pow_le_pow_left hm_ge17 2
    have hlt : m ^ 2 < d := hsmall
    omega
  have hd_pos : (0 : ℝ) < d := by positivity
  have hmlogd : (m : ℝ) * Real.log (d : ℝ) ≤ 4 * (n : ℝ) := by
    have hsqrt_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
    have hm_le_sq : (m : ℝ) ≤ Real.sqrt (d : ℝ) := by
      have : (m : ℝ) ^ 2 ≤ (d : ℝ) := by exact_mod_cast hsmall.le
      have := Real.sqrt_le_sqrt this
      rwa [Real.sqrt_sq hm_pos.le] at this
    have hlog_sq : Real.log (d : ℝ) ≤ 2 * Real.sqrt (d : ℝ) := by
      have heq : Real.log (d : ℝ) = 2 * Real.log (Real.sqrt (d : ℝ)) := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← Real.log_pow, Real.sq_sqrt hd_pos.le]
      rw [heq]
      linarith [Real.log_le_sub_one_of_pos hsqrt_pos]
    calc (m : ℝ) * Real.log (d : ℝ)
        ≤ Real.sqrt (d : ℝ) * (2 * Real.sqrt (d : ℝ)) :=
          mul_le_mul hm_le_sq hlog_sq (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))) hsqrt_pos.le
      _ = 2 * (Real.sqrt (d : ℝ)) ^ 2 := by ring
      _ = 2 * (d : ℝ) := by rw [Real.sq_sqrt hd_pos.le]
      _ = 4 * (n : ℝ) := by dsimp [d]; push_cast; ring
  have hmlog_all : (m : ℝ) * Real.log (8 * (d : ℝ) ^ 3 / ξ) ≤ 20 * (n : ℝ) * paperLog ((m : ℝ) / ξ) := by
    have hsplit : Real.log (8 * (d : ℝ) ^ 3 / ξ) = 3 * Real.log (d : ℝ) + Real.log (8 / ξ) := by
      rw [show 8 * (d : ℝ) ^ 3 / ξ = (d : ℝ) ^ 3 * (8 / ξ) by ring,
        Real.log_mul (by positivity) (by positivity), Real.log_pow]
      push_cast; rfl
    have h8ξ : Real.log (8 / ξ) ≤ paperLog ((m : ℝ) / ξ) := by
      have hle : 8 / ξ ≤ (m : ℝ) / ξ := by
        apply div_le_div_of_nonneg_right _ hξ0.le
        have : (17 : ℝ) ≤ m := by exact_mod_cast hm_ge17
        linarith
      calc Real.log (8 / ξ) ≤ Real.log ((m : ℝ) / ξ) := Real.log_le_log (by positivity) hle
        _ ≤ paperLog ((m : ℝ) / ξ) * Real.log 2 := log_le_paperLog_mul_log_two
        _ ≤ paperLog ((m : ℝ) / ξ) := by nlinarith [paperLog_pos ((m : ℝ) / ξ)]
    have hm_le_n : (m : ℝ) ≤ 2 * (n : ℝ) := by
      have h1 : (m : ℝ) ^ 2 < 2 * (n : ℝ) := by exact_mod_cast hsmall
      nlinarith [show (1 : ℝ) ≤ m by exact_mod_cast (by omega : 1 ≤ m)]
    rw [hsplit, mul_add]
    have h1 : (m : ℝ) * (3 * Real.log (d : ℝ)) ≤ 12 * (n : ℝ) * paperLog ((m : ℝ) / ξ) := by
      have : (m : ℝ) * (3 * Real.log (d : ℝ)) ≤ 12 * (n : ℝ) := by linarith
      nlinarith [hpl_ge1]
    have h2 : (m : ℝ) * Real.log (8 / ξ) ≤ 2 * (n : ℝ) * paperLog ((m : ℝ) / ξ) :=
      mul_le_mul hm_le_n h8ξ (Real.log_nonneg (by rw [one_le_div hξ0]; linarith)) (by positivity)
    have hnp : 0 ≤ (n : ℝ) * paperLog ((m : ℝ) / ξ) := by positivity
    linarith
  have hsRec_le : (sRec : ℝ) ≤ 2 * η ^ (-2 : ℤ) * Real.log (8 * (d : ℝ) ^ 3 / ξ) + 1 :=
    le_of_lt (Nat.ceil_lt_add_one (mul_nonneg (by positivity)
      (Real.log_nonneg (by
        rw [one_le_div hξ0]
        have : (1 : ℝ) ≤ (d : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ d))
        nlinarith))))
  have h18_le : (16 * (n : ℝ) * (m : ℝ) + 2 * (n : ℝ)) ≤ 18 * (n : ℝ) * (m : ℝ) := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
    nlinarith
  have hm_le_2n : (m : ℝ) ≤ 2 * (n : ℝ) := by
    have h1 : (m : ℝ) ^ 2 < 2 * (n : ℝ) := by exact_mod_cast hsmall
    nlinarith [show (1 : ℝ) ≤ m by exact_mod_cast (by omega : 1 ≤ m)]
  push_cast
  calc 16 * (n : ℝ) * (m : ℝ) * (sRec : ℝ) + 2 * (n : ℝ) * (sRec : ℝ)
      = (16 * (n : ℝ) * (m : ℝ) + 2 * (n : ℝ)) * (sRec : ℝ) := by ring
    _ ≤ (18 * (n : ℝ) * (m : ℝ)) * (2 * η ^ (-2 : ℤ) * Real.log (8 * (d : ℝ) ^ 3 / ξ) + 1) :=
        mul_le_mul h18_le hsRec_le (Nat.cast_nonneg _) (by positivity)
    _ = 36 * (n : ℝ) * η ^ (-2 : ℤ) * ((m : ℝ) * Real.log (8 * (d : ℝ) ^ 3 / ξ)) + 18 * (n : ℝ) * (m : ℝ) := by ring
    _ ≤ 36 * (n : ℝ) * η ^ (-2 : ℤ) * (20 * (n : ℝ) * paperLog ((m : ℝ) / ξ)) +
          18 * (n : ℝ) * (2 * (n : ℝ)) := by
        apply add_le_add (mul_le_mul_of_nonneg_left hmlog_all (by positivity))
          (mul_le_mul_of_nonneg_left hm_le_2n (by positivity))
    _ = 720 * ((n : ℝ) ^ 2 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ)) + 36 * (n : ℝ) ^ 2 := by ring
    _ ≤ 150000 * (n : ℝ) ^ 2 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ) := by
        have h1 : 36 * (n : ℝ) ^ 2 ≤ 36 * ((n : ℝ) ^ 2 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ)) := by
          have : 1 ≤ η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ) := by nlinarith
          nlinarith [sq_nonneg (n : ℝ)]
        have hnn : 0 ≤ (n : ℝ) ^ 2 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ) := by positivity
        linarith [show 150000 * (n : ℝ) ^ 2 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ) =
            150000 * ((n : ℝ) ^ 2 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ)) by ring]

private def poolSingleRecProtocol {n : ℕ} (H : FermionicObjective n)
    (i : Fin (2 * n)) (hi : 0 < H.commonWeight i) (m sRec : ℕ) (hsRec : 0 < sRec) :
    Finset (Finset (Fin (2 * n))) × Bool → AdaptiveBatchProtocol (QubitVec n) (Finset (Fin (2 * n)) → ℝ) 1
  | (_, true) => .halt (fun _ => 0)
  | (S, false) =>
      protocolBind (measureSingletonsProtocol H i hi sRec hsRec) fun estSing =>
        protocolMap
          (fun estTrip T => if T ∈ singletonsAt n i then estSing T else estTrip T)
          (recoveryTriplesProtocol H i hi S m sRec hsRec)

private lemma poolSingleRecProtocol_copies_le {n : ℕ} (H : FermionicObjective n)
    (i : Fin (2 * n)) (hi : 0 < H.commonWeight i) (m sRec : ℕ) (hsRec : 0 < sRec)
    (state : Finset (Finset (Fin (2 * n))) × Bool)
    (t : AdaptiveBatchProtocol.Transcript (poolSingleRecProtocol H i hi m sRec hsRec state)) :
    AdaptiveBatchProtocol.transcriptCopies t ≤ 16 * n * m * sRec + 2 * n * sRec := by
  rcases state with ⟨S, b⟩
  cases b
  · dsimp only [poolSingleRecProtocol] at t ⊢
    have hb := transcriptCopies_bind_le'
      (measureSingletonsProtocol H i hi sRec hsRec)
      (fun estSing => protocolMap (fun estTrip T => if T ∈ singletonsAt n i then estSing T else estTrip T)
        (recoveryTriplesProtocol H i hi S m sRec hsRec))
      (measureSingletonsProtocol_copies_le H i hi sRec hsRec)
      (fun _ => transcriptCopies_map_le _ _ (recoveryTriplesProtocol_copies_le H i hi S m sRec hsRec)) t
    omega
  · dsimp only [poolSingleRecProtocol] at t ⊢
    exact Nat.zero_le _

private lemma poolSingleRecProtocol_fail_le {n : ℕ} (hn : 2 ≤ n)
    (H : FermionicObjective n) (i : Fin (2 * n)) (hi : 0 < H.commonWeight i)
    (m sRec : ℕ) (hsRec : 0 < sRec) {η ξ : ℝ} (hη0 : 0 < η) (hξ0 : 0 < ξ)
    (hexp_rec : 2 * Real.exp (-(sRec : ℝ) * η ^ 2 / 2) ≤ ξ / (4 * (2 * (n : ℝ)) ^ 3))
    (ρ : MState (QubitVec n))
    (S : Finset (Finset (Fin (2 * n))))
    (hsubT : S ⊆ triplesAt n i) (hcapS : pairCapOk S m)
    (hMle : (Finset.univ.filter (fun v : Fin (2 * n) => 3 * m ^ 2 < (S.filter (fun e => v ∈ e)).card)).card ≤ 3 * m)
    (hHcov : ∀ e ∈ triplesAt n i, η < |H.componentZ ρ i (insert i e)| →
      e ∈ S ∨ ∃ v ∈ Finset.univ.filter (fun v : Fin (2 * n) => 3 * m ^ 2 < (S.filter (fun e => v ∈ e)).card), v ∈ e) :
    probEvent (AdaptiveBatchProtocol.transcriptLaw (poolSingleRecProtocol H i hi m sRec hsRec (S, false))
        (AdaptiveBatchProtocol.iidSupply ρ))
      (fun t => ∃ T, (T ∈ singletonsAt n i ∨ ∃ e ∈ triplesAt n i, T = insert i e) ∧
        η < |(AdaptiveBatchProtocol.transcriptOut t) T - H.componentZ ρ i T|) ≤ ξ / 2 := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := mul_pos zero_lt_two hn_pos
  have h2n_ge1 : (1 : ℝ) ≤ 2 * (n : ℝ) := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  let badSing : (Finset (Fin (2 * n)) → ℝ) → Prop := fun est =>
    ∃ T ∈ singletonsAt n i, η < |est T - H.componentZ ρ i T|
  let badFinal : (Finset (Fin (2 * n)) → ℝ) → Prop := fun est =>
    ∃ T, (T ∈ singletonsAt n i ∨ ∃ e ∈ triplesAt n i, T = insert i e) ∧
      η < |est T - H.componentZ ρ i T|
  dsimp only [poolSingleRecProtocol]
  have hSing : probEvent (AdaptiveBatchProtocol.transcriptLaw
        (measureSingletonsProtocol H i hi sRec hsRec) (AdaptiveBatchProtocol.iidSupply ρ))
      (fun t => badSing (AdaptiveBatchProtocol.transcriptOut t)) ≤ ξ / 4 := by
    calc _ ≤ (2 * (n : ℝ)) * (2 * Real.exp (-(sRec : ℝ) * η ^ 2 / 2)) :=
          measureSingletonsProtocol_fail_le H i hi sRec hsRec ρ hη0.le
      _ ≤ (2 * (n : ℝ)) * (ξ / (4 * (2 * (n : ℝ)) ^ 3)) :=
          mul_le_mul_of_nonneg_left hexp_rec h2n_pos.le
      _ ≤ ξ / 4 := by
          have hd1 : 2 * (n : ℝ) ≤ (2 * (n : ℝ)) ^ 3 := by nlinarith [sq_nonneg (2 * (n : ℝ))]
          rw [mul_div_assoc', div_le_div_iff₀ (mul_pos (by norm_num) (pow_pos h2n_pos 3)) (by norm_num)]
          nlinarith only [hd1, hξ0]
  have hTrip : ∀ estSing, ¬ badSing estSing →
      probEvent (AdaptiveBatchProtocol.transcriptLaw
        (protocolMap (fun estTrip T => if T ∈ singletonsAt n i then estSing T else estTrip T)
          (recoveryTriplesProtocol H i hi S m sRec hsRec))
        (AdaptiveBatchProtocol.iidSupply ρ))
        (fun t => badFinal (AdaptiveBatchProtocol.transcriptOut t)) ≤ ξ / 4 := by
    intro estSing hgoodS
    rw [probEvent_protocolMap (E := badFinal)]
    refine (probEvent_mono
        (AdaptiveBatchProtocol.transcriptLaw
          (recoveryTriplesProtocol H i hi S m sRec hsRec) (AdaptiveBatchProtocol.iidSupply ρ))
        (F := fun t => ∃ e ∈ triplesAt n i, η < |(AdaptiveBatchProtocol.transcriptOut t) (insert i e) -
          H.componentZ ρ i (insert i e)|) ?_).trans ?_
    · rintro t ⟨T, hT1 | ⟨e, heT, rfl⟩, hTbad⟩
      · exfalso; simp only [hT1, ↓reduceIte] at hTbad; exact hgoodS ⟨T, hT1, hTbad⟩
      · have hnotS : insert i e ∉ singletonsAt n i := by
          intro hS
          rcases Finset.mem_image.mp hS with ⟨j, hj, heq⟩
          have hcard1 : (insert i e).card = 4 := by
            rw [Finset.card_insert_of_notMem (triplesAt_mem_iff.mp heT).2, (triplesAt_mem_iff.mp heT).1]
          have hcard2 : ({i, j} : Finset (Fin (2 * n))).card = 2 :=
            Finset.card_pair (Finset.mem_erase.mp hj).1.symm
          rw [← heq] at hcard1; omega
        simp only [hnotS, ↓reduceIte] at hTbad
        exact ⟨e, heT, hTbad⟩
    · have hrec := recoveryTriplesProtocol_fail_le H i hi S m sRec hsRec ρ hη0.le
        hsubT hcapS hMle hHcov
      calc _ ≤ (2 * (n : ℝ)) ^ 3 * (2 * Real.exp (-(sRec : ℝ) * η ^ 2 / 2)) := hrec
        _ ≤ (2 * (n : ℝ)) ^ 3 * (ξ / (4 * (2 * (n : ℝ)) ^ 3)) :=
            mul_le_mul_of_nonneg_left hexp_rec (pow_nonneg h2n_pos.le 3)
        _ = ξ / 4 := by field_simp [h2n_pos.ne']
  have hc := probEvent_protocolBind_le _ _ (AdaptiveBatchProtocol.iidSupply ρ)
    badSing badFinal (div_nonneg hξ0.le (by norm_num)) hSing hTrip
  change probEvent _ (fun t => badFinal (AdaptiveBatchProtocol.transcriptOut t)) ≤ ξ / 2
  linarith only [hc]

private lemma pool_single_prune_phase_fail_le {n : ℕ}
    (H : FermionicObjective n) (i : Fin (2 * n)) (hi : 0 < H.commonWeight i)
    {η ξ : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    (hsmall : (Nat.ceil (16 / η ^ 2)) ^ 2 < 2 * n)
    (ρ : MState (QubitVec n))
    (W : Finset (Finset (Fin (2 * n))))
    (hBpair : pairCapOk ((triplesAt n i).filter (fun e => η / 4 ≤ |H.componentZ ρ i (insert i e)|))
      (Nat.ceil (16 / η ^ 2)))
    (hW_sub : W ⊆ (triplesAt n i).filter (fun e => η < |H.componentZ ρ i (insert i e)|))
    (hW_card : W.card ≤ 10 * (Nat.ceil (16 / η ^ 2)) ^ 3)
    (Δ shots : ℕ → ℕ) (hshots_pos : ∀ s, 0 < shots s)
    (hΔ_def : ∀ s, Δ s = if s = 0 then 2 * n else Nat.ceil (16 / η ^ 2) + Nat.ceil ((2 * n : ℝ) / (2 : ℝ) ^ s))
    (hexp_s : ∀ s, 2 * Real.exp (-(shots s : ℝ) * (η / 4) ^ 2 / 2) ≤
      ξ / ((2 : ℝ) ^ (10 + s) * (Nat.ceil (16 / η ^ 2) : ℝ) ^ 3)) :
    let d : ℕ := 2 * n
    let J : ℕ := (Nat.clog 2 d + 1) / 2
    let Bset : Finset (Finset (Fin (2 * n))) :=
      (triplesAt n i).filter (fun e => η / 4 ≤ |H.componentZ ρ i (insert i e)|)
    probEvent (AdaptiveBatchProtocol.transcriptLaw (pruneRoundsProtocol H i hi Δ shots hshots_pos η J)
        (AdaptiveBatchProtocol.iidSupply ρ))
      (fun t => (AdaptiveBatchProtocol.transcriptOut t).2 = true ∨
        ¬ ((AdaptiveBatchProtocol.transcriptOut t).1 ⊆ Bset) ∨
        ¬ (W ⊆ (AdaptiveBatchProtocol.transcriptOut t).1)) ≤ 3 * ξ / 8 := by
  intro d J Bset
  set m : ℕ := Nat.ceil (16 / η ^ 2)
  have hm_ge17 : 17 ≤ m := by
    have hlt : (16 : ℝ) < 16 / η ^ 2 := by rw [lt_div_iff₀ (pow_pos hη0 2)]; nlinarith
    have : (16 : ℝ) < (m : ℝ) := lt_of_lt_of_le hlt (Nat.le_ceil _)
    have : (16 : ℕ) < m := by exact_mod_cast this
    omega
  have hm_pos : (0 : ℝ) < m := by positivity
  have hd_gt289 : 289 < d := by
    have h289 : 289 ≤ m ^ 2 := by simpa using Nat.pow_le_pow_left hm_ge17 2
    have hlt : m ^ 2 < d := hsmall
    omega
  have hd_pos : (0 : ℝ) < d := by positivity
  let t_s : ℕ → ℕ := fun s => Nat.ceil ((d : ℝ) / (2 : ℝ) ^ s)
  let p_s : ℕ → ℝ := fun s => ξ / ((2 : ℝ) ^ (10 + s) * (m : ℝ) ^ 3)
  have hp0_eq : p_s 0 = ξ / (1024 * (m : ℝ) ^ 3) := by dsimp [p_s]; norm_num
  have hps_pos : ∀ s, 0 < p_s s := fun s => by dsimp [p_s]; positivity
  have hps_le_p0 : ∀ s, p_s s ≤ p_s 0 := fun s => by
    dsimp [p_s]
    apply div_le_div_of_nonneg_left hξ0.le (mul_pos (pow_pos zero_lt_two _) (pow_pos hm_pos 3))
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (by omega)) (pow_nonneg hm_pos.le 3)
  have hcap_arith := single_pruning_cap_union_bound hm_ge17 hsmall rfl hξ0 hξ1
  let Pprune := pruneRoundsProtocol H i hi Δ shots hshots_pos η J
  let lawP := AdaptiveBatchProtocol.transcriptLaw Pprune (AdaptiveBatchProtocol.iidSupply ρ)
  have habort_le : probEvent lawP (fun t => (AdaptiveBatchProtocol.transcriptOut t).2 = true) ≤ ξ / 8 := by
    refine (pruneRoundsProtocol_abort_le H i hi Δ shots hshots_pos η ρ J).trans ?_
    have hs0_zero : probEvent (AdaptiveBatchProtocol.transcriptLaw
        (pruneRoundsProtocol H i hi Δ shots hshots_pos η 0) (AdaptiveBatchProtocol.iidSupply ρ))
        (fun t => (AdaptiveBatchProtocol.transcriptOut t).2 = false ∧
          ¬ pairCapOk (AdaptiveBatchProtocol.transcriptOut t).1 (Δ 0)) = 0 := by
      rw [probEvent_protocol_eq (show pruneRoundsProtocol H i hi Δ shots hshots_pos η 0 = .halt (triplesAt n i, false) from rfl) _
            (fun p : Finset (Finset (Fin (2 * n))) × Bool => p.2 = false ∧ ¬ pairCapOk p.1 (Δ 0)),
          probEvent_halt (E := fun p : Finset (Finset (Fin (2 * n))) × Bool => p.2 = false ∧ ¬ pairCapOk p.1 (Δ 0))]
      have hok0 : pairCapOk (triplesAt n i) (Δ 0) := by
        rw [hΔ_def 0]; simp only [↓reduceIte]; exact pairCapOk_triplesAt i
      simp [hok0]
    have hper_s : ∀ s ∈ Finset.Ico 1 J,
        probEvent (AdaptiveBatchProtocol.transcriptLaw
            (pruneRoundsProtocol H i hi Δ shots hshots_pos η s) (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => (AdaptiveBatchProtocol.transcriptOut t).2 = false ∧
            ¬ pairCapOk (AdaptiveBatchProtocol.transcriptOut t).1 (Δ s)) ≤
          (d : ℝ) ^ 2 * ((d.choose (t_s s) : ℝ) * (p_s 0) ^ (s * t_s s)) := by
      intro s hs
      have hs1 : 1 ≤ s := (Finset.mem_Ico.mp hs).1
      have hs0 : s ≠ 0 := by omega
      have hts_pos : 1 ≤ t_s s := Nat.ceil_pos.mpr (div_pos hd_pos (pow_pos zero_lt_two s))
      let lawS := AdaptiveBatchProtocol.transcriptLaw
        (pruneRoundsProtocol H i hi Δ shots hshots_pos η s) (AdaptiveBatchProtocol.iidSupply ρ)
      let falsePool : Fin (2 * n) × Fin (2 * n) → Finset (Finset (Fin (2 * n))) := fun uw =>
        ((triplesAt n i) \ Bset).filter (fun e => uw.1 ∈ e ∧ uw.2 ∈ e)
      have hsub_ev : probEvent lawS (fun t => (AdaptiveBatchProtocol.transcriptOut t).2 = false ∧
            ¬ pairCapOk (AdaptiveBatchProtocol.transcriptOut t).1 (Δ s)) ≤
          probEvent lawS (fun t => (∃ uw ∈ (Finset.univ : Finset (Fin (2 * n) × Fin (2 * n))),
              uw.1 ≠ uw.2 ∧ ∃ F ∈ (falsePool uw).powersetCard (t_s s),
                F ⊆ (AdaptiveBatchProtocol.transcriptOut t).1) ∨
            ¬ ((AdaptiveBatchProtocol.transcriptOut t).1 ⊆ triplesAt n i)) := by
        apply probEvent_mono
        rintro t ⟨_, hnotcap⟩
        by_cases hsubT : (AdaptiveBatchProtocol.transcriptOut t).1 ⊆ triplesAt n i
        · left
          unfold pairCapOk at hnotcap; push Not at hnotcap
          rcases hnotcap with ⟨u, w, huw, hdeg_gt⟩
          unfold pairDegree at hdeg_gt
          rw [hΔ_def s, ite_eq_right hs0] at hdeg_gt
          have hcast_d : ((2 * n : ℝ) / (2 : ℝ) ^ s) = ((d : ℝ) / (2 : ℝ) ^ s) := by dsimp [d]; push_cast; rfl
          rw [hcast_d] at hdeg_gt
          let St := (AdaptiveBatchProtocol.transcriptOut t).1
          have hdeg_gt' : m + t_s s < (St.filter (fun e => u ∈ e ∧ w ∈ e)).card := hdeg_gt
          have hsplit : (St.filter (fun e => u ∈ e ∧ w ∈ e)).card ≤
              (Bset.filter (fun e => u ∈ e ∧ w ∈ e)).card + ((St ∩ falsePool (u, w))).card := by
            have hsubU : St.filter (fun e => u ∈ e ∧ w ∈ e) ⊆
                Bset.filter (fun e => u ∈ e ∧ w ∈ e) ∪ (St ∩ falsePool (u, w)) := by
              intro e he
              rcases Finset.mem_filter.mp he with ⟨heSt, huw_e⟩
              by_cases heB : e ∈ Bset
              · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heB, huw_e⟩)
              · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨heSt,
                  Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hsubT heSt, heB⟩, huw_e⟩⟩)
            exact (Finset.card_le_card hsubU).trans (Finset.card_union_le _ _)
          have hBdeg : (Bset.filter (fun e => u ∈ e ∧ w ∈ e)).card ≤ m := hBpair u w huw
          have hge_ts : t_s s ≤ (St ∩ falsePool (u, w)).card := by omega
          obtain ⟨F, hFsub, hFcard⟩ := Finset.exists_subset_card_eq hge_ts
          refine ⟨(u, w), Finset.mem_univ _, huw, F,
            Finset.mem_powersetCard.mpr ⟨hFsub.trans Finset.inter_subset_right, hFcard⟩,
            hFsub.trans Finset.inter_subset_left⟩
        · exact Or.inr hsubT
      refine hsub_ev.trans ((probEvent_union_le lawS _ _).trans ?_)
      rw [pruneRoundsProtocol_sub_triplesAt H i hi Δ shots hshots_pos η ρ s, add_zero]
      refine (probEvent_biUnion_le lawS (Finset.univ : Finset (Fin (2 * n) × Fin (2 * n))) _).trans ?_
      have hper_uw : ∀ uw : Fin (2 * n) × Fin (2 * n),
          probEvent lawS (fun t => uw.1 ≠ uw.2 ∧ ∃ F ∈ (falsePool uw).powersetCard (t_s s),
              F ⊆ (AdaptiveBatchProtocol.transcriptOut t).1) ≤
            (d.choose (t_s s) : ℝ) * (p_s 0) ^ (s * t_s s) := by
        intro uw
        by_cases huw : uw.1 ≠ uw.2
        · have hsimp_ev : probEvent lawS (fun t => uw.1 ≠ uw.2 ∧ ∃ F ∈ (falsePool uw).powersetCard (t_s s),
              F ⊆ (AdaptiveBatchProtocol.transcriptOut t).1) =
              probEvent lawS (fun t => ∃ F ∈ (falsePool uw).powersetCard (t_s s),
                F ⊆ (AdaptiveBatchProtocol.transcriptOut t).1) := by
            congr 1; funext t; exact propext ⟨fun h => h.2, fun h => ⟨huw, h⟩⟩
          rw [hsimp_ev]
          refine (probEvent_biUnion_le lawS ((falsePool uw).powersetCard (t_s s)) _).trans ?_
          have hperF : ∀ F ∈ (falsePool uw).powersetCard (t_s s),
              probEvent lawS (fun t => F ⊆ (AdaptiveBatchProtocol.transcriptOut t).1) ≤
                (p_s 0) ^ (s * t_s s) := by
            intro F hF
            rcases Finset.mem_powersetCard.mp hF with ⟨hFsub, hFcard⟩
            have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
            have hFfalse : ∀ e ∈ F, |H.componentZ ρ i (insert i e)| < η / 4 := by
              intro e heF
              have hm := Finset.mem_sdiff.mp (Finset.mem_filter.mp (hFsub heF)).1
              by_contra hge; push Not at hge
              exact hm.2 (Finset.mem_filter.mpr ⟨hm.1, hge⟩)
            have hFsep : F.card = 1 ∨ ∃ u w : Fin (2 * n), u ≠ w ∧ ∀ e ∈ F, u ∈ e ∧ w ∈ e :=
              Or.inr ⟨uw.1, uw.2, huw, fun e heF => (Finset.mem_filter.mp (hFsub heF)).2⟩
            have hj := pruneRoundsProtocol_joint_false_le H i hi Δ shots hshots_pos hη0 ρ F hFne hFfalse hFsep s
            refine hj.trans ?_
            calc ∏ a ∈ Finset.range s, (2 * Real.exp (-(shots a : ℝ) * (η / 4) ^ 2 / 2)) ^ F.card
                ≤ ∏ _a ∈ Finset.range s, (p_s 0) ^ (t_s s) := by
                  refine finset_prod_le_prod_nonneg
                    (fun _ _ => pow_nonneg (mul_nonneg zero_le_two (Real.exp_pos _).le) _) ?_
                  intro a _
                  rw [hFcard]
                  exact pow_le_pow_left₀ (mul_nonneg zero_le_two (Real.exp_pos _).le)
                    ((hexp_s a).trans (hps_le_p0 a)) _
              _ = ((p_s 0) ^ (t_s s)) ^ s := by rw [Finset.prod_const, Finset.card_range]
              _ = (p_s 0) ^ (s * t_s s) := by rw [← pow_mul, mul_comm]
          have hfp_card : (falsePool uw).card ≤ d :=
            (Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)).trans
              (pairCapOk_triplesAt i uw.1 uw.2 huw)
          calc ∑ F ∈ (falsePool uw).powersetCard (t_s s), _
              ≤ ∑ _F ∈ (falsePool uw).powersetCard (t_s s), (p_s 0) ^ (s * t_s s) := Finset.sum_le_sum hperF
            _ = (((falsePool uw).card.choose (t_s s)) : ℝ) * (p_s 0) ^ (s * t_s s) := by
                rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard]
            _ ≤ (d.choose (t_s s) : ℝ) * (p_s 0) ^ (s * t_s s) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_choose (t_s s) hfp_card)
                  (pow_nonneg (hps_pos 0).le _)
        · simp only [huw, false_and, probEvent, Finset.filter_false, Finset.sum_empty]
          exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hps_pos 0).le _)
      calc ∑ uw : Fin (2 * n) × Fin (2 * n), _
          ≤ ∑ _uw : Fin (2 * n) × Fin (2 * n), ((d.choose (t_s s) : ℝ) * (p_s 0) ^ (s * t_s s)) :=
            Finset.sum_le_sum fun uw _ => hper_uw uw
        _ = (d : ℝ) ^ 2 * ((d.choose (t_s s) : ℝ) * (p_s 0) ^ (s * t_s s)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
            dsimp [d]; push_cast; ring
    have hJ_pos : 1 ≤ J := by
      have hclog_ge1 : 1 ≤ Nat.clog 2 d := by
        by_contra h0; push Not at h0
        have hcz : Nat.clog 2 d = 0 := by omega
        have := Nat.le_pow_clog (by norm_num : 1 < 2) d; rw [hcz] at this; omega
      omega
    have hsplit_range : Finset.range J = insert 0 (Finset.Ico 1 J) := by
      ext s; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit_range, Finset.sum_insert (by simp), hs0_zero, zero_add]
    refine (Finset.sum_le_sum hper_s).trans ?_
    simp_rw [hp0_eq]
    exact hcap_arith.1
  have hfalse_le : probEvent lawP (fun t => ¬ ((AdaptiveBatchProtocol.transcriptOut t).1 ⊆ Bset)) ≤ ξ / 8 := by
    have hsub_ev : probEvent lawP (fun t => ¬ ((AdaptiveBatchProtocol.transcriptOut t).1 ⊆ Bset)) ≤
        probEvent lawP (fun t => (∃ e ∈ (triplesAt n i) \ Bset, e ∈ (AdaptiveBatchProtocol.transcriptOut t).1) ∨
            ¬ ((AdaptiveBatchProtocol.transcriptOut t).1 ⊆ triplesAt n i)) := by
      apply probEvent_mono
      intro t ht
      by_cases hsubT : (AdaptiveBatchProtocol.transcriptOut t).1 ⊆ triplesAt n i
      · left
        rw [Finset.subset_iff] at ht; push Not at ht
        rcases ht with ⟨e, he1, heB⟩
        exact ⟨e, Finset.mem_sdiff.mpr ⟨hsubT he1, heB⟩, he1⟩
      · exact Or.inr hsubT
    refine hsub_ev.trans ((probEvent_union_le lawP _ _).trans ?_)
    rw [pruneRoundsProtocol_sub_triplesAt H i hi Δ shots hshots_pos η ρ J, add_zero]
    refine (probEvent_biUnion_le lawP ((triplesAt n i) \ Bset) _).trans ?_
    have hper_e : ∀ e ∈ (triplesAt n i) \ Bset,
        probEvent lawP (fun t => e ∈ (AdaptiveBatchProtocol.transcriptOut t).1) ≤ (p_s 0) ^ J := by
      intro e he
      have heT : e ∈ triplesAt n i := (Finset.mem_sdiff.mp he).1
      have heNotB : e ∉ Bset := (Finset.mem_sdiff.mp he).2
      have hfz : |H.componentZ ρ i (insert i e)| < η / 4 := by
        by_contra hge; push Not at hge; exact heNotB (Finset.mem_filter.mpr ⟨heT, hge⟩)
      have hrew : probEvent lawP (fun t => e ∈ (AdaptiveBatchProtocol.transcriptOut t).1) =
          probEvent lawP (fun t => ({e} : Finset _) ⊆ (AdaptiveBatchProtocol.transcriptOut t).1) := by
        congr 1; funext t; exact propext Finset.singleton_subset_iff.symm
      rw [hrew]
      have hj := pruneRoundsProtocol_joint_false_le H i hi Δ shots hshots_pos hη0 ρ {e}
        (Finset.singleton_nonempty e)
        (fun e' he' => by rw [Finset.mem_singleton.mp he']; exact hfz)
        (Or.inl (Finset.card_singleton e)) J
      refine hj.trans ?_
      calc ∏ a ∈ Finset.range J, (2 * Real.exp (-(shots a : ℝ) * (η / 4) ^ 2 / 2)) ^ ({e} : Finset _).card
          ≤ ∏ _a ∈ Finset.range J, p_s 0 := by
            refine finset_prod_le_prod_nonneg
              (fun _ _ => pow_nonneg (mul_nonneg zero_le_two (Real.exp_pos _).le) _) ?_
            intro a _
            rw [Finset.card_singleton, pow_one]
            exact (hexp_s a).trans (hps_le_p0 a)
        _ = (p_s 0) ^ J := by rw [Finset.prod_const, Finset.card_range]
    calc ∑ e ∈ (triplesAt n i) \ Bset, _
        ≤ ∑ _e ∈ (triplesAt n i) \ Bset, (p_s 0) ^ J := Finset.sum_le_sum hper_e
      _ = (((triplesAt n i) \ Bset).card : ℝ) * (p_s 0) ^ J := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (d : ℝ) ^ 3 * (p_s 0) ^ J :=
          mul_le_mul_of_nonneg_right
            (by exact_mod_cast (Finset.card_le_card Finset.sdiff_subset).trans (card_triplesAt_le n i))
            (pow_nonneg (hps_pos 0).le J)
      _ ≤ ξ / 8 := by rw [hp0_eq]; exact hcap_arith.2
  have hwit_le : probEvent lawP
      (fun t => (AdaptiveBatchProtocol.transcriptOut t).2 = false ∧ ¬ (W ⊆ (AdaptiveBatchProtocol.transcriptOut t).1)) ≤
      ξ / 8 := by
    have hsub_ev : probEvent lawP
        (fun t => (AdaptiveBatchProtocol.transcriptOut t).2 = false ∧ ¬ (W ⊆ (AdaptiveBatchProtocol.transcriptOut t).1)) ≤
        probEvent lawP
          (fun t => ∃ e ∈ W, (AdaptiveBatchProtocol.transcriptOut t).2 = false ∧
            e ∉ (AdaptiveBatchProtocol.transcriptOut t).1) := by
      apply probEvent_mono
      rintro t ⟨hfalse, hnotW⟩
      rw [Finset.subset_iff] at hnotW; push Not at hnotW
      rcases hnotW with ⟨e, heW, heNot⟩
      exact ⟨e, heW, hfalse, heNot⟩
    refine hsub_ev.trans ((probEvent_biUnion_le lawP W _).trans ?_)
    have hper_w : ∀ e ∈ W,
        probEvent lawP
          (fun t => (AdaptiveBatchProtocol.transcriptOut t).2 = false ∧
            e ∉ (AdaptiveBatchProtocol.transcriptOut t).1) ≤ 2 * p_s 0 := by
      intro e heW
      have heH := hW_sub heW
      have heT : e ∈ triplesAt n i := (Finset.mem_filter.mp heH).1
      have hHz : η < |H.componentZ ρ i (insert i e)| := (Finset.mem_filter.mp heH).2
      refine (pruneRoundsProtocol_witness_drop_le H i hi Δ shots hshots_pos hη0 ρ heT hHz J).trans ?_
      have hsum_le : ∑ s ∈ Finset.range J, 2 * Real.exp (-(shots s : ℝ) * (η / 4) ^ 2 / 2) ≤
          p_s 0 * ∑ s ∈ Finset.range J, (1 / 2 : ℝ) ^ s := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun s _ => ?_
        refine (hexp_s s).trans ?_
        have heq : p_s s = p_s 0 * (1 / 2 : ℝ) ^ s := by
          dsimp [p_s]; rw [pow_add, one_div, inv_pow]; field_simp [hξ0.ne', hm_pos.ne']
        exact le_of_eq heq
      have hg := mul_le_mul_of_nonneg_left (geom_sum_half_le J) (hps_pos 0).le
      linarith only [hsum_le, hg]
    calc ∑ e ∈ W, _ ≤ ∑ _e ∈ W, (2 * p_s 0) := Finset.sum_le_sum hper_w
      _ = (W.card : ℝ) * (2 * p_s 0) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (10 * (m : ℝ) ^ 3) * (2 * (ξ / (1024 * (m : ℝ) ^ 3))) := by
          rw [← hp0_eq]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hW_card) (mul_nonneg zero_le_two (hps_pos 0).le)
      _ = 20 * ξ / 1024 := by field_simp [hm_pos.ne']; ring
      _ ≤ ξ / 8 := by linarith only [hξ0]
  have h1 : probEvent lawP
        (fun t => (AdaptiveBatchProtocol.transcriptOut t).2 = true ∨
          ¬ ((AdaptiveBatchProtocol.transcriptOut t).1 ⊆ Bset) ∨
          ¬ (W ⊆ (AdaptiveBatchProtocol.transcriptOut t).1)) ≤
      probEvent lawP
        (fun t => ((AdaptiveBatchProtocol.transcriptOut t).2 = true ∨
          ¬ ((AdaptiveBatchProtocol.transcriptOut t).1 ⊆ Bset)) ∨
          ((AdaptiveBatchProtocol.transcriptOut t).2 = false ∧
            ¬ (W ⊆ (AdaptiveBatchProtocol.transcriptOut t).1))) := by
    apply probEvent_mono
    intro t ht
    rcases ht with h1 | h2 | h3
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · by_cases hab : (AdaptiveBatchProtocol.transcriptOut t).2 = true
      · exact Or.inl (Or.inl hab)
      · exact Or.inr ⟨Bool.eq_false_iff.mpr hab, h3⟩
  have hu1 := probEvent_union_le lawP
    (fun t => (AdaptiveBatchProtocol.transcriptOut t).2 = true ∨ ¬ ((AdaptiveBatchProtocol.transcriptOut t).1 ⊆ Bset))
    (fun t => (AdaptiveBatchProtocol.transcriptOut t).2 = false ∧ ¬ (W ⊆ (AdaptiveBatchProtocol.transcriptOut t).1))
  have hu2 := probEvent_union_le lawP
    (fun t => (AdaptiveBatchProtocol.transcriptOut t).2 = true)
    (fun t => ¬ ((AdaptiveBatchProtocol.transcriptOut t).1 ⊆ Bset))
  linarith only [h1, hu1, hu2, habort_le, hfalse_le, hwit_le]

private theorem pool_single_fixed_index_prune {n : ℕ} (hn : 2 ≤ n)
    (H : FermionicObjective n) (i : Fin (2 * n)) (hi : 0 < H.commonWeight i)
    {η ξ : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    (hsmall : (Nat.ceil (16 / η ^ 2)) ^ 2 < 2 * n) :
    let m : ℕ := Nat.ceil (16 / η ^ 2)
    ∃ (N : ℕ) (P : AdaptiveBatchProtocol (QubitVec n) (Finset (Fin (2 * n)) → ℝ) 1),
      (N : ℝ) ≤ 200000 * (n : ℝ) ^ 2 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ) ∧
      (∀ t : AdaptiveBatchProtocol.Transcript P, AdaptiveBatchProtocol.transcriptCopies t ≤ N) ∧
      ∀ ρ : MState (QubitVec n),
        probEvent (AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => ∀ T : Finset (Fin (2 * n)),
            (T ∈ singletonsAt n i ∨ ∃ e ∈ triplesAt n i, T = insert i e) →
            |(AdaptiveBatchProtocol.transcriptOut t) T - H.componentZ ρ i T| ≤ η) ≥ 1 - ξ := by
  classical
  intro m
  have hn_pos : (0 : ℝ) < n := by positivity
  have hη2_eq : η ^ (-2 : ℤ) = 1 / η ^ 2 := by rw [_root_.zpow_neg, zpow_ofNat, one_div]
  have hm_ge17 : 17 ≤ m := by
    have hlt : (16 : ℝ) < 16 / η ^ 2 := by rw [lt_div_iff₀ (pow_pos hη0 2)]; nlinarith
    have : (16 : ℝ) < (m : ℝ) := lt_of_lt_of_le hlt (Nat.le_ceil _)
    have : (16 : ℕ) < m := by exact_mod_cast this
    omega
  have hm_pos : (0 : ℝ) < m := by positivity
  let d : ℕ := 2 * n
  let J : ℕ := (Nat.clog 2 d + 1) / 2
  let t_s : ℕ → ℕ := fun s => Nat.ceil ((d : ℝ) / (2 : ℝ) ^ s)
  let Δ : ℕ → ℕ := fun s => if s = 0 then d else m + t_s s
  let p_s : ℕ → ℝ := fun s => ξ / ((2 : ℝ) ^ (10 + s) * (m : ℝ) ^ 3)
  let shots : ℕ → ℕ := fun s => Nat.ceil (32 * η ^ (-2 : ℤ) * Real.log (2 / p_s s))
  let sRec : ℕ := Nat.ceil (2 * η ^ (-2 : ℤ) * Real.log (8 * (d : ℝ) ^ 3 / ξ))
  have hd_gt289 : 289 < d := by
    have h289 : 289 ≤ m ^ 2 := by simpa using Nat.pow_le_pow_left hm_ge17 2
    have hlt : m ^ 2 < d := hsmall
    omega
  have hd_pos : (0 : ℝ) < d := by positivity
  have hps_pos : ∀ s, 0 < p_s s := fun s => by dsimp [p_s]; positivity
  have hps_lt1 : ∀ s, p_s s < 1 := fun s => by
    dsimp [p_s]
    rw [div_lt_one (by positivity)]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (10 + s) := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ (m : ℝ) ^ 3 := one_le_pow₀ (by linarith [show (17 : ℝ) ≤ m by exact_mod_cast hm_ge17])
    nlinarith
  have hshots_pos : ∀ s, 0 < shots s := fun s => by
    dsimp [shots]
    refine Nat.ceil_pos.mpr (mul_pos (by positivity) (Real.log_pos ?_))
    rw [one_lt_div (hps_pos s)]; linarith [hps_lt1 s]
  have hsRec_pos : 0 < sRec := by
    dsimp [sRec]
    refine Nat.ceil_pos.mpr (mul_pos (by positivity) (Real.log_pos ?_))
    rw [one_lt_div hξ0]
    have : (1 : ℝ) ≤ (d : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ d))
    nlinarith
  have hexp_s : ∀ s, 2 * Real.exp (-(shots s : ℝ) * (η / 4) ^ 2 / 2) ≤ p_s s := by
    intro s
    have hge : 32 * η ^ (-2 : ℤ) * Real.log (2 / p_s s) ≤ (shots s : ℝ) := Nat.le_ceil _
    have harg : -(shots s : ℝ) * (η / 4) ^ 2 / 2 ≤ -Real.log (2 / p_s s) := by
      have hmul := mul_le_mul_of_nonneg_right hge (div_nonneg (sq_nonneg (η / 4)) zero_le_two)
      have hsimp : 32 * η ^ (-2 : ℤ) * Real.log (2 / p_s s) * ((η / 4) ^ 2 / 2) = Real.log (2 / p_s s) := by
        rw [hη2_eq]; field_simp [hη0.ne']; ring
      linarith only [hmul, hsimp]
    calc 2 * Real.exp (-(shots s : ℝ) * (η / 4) ^ 2 / 2)
        ≤ 2 * Real.exp (-Real.log (2 / p_s s)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) zero_le_two
      _ = 2 * (2 / p_s s)⁻¹ := by rw [Real.exp_neg, Real.exp_log (div_pos zero_lt_two (hps_pos s))]
      _ = p_s s := by field_simp [(hps_pos s).ne']
  have hexp_rec : 2 * Real.exp (-(sRec : ℝ) * η ^ 2 / 2) ≤ ξ / (4 * (2 * (n : ℝ)) ^ 3) := by
    have hd_eq : (d : ℝ) = 2 * (n : ℝ) := by dsimp [d]; push_cast; ring
    have hge : 2 * η ^ (-2 : ℤ) * Real.log (8 * (d : ℝ) ^ 3 / ξ) ≤ (sRec : ℝ) := Nat.le_ceil _
    have harg : -(sRec : ℝ) * η ^ 2 / 2 ≤ -Real.log (8 * (d : ℝ) ^ 3 / ξ) := by
      have hmul := mul_le_mul_of_nonneg_right hge (div_nonneg (sq_nonneg η) zero_le_two)
      have hsimp : 2 * η ^ (-2 : ℤ) * Real.log (8 * (d : ℝ) ^ 3 / ξ) * (η ^ 2 / 2) =
          Real.log (8 * (d : ℝ) ^ 3 / ξ) := by rw [hη2_eq]; field_simp [hη0.ne']
      linarith only [hmul, hsimp]
    calc 2 * Real.exp (-(sRec : ℝ) * η ^ 2 / 2)
        ≤ 2 * Real.exp (-Real.log (8 * (d : ℝ) ^ 3 / ξ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) zero_le_two
      _ = 2 * (8 * (d : ℝ) ^ 3 / ξ)⁻¹ := by
          rw [Real.exp_neg, Real.exp_log (div_pos (mul_pos (by norm_num) (pow_pos hd_pos 3)) hξ0)]
      _ = ξ / (4 * (d : ℝ) ^ 3) := by field_simp [hξ0.ne', hd_pos.ne']; ring
      _ = ξ / (4 * (2 * (n : ℝ)) ^ 3) := by rw [hd_eq]
  have hcopies_bound : (((∑ s ∈ Finset.range J, 4 * n * Δ s * shots s) + (16 * n * m * sRec + 2 * n * sRec) : ℕ) : ℝ) ≤
      200000 * (n : ℝ) ^ 2 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ) := by
    rw [Nat.cast_add]
    have h1 := pool_single_prune_part1_copies hn hη0 hη1 hξ0 hξ1 hsmall
    have h2 := pool_single_prune_part2_copies hn hη0 hη1 hξ0 hξ1 hsmall
    exact (add_le_add h1 h2).trans (le_of_eq (by ring))
  let Pprune := pruneRoundsProtocol H i hi Δ shots hshots_pos η J
  let Prec := poolSingleRecProtocol H i hi m sRec hsRec_pos
  let Pfull := protocolBind Pprune Prec
  let Ntot : ℕ := (∑ s ∈ Finset.range J, 4 * n * Δ s * shots s) + (16 * n * m * sRec + 2 * n * sRec)
  refine ⟨Ntot, Pfull, hcopies_bound, ?_, ?_⟩
  · intro t
    exact transcriptCopies_bind_le' Pprune Prec
      (pruneRoundsProtocol_copies_le H i hi Δ shots hshots_pos η J)
      (poolSingleRecProtocol_copies_le H i hi m sRec hsRec_pos) t
  · intro ρ
    rw [ge_iff_le]
    obtain ⟨_, hBpair, C, W, hC_card, hW_sub, hW_card, hWitness⟩ :=
      single_witness_structure H i ρ hη0 hη1
    let Bset : Finset (Finset (Fin (2 * n))) :=
      (triplesAt n i).filter (fun e => η / 4 ≤ |H.componentZ ρ i (insert i e)|)
    let badPrune : (Finset (Finset (Fin (2 * n))) × Bool) → Prop := fun st =>
      st.2 = true ∨ ¬ (st.1 ⊆ Bset) ∨ ¬ (W ⊆ st.1)
    let badFinal : (Finset (Fin (2 * n)) → ℝ) → Prop := fun est =>
      ∃ T, (T ∈ singletonsAt n i ∨ ∃ e ∈ triplesAt n i, T = insert i e) ∧
        η < |est T - H.componentZ ρ i T|
    have hcompl : 1 - probEvent (AdaptiveBatchProtocol.transcriptLaw Pfull (AdaptiveBatchProtocol.iidSupply ρ))
        (fun t => ∀ T, (T ∈ singletonsAt n i ∨ ∃ e ∈ triplesAt n i, T = insert i e) →
          |(AdaptiveBatchProtocol.transcriptOut t) T - H.componentZ ρ i T| ≤ η) =
        probEvent (AdaptiveBatchProtocol.transcriptLaw Pfull (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => badFinal (AdaptiveBatchProtocol.transcriptOut t)) := by
      rw [← probEvent_compl]; congr 1; funext t; apply propext
      simp only [badFinal, not_forall, not_le]
      exact exists_congr fun T => ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩
    suffices hbad : probEvent (AdaptiveBatchProtocol.transcriptLaw Pfull (AdaptiveBatchProtocol.iidSupply ρ))
        (fun t => badFinal (AdaptiveBatchProtocol.transcriptOut t)) ≤ ξ by linarith only [hcompl, hbad]
    have hPrune_fail : probEvent (AdaptiveBatchProtocol.transcriptLaw Pprune (AdaptiveBatchProtocol.iidSupply ρ))
        (fun t => badPrune (AdaptiveBatchProtocol.transcriptOut t)) ≤ 3 * ξ / 8 :=
      pool_single_prune_phase_fail_le H i hi hη0 hη1 hξ0 hξ1 hsmall ρ W hBpair hW_sub hW_card
        Δ shots hshots_pos
        (fun s => by dsimp only [Δ, d, t_s]; split_ifs <;> simp [m])
        hexp_s
    have hRec_fail : ∀ st, ¬ badPrune st →
        probEvent (AdaptiveBatchProtocol.transcriptLaw (Prec st) (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => badFinal (AdaptiveBatchProtocol.transcriptOut t)) ≤ ξ / 2 := by
      rintro ⟨S, b⟩ hgood
      have hb : b = false := Bool.eq_false_iff.mpr fun h => hgood (Or.inl h)
      subst hb
      have hSB : S ⊆ Bset := by by_contra h; exact hgood (Or.inr (Or.inl h))
      have hWS : W ⊆ S := by by_contra h; exact hgood (Or.inr (Or.inr h))
      have hsubT : S ⊆ triplesAt n i := hSB.trans (Finset.filter_subset _ _)
      have hcapS : pairCapOk S m := fun u v huv =>
        (Finset.card_le_card (Finset.filter_subset_filter _ hSB)).trans (hBpair u v huv)
      obtain ⟨hMC, hHcov⟩ := hWitness S hSB hWS
      have hMle : (Finset.univ.filter (fun v : Fin (2 * n) => 3 * m ^ 2 < (S.filter (fun e => v ∈ e)).card)).card ≤
          3 * m := (Finset.card_le_card hMC).trans hC_card
      exact poolSingleRecProtocol_fail_le hn H i hi m sRec hsRec_pos hη0 hξ0 hexp_rec ρ S hsubT hcapS hMle
        (fun e heT hHz => hHcov e (Finset.mem_filter.mpr ⟨heT, hHz⟩))
    have hcomb := probEvent_protocolBind_le Pprune Prec (AdaptiveBatchProtocol.iidSupply ρ)
      badPrune badFinal (div_nonneg hξ0.le zero_le_two) hPrune_fail hRec_fail
    linarith only [hcomb, hξ0]

/-- **Fixed-index single-copy protocol (`app_pool.tex:180–248`):**
    For any `n ≥ 2`, active index `i` (`u_i > 0`), tolerance `0 < η < 1`, and failure budget
    `0 < ξ < 1`, constructs a genuine single-copy adaptive protocol (`B = 1`) using at most
    `200000 * n^2 * η^(-2) * paperLog (m / ξ)` copies (with `m = ⌈16 / η^2⌉₊`) that estimates
    `z_{i, T}` to additive error `≤ η` simultaneously for all singletons `{i, j}` and quartics
    `insert i e` (`e ∈ triplesAt n i`) with probability at least `1 - ξ`. -/
theorem pool_single_fixed_index {n : ℕ} (hn : 2 ≤ n)
    (H : FermionicObjective n) (i : Fin (2 * n)) (hi : 0 < H.commonWeight i)
    {η ξ : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hξ0 : 0 < ξ) (hξ1 : ξ < 1) :
    let m : ℕ := Nat.ceil (16 / η ^ 2)
    ∃ (N : ℕ) (P : AdaptiveBatchProtocol (QubitVec n) (Finset (Fin (2 * n)) → ℝ) 1),
      (N : ℝ) ≤ 200000 * (n : ℝ) ^ 2 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ) ∧
      (∀ t : AdaptiveBatchProtocol.Transcript P, AdaptiveBatchProtocol.transcriptCopies t ≤ N) ∧
      ∀ ρ : MState (QubitVec n),
        probEvent (AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => ∀ T : Finset (Fin (2 * n)),
            (T ∈ singletonsAt n i ∨ ∃ e ∈ triplesAt n i, T = insert i e) →
            |(AdaptiveBatchProtocol.transcriptOut t) T - H.componentZ ρ i T| ≤ η) ≥ 1 - ξ := by
  by_cases hsmall : 2 * n ≤ (Nat.ceil (16 / η ^ 2)) ^ 2
  · exact pool_single_fixed_index_small hn H i hi hη0 hη1 hξ0 hξ1 hsmall
  · exact pool_single_fixed_index_prune hn H i hi hη0 hη1 hξ0 hξ1 (not_le.mp hsmall)

/-- **Item 4 (`pool_single_full_list_ub`, `app_pool.tex:163–249`):**
    Single-copy full-list gradient estimation in `O(n^2 L^2 paperLog((2 + s) / δ))` copies
    (`s = min(n, L)`, batch size `B = 1`) for any even ≤2-body fermionic objective `H`
    (`λ_H > 0`, `n ≥ 2`, `L = λ_H / ε ≥ 1`, `0 < δ < 1`):
    takes the cheaper of random perfect Majorana matching (`L ≥ n`) and per-index multi-round
    witness-preserving pair-cap pruning (`L < n`), achieving `|est T - g(Q_T)| ≤ ε / 2`
    simultaneously for every quadratic and quartic Majorana word `Q_T` (hence error `≤ ε` for
    every single and double excitation `F - F†`) with probability at least `1 - δ`. -/
theorem pool_single_full_list_ub {n : ℕ} (hn : 2 ≤ n)
    (H : FermionicObjective n) (hlam : 0 < H.lambdaH)
    {ε δ : ℝ} (hε : 0 < ε) (hL : 1 ≤ H.lambdaH / ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let L := H.lambdaH / ε
    let s := min (n : ℝ) L
    ∃ (N : ℕ) (P : AdaptiveBatchProtocol (QubitVec n) (Finset (Fin (2 * n)) → ℝ) 1),
      (N : ℝ) ≤ 10 ^ 9 * (n : ℝ) ^ 2 * L ^ 2 * paperLog ((2 + s) / δ) ∧
      (∀ t : AdaptiveBatchProtocol.Transcript P, AdaptiveBatchProtocol.transcriptCopies t ≤ N) ∧
      ∀ ρ : MState (QubitVec n),
        probEvent (AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => ∀ T : Finset (Fin (2 * n)), (T.card = 2 ∨ T.card = 4) →
            |(AdaptiveBatchProtocol.transcriptOut t) T -
              gradVal H.mat ρ (majoranaWordHerm n T)| ≤ ε / 2) ≥ 1 - δ := by
  intro L s
  by_cases hLn : (n : ℝ) ≤ L
  · -- Regime `L ≥ n`: `s = n`; use random perfect Majorana matching (`B = 1`)
    have hs : s = (n : ℝ) := min_eq_left hLn
    obtain ⟨N, P, hN, hcap, hprob⟩ := random_matching_full_list_ub hn H hlam hε hL hδ0 hδ1
    refine ⟨N, P, ?_, hcap, hprob⟩
    rw [hs]
    have hmono : paperLog ((n : ℝ) / δ) ≤ paperLog ((2 + (n : ℝ)) / δ) :=
      paperLog_mono (by positivity) (div_le_div_of_nonneg_right (by linarith) hδ0.le)
    have hpl := paperLog_pos ((2 + (n : ℝ)) / δ)
    have h1 : 256 * (n : ℝ) ^ 2 * L ^ 2 * paperLog ((n : ℝ) / δ) ≤
        256 * (n : ℝ) ^ 2 * L ^ 2 * paperLog ((2 + (n : ℝ)) / δ) :=
      mul_le_mul_of_nonneg_left hmono (by positivity)
    nlinarith [hN, h1, hpl, sq_nonneg (n : ℝ), sq_nonneg L]
  · -- Regime `L < n`: `s = L`; run `pool_single_fixed_index` for each active `i`
    push Not at hLn
    have hs : s = L := min_eq_right hLn.le
    have hn_pos : (0 : ℝ) < n := by positivity
    have hchoice : ∀ i : Fin (2 * n),
        ∃ (Ni : ℕ) (Pi : AdaptiveBatchProtocol (QubitVec n) (Finset (Fin (2 * n)) → ℝ) 1),
          (Ni : ℝ) ≤ (if 0 < H.commonWeight i ∧ H.poolTol ε i < 1 then
            200000 * (n : ℝ) ^ 2 * (H.poolTol ε i) ^ (-2 : ℤ) *
              paperLog ((Nat.ceil (16 / (H.poolTol ε i) ^ 2) : ℝ) / H.poolFail δ i) else 0) ∧
          (∀ t, AdaptiveBatchProtocol.transcriptCopies (P := Pi) t ≤ Ni) ∧
          ∀ ρ : MState (QubitVec n),
            probEvent (AdaptiveBatchProtocol.transcriptLaw Pi (AdaptiveBatchProtocol.iidSupply ρ))
              (fun t => ∀ T : Finset (Fin (2 * n)),
                (T ∈ singletonsAt n i ∨ ∃ e ∈ triplesAt n i, T = insert i e) →
                |(AdaptiveBatchProtocol.transcriptOut t) T - H.componentZ ρ i T| ≤
                  if 0 < H.commonWeight i then H.poolTol ε i else 0) ≥
              1 - H.poolFail δ i := by
      intro i
      by_cases hact : 0 < H.commonWeight i ∧ H.poolTol ε i < 1
      · have hξ0 : 0 < H.poolFail δ i := by
          unfold FermionicObjective.poolFail
          have h1 : 0 < δ / (4 * (n : ℝ)) := by positivity
          have h2 : 0 ≤ δ * H.commonWeight i / (8 * H.lambdaH) := by
            have := H.commonWeight_nonneg i; positivity
          linarith
        have hξ1 : H.poolFail δ i < 1 := by
          unfold FermionicObjective.poolFail
          have h2n : (2 : ℝ) ≤ n := by exact_mod_cast hn
          have hu_le : H.commonWeight i ≤ H.lambdaH := H.commonWeight_le_lambdaH i
          have h1 : δ / (4 * (n : ℝ)) ≤ δ / 8 := by
            apply div_le_div_of_nonneg_left hδ0.le (by norm_num); linarith
          have h2 : δ * H.commonWeight i / (8 * H.lambdaH) ≤ δ / 8 := by
            calc δ * H.commonWeight i / (8 * H.lambdaH)
                ≤ δ * H.lambdaH / (8 * H.lambdaH) := by gcongr
              _ = δ / 8 := by field_simp [hlam.ne']
          linarith
        have hη0 : 0 < H.poolTol ε i := by
          unfold FermionicObjective.poolTol; exact div_pos hε (by linarith [hact.1])
        obtain ⟨Ni, Pi, hNi, hcap, hprob⟩ :=
          pool_single_fixed_index hn H i hact.1 hη0 hact.2 hξ0 hξ1
        refine ⟨Ni, Pi, by simp only [hact, and_self, ↓reduceIte]; exact hNi, hcap, fun ρ => ?_⟩
        simpa [hact.1] using hprob ρ
      · -- Inactive index (`u_i = 0` or `η_i ≥ 1`): return `0` at cost `0`
        refine ⟨0, .halt (fun _ => 0), by simp [hact], fun _ => le_rfl, fun ρ => ?_⟩
        have hξ0 : 0 ≤ H.poolFail δ i := by
          unfold FermionicObjective.poolFail
          have := H.commonWeight_nonneg i; positivity
        have hdet : ∀ T : Finset (Fin (2 * n)),
            (T ∈ singletonsAt n i ∨ ∃ e ∈ triplesAt n i, T = insert i e) →
            |(0 : ℝ) - H.componentZ ρ i T| ≤ if 0 < H.commonWeight i then H.poolTol ε i else 0 := by
          intro T _
          by_cases hui : 0 < H.commonWeight i
          · simp only [hui, ↓reduceIte, zero_sub, abs_neg]
            have hge1 : 1 ≤ H.poolTol ε i := by
              by_contra hlt; push Not at hlt; exact hact ⟨hui, hlt⟩
            have hz_le1 : |H.componentZ ρ i T| ≤ 1 := by
              have h1 := H.componentZ_anticomm_sum_sq_le_one ρ i {T} (fun _ h1 _ h2 hne =>
                False.elim (hne ((Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm)))
              simp only [Finset.sum_singleton] at h1
              have hsq : |H.componentZ ρ i T| ^ 2 ≤ 1 ^ 2 := by rw [sq_abs]; linarith
              nlinarith [abs_nonneg (H.componentZ ρ i T)]
            exact hz_le1.trans hge1
          · have hu0 : H.commonWeight i = 0 :=
              le_antisymm (not_lt.mp hui) (H.commonWeight_nonneg i)
            simp [FermionicObjective.componentZ, hu0]
        have hev1 : probEvent (AdaptiveBatchProtocol.transcriptLaw
            (.halt (B := 1) (fun _ : Finset (Fin (2 * n)) => (0 : ℝ)))
            (AdaptiveBatchProtocol.iidSupply ρ))
            (fun t => ∀ T : Finset (Fin (2 * n)),
              (T ∈ singletonsAt n i ∨ ∃ e ∈ triplesAt n i, T = insert i e) →
              |(AdaptiveBatchProtocol.transcriptOut t) T - H.componentZ ρ i T| ≤
                if 0 < H.commonWeight i then H.poolTol ε i else 0) = 1 := by
          rw [probEvent_eq_expect]
          have h1 := probExpect_halt (B := 1) (fun _ : Finset (Fin (2 * n)) => (0 : ℝ))
            (AdaptiveBatchProtocol.iidSupply ρ)
            (fun est : Finset (Fin (2 * n)) → ℝ =>
              if ∀ T : Finset (Fin (2 * n)),
                (T ∈ singletonsAt n i ∨ ∃ e ∈ triplesAt n i, T = insert i e) →
                |est T - H.componentZ ρ i T| ≤ if 0 < H.commonWeight i then H.poolTol ε i else 0
              then (1 : ℝ) else 0)
          rw [h1]
          exact ite_eq_left_iff.mpr fun h => False.elim (h hdet)
        rw [hev1]; linarith
    choose Ni Pi hNi hcap_i hprob_i using hchoice
    let Pcomb : AdaptiveBatchProtocol (QubitVec n) (Finset (Fin (2 * n)) → ℝ) 1 :=
      protocolMap (fun zEst T => ∑ i ∈ T, H.commonWeight i * zEst i T) (protocolSeqFin Pi)
    refine ⟨∑ i : Fin (2 * n), Ni i, Pcomb, ?_, ?_, ?_⟩
    · -- Total copies `≤ 10^9 * n^2 * L^2 * paperLog((2 + L) / δ)`
      rw [hs, Nat.cast_sum]
      have hlog_mi : ∀ i : Fin (2 * n), 0 < H.commonWeight i → H.poolTol ε i < 1 →
          paperLog ((Nat.ceil (16 / (H.poolTol ε i) ^ 2) : ℝ) / H.poolFail δ i) ≤
            15 * paperLog ((2 + L) / δ) := by
        intro i hui hηlt1
        have hη0 : 0 < H.poolTol ε i := by unfold FermionicObjective.poolTol; exact div_pos hε (by linarith)
        have hξ0 : 0 < H.poolFail δ i := by
          unfold FermionicObjective.poolFail; have := H.commonWeight_nonneg i; positivity
        have hξ1 : H.poolFail δ i < 1 := by
          unfold FermionicObjective.poolFail
          have h2n : (2 : ℝ) ≤ n := by exact_mod_cast hn
          have hu_le := H.commonWeight_le_lambdaH i
          have h1 : δ / (4 * (n : ℝ)) ≤ δ / 8 := by
            apply div_le_div_of_nonneg_left hδ0.le (by norm_num); linarith
          have h2 : δ * H.commonWeight i / (8 * H.lambdaH) ≤ δ / 8 := by
            calc δ * H.commonWeight i / (8 * H.lambdaH)
                ≤ δ * H.lambdaH / (8 * H.lambdaH) := by gcongr
              _ = δ / 8 := by field_simp [hlam.ne']
          linarith
        have hprod := H.poolTol_mul_poolFail_ge hε hδ0 hlam i hui
        have hm_le : (Nat.ceil (16 / (H.poolTol ε i) ^ 2) : ℝ) ≤ 17 / (H.poolTol ε i) ^ 2 := by
          have hlt := Nat.ceil_lt_add_one (show 0 ≤ 16 / (H.poolTol ε i) ^ 2 by positivity)
          have h1 : 1 ≤ 1 / (H.poolTol ε i) ^ 2 := by
            rw [one_le_div (pow_pos hη0 2)]; exact pow_le_one₀ hη0.le hηlt1.le
          have hadd : 16 / (H.poolTol ε i) ^ 2 + 1 / (H.poolTol ε i) ^ 2 = 17 / (H.poolTol ε i) ^ 2 := by ring
          linarith
        have hratio : (Nat.ceil (16 / (H.poolTol ε i) ^ 2) : ℝ) / H.poolFail δ i ≤
            17 * (64 * L / δ) ^ 2 := by
          have hden : (δ / (64 * L)) ^ 2 ≤ (H.poolTol ε i) ^ 2 * H.poolFail δ i := by
            have h1 : (δ / (64 * L)) ^ 2 ≤ (H.poolTol ε i * H.poolFail δ i) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hprod 2
            have h2 : (H.poolFail δ i) ^ 2 ≤ H.poolFail δ i := by nlinarith
            have h3 : (H.poolTol ε i * H.poolFail δ i) ^ 2 ≤ (H.poolTol ε i) ^ 2 * H.poolFail δ i := by
              rw [mul_pow]; exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
            exact h1.trans h3
          calc (Nat.ceil (16 / (H.poolTol ε i) ^ 2) : ℝ) / H.poolFail δ i
              ≤ (17 / (H.poolTol ε i) ^ 2) / H.poolFail δ i := div_le_div_of_nonneg_right hm_le hξ0.le
            _ = 17 / ((H.poolTol ε i) ^ 2 * H.poolFail δ i) := by rw [div_div]
            _ ≤ 17 / (δ / (64 * L)) ^ 2 := div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
            _ = 17 * (64 * L / δ) ^ 2 := by
                have hLpos : 0 < L := by positivity
                field_simp [hδ0.ne', hLpos.ne']
        have hbase_ge3 : (3 : ℝ) ≤ (2 + L) / δ := by
          rw [le_div_iff₀ hδ0]; nlinarith
        have hpow15 : 17 * (64 * L / δ) ^ 2 ≤ ((2 + L) / δ) ^ 15 := by
          have hconst : (17 * 64 ^ 2 : ℝ) ≤ ((2 + L) / δ) ^ 13 := by
            calc (17 * 64 ^ 2 : ℝ) ≤ 3 ^ 13 := by norm_num
              _ ≤ ((2 + L) / δ) ^ 13 := pow_le_pow_left₀ (by norm_num) hbase_ge3 13
          have hL2 : (L / δ) ^ 2 ≤ ((2 + L) / δ) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (by linarith) hδ0.le) 2
          calc 17 * (64 * L / δ) ^ 2 = (17 * 64 ^ 2) * (L / δ) ^ 2 := by ring
            _ ≤ ((2 + L) / δ) ^ 13 * ((2 + L) / δ) ^ 2 := mul_le_mul hconst hL2 (by positivity) (by positivity)
            _ = ((2 + L) / δ) ^ 15 := by ring
        have hpl_mono := paperLog_mono (by positivity) (hratio.trans hpow15)
        have hpl_pow : paperLog (((2 + L) / δ) ^ 15) ≤ 15 * paperLog ((2 + L) / δ) := by
          unfold paperLog
          refine max_le (by linarith [le_max_left 1 (Real.logb 2 ((2 + L) / δ))]) ?_
          rw [Real.logb_pow]
          exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
        exact hpl_mono.trans hpl_pow
      have hterm : ∀ i : Fin (2 * n), (Ni i : ℝ) ≤
          200000 * 15 * 64 * (n : ℝ) ^ 2 * (H.commonWeight i / ε) ^ 2 * paperLog ((2 + L) / δ) := by
        intro i
        refine (hNi i).trans ?_
        by_cases hact : 0 < H.commonWeight i ∧ H.poolTol ε i < 1
        · simp only [hact, and_self, ↓reduceIte]
          have hη2 : (H.poolTol ε i) ^ (-2 : ℤ) = 64 * (H.commonWeight i / ε) ^ 2 := by
            unfold FermionicObjective.poolTol
            rw [_root_.zpow_neg, zpow_ofNat, div_pow, inv_div]
            field_simp [hε.ne']; ring
          rw [hη2]
          have hl := hlog_mi i hact.1 hact.2
          have hmul := mul_le_mul_of_nonneg_left hl
            (show 0 ≤ 200000 * (n : ℝ) ^ 2 * (64 * (H.commonWeight i / ε) ^ 2) by positivity)
          linarith
        · simp only [hact, ↓reduceIte]
          have := paperLog_pos ((2 + L) / δ)
          positivity
      have hsum_u2 : ∑ i : Fin (2 * n), (H.commonWeight i / ε) ^ 2 ≤ 4 * L ^ 2 := by
        calc ∑ i : Fin (2 * n), (H.commonWeight i / ε) ^ 2
            = (∑ i : Fin (2 * n), (H.commonWeight i) ^ 2) / ε ^ 2 := by
              simp_rw [div_pow, ← Finset.sum_div]
          _ ≤ (4 * H.lambdaH ^ 2) / ε ^ 2 :=
              div_le_div_of_nonneg_right (H.sum_commonWeight_sq_le) (by positivity)
          _ = 4 * L ^ 2 := by dsimp [L]; rw [div_pow]; ring
      calc ∑ i : Fin (2 * n), (Ni i : ℝ)
          ≤ ∑ i : Fin (2 * n), 200000 * 15 * 64 * (n : ℝ) ^ 2 * (H.commonWeight i / ε) ^ 2 *
              paperLog ((2 + L) / δ) := Finset.sum_le_sum fun i _ => hterm i
        _ = 200000 * 15 * 64 * (n : ℝ) ^ 2 * paperLog ((2 + L) / δ) *
              ∑ i : Fin (2 * n), (H.commonWeight i / ε) ^ 2 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        _ ≤ 200000 * 15 * 64 * (n : ℝ) ^ 2 * paperLog ((2 + L) / δ) * (4 * L ^ 2) :=
              mul_le_mul_of_nonneg_left hsum_u2 (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (paperLog_pos _).le)
        _ ≤ 10 ^ 9 * (n : ℝ) ^ 2 * L ^ 2 * paperLog ((2 + L) / δ) := by
              have hnn : 0 ≤ (n : ℝ) ^ 2 * L ^ 2 * paperLog ((2 + L) / δ) :=
                mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (paperLog_pos _).le
              linarith [show 200000 * 15 * 64 * (n : ℝ) ^ 2 * paperLog ((2 + L) / δ) * (4 * L ^ 2) =
                  768000000 * ((n : ℝ) ^ 2 * L ^ 2 * paperLog ((2 + L) / δ)) by ring,
                show (10 : ℝ) ^ 9 * (n : ℝ) ^ 2 * L ^ 2 * paperLog ((2 + L) / δ) =
                  1000000000 * ((n : ℝ) ^ 2 * L ^ 2 * paperLog ((2 + L) / δ)) by ring]
    · -- Copy cap
      intro t
      exact transcriptCopies_map_le _ _ (transcriptCopies_seqFin_le Pi Ni hcap_i) t
    · -- Correctness: exact same assembly as `pool_pairs_full_list_ub`
      intro ρ
      rw [ge_iff_le]
      let failI : Fin (2 * n) → (Finset (Fin (2 * n)) → ℝ) → Prop := fun i est =>
        ∃ T : Finset (Fin (2 * n)),
          (T ∈ singletonsAt n i ∨ ∃ e ∈ triplesAt n i, T = insert i e) ∧
          (if 0 < H.commonWeight i then H.poolTol ε i else 0) < |est T - H.componentZ ρ i T|
      have hfail_sub : probEvent (AdaptiveBatchProtocol.transcriptLaw Pcomb (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => ¬ ∀ T : Finset (Fin (2 * n)), (T.card = 2 ∨ T.card = 4) →
            |(AdaptiveBatchProtocol.transcriptOut t) T - gradVal H.mat ρ (majoranaWordHerm n T)| ≤ ε / 2) ≤
          probEvent (AdaptiveBatchProtocol.transcriptLaw (protocolSeqFin Pi) (AdaptiveBatchProtocol.iidSupply ρ))
            (fun t => ∃ i : Fin (2 * n), failI i ((AdaptiveBatchProtocol.transcriptOut t) i)) := by
        rw [probEvent_protocolMap (E := fun est : Finset (Fin (2 * n)) → ℝ =>
          ¬ ∀ T : Finset (Fin (2 * n)), (T.card = 2 ∨ T.card = 4) →
            |est T - gradVal H.mat ρ (majoranaWordHerm n T)| ≤ ε / 2)]
        apply probEvent_mono
        intro t hbad
        by_contra hgood
        push Not at hgood
        apply hbad
        intro T hTcard
        rw [H.gradVal_eq_sum_commonIndex ρ T, ← Finset.sum_sub_distrib]
        have hrew : ∑ i ∈ T, (H.commonWeight i * (AdaptiveBatchProtocol.transcriptOut t) i T -
            H.commonWeight i * H.componentZ ρ i T) =
            ∑ i ∈ T, H.commonWeight i * ((AdaptiveBatchProtocol.transcriptOut t) i T - H.componentZ ρ i T) :=
          Finset.sum_congr rfl fun _ _ => by ring
        rw [hrew]
        have hterm_le : ∀ i ∈ T,
            |H.commonWeight i * ((AdaptiveBatchProtocol.transcriptOut t) i T - H.componentZ ρ i T)| ≤ ε / 8 := by
          intro i hiT
          have hmem : T ∈ singletonsAt n i ∨ ∃ e ∈ triplesAt n i, T = insert i e := by
            rcases hTcard with h2 | h4
            · left
              have hcard_er : (T.erase i).card = 1 := by rw [Finset.card_erase_of_mem hiT, h2]
              rcases Finset.card_eq_one.mp hcard_er with ⟨j, hj⟩
              have hji : j ≠ i := by
                intro heq; subst heq
                have := Finset.notMem_erase j T
                rw [hj] at this; exact this (Finset.mem_singleton_self j)
              refine Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩, ?_⟩
              rw [← Finset.insert_erase hiT, hj]
            · right
              refine ⟨T.erase i, ?_, (Finset.insert_erase hiT).symm⟩
              rw [triplesAt_mem_iff]
              exact ⟨by rw [Finset.card_erase_of_mem hiT, h4], Finset.notMem_erase i T⟩
          have hgi : |(AdaptiveBatchProtocol.transcriptOut t) i T - H.componentZ ρ i T| ≤
              if 0 < H.commonWeight i then H.poolTol ε i else 0 := by
            by_contra hlt; push Not at hlt
            exact hgood i ⟨T, hmem, hlt⟩
          rw [abs_mul, abs_of_nonneg (H.commonWeight_nonneg i)]
          by_cases hui : 0 < H.commonWeight i
          · simp only [hui, ↓reduceIte] at hgi
            have hmul := mul_le_mul_of_nonneg_left hgi hui.le
            have hprod : H.commonWeight i * H.poolTol ε i = ε / 8 := by
              unfold FermionicObjective.poolTol; field_simp [hui.ne']
            linarith only [hmul, hprod]
          · have hu0 : H.commonWeight i = 0 := le_antisymm (not_lt.mp hui) (H.commonWeight_nonneg i)
            rw [hu0, zero_mul]; linarith only [hε]
        have hTcard_le : (T.card : ℝ) ≤ 4 := by
          rcases hTcard with h2 | h4
          · rw [h2]; norm_num
          · rw [h4]; norm_num
        calc |∑ i ∈ T, H.commonWeight i * ((AdaptiveBatchProtocol.transcriptOut t) i T - H.componentZ ρ i T)|
            ≤ ∑ i ∈ T, |H.commonWeight i * ((AdaptiveBatchProtocol.transcriptOut t) i T - H.componentZ ρ i T)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i ∈ T, (ε / 8) := Finset.sum_le_sum hterm_le
          _ = (T.card : ℝ) * (ε / 8) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 4 * (ε / 8) := by nlinarith only [hTcard_le, hε]
          _ = ε / 2 := by ring
      have hunion := probEvent_seqFin_union_le (AdaptiveBatchProtocol.iidSupply ρ) Pi failI
      have hfail_i : ∀ i : Fin (2 * n),
          probEvent (AdaptiveBatchProtocol.transcriptLaw (Pi i) (AdaptiveBatchProtocol.iidSupply ρ))
            (fun t => failI i (AdaptiveBatchProtocol.transcriptOut t)) ≤ H.poolFail δ i := by
        intro i
        have hcompl_i : probEvent (AdaptiveBatchProtocol.transcriptLaw (Pi i) (AdaptiveBatchProtocol.iidSupply ρ))
            (fun t => failI i (AdaptiveBatchProtocol.transcriptOut t)) =
            1 - probEvent (AdaptiveBatchProtocol.transcriptLaw (Pi i) (AdaptiveBatchProtocol.iidSupply ρ))
              (fun t => ∀ T : Finset (Fin (2 * n)),
                (T ∈ singletonsAt n i ∨ ∃ e ∈ triplesAt n i, T = insert i e) →
                |(AdaptiveBatchProtocol.transcriptOut t) T - H.componentZ ρ i T| ≤
                  if 0 < H.commonWeight i then H.poolTol ε i else 0) := by
          rw [← probEvent_compl]
          congr 1; funext t; apply propext
          simp only [failI, not_forall, not_le]
          exact exists_congr fun T => ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩
        rw [hcompl_i]
        linarith [hprob_i i ρ]
      have htot_fail : probEvent (AdaptiveBatchProtocol.transcriptLaw Pcomb (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => ¬ ∀ T : Finset (Fin (2 * n)), (T.card = 2 ∨ T.card = 4) →
            |(AdaptiveBatchProtocol.transcriptOut t) T - gradVal H.mat ρ (majoranaWordHerm n T)| ≤ ε / 2) ≤ δ := by
        calc _ ≤ ∑ i : Fin (2 * n), probEvent (AdaptiveBatchProtocol.transcriptLaw (Pi i)
              (AdaptiveBatchProtocol.iidSupply ρ))
              (fun t => failI i (AdaptiveBatchProtocol.transcriptOut t)) := hfail_sub.trans hunion
          _ ≤ ∑ i : Fin (2 * n), H.poolFail δ i := Finset.sum_le_sum fun i _ => hfail_i i
          _ ≤ δ := H.sum_poolFail_le (by omega) hδ0.le hlam
      rw [probEvent_compl] at htot_fail
      linarith

end SingleCopyFullListUB

end WUP.FermionicPool
