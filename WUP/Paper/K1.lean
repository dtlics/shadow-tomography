import WUP.FermionicPool.UpperCore

/-!
# Weighted uncertainty for the mixed excitation pool

The vertices used for matching may include formal labels. Only the decoded
Majorana support `T e` acts on the physical qubits. We adapt the square and
link arguments of `UpperCore` to this independent combinatorial indexing.
-/

noncomputable section

namespace WUP.FermionicPool

open BigOperators Finset Matrix WUP.Foundations
open scoped ComplexOrder Kronecker RealInnerProductSpace

set_option maxHeartbeats 2000000

private lemma mixedWordSq (n : ℕ) (S : Finset (Fin (2 * n))) :
    (majoranaWordHerm n S).mat * (majoranaWordHerm n S).mat = 1 :=
  majoranaWord_sq_one n S

/-- The square identity counts commuting cross terms once and diagonal terms three times. -/
theorem mixed_cubic_square_identity {r n : ℕ}
    (E : Finset (Finset (Fin (2 * r)))) (hE : ∀ e ∈ E, e.card = 3)
    (T : Finset (Fin (2 * r)) → Finset (Fin (2 * n)))
    (hanti : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → (e₁ ∩ e₂).card ≠ 1 →
      (majoranaWordHerm n (T e₁)).mat * (majoranaWordHerm n (T e₂)).mat =
        -((majoranaWordHerm n (T e₂)).mat * (majoranaWordHerm n (T e₁)).mat))
    (b : Finset (Fin (2 * r)) → ℝ) :
    let K : HermitianMat (QubitVec n) ℂ := ∑ e ∈ E, b e • majoranaWordHerm n (T e)
    let Kv : Fin (2 * r) → HermitianMat (QubitVec n) ℂ :=
      fun v => ∑ e ∈ E.filter (fun e => v ∈ e), b e • majoranaWordHerm n (T e)
    K ^ 2 = (∑ v : Fin (2 * r), (Kv v) ^ 2) -
      (2 * ∑ e ∈ E, (b e) ^ 2) • (1 : HermitianMat (QubitVec n) ℂ) := by
  intro K Kv
  set Q : Finset (Fin (2 * r)) → Matrix (QubitVec n) (QubitVec n) ℂ :=
    fun e => (majoranaWordHerm n (T e)).mat
  have hKmat : K.mat = ∑ e ∈ E, (b e : ℂ) • Q e := by
    simp only [K, HermitianMat.mat_finset_sum, HermitianMat.mat_smul, Q]
    refine Finset.sum_congr rfl fun e _ => ?_
    ext x y; simp [Complex.real_smul]
  have hKvmat : ∀ v : Fin (2 * r), (Kv v).mat = ∑ e ∈ E.filter (fun e => v ∈ e), (b e : ℂ) • Q e := by
    intro v
    simp only [Kv, HermitianMat.mat_finset_sum, HermitianMat.mat_smul, Q]
    refine Finset.sum_congr rfl fun e _ => ?_
    ext x y; simp [Complex.real_smul]
  -- Helper: any antisymmetric sum over anticommuting pairs vanishes
  have hanti_zero : ∀ (w : Finset (Fin (2 * r)) → Finset (Fin (2 * r)) → ℂ),
      (∀ e₁ e₂, w e₁ e₂ = w e₂ e₁) →
      ∑ p ∈ (E ×ˢ E).filter (fun p => p.1 ≠ p.2 ∧ (p.1 ∩ p.2).card ≠ 1),
        w p.1 p.2 • (Q p.1 * Q p.2) = 0 := by
    intro w hw
    set S := ∑ p ∈ (E ×ˢ E).filter (fun p => p.1 ≠ p.2 ∧ (p.1 ∩ p.2).card ≠ 1),
      w p.1 p.2 • (Q p.1 * Q p.2)
    have hneg : S = -S := by
      simp only [S]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, Ne.symm hp.2.1, by rw [Finset.inter_comm]; exact hp.2.2⟩
      · intro p₁ _ p₂ _ h; ext <;> simp_all
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product] at hp
        exact ⟨(p.2, p.1), by
          simp only [Finset.mem_filter, Finset.mem_product]
          exact ⟨⟨hp.1.2, hp.1.1⟩, Ne.symm hp.2.1, by rw [Finset.inter_comm]; exact hp.2.2⟩, rfl⟩
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product] at hp
        dsimp
        have ha := hanti p.1 hp.1.1 p.2 hp.1.2 hp.2.1 hp.2.2
        change w p.1 p.2 • (Q p.1 * Q p.2) = -(w p.2 p.1 • (Q p.2 * Q p.1))
        rw [ha, smul_neg, hw p.1 p.2]
    have h2 : (2 : ℂ) • S = 0 := by
      rw [two_smul]
      conv_lhs => rhs; rw [hneg]
      simp
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  -- Helper: partition `E ×ˢ E` into diagonal, commuting cross, and anticommuting cross
  have hpart : ∀ f : Finset (Fin (2 * r)) × Finset (Fin (2 * r)) → Matrix (QubitVec n) (QubitVec n) ℂ,
      ∑ p ∈ E ×ˢ E, f p =
        (∑ e ∈ E, f (e, e)) +
        (∑ p ∈ (E ×ˢ E).filter (fun p => p.1 ≠ p.2 ∧ (p.1 ∩ p.2).card = 1), f p) +
        (∑ p ∈ (E ×ˢ E).filter (fun p => p.1 ≠ p.2 ∧ (p.1 ∩ p.2).card ≠ 1), f p) := by
    intro f
    rw [← Finset.sum_filter_add_sum_filter_not (E ×ˢ E) (fun p => p.1 = p.2)]
    have hdiag : ∑ p ∈ (E ×ˢ E).filter (fun p => p.1 = p.2), f p = ∑ e ∈ E, f (e, e) := by
      refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
      · intro p hp; exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
      · intro p₁ hp₁ p₂ hp₂ h
        have h1 := (Finset.mem_filter.mp hp₁).2
        have h2 := (Finset.mem_filter.mp hp₂).2
        ext <;> simp_all
      · intro e he; exact ⟨(e, e), by simp [he], rfl⟩
      · intro p hp
        have h1 := (Finset.mem_filter.mp hp).2
        cases p; simp_all
    rw [hdiag, add_assoc]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not ((E ×ˢ E).filter (fun p => ¬ p.1 = p.2))
      (fun p => (p.1 ∩ p.2).card = 1)]
    congr 1 <;> (congr 1; ext p; simp only [Finset.mem_filter]; tauto)
  -- Expand `K.mat * K.mat`
  have hK2 : K.mat * K.mat =
      ((∑ e ∈ E, (b e) ^ 2 : ℝ) : ℂ) • (1 : Matrix (QubitVec n) (QubitVec n) ℂ) +
      ∑ p ∈ (E ×ˢ E).filter (fun p => p.1 ≠ p.2 ∧ (p.1 ∩ p.2).card = 1),
        ((b p.1 : ℂ) * (b p.2 : ℂ)) • (Q p.1 * Q p.2) := by
    rw [hKmat, Finset.sum_mul]
    simp_rw [Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [← Finset.sum_product']
    rw [hpart (fun p => ((b p.1 : ℂ) * (b p.2 : ℂ)) • (Q p.1 * Q p.2))]
    have hanti := hanti_zero (fun e₁ e₂ => (b e₁ : ℂ) * (b e₂ : ℂ)) (fun e₁ e₂ => mul_comm _ _)
    rw [hanti, add_zero]
    congr 1
    dsimp only
    have hsq : ∀ e ∈ E, ((b e : ℂ) * (b e : ℂ)) • (Q e * Q e) =
        (((b e) ^ 2 : ℝ) : ℂ) • (1 : Matrix (QubitVec n) (QubitVec n) ℂ) := by
      intro e he
      rw [mixedWordSq n (T e)]
      congr 1; push_cast; ring
    rw [Finset.sum_congr rfl hsq, ← Finset.sum_smul]
    congr 1; push_cast; rfl
  -- Expand `∑ v, (Kv v).mat * (Kv v).mat`
  have hKv2 : ∑ v : Fin (2 * r), (Kv v).mat * (Kv v).mat =
      ((3 * ∑ e ∈ E, (b e) ^ 2 : ℝ) : ℂ) • (1 : Matrix (QubitVec n) (QubitVec n) ℂ) +
      ∑ p ∈ (E ×ˢ E).filter (fun p => p.1 ≠ p.2 ∧ (p.1 ∩ p.2).card = 1),
        ((b p.1 : ℂ) * (b p.2 : ℂ)) • (Q p.1 * Q p.2) := by
    have hswap : ∑ v : Fin (2 * r), (Kv v).mat * (Kv v).mat =
        ∑ p ∈ E ×ˢ E, ((((p.1 ∩ p.2).card : ℕ) : ℂ) * ((b p.1 : ℂ) * (b p.2 : ℂ))) •
          (Q p.1 * Q p.2) := by
      have hterm : ∀ v : Fin (2 * r), (Kv v).mat * (Kv v).mat =
          ∑ p ∈ E ×ˢ E, if v ∈ p.1 ∩ p.2 then ((b p.1 : ℂ) * (b p.2 : ℂ)) • (Q p.1 * Q p.2) else 0 := by
        intro v
        rw [hKvmat v, Finset.sum_mul]
        simp_rw [Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        rw [← Finset.sum_product', ← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext ⟨e₁, e₂⟩
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_inter]
        tauto
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_filter]
      have hfilt : Finset.univ.filter (fun v : Fin (2 * r) => v ∈ p.1 ∩ p.2) = p.1 ∩ p.2 := by
        ext v; simp
      rw [hfilt, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    rw [hswap, hpart]
    have hanti := hanti_zero
      (fun e₁ e₂ => (((e₁ ∩ e₂).card : ℕ) : ℂ) * ((b e₁ : ℂ) * (b e₂ : ℂ)))
      (fun e₁ e₂ => by rw [Finset.inter_comm, mul_comm (b e₁ : ℂ) (b e₂ : ℂ)])
    rw [hanti, add_zero]
    congr 1
    · have hdiag : ∀ e ∈ E,
          ((((e ∩ e).card : ℕ) : ℂ) * ((b e : ℂ) * (b e : ℂ))) • (Q e * Q e) =
          (((3 * (b e) ^ 2 : ℝ) : ℂ)) • (1 : Matrix (QubitVec n) (QubitVec n) ℂ) := by
        intro e he
        rw [Finset.inter_self, hE e he, mixedWordSq n (T e)]
        congr 1; push_cast; ring
      rw [Finset.sum_congr rfl hdiag, ← Finset.sum_smul]
      congr 1
      rw [Finset.mul_sum]; push_cast; rfl
    · refine Finset.sum_congr rfl fun p hp => ?_
      have h1 := (Finset.mem_filter.mp hp).2.2
      rw [h1]; simp
  -- Subtract `2 ∑ b_e^2 • 1` from `hKv2` to obtain `hK2`
  ext x y
  have hmat_eq : (K ^ 2).mat =
      ((∑ v : Fin (2 * r), (Kv v) ^ 2) -
        (2 * ∑ e ∈ E, (b e) ^ 2) • (1 : HermitianMat (QubitVec n) ℂ)).mat := by
    have hsum_sq : (∑ v : Fin (2 * r), (Kv v) ^ 2).mat =
        ∑ v : Fin (2 * r), (Kv v).mat * (Kv v).mat := by
      rw [HermitianMat.mat_finset_sum]
      refine Finset.sum_congr rfl fun v _ => by rw [HermitianMat.mat_pow, sq]
    rw [HermitianMat.mat_pow, sq, HermitianMat.mat_sub, hsum_sq,
      HermitianMat.mat_smul, HermitianMat.mat_one, hK2, hKv2]
    ext a c
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
    push_cast
    ring
  exact congrFun₂ hmat_eq x y

/-- Each greedy link controls the weighted uncertainty at its vertex. -/
lemma mixed_link_bound {r n : ℕ}
    (E : Finset (Finset (Fin (2 * r)))) (hE : ∀ e ∈ E, e.card = 3)
    (T : Finset (Fin (2 * r)) → Finset (Fin (2 * n)))
    (hanti : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → (e₁ ∩ e₂).card ≠ 1 →
      (majoranaWordHerm n (T e₁)).mat * (majoranaWordHerm n (T e₂)).mat =
        -((majoranaWordHerm n (T e₂)).mat * (majoranaWordHerm n (T e₁)).mat))
    (w : Finset (Fin (2 * r)) → ℝ) (hw : ∀ e ∈ E, 0 ≤ w e)
    (v : Fin (2 * r)) (σ : MState (QubitVec n)) :
    ∑ e ∈ E.filter (fun e => v ∈ e), w e * (σ.exp_val (majoranaWordHerm n (T e))) ^ 2 ≤
      2 * ∑ m ∈ greedyMatchingAt E w v, w m := by
  classical
  let Ev := E.filter (fun e => v ∈ e)
  have hcharge : ∀ e ∈ Ev,
      ∃ m ∈ greedyMatchingAt E w v, ∃ u ∈ m.erase v, u ∈ e.erase v ∧ w e ≤ w m := by
    intro e he
    rcases greedyMatchingAt_charge E (fun x hx => hE x hx) w v e he with ⟨m, hm, hle, hndisj⟩
    obtain ⟨u, hu1, hu2⟩ := Finset.not_disjoint_iff.mp hndisj
    exact ⟨m, hm, u, hu2, hu1, hle⟩
  choose chM chM_mem chU chU_mem hch using fun e : {x // x ∈ Ev} => hcharge e.1 e.2
  -- Bound each term `w e ⟨Q_e⟩^2 ≤ w (chM e) ⟨Q_e⟩^2` and group by `(chM e, chU e)`
  have hstep1 : ∑ e ∈ Ev, w e * (σ.exp_val (majoranaWordHerm n (T e))) ^ 2 ≤
      ∑ m ∈ greedyMatchingAt E w v, w m *
        ∑ u ∈ m.erase v, ∑ e ∈ Ev.filter (fun e => u ∈ e.erase v),
          (σ.exp_val (majoranaWordHerm n (T e))) ^ 2 := by
    have hpt : ∀ e : {x // x ∈ Ev},
        w e.1 * (σ.exp_val (majoranaWordHerm n (T e.1))) ^ 2 ≤
          ∑ m ∈ greedyMatchingAt E w v, w m *
            ∑ u ∈ m.erase v,
              if m = chM e ∧ u = chU e then (σ.exp_val (majoranaWordHerm n (T e.1))) ^ 2 else 0 := by
      intro e
      rw [Finset.sum_eq_single (chM e)]
      · rw [Finset.sum_eq_single (chU e)]
        · simp only [and_self, ↓reduceIte]
          exact mul_le_mul_of_nonneg_right (hch e).2 (sq_nonneg _)
        · intro u _ hu; simp [hu]
        · intro hnot; exact False.elim (hnot (chU_mem e))
      · intro m _ hm
        rw [Finset.sum_eq_zero (fun u _ => by simp [hm]), mul_zero]
      · intro hnot; exact False.elim (hnot (chM_mem e))
    calc ∑ e ∈ Ev, w e * (σ.exp_val (majoranaWordHerm n (T e))) ^ 2
        = ∑ e : {x // x ∈ Ev}, w e.1 * (σ.exp_val (majoranaWordHerm n (T e.1))) ^ 2 :=
          (Finset.sum_attach Ev _).symm
      _ ≤ ∑ e : {x // x ∈ Ev}, ∑ m ∈ greedyMatchingAt E w v, w m *
            ∑ u ∈ m.erase v,
              if m = chM e ∧ u = chU e then (σ.exp_val (majoranaWordHerm n (T e.1))) ^ 2 else 0 :=
          Finset.sum_le_sum fun e _ => hpt e
      _ = ∑ m ∈ greedyMatchingAt E w v, w m *
            ∑ u ∈ m.erase v, ∑ e : {x // x ∈ Ev},
              if m = chM e ∧ u = chU e then (σ.exp_val (majoranaWordHerm n (T e.1))) ^ 2 else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [← Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
      _ ≤ ∑ m ∈ greedyMatchingAt E w v, w m *
            ∑ u ∈ m.erase v, ∑ e ∈ Ev.filter (fun e => u ∈ e.erase v),
              (σ.exp_val (majoranaWordHerm n (T e))) ^ 2 := by
          refine Finset.sum_le_sum fun m hm => ?_
          apply mul_le_mul_of_nonneg_left _ (hw m (Finset.mem_filter.mp (greedyMatchingAt_subset E w v hm)).1)
          refine Finset.sum_le_sum fun u _ => ?_
          have hsub : ∑ e : {x // x ∈ Ev},
              (if m = chM e ∧ u = chU e then (σ.exp_val (majoranaWordHerm n (T e.1))) ^ 2 else 0) ≤
              ∑ e : {x // x ∈ Ev},
                (if u ∈ e.1.erase v then (σ.exp_val (majoranaWordHerm n (T e.1))) ^ 2 else 0) := by
            refine Finset.sum_le_sum fun e _ => ?_
            split_ifs with h1 h2
            · exact le_rfl
            · exact False.elim (h2 (h1.2 ▸ (hch e).1))
            · exact sq_nonneg _
            · exact le_rfl
          refine hsub.trans (le_of_eq ?_)
          rw [Finset.sum_coe_sort Ev (fun e => if u ∈ e.erase v then (σ.exp_val (majoranaWordHerm n (T e))) ^ 2 else 0),
            ← Finset.sum_filter]
  -- Every family `Ev.filter (u ∈ e.erase v)` is pairwise anticommuting (distinct triples share `{v, u}`)!
  have hstar : ∀ u : Fin (2 * r), u ≠ v →
      ∑ e ∈ Ev.filter (fun e => u ∈ e.erase v), (σ.exp_val (majoranaWordHerm n (T e))) ^ 2 ≤ 1 := by
    intro u huv
    refine anticomm_involution_uncertainty _ (fun e => majoranaWordHerm n (T e)) ?_ ?_ σ
    · intro e he
      exact mixedWordSq n (T e)
    · intro e₁ he₁ e₂ he₂ hne
      have h1 := Finset.mem_filter.mp he₁
      have h2 := Finset.mem_filter.mp he₂
      have he₁E := Finset.mem_filter.mp h1.1
      have he₂E := Finset.mem_filter.mp h2.1
      have hsub : ({v, u} : Finset (Fin (2 * r))) ⊆ e₁ ∩ e₂ := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨he₁E.2, he₂E.2⟩
        · exact Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase h1.2, Finset.mem_of_mem_erase h2.2⟩
      have hge2 : 2 ≤ (e₁ ∩ e₂).card := by
        calc 2 = ({v, u} : Finset (Fin (2 * r))).card := (Finset.card_pair huv.symm).symm
          _ ≤ (e₁ ∩ e₂).card := Finset.card_le_card hsub
      exact hanti e₁ he₁E.1 e₂ he₂E.1 hne (by omega)
  refine hstep1.trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm => ?_
  have hmE := Finset.mem_filter.mp (greedyMatchingAt_subset E w v hm)
  have hwm := hw m hmE.1
  calc w m * ∑ u ∈ m.erase v, ∑ e ∈ Ev.filter (fun e => u ∈ e.erase v),
          (σ.exp_val (majoranaWordHerm n (T e))) ^ 2
      ≤ w m * ∑ _u ∈ m.erase v, (1 : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ hwm
        refine Finset.sum_le_sum fun u hu => hstar u (Finset.ne_of_mem_erase hu)
    _ = 2 * w m := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem hmE.2, hE m hmE.1]
        norm_num; ring

/-- Lemma K.1 for any decoded triple family satisfying the intersection rule.
The bound on the second moments is unchanged if words are negated. -/
theorem lem_triple_mixed {r n : ℕ} (hr : 1 ≤ r) (i : Fin (2 * n))
    (E : Finset (Finset (Fin (2 * r)))) (hE : ∀ e ∈ E, e.card = 3)
    (T : Finset (Fin (2 * r)) → Finset (Fin (2 * n)))
    (hanti : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → (e₁ ∩ e₂).card ≠ 1 →
      (majoranaWordHerm n (T e₁)).mat * (majoranaWordHerm n (T e₂)).mat =
        -((majoranaWordHerm n (T e₂)).mat * (majoranaWordHerm n (T e₁)).mat))
    (w : Finset (Fin (2 * r)) → ℝ) (hw : ∀ e ∈ E, 0 ≤ w e) :
    let W := maxGreedyMatchingWeight hr E w
    (∀ σ : MState (QubitVec n),
      ∑ e ∈ E, w e * (σ.exp_val (majoranaWordHerm n (T e))) ^ 2 ≤ 6 * W) ∧
    (∀ (H : FermionicObjective n) (ρ : MState (QubitVec n)),
      ∑ e ∈ E, w e * (H.componentZ ρ i (T e)) ^ 2 ≤ 6 * W) := by
  intro W
  -- Part 1: prove `∑_{e ∈ E} w e ⟨Q_e⟩_σ^2 ≤ 6 W` for every state `σ`
  have hpart1 : ∀ σ : MState (QubitVec n),
      ∑ e ∈ E, w e * (σ.exp_val (majoranaWordHerm n (T e))) ^ 2 ≤ 6 * W := by
    intro σ
    let Epos := E.filter (fun e => 0 < w e)
    have hEpos_sub : Epos ⊆ E := Finset.filter_subset _ _
    have hEpos_eq : ∑ e ∈ E, w e * (σ.exp_val (majoranaWordHerm n (T e))) ^ 2 =
        ∑ e ∈ Epos, w e * (σ.exp_val (majoranaWordHerm n (T e))) ^ 2 := by
      refine (Finset.sum_subset hEpos_sub ?_).symm
      intro e he hnot
      have hle0 : w e ≤ 0 := by
        simp only [Epos, Finset.mem_filter, not_and, not_lt] at hnot
        exact hnot he
      have hw0 : w e = 0 := le_antisymm hle0 (hw e he)
      simp [hw0]
    rw [hEpos_eq]
    let b : Finset (Fin (2 * r)) → ℝ := fun e => w e * σ.exp_val (majoranaWordHerm n (T e))
    let K : HermitianMat (QubitVec n) ℂ := ∑ e ∈ Epos, b e • majoranaWordHerm n (T e)
    let Kv : Fin (2 * r) → HermitianMat (QubitVec n) ℂ :=
      fun v => ∑ e ∈ Epos.filter (fun e => v ∈ e), b e • majoranaWordHerm n (T e)
    -- Bound each `Kv v` via Cauchy-Schwarz + `mixed_link_bound`
    have hKv_sq : ∀ v : Fin (2 * r),
        (Kv v) ^ 2 ≤ (2 * W * ∑ e ∈ Epos.filter (fun e => v ∈ e), (b e) ^ 2 / w e) •
          (1 : HermitianMat (QubitVec n) ℂ) := by
      intro v
      refine hermitian_sq_le_of_exp_val_sq_le (Kv v) fun τ => ?_
      have hKv_exp : τ.exp_val (Kv v) =
          ∑ e ∈ Epos.filter (fun e => v ∈ e),
            (b e / Real.sqrt (w e)) * (Real.sqrt (w e) * τ.exp_val (majoranaWordHerm n (T e))) := by
        simp only [Kv, exp_val_finset_sum, MState.exp_val_smul]
        refine Finset.sum_congr rfl fun e he => ?_
        have hwpos : 0 < w e := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
        have hsq_ne : Real.sqrt (w e) ≠ 0 := (Real.sqrt_pos.mpr hwpos).ne'
        field_simp [hsq_ne]
      rw [hKv_exp]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := Epos.filter (fun e => v ∈ e))
        (f := fun e => b e / Real.sqrt (w e))
        (g := fun e => Real.sqrt (w e) * τ.exp_val (majoranaWordHerm n (T e)))
      have h1 : ∑ e ∈ Epos.filter (fun e => v ∈ e), (b e / Real.sqrt (w e)) ^ 2 =
          ∑ e ∈ Epos.filter (fun e => v ∈ e), (b e) ^ 2 / w e := by
        refine Finset.sum_congr rfl fun e he => ?_
        have hwpos : 0 < w e := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
        rw [div_pow, Real.sq_sqrt hwpos.le]
      have h2 : ∑ e ∈ Epos.filter (fun e => v ∈ e),
            (Real.sqrt (w e) * τ.exp_val (majoranaWordHerm n (T e))) ^ 2 ≤ 2 * W := by
        have heq : ∑ e ∈ Epos.filter (fun e => v ∈ e),
              (Real.sqrt (w e) * τ.exp_val (majoranaWordHerm n (T e))) ^ 2 =
            ∑ e ∈ Epos.filter (fun e => v ∈ e),
              w e * (τ.exp_val (majoranaWordHerm n (T e))) ^ 2 := by
          refine Finset.sum_congr rfl fun e he => ?_
          have hwpos : 0 < w e := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
          rw [mul_pow, Real.sq_sqrt hwpos.le]
        rw [heq]
        have hsub : Epos.filter (fun e => v ∈ e) ⊆ E.filter (fun e => v ∈ e) :=
          Finset.filter_subset_filter _ hEpos_sub
        calc ∑ e ∈ Epos.filter (fun e => v ∈ e), w e * (τ.exp_val (majoranaWordHerm n (T e))) ^ 2
            ≤ ∑ e ∈ E.filter (fun e => v ∈ e), w e * (τ.exp_val (majoranaWordHerm n (T e))) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun e he _ =>
                mul_nonneg (hw e (Finset.mem_filter.mp he).1) (sq_nonneg _)
          _ ≤ 2 * ∑ m ∈ greedyMatchingAt E w v, w m :=
              mixed_link_bound E hE T hanti w hw v τ
          _ ≤ 2 * W := mul_le_mul_of_nonneg_left (sum_greedyMatchingAt_le_max hr E w v) (by norm_num)
      rw [h1] at hcs
      have hnn : 0 ≤ ∑ e ∈ Epos.filter (fun e => v ∈ e), (b e) ^ 2 / w e :=
        Finset.sum_nonneg fun e he =>
          div_nonneg (sq_nonneg _) (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2.le
      calc (∑ e ∈ Epos.filter (fun e => v ∈ e),
              b e / Real.sqrt (w e) * (Real.sqrt (w e) * τ.exp_val (majoranaWordHerm n (T e)))) ^ 2
          ≤ (∑ e ∈ Epos.filter (fun e => v ∈ e), (b e) ^ 2 / w e) *
            (∑ e ∈ Epos.filter (fun e => v ∈ e),
              (Real.sqrt (w e) * τ.exp_val (majoranaWordHerm n (T e))) ^ 2) := hcs
        _ ≤ (∑ e ∈ Epos.filter (fun e => v ∈ e), (b e) ^ 2 / w e) * (2 * W) :=
            mul_le_mul_of_nonneg_left h2 hnn
        _ = 2 * W * ∑ e ∈ Epos.filter (fun e => v ∈ e), (b e) ^ 2 / w e := by ring
    -- Apply `mixed_cubic_square_identity` to `Epos` and evaluate on `σ`
    have hcid := mixed_cubic_square_identity Epos (fun e he => hE e (hEpos_sub he))
      T (fun e he f hf => hanti e (hEpos_sub he) f (hEpos_sub hf)) b
    have hK2_exp : σ.exp_val (K ^ 2) ≤ 6 * W * ∑ e ∈ Epos, (b e) ^ 2 / w e := by
      rw [hcid, σ.exp_val_sub, exp_val_finset_sum, σ.exp_val_smul, σ.exp_val_one, mul_one]
      have hdrop : 0 ≤ 2 * ∑ e ∈ Epos, (b e) ^ 2 :=
        mul_nonneg (by norm_num) (Finset.sum_nonneg fun e _ => sq_nonneg _)
      have hsum_v : ∑ v : Fin (2 * r), σ.exp_val ((Kv v) ^ 2) ≤
          ∑ v : Fin (2 * r), 2 * W * ∑ e ∈ Epos.filter (fun e => v ∈ e), (b e) ^ 2 / w e := by
        refine Finset.sum_le_sum fun v _ => ?_
        have hle := σ.exp_val_le_exp_val (hKv_sq v)
        simpa [MState.exp_val_smul, MState.exp_val_one] using hle
      have hdouble : ∑ v : Fin (2 * r), ∑ e ∈ Epos.filter (fun e => v ∈ e), (b e) ^ 2 / w e =
          3 * ∑ e ∈ Epos, (b e) ^ 2 / w e := by
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e he => ?_
        rw [← Finset.sum_filter]
        have hfilt : Finset.univ.filter (fun v : Fin (2 * r) => v ∈ e) = e := by ext v; simp
        rw [hfilt, Finset.sum_const, nsmul_eq_mul, hE e (hEpos_sub he)]
        norm_num
      calc ∑ v : Fin (2 * r), σ.exp_val ((Kv v) ^ 2) - 2 * ∑ e ∈ Epos, (b e) ^ 2
          ≤ ∑ v : Fin (2 * r), σ.exp_val ((Kv v) ^ 2) := by linarith
        _ ≤ ∑ v : Fin (2 * r), 2 * W * ∑ e ∈ Epos.filter (fun e => v ∈ e), (b e) ^ 2 / w e := hsum_v
        _ = 2 * W * ∑ v : Fin (2 * r), ∑ e ∈ Epos.filter (fun e => v ∈ e), (b e) ^ 2 / w e :=
            (Finset.mul_sum _ _ _).symm
        _ = 6 * W * ∑ e ∈ Epos, (b e) ^ 2 / w e := by rw [hdouble]; ring
    set S := ∑ e ∈ Epos, w e * (σ.exp_val (majoranaWordHerm n (T e))) ^ 2
    have hK_eq_S : σ.exp_val K = S := by
      simp only [K, exp_val_finset_sum, MState.exp_val_smul, b, S]
      refine Finset.sum_congr rfl fun e _ => by ring
    have hbw_eq_S : ∑ e ∈ Epos, (b e) ^ 2 / w e = S := by
      refine Finset.sum_congr rfl fun e he => ?_
      have hwpos : 0 < w e := (Finset.mem_filter.mp he).2
      dsimp [b]; field_simp [hwpos.ne']
    have hsq_le : S ^ 2 ≤ 6 * W * S := by
      calc S ^ 2 = (σ.exp_val K) ^ 2 := by rw [hK_eq_S]
        _ ≤ σ.exp_val (K ^ 2) := exp_val_sq_le_exp_val_pow_two σ K
        _ ≤ 6 * W * ∑ e ∈ Epos, (b e) ^ 2 / w e := hK2_exp
        _ = 6 * W * S := by rw [hbw_eq_S]
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun e he =>
      mul_nonneg (Finset.mem_filter.mp he).2.le (sq_nonneg _)
    by_cases hS : S = 0
    · rw [hS]
      exact mul_nonneg (by norm_num) (maxGreedyMatchingWeight_nonneg hr E w hw)
    · have hSpos : 0 < S := lt_of_le_of_ne hS0 (Ne.symm hS)
      nlinarith
  refine ⟨hpart1, ?_⟩
  -- Part 2: `∑_{e ∈ E} w_e z_{i, T e}^2 ≤ 6 W` via convexity on shifted states
  intro H ρ
  by_cases hui : H.commonWeight i = 0
  · have h0 : ∀ e ∈ E, w e * (H.componentZ ρ i (T e)) ^ 2 = 0 := by
      intro e _; simp [FermionicObjective.componentZ, hui]
    rw [Finset.sum_eq_zero h0]
    exact mul_nonneg (by norm_num) (maxGreedyMatchingWeight_nonneg hr E w hw)
  · have hipos : 0 < H.commonWeight i :=
      lt_of_le_of_ne (H.commonWeight_nonneg i) (Ne.symm hui)
    let p := H.indexTermDist i hipos
    let σ : H.ι → MState (QubitVec n) := fun a =>
      reversedShiftState (majoranaWordHerm n (H.supp a)) (FermionicObjective.coeffSign (H.coeff a)) ρ
    have hcs : ∀ e ∈ E, (H.componentZ ρ i (T e)) ^ 2 ≤
        probExpect p (fun a => ((σ a).exp_val (majoranaWordHerm n (T e))) ^ 2) := by
      intro e he
      rw [H.componentZ_eq_shifted_expect ρ i hipos (T e)]
      let g : H.ι → ℝ := fun a =>
        if H.assignedTo i (T e) a then (σ a).exp_val (majoranaWordHerm n (T e)) else 0
      have hsq_le : (probExpect p g) ^ 2 ≤ probExpect p (fun a => (g a) ^ 2) := by
        have h1 := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset H.ι))
          (f := fun a => Real.sqrt (p a : ℝ))
          (g := fun a => Real.sqrt (p a : ℝ) * g a)
        have h2 : ∑ a : H.ι, Real.sqrt (p a : ℝ) * (Real.sqrt (p a : ℝ) * g a) = probExpect p g := by
          unfold probExpect
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← mul_assoc, Real.mul_self_sqrt (prob_nonneg p a)]
        have h3 : ∑ a : H.ι, (Real.sqrt (p a : ℝ)) ^ 2 = 1 := by
          have : ∑ a : H.ι, (Real.sqrt (p a : ℝ)) ^ 2 = ∑ a : H.ι, (p a : ℝ) :=
            Finset.sum_congr rfl fun a _ => Real.sq_sqrt (prob_nonneg p a)
          rw [this, p.normalized]
        have h4 : ∑ a : H.ι, (Real.sqrt (p a : ℝ) * g a) ^ 2 = probExpect p (fun a => (g a) ^ 2) := by
          unfold probExpect
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [mul_pow, Real.sq_sqrt (prob_nonneg p a)]
        rw [h2, h3, h4, one_mul] at h1
        exact h1
      refine hsq_le.trans (probExpect_mono p fun a => ?_)
      dsimp [g]; split_ifs
      · exact le_rfl
      · simpa using sq_nonneg ((σ a).exp_val (majoranaWordHerm n (T e)))
    calc ∑ e ∈ E, w e * (H.componentZ ρ i (T e)) ^ 2
        ≤ ∑ e ∈ E, w e * probExpect p (fun a => ((σ a).exp_val (majoranaWordHerm n (T e))) ^ 2) :=
          Finset.sum_le_sum fun e he => mul_le_mul_of_nonneg_left (hcs e he) (hw e he)
      _ = probExpect p (fun a => ∑ e ∈ E, w e * ((σ a).exp_val (majoranaWordHerm n (T e))) ^ 2) := by
          simp only [probExpect, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun e _ => by ring
      _ ≤ probExpect p (fun _ => 6 * W) := probExpect_mono p fun a => hpart1 (σ a)
      _ = 6 * W := probExpect_const p (6 * W)

end WUP.FermionicPool
