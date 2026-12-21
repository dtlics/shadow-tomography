import WUP.FermionicPool.Table3Row12FullList

/-!
# Table 3 Rows 1 & 2 Compiled Selection Schedules (`WUP.FermionicPool.Table3Row12Selection`)

Constructs explicit `Table3Schedule` instances (and compiles them via
`Table3Schedule.compile_sound` to genuine `CostedBatchProtocol`s with ancilla-free
Clifford+T circuits, `pBits`-bit dyadic / Fisher-Yates draws, `≤ δ / 2` TV slack,
zero oracle calls, and polynomial total work) for Table 3 **Rows 1 & 2 Dedicated Selection**:

1. **Selection polynomial work helper (`table3Schedule_compile_poly_work_sel`)** and
   **Compiled Median-Elimination Tournament (`tournamentSched_exists`, `B = 1`)**.
2. **Row 1 Single-Copy Dedicated Selection (`row1SelectionSched_exists`, `row1SelectionCompiled`):**
   `B = 1`, `O(n^2 L^2 paperLog(1 / δ))` copies, peak width `≤ n`, `0` oracles, polynomial work
   `≤ 10^39 * X^11`, Born-rule accuracy `≥ 1 - δ` for `ε`-optimal gate selection.
3. **Row 2 Two-Copy Dedicated Selection (`row2SelectionSched_exists`, `row2SelectionCompiled`):**
   `B = 2`, `O(s^2 L^2 paperLog(n / (s * δ)))` copies (`s = min(n, L)`), peak width `≤ 2n`,
   `0` oracles, polynomial work `≤ 10^41 * X^11`, Born-rule accuracy `≥ 1 - δ` for `ε`-optimal
   gate selection (covering both `L ≥ n` and `L < n`, and both `h = L^4 / n < 1` and `h ≥ 1`).
-/

noncomputable section

namespace WUP.FermionicPool

open BigOperators Matrix WUP.Foundations
open scoped ComplexOrder Kronecker RealInnerProductSpace Matrix.Norms.L2Operator

/-! ## Section 1: Local Arithmetic, Cardinality, Transcript & Poly-Work Helpers -/

section SelectionHelpers

private lemma geom_sum_le_inv_sub' {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ b ∈ Finset.range N, r ^ b ≤ 1 / (1 - r) := by
  have h1r : 0 < 1 - r := by linarith
  have hsum : (1 - r) * ∑ b ∈ Finset.range N, r ^ b = 1 - r ^ N := by
    induction N with
    | zero => simp
    | succ k ih =>
        rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
        ring
  have hrN : 0 ≤ r ^ N := pow_nonneg hr0 N
  rw [le_div_iff₀' h1r]
  linarith

/-- Exact algebraic bound `∑_{b < N} b r^b ≤ 1 / (1 - r)^2` for `0 ≤ r < 1`. -/
private lemma weighted_geom_sum_le' {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ b ∈ Finset.range N, (b : ℝ) * r ^ b ≤ 1 / (1 - r) ^ 2 := by
  have h1r : 0 < 1 - r := by linarith
  have hsum : (1 - r) * ∑ b ∈ Finset.range N, (b : ℝ) * r ^ b =
      (∑ b ∈ Finset.range N, r ^ (b + 1)) - (N : ℝ) * r ^ N := by
    induction N with
    | zero => simp
    | succ k ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, ih]
        push_cast
        rw [pow_succ r k]
        ring
  have hle_geom : (1 - r) * ∑ b ∈ Finset.range N, (b : ℝ) * r ^ b ≤ ∑ b ∈ Finset.range N, r ^ b := by
    rw [hsum]
    have h1 : ∑ b ∈ Finset.range N, r ^ (b + 1) ≤ ∑ b ∈ Finset.range N, r ^ b :=
      Finset.sum_le_sum fun b _ => by
        rw [pow_succ]; nlinarith [pow_nonneg hr0 b]
    have h2 : 0 ≤ (N : ℝ) * r ^ N := mul_nonneg (Nat.cast_nonneg N) (pow_nonneg hr0 N)
    linarith
  have hg := (le_div_iff₀' h1r).mp (geom_sum_le_inv_sub' hr0 hr1 N)
  rw [le_div_iff₀' (pow_pos h1r 2)]
  have hrew : (1 - r) ^ 2 * ∑ b ∈ Finset.range N, (b : ℝ) * r ^ b =
      (1 - r) * ((1 - r) * ∑ b ∈ Finset.range N, (b : ℝ) * r ^ b) := by ring
  rw [hrew]
  exact (mul_le_mul_of_nonneg_left hle_geom h1r.le).trans hg

private lemma markov_card_filter_le' {Ω α : Type} [Fintype Ω] [Fintype α] [DecidableEq α]
    (μ : ProbDistribution Ω) (S : Finset α) (bad : α → Ω → Prop)
    [∀ a, DecidablePred (bad a)] {p thr : ℝ} (hthr : 0 < thr)
    (hper : ∀ a ∈ S, probEvent μ (fun ω => bad a ω) ≤ p) :
    probEvent μ (fun ω => thr ≤ ((S.filter (fun a => bad a ω)).card : ℝ)) ≤
      (S.card : ℝ) * p / thr := by
  have hexp_eq : probExpect μ (fun ω => ((S.filter (fun a => bad a ω)).card : ℝ)) =
      ∑ a ∈ S, probEvent μ (fun ω => bad a ω) := by
    unfold probExpect
    have hcard : ∀ ω : Ω, ((S.filter (fun a => bad a ω)).card : ℝ) =
        ∑ a ∈ S, (if bad a ω then (1 : ℝ) else 0) := by
      intro ω; rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
    simp_rw [hcard, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [probEvent_eq_expect]; rfl
  have hexp_le : probExpect μ (fun ω => ((S.filter (fun a => bad a ω)).card : ℝ)) ≤ (S.card : ℝ) * p := by
    rw [hexp_eq]
    calc ∑ a ∈ S, probEvent μ (fun ω => bad a ω) ≤ ∑ _a ∈ S, p := Finset.sum_le_sum hper
      _ = (S.card : ℝ) * p := by rw [Finset.sum_const, nsmul_eq_mul]
  have hmark : thr * probEvent μ (fun ω => thr ≤ ((S.filter (fun a => bad a ω)).card : ℝ)) ≤
      probExpect μ (fun ω => ((S.filter (fun a => bad a ω)).card : ℝ)) := by
    rw [probEvent_eq_expect, ← probExpect_smul]
    refine probExpect_mono μ fun ω => ?_
    split_ifs with hge
    · simpa using hge
    · simp [Nat.cast_nonneg]
  rw [le_div_iff₀ hthr]
  linarith

private lemma transcriptOut_protocolBind' {d O₁ O₂ : Type} [Fintype d] [DecidableEq d] {B : ℕ}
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

private lemma transcriptOut_protocolMap' {d O₁ O₂ : Type} [Fintype d] [DecidableEq d] {B : ℕ}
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

private lemma transcriptOut_protocol_eq' {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    {P Q : AdaptiveBatchProtocol d Out B} (he : P = Q)
    (tP : AdaptiveBatchProtocol.Transcript P) :
    ∃ tQ : AdaptiveBatchProtocol.Transcript Q,
      AdaptiveBatchProtocol.transcriptOut tP = AdaptiveBatchProtocol.transcriptOut tQ := by
  subst he; exact ⟨tP, rfl⟩

private lemma transcriptOut_protocolSeqFin_coord' {d Out : Type} [Fintype d] [DecidableEq d] {B r : ℕ}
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
    obtain ⟨t0, tm, hm_eq⟩ := transcriptOut_protocolBind' (P 0)
      (fun x₀ => protocolMap (Fin.cons (α := fun _ => Out) x₀) (protocolSeqFin (fun k => P k.succ))) ts
    obtain ⟨trest, hr_eq⟩ := transcriptOut_protocolMap'
      (Fin.cons (α := fun _ => Out) (AdaptiveBatchProtocol.transcriptOut t0))
      (protocolSeqFin (fun k => P k.succ)) tm
    refine Fin.cases ?_ ?_ j
    · exact ⟨t0, by rw [hm_eq, hr_eq]; simp⟩
    · intro j'
      obtain ⟨tj', hj'⟩ := ih (fun k => P k.succ) trest j'
      exact ⟨tj', by rw [hm_eq, hr_eq]; simp [hj']⟩

private lemma candidate_component_mem_allSupps' {n : ℕ} {isOcc : Fin n → Bool}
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

private lemma card_excitationCandidate_subset_clog_le {n : ℕ} (hn1 : 1 ≤ n) {isOcc : Fin n → Bool}
    (C : Finset (ExcitationCandidate n isOcc)) :
    Nat.clog 2 C.card ≤ 4 * (2 * n) := by
  classical
  have hsub : C ⊆ Finset.univ.biUnion
      (fun j : Fin (2 * n) => Finset.univ.filter (fun c : ExcitationCandidate n isOcc => j ∈ c.majoranaIndices)) := by
    intro c _
    rcases c.majoranaIndices_nonempty with ⟨j, hj⟩
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hj⟩⟩
  have hcard : C.card ≤ (2 * n) ^ 4 := by
    calc C.card
        ≤ (Finset.univ.biUnion (fun j : Fin (2 * n) =>
            Finset.univ.filter (fun c : ExcitationCandidate n isOcc => j ∈ c.majoranaIndices))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ j : Fin (2 * n), (Finset.univ.filter (fun c : ExcitationCandidate n isOcc => j ∈ c.majoranaIndices)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin (2 * n), (2 * n ^ 3) :=
          Finset.sum_le_sum fun j _ => ExcitationCandidate.card_candidates_touching_le hn1 isOcc j
      _ = 2 * n * (2 * n ^ 3) := by simp [Finset.sum_const, smul_eq_mul]
      _ ≤ (2 * n) ^ 4 := by
          have h4 : 2 * n * (2 * n ^ 3) = 4 * n ^ 4 := by ring
          have h16 : (2 * n) ^ 4 = 16 * n ^ 4 := by ring
          omega
  have hpow : (2 * n) ^ 4 ≤ 2 ^ (4 * (2 * n)) := by
    have h1 : 2 * n ≤ 2 ^ (2 * n) := (Nat.lt_two_pow_self (n := 2 * n)).le
    calc (2 * n) ^ 4 ≤ (2 ^ (2 * n)) ^ 4 := Nat.pow_le_pow_left h1 4
      _ = 2 ^ (2 * n * 4) := (pow_mul 2 (2 * n) 4).symm
      _ = 2 ^ (4 * (2 * n)) := by rw [mul_comm]
  exact (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr (hcard.trans hpow)

private lemma poly_work_arith_11 {n numTerms N M_obs Post pBits : ℕ} {X C_N : ℝ}
    (_hn : 2 ≤ n) (hX_ge1 : 1 ≤ X) (hn_le_X : (n : ℝ) ≤ X) (hι_le_X : (numTerms : ℝ) ≤ X)
    (hCN : 1 ≤ C_N) (hN_le : (N : ℝ) ≤ C_N * X ^ 5)
    (hM_le : M_obs ≤ 2 * (2 * n) ^ 3 + 1) (hPost_le : Post ≤ 4096 * (2 * n) ^ 6 * (N + 1))
    (hpBits_le : (pBits : ℝ) ≤ 250 * C_N * X) :
    (N : ℝ) * ((Table3Schedule.singleShotGates n : ℝ) + (Table3Schedule.bellShotGates n : ℝ) +
        (Table3Schedule.stepBitOps n numTerms M_obs pBits : ℝ)) + (Post : ℝ) ≤
      (10 ^ 9 * C_N ^ 2) * X ^ 11 := by
  have hX_pos : (0 : ℝ) < X := by linarith only [hX_ge1]
  have hX_nn : (0 : ℝ) ≤ X := hX_pos.le
  have hCN_nn : (0 : ℝ) ≤ C_N := by linarith only [hCN]
  have hX12 : X ≤ X ^ 2 := by nlinarith only [hX_ge1]
  have hX23 : X ^ 2 ≤ X ^ 3 := by
    have : X ^ 3 = X * X ^ 2 := by ring
    nlinarith only [hX_ge1, this, sq_nonneg X]
  have hX13 : X ≤ X ^ 3 := hX12.trans hX23
  have hX24 : X ^ 2 ≤ X ^ 4 := by
    have : X ^ 4 = X ^ 2 * X ^ 2 := by ring
    nlinarith only [hX_ge1, hX12, this, sq_nonneg X]
  have h1_X2 : (1 : ℝ) ≤ X ^ 2 := one_le_pow₀ hX_ge1
  have h1_X3 : (1 : ℝ) ≤ X ^ 3 := one_le_pow₀ hX_ge1
  have h1_X5 : (1 : ℝ) ≤ X ^ 5 := one_le_pow₀ hX_ge1
  have hX9_X11 : X ^ 9 ≤ X ^ 11 := by
    have : X ^ 11 = X ^ 9 * X ^ 2 := by ring
    have hnn9 : 0 ≤ X ^ 9 := pow_nonneg hX_nn 9
    nlinarith only [this, h1_X2, hnn9]
  have hBN1 : (1 : ℝ) ≤ C_N * X ^ 5 := by nlinarith only [hCN, h1_X5]
  have hn2_X2 : (n : ℝ) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg n) hn_le_X 2
  have hn3_X3 : (n : ℝ) ^ 3 ≤ X ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg n) hn_le_X 3
  have hn6_X6 : (n : ℝ) ^ 6 ≤ X ^ 6 := pow_le_pow_left₀ (Nat.cast_nonneg n) hn_le_X 6
  have hgates : (Table3Schedule.singleShotGates n : ℝ) + (Table3Schedule.bellShotGates n : ℝ) ≤ 40 * X ^ 2 := by
    unfold Table3Schedule.singleShotGates Table3Schedule.bellShotGates
    push_cast
    linarith only [hn2_X2, hn_le_X, hX12, h1_X2]
  have hM_r : (M_obs : ℝ) ≤ 17 * X ^ 3 := by
    have h1 : (M_obs : ℝ) ≤ 2 * (2 * (n : ℝ)) ^ 3 + 1 := by exact_mod_cast hM_le
    linarith only [h1, hn3_X3, h1_X3, show 2 * (2 * (n : ℝ)) ^ 3 = 16 * (n : ℝ) ^ 3 by ring]
  have hX4_nn : 0 ≤ C_N * X ^ 4 := mul_nonneg hCN_nn (pow_nonneg hX_nn 4)
  have hstep : (Table3Schedule.stepBitOps n numTerms M_obs pBits : ℝ) ≤
      (5 * 10 ^ 5 * C_N) * X ^ 4 := by
    unfold Table3Schedule.stepBitOps
    push_cast
    have hf1 : 2 * (numTerms : ℝ) + (M_obs : ℝ) + 4 * (n : ℝ) ^ 2 + 1 ≤ 24 * X ^ 3 := by
      linarith only [hι_le_X, hX13, hM_r, hn2_X2, hX23, h1_X3]
    have hf2 : (pBits : ℝ) + (n : ℝ) + 1 ≤ 252 * C_N * X := by
      have h1 : (n : ℝ) + 1 ≤ 2 * X := by linarith only [hn_le_X, hX_ge1]
      have h2 : X ≤ C_N * X := by nlinarith only [hCN, hX_pos]
      linarith only [hpBits_le, h1, h2]
    have hprod := mul_le_mul hf1 hf2
      (add_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) zero_le_one)
      (mul_nonneg (by norm_num) (pow_nonneg hX_nn 3))
    have hmul := mul_le_mul_of_nonneg_left hprod (by norm_num : (0 : ℝ) ≤ 64)
    linarith only [hmul, hX4_nn,
      show 64 * (24 * X ^ 3 * (252 * C_N * X)) = 387072 * (C_N * X ^ 4) by ring,
      show (5 * 10 ^ 5 * C_N) * X ^ 4 = 500000 * (C_N * X ^ 4) by ring]
  have hstep_tot : (Table3Schedule.singleShotGates n : ℝ) + (Table3Schedule.bellShotGates n : ℝ) +
      (Table3Schedule.stepBitOps n numTerms M_obs pBits : ℝ) ≤ (6 * 10 ^ 5 * C_N) * X ^ 4 := by
    have h40 : 40 * X ^ 2 ≤ 40 * C_N * X ^ 4 := by
      have h1 : X ^ 4 ≤ C_N * X ^ 4 := by
        have := mul_le_mul_of_nonneg_right hCN (pow_nonneg hX_nn 4)
        linarith only [this]
      linarith only [hX24, h1]
    linarith only [hgates, hstep, h40, hX4_nn]
  have hterm1 : (N : ℝ) * ((Table3Schedule.singleShotGates n : ℝ) + (Table3Schedule.bellShotGates n : ℝ) +
      (Table3Schedule.stepBitOps n numTerms M_obs pBits : ℝ)) ≤
      (6 * 10 ^ 5 * C_N ^ 2) * X ^ 11 := by
    have hstep_nn : 0 ≤ (Table3Schedule.singleShotGates n : ℝ) + (Table3Schedule.bellShotGates n : ℝ) +
        (Table3Schedule.stepBitOps n numTerms M_obs pBits : ℝ) :=
      add_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    have hprod := mul_le_mul hN_le hstep_tot hstep_nn (mul_nonneg hCN_nn (pow_nonneg hX_nn 5))
    have h9 : (6 * 10 ^ 5 * C_N ^ 2) * X ^ 9 ≤ (6 * 10 ^ 5 * C_N ^ 2) * X ^ 11 :=
      mul_le_mul_of_nonneg_left hX9_X11 (mul_nonneg (by norm_num) (sq_nonneg C_N))
    linarith only [hprod, h9,
      show (C_N * X ^ 5) * ((6 * 10 ^ 5 * C_N) * X ^ 4) = (6 * 10 ^ 5 * C_N ^ 2) * X ^ 9 by ring]
  have hX11 : 0 ≤ X ^ 11 := pow_nonneg hX_nn 11
  have hnn11 : 0 ≤ C_N ^ 2 * X ^ 11 := mul_nonneg (sq_nonneg C_N) hX11
  have hPost_r : (Post : ℝ) ≤ (6 * 10 ^ 5 * C_N ^ 2) * X ^ 11 := by
    have h1 : (Post : ℝ) ≤ 4096 * (2 * (n : ℝ)) ^ 6 * ((N : ℝ) + 1) := by exact_mod_cast hPost_le
    have h3 : (N : ℝ) + 1 ≤ 2 * C_N * X ^ 5 := by linarith only [hN_le, hBN1]
    have h4 : 4096 * (2 * (n : ℝ)) ^ 6 ≤ 262144 * X ^ 6 := by
      linarith only [hn6_X6, show 4096 * (2 * (n : ℝ)) ^ 6 = 262144 * (n : ℝ) ^ 6 by ring]
    have hprod := mul_le_mul h4 h3 (add_nonneg (Nat.cast_nonneg N) zero_le_one)
      (mul_nonneg (by norm_num) (pow_nonneg hX_nn 6))
    have hCN_sq : C_N ≤ C_N ^ 2 := by nlinarith only [hCN]
    have hle_sq : 524288 * C_N * X ^ 11 ≤ 524288 * C_N ^ 2 * X ^ 11 := by
      have := mul_le_mul_of_nonneg_right hCN_sq hX11
      linarith only [this]
    linarith only [h1, hprod, hle_sq, hnn11,
      show 262144 * X ^ 6 * (2 * C_N * X ^ 5) = 524288 * C_N * X ^ 11 by ring,
      show (6 * 10 ^ 5 * C_N ^ 2) * X ^ 11 = 600000 * (C_N ^ 2 * X ^ 11) by ring]
  linarith only [hterm1, hPost_r, hnn11,
    show (6 * 10 ^ 5 * C_N ^ 2) * X ^ 11 + (6 * 10 ^ 5 * C_N ^ 2) * X ^ 11 =
      1200000 * (C_N ^ 2 * X ^ 11) by ring,
    show (10 ^ 9 * C_N ^ 2) * X ^ 11 = 1000000000 * (C_N ^ 2 * X ^ 11) by ring]

/-- Polynomial work bound for compiled selection `Table3Schedule`s with postprocessing bound
    `Post ≤ 4096 * (2*n)^6 * (N + 1)` and copy bound `N ≤ C_N * X^5`: yields total executed work
    `≤ (10^9 * C_N^2) * X^11`. -/
lemma table3Schedule_compile_poly_work_sel {n : ℕ} (hn : 2 ≤ n)
    (H : FermionicObjective n) {Out : Type} {B N M_obs Post : ℕ}
    {L δ C_N : ℝ} (hL : 1 ≤ L) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hCN : 1 ≤ C_N)
    (S : Table3Schedule H Out B) (hB : S.Bounded N M_obs Post)
    (hN_le : (N : ℝ) ≤ C_N * ((n : ℝ) + (Fintype.card H.ι : ℝ) + L + paperLog (1 / δ)) ^ 5)
    (hM_le : M_obs ≤ 2 * (2 * n) ^ 3 + 1)
    (hPost_le : Post ≤ 4096 * (2 * n) ^ 6 * (N + 1)) :
    let X : ℝ := (n : ℝ) + (Fintype.card H.ι : ℝ) + L + paperLog (1 / δ)
    let pBits := Table3Schedule.dyadicPrecisionBits n (Fintype.card H.ι) N δ
    ∀ τ : (S.toCompiled pBits).Transcript,
      ((S.toCompiled pBits).transcriptWork τ : ℝ) ≤ (10 ^ 9 * C_N ^ 2) * X ^ 11 := by
  intro X pBits τ
  have hpl_ge1 : (1 : ℝ) ≤ paperLog (1 / δ) := paperLog_ge_one _
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hX_ge1 : (1 : ℝ) ≤ X := by
    dsimp only [X]; linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card H.ι)]
  have hn_le_X : (n : ℝ) ≤ X := by dsimp only [X]; linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card H.ι)]
  have hι_le_X : (Fintype.card H.ι : ℝ) ≤ X := by dsimp only [X]; linarith
  have hpBits_le : (pBits : ℝ) ≤ 250 * C_N * X :=
    dyadicPrecisionBits_poly_le n (Fintype.card H.ι) N hn hL hδ0 hδ1 hCN hN_le
  have hwork_r : ((S.toCompiled pBits).transcriptWork τ : ℝ) ≤
      (N : ℝ) * ((Table3Schedule.singleShotGates n : ℝ) + (Table3Schedule.bellShotGates n : ℝ) +
        (Table3Schedule.stepBitOps n (Fintype.card H.ι) M_obs pBits : ℝ)) + (Post : ℝ) := by
    exact_mod_cast (S.compile_sound pBits hB).2.2.2.1 τ
  exact hwork_r.trans (poly_work_arith_11 hn hX_ge1 hn_le_X hι_le_X hCN hN_le hM_le hPost_le hpBits_le)

end SelectionHelpers

/-! ## Section 2: Compiled `Table3Schedule` Median-Elimination Tournament (`B = 1`) -/

section TournamentSchedule

private def tournIndexSched {n : ℕ} (hn1 : 1 ≤ n) {isOcc : Fin n → Bool}
    (H : FermionicObjective n) (I : Finset (Fin (2 * n)))
    (C : Finset (ExcitationCandidate n isOcc)) (ε a p_comp : ℝ)
    (i : Fin (2 * n)) : Table3Schedule H (Finset (Fin (2 * n)) → ℝ) 1 :=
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
    Table3Schedule.schedBind (measureSubSingletonsSched H i hact.2.1 Sing shots) fun estSing =>
      Table3Schedule.schedMap
        (fun estTrip T =>
          if T ∈ Sing then estSing T
          else if T.erase i ∈ Trip ∧ T = insert i (T.erase i) then estTrip (T.erase i)
          else 0)
        (8 * (2 * n) ^ 3)
        (measurePartitionSched H i hact.2.1 hTrip_sub Ppart shots hshots_pos)
  else
    .halt (fun _ => 0) 0

private def tournIndexCopies {n : ℕ} (hn1 : 1 ≤ n) {isOcc : Fin n → Bool}
    (H : FermionicObjective n) (I : Finset (Fin (2 * n)))
    (C : Finset (ExcitationCandidate n isOcc)) (ε a p_comp : ℝ)
    (i : Fin (2 * n)) : ℕ :=
  if hact : i ∈ I ∧ 0 < H.commonWeight i ∧ a * ε / (8 * H.commonWeight i) < 1 ∧
      0 < a ∧ 0 < ε ∧ 0 < p_comp ∧ p_comp < 1 then
    let ηi := a * ε / (8 * H.commonWeight i)
    let shots : ℕ := Nat.ceil (2 * ηi ^ (-2 : ℤ) * Real.log (2 / p_comp))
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
    Sing.card * shots + Ppart.numGroups * shots
  else 0

private lemma tournIndexSched_bounded {n : ℕ} (hn1 : 1 ≤ n) {isOcc : Fin n → Bool}
    (H : FermionicObjective n) (I : Finset (Fin (2 * n)))
    (C : Finset (ExcitationCandidate n isOcc)) (ε a p_comp : ℝ) (i : Fin (2 * n)) :
    let Ni := tournIndexCopies hn1 H I C ε a p_comp i
    (tournIndexSched hn1 H I C ε a p_comp i).Bounded Ni ((2 * n) ^ 3 + 1) (32 * (2 * n) ^ 3 * (Ni + 1)) := by
  intro Ni
  unfold tournIndexSched
  dsimp only [Ni, tournIndexCopies]
  split_ifs with hact
  · set ηi := a * ε / (8 * H.commonWeight i)
    set shots : ℕ := Nat.ceil (2 * ηi ^ (-2 : ℤ) * Real.log (2 / p_comp))
    have hshots_pos : 0 < shots := by
      dsimp only [shots, ηi]
      have hη0 : 0 < a * ε / (8 * H.commonWeight i) := div_pos (mul_pos hact.2.2.2.1 hact.2.2.2.2.1)
        (mul_pos (by norm_num) hact.2.1)
      have hlog : 0 < Real.log (2 / p_comp) := Real.log_pos (by
        rw [one_lt_div hact.2.2.2.2.2.1]; linarith [hact.2.2.2.2.2.2])
      exact Nat.ceil_pos.mpr (mul_pos (mul_pos zero_lt_two (zpow_pos hη0 _)) hlog)
    set Sing := (C.biUnion ExcitationCandidate.wordSet).filter (fun T => T.card = 2 ∧ i ∈ T)
    set Trip := ((C.biUnion ExcitationCandidate.wordSet).filter (fun T => T.card = 4 ∧ i ∈ T)).image (·.erase i)
    have hTrip_sub : Trip ⊆ triplesAt n i := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨T, hT, rfl⟩
      rcases Finset.mem_filter.mp hT with ⟨_, hT4, hiT⟩
      rw [triplesAt_mem_iff]
      exact ⟨by rw [Finset.card_erase_of_mem hiT, hT4], Finset.notMem_erase i T⟩
    set Ppart : TriplePartition n Trip :=
      Classical.choose (triples_partition_sqrt_nm hn1 Trip (fun e he => (triplesAt_mem_iff.mp (hTrip_sub he)).1))
    have hB1 := measureSubSingletonsSched_bounded H i hact.2.1 Sing shots
    have hB2 := fun (estSing : Finset (Fin (2 * n)) → ℝ) =>
      Table3Schedule.schedMap_bounded
        (fun estTrip T =>
          if T ∈ Sing then estSing T
          else if T.erase i ∈ Trip ∧ T = insert i (T.erase i) then estTrip (T.erase i)
          else 0)
        (8 * (2 * n) ^ 3)
        (measurePartitionSched_bounded H i hact.2.1 hTrip_sub Ppart shots hshots_pos)
    refine (Table3Schedule.schedBind_bounded hB1 hB2).mono le_rfl (by simp) ?_
    have h2n3_ge1 : 1 ≤ (2 * n) ^ 3 := Nat.one_le_pow 3 (2 * n) (by omega)
    have hsh2 : shots + 1 ≤ 2 * shots := by omega
    have hA : Sing.card * (8 * (shots + 1)) ≤ 16 * (2 * n) ^ 3 * (Sing.card * shots) := by
      calc Sing.card * (8 * (shots + 1))
          ≤ Sing.card * (8 * (2 * shots)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsh2)
        _ = 16 * 1 * (Sing.card * shots) := by ring
        _ ≤ 16 * (2 * n) ^ 3 * (Sing.card * shots) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2n3_ge1)
    have hB_sing : 8 * (Sing.card + 1) ≤ 8 * (2 * n) ^ 3 * (Sing.card * shots) + 8 * (2 * n) ^ 3 := by
      have hsc : Sing.card ≤ Sing.card * shots := Nat.le_mul_of_pos_right _ hshots_pos
      have hsc2 : 8 * Sing.card ≤ 8 * (2 * n) ^ 3 * (Sing.card * shots) := by
        calc 8 * Sing.card ≤ 8 * (Sing.card * shots) := Nat.mul_le_mul_left _ hsc
          _ = 8 * 1 * (Sing.card * shots) := by ring
          _ ≤ 8 * (2 * n) ^ 3 * (Sing.card * shots) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2n3_ge1)
      have h8 : 8 ≤ 8 * (2 * n) ^ 3 := by
        calc 8 = 8 * 1 := by ring
          _ ≤ 8 * (2 * n) ^ 3 := Nat.mul_le_mul_left _ h2n3_ge1
      omega
    have hC_trip : Ppart.numGroups * (8 * (2 * n) ^ 3 * (shots + 1)) ≤
        16 * (2 * n) ^ 3 * (Ppart.numGroups * shots) := by
      calc Ppart.numGroups * (8 * (2 * n) ^ 3 * (shots + 1))
          ≤ Ppart.numGroups * (8 * (2 * n) ^ 3 * (2 * shots)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsh2)
        _ = 16 * (2 * n) ^ 3 * (Ppart.numGroups * shots) := by ring
    have hsum_all :
        Sing.card * (8 * (shots + 1)) + 8 * (Sing.card + 1) +
          (Ppart.numGroups * (8 * (2 * n) ^ 3 * (shots + 1)) + 8 * (2 * n) ^ 3 + 8 * (2 * n) ^ 3) ≤
        24 * (2 * n) ^ 3 * (Sing.card * shots + Ppart.numGroups * shots) + 24 * (2 * n) ^ 3 := by
      have hr : 24 * (2 * n) ^ 3 * (Sing.card * shots + Ppart.numGroups * shots) =
          24 * (2 * n) ^ 3 * (Sing.card * shots) + 24 * (2 * n) ^ 3 * (Ppart.numGroups * shots) := by ring
      have h16_8 : 16 * (2 * n) ^ 3 * (Sing.card * shots) + 8 * (2 * n) ^ 3 * (Sing.card * shots) =
          24 * (2 * n) ^ 3 * (Sing.card * shots) := by ring
      have h16_24 : 16 * (2 * n) ^ 3 * (Ppart.numGroups * shots) ≤
          24 * (2 * n) ^ 3 * (Ppart.numGroups * shots) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      omega
    calc _ ≤ 24 * (2 * n) ^ 3 * (Sing.card * shots + Ppart.numGroups * shots) + 24 * (2 * n) ^ 3 := hsum_all
      _ = 24 * (2 * n) ^ 3 * (Sing.card * shots + Ppart.numGroups * shots + 1) := by ring
      _ ≤ 32 * (2 * n) ^ 3 * (Sing.card * shots + Ppart.numGroups * shots + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  · exact Nat.zero_le _

private lemma tournIndexCopies_real_le {n : ℕ} (hn1 : 1 ≤ n) {isOcc : Fin n → Bool}
    (H : FermionicObjective n) (I : Finset (Fin (2 * n)))
    (C : Finset (ExcitationCandidate n isOcc)) {ε a p_comp : ℝ}
    (hε : 0 < ε) (ha : 0 < a) (hp0 : 0 < p_comp) (hp1 : p_comp < 1) (i : Fin (2 * n)) :
    (tournIndexCopies hn1 H I C ε a p_comp i : ℝ) ≤
      if i ∈ I then
        13000 * Real.sqrt ((n : ℝ) * (C.card : ℝ)) * a ^ (-2 : ℤ) * (Real.log (2 / p_comp) + 1) *
          (H.commonWeight i / ε) ^ 2
      else 0 := by
  classical
  unfold tournIndexCopies
  split_ifs with hact hiI
  · set Sing := (C.biUnion ExcitationCandidate.wordSet).filter (fun T => T.card = 2 ∧ i ∈ T)
    set Trip := ((C.biUnion ExcitationCandidate.wordSet).filter (fun T => T.card = 4 ∧ i ∈ T)).image (·.erase i)
    have hTrip_sub : Trip ⊆ triplesAt n i := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨T, hT, rfl⟩
      rcases Finset.mem_filter.mp hT with ⟨_, hT4, hiT⟩
      rw [triplesAt_mem_iff]
      exact ⟨by rw [Finset.card_erase_of_mem hiT, hT4], Finset.notMem_erase i T⟩
    set Ppart := Classical.choose (triples_partition_sqrt_nm hn1 Trip (fun e he => (triplesAt_mem_iff.mp (hTrip_sub he)).1))
    set ηi := a * ε / (8 * H.commonWeight i)
    set shots := Nat.ceil (2 * ηi ^ (-2 : ℤ) * Real.log (2 / p_comp))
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
        nlinarith only [h1, h2, Nat.cast_nonneg (α := ℝ) Sing.card]
      have hle := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (Nat.cast_nonneg _), Real.sqrt_mul (by norm_num)] at hle
      have h16 : Real.sqrt 16 = 4 := by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rwa [h16] at hle
    have hTrip_le : Trip.card ≤ 8 * C.card :=
      (Finset.card_image_le).trans ((Finset.card_le_card (Finset.filter_subset _ _)).trans hbi_card)
    have hPpart_le : (Ppart.numGroups : ℝ) ≤ 60 * Real.sqrt ((n : ℝ) * (C.card : ℝ)) := by
      have hsp := Classical.choose_spec (triples_partition_sqrt_nm hn1 Trip (fun e he => (triplesAt_mem_iff.mp (hTrip_sub he)).1))
      have hsub : (n : ℝ) * (Trip.card : ℝ) ≤ 9 * ((n : ℝ) * (C.card : ℝ)) := by
        have htr : (Trip.card : ℝ) ≤ 8 * (C.card : ℝ) := by exact_mod_cast hTrip_le
        nlinarith only [htr, Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) C.card]
      calc (Ppart.numGroups : ℝ)
          ≤ 20 * Real.sqrt ((n : ℝ) * (Trip.card : ℝ)) := hsp
        _ ≤ 20 * Real.sqrt (9 * ((n : ℝ) * (C.card : ℝ))) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsub) (by norm_num)
        _ = 60 * Real.sqrt ((n : ℝ) * (C.card : ℝ)) := by
            rw [Real.sqrt_mul (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; ring
    have hη_eq : ηi ^ (-2 : ℤ) = 64 * a ^ (-2 : ℤ) * (H.commonWeight i / ε) ^ 2 := by
      dsimp only [ηi]
      rw [_root_.zpow_neg, zpow_ofNat, _root_.zpow_neg, zpow_ofNat]
      field_simp [ha.ne', hε.ne', hact.2.1.ne']; ring
    have hη_ge1 : (1 : ℝ) ≤ ηi ^ (-2 : ℤ) := by
      have hη0 : 0 < ηi := div_pos (mul_pos ha hε) (mul_pos (by norm_num) hact.2.1)
      rw [_root_.zpow_neg, zpow_ofNat, ← one_div, one_le_div (pow_pos hη0 2)]
      exact pow_le_one₀ hη0.le hact.2.2.1.le
    have hshots_le : (shots : ℝ) ≤ 192 * a ^ (-2 : ℤ) * (Real.log (2 / p_comp) + 1) * (H.commonWeight i / ε) ^ 2 := by
      have hlog_nn : 0 ≤ Real.log (2 / p_comp) := Real.log_nonneg (by rw [one_le_div hp0]; linarith)
      have hlt := Nat.ceil_lt_add_one (show 0 ≤ 2 * ηi ^ (-2 : ℤ) * Real.log (2 / p_comp) by
        exact mul_nonneg (mul_nonneg zero_le_two (by linarith only [hη_ge1])) hlog_nn)
      have h1 : (shots : ℝ) ≤ ηi ^ (-2 : ℤ) * (2 * Real.log (2 / p_comp) + 1) := by linarith only [hlt, hη_ge1]
      rw [hη_eq] at h1
      have hnn : 0 ≤ a ^ (-2 : ℤ) * (H.commonWeight i / ε) ^ 2 :=
        mul_nonneg (zpow_nonneg ha.le _) (sq_nonneg _)
      calc (shots : ℝ)
          ≤ 64 * a ^ (-2 : ℤ) * (H.commonWeight i / ε) ^ 2 * (2 * Real.log (2 / p_comp) + 1) := h1
        _ ≤ 64 * a ^ (-2 : ℤ) * (H.commonWeight i / ε) ^ 2 * (3 * (Real.log (2 / p_comp) + 1)) := by
            exact mul_le_mul_of_nonneg_left (by linarith only [hlog_nn]) (by linarith only [hnn])
        _ = 192 * a ^ (-2 : ℤ) * (Real.log (2 / p_comp) + 1) * (H.commonWeight i / ε) ^ 2 := by ring
    push_cast
    calc (Sing.card : ℝ) * (shots : ℝ) + (Ppart.numGroups : ℝ) * (shots : ℝ)
        = ((Sing.card : ℝ) + (Ppart.numGroups : ℝ)) * (shots : ℝ) := by ring
      _ ≤ (64 * Real.sqrt ((n : ℝ) * (C.card : ℝ))) *
            (192 * a ^ (-2 : ℤ) * (Real.log (2 / p_comp) + 1) * (H.commonWeight i / ε) ^ 2) :=
          mul_le_mul (by linarith only [hSing_sqrt, hPpart_le]) hshots_le (Nat.cast_nonneg _)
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
          linarith only [hnn,
            show 13000 * Real.sqrt ((n : ℝ) * (C.card : ℝ)) * a ^ (-2 : ℤ) *
                (Real.log (2 / p_comp) + 1) * (H.commonWeight i / ε) ^ 2 =
              13000 * (Real.sqrt ((n : ℝ) * (C.card : ℝ)) * a ^ (-2 : ℤ) *
                (Real.log (2 / p_comp) + 1) * (H.commonWeight i / ε) ^ 2) by ring]
  · exact False.elim (hiI hact.1)
  · rw [Nat.cast_zero]
    have hlog_nn : 0 ≤ Real.log (2 / p_comp) + 1 := by
      have := Real.log_nonneg (show 1 ≤ 2 / p_comp by rw [one_le_div hp0]; linarith)
      linarith
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
      (zpow_nonneg ha.le _)) hlog_nn) (sq_nonneg _)
  · simp

private lemma tournIndexSched_comp_fail_le {n : ℕ} (hn1 : 1 ≤ n) {isOcc : Fin n → Bool}
    (H : FermionicObjective n) (I : Finset (Fin (2 * n)))
    (C : Finset (ExcitationCandidate n isOcc)) {ε a p_comp : ℝ}
    (hε : 0 < ε) (ha : 0 < a) (hp0 : 0 < p_comp) (hp1 : p_comp < 1)
    (ρ : MState (QubitVec n))
    {c : ExcitationCandidate n isOcc} (hcC : c ∈ C)
    {i : Fin (2 * n)} {T : Finset (Fin (2 * n))} (hiI : i ∈ I) (hcomp : (i, T) ∈ c.components) :
    probEvent ((tournIndexSched hn1 H I C ε a p_comp i).toIdeal.transcriptLaw
        (AdaptiveBatchProtocol.iidSupply ρ))
      (fun t => a * ε / 8 < H.commonWeight i * |(AdaptiveBatchProtocol.transcriptOut t) T - H.componentZ ρ i T|) ≤
      p_comp := by
  classical
  rcases Finset.mem_biUnion.mp hcomp with ⟨T', hT'w, hpair⟩
  rcases Finset.mem_image.mp hpair with ⟨i', hi'T', hEq⟩
  have hi_eq : i = i' := (Prod.mk.inj hEq).1.symm
  have hT_eq : T = T' := (Prod.mk.inj hEq).2.symm
  subst hi_eq; subst hT_eq
  rcases Finset.mem_image.mp hT'w with ⟨j₀, _, rfl⟩
  have hTw : c.wordSupp j₀ ∈ C.biUnion ExcitationCandidate.wordSet :=
    Finset.mem_biUnion.mpr ⟨c, hcC, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hTcard := c.wordSupp_card_two_or_four j₀
  let Efail : (Finset (Fin (2 * n)) → ℝ) → Prop := fun est =>
    a * ε / 8 < H.commonWeight i * |est (c.wordSupp j₀) - H.componentZ ρ i (c.wordSupp j₀)|
  by_cases hact : i ∈ I ∧ 0 < H.commonWeight i ∧ a * ε / (8 * H.commonWeight i) < 1 ∧
      0 < a ∧ 0 < ε ∧ 0 < p_comp ∧ p_comp < 1
  · set ηi := a * ε / (8 * H.commonWeight i)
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
    have hTrip_sub : Trip ⊆ triplesAt n i := by
      intro e' he'
      rcases Finset.mem_image.mp he' with ⟨T, hT, rfl⟩
      rcases Finset.mem_filter.mp hT with ⟨_, hT4, hiT⟩
      rw [triplesAt_mem_iff]
      exact ⟨by rw [Finset.card_erase_of_mem hiT, hT4], Finset.notMem_erase i T⟩
    let Ppart : TriplePartition n Trip :=
      Classical.choose (triples_partition_sqrt_nm hn1 Trip (fun e' he' => (triplesAt_mem_iff.mp (hTrip_sub he')).1))
    have hEq_prot : (tournIndexSched hn1 H I C ε a p_comp i).toIdeal =
        protocolBind (measureSubSingletonsProtocol H i hact.2.1 Sing shots) fun estSing =>
          protocolMap
            (fun estTrip T =>
              if T ∈ Sing then estSing T
              else if T.erase i ∈ Trip ∧ T = insert i (T.erase i) then estTrip (T.erase i)
              else 0)
            (measurePartitionProtocol H i hact.2.1 hTrip_sub Ppart shots hshots_pos) := by
      unfold tournIndexSched
      rw [dite_eq_left hact, Table3Schedule.schedBind_toIdeal, measureSubSingletonsSched_toIdeal]
      congr 1; funext estSing
      rw [Table3Schedule.schedMap_toIdeal, measurePartitionSched_toIdeal]
    rw [probEvent_protocol_eq hEq_prot _ Efail]
    have hiff : ∀ x : ℝ, (a * ε / 8 < H.commonWeight i * |x - H.componentZ ρ i (c.wordSupp j₀)|) ↔
        ηi < |x - H.componentZ ρ i (c.wordSupp j₀)| := by
      intro x; rw [← hη_mul, mul_lt_mul_iff_right₀ hact.2.1]
    rcases hTcard with h2 | h4
    · have hmemS : c.wordSupp j₀ ∈ Sing := Finset.mem_filter.mpr ⟨hTw, h2, hi'T'⟩
      rw [probEvent_protocolBind (E := Efail)]
      conv_lhs =>
        arg 2; ext t₁
        rw [probEvent_protocolMap (E := Efail)]
        dsimp only [Efail]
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
      rw [probEvent_protocolBind (E := Efail)]
      refine (probExpect_mono _ fun t₁ => ?_).trans (le_of_eq (probExpect_const _ p_comp))
      rw [probEvent_protocolMap (E := Efail)]
      set e := (c.wordSupp j₀).erase i
      have hins_e : insert i e = c.wordSupp j₀ := Finset.insert_erase hi'T'
      refine (probEvent_mono (AdaptiveBatchProtocol.transcriptLaw
          (measurePartitionProtocol H i hact.2.1 hTrip_sub Ppart shots hshots_pos) (AdaptiveBatchProtocol.iidSupply ρ))
        (F := fun t₂ => ∀ e' ∈ ({e} : Finset _), ηi ≤ |(AdaptiveBatchProtocol.transcriptOut t₂) e' -
          H.componentZ ρ i (insert i e')|)
        (fun t₂ ht₂ e' he' => by
          dsimp only [Efail] at ht₂
          rw [ite_eq_right hnotS, ite_eq_left hcond] at ht₂
          rw [Finset.mem_singleton.mp he', hins_e]
          exact ((hiff _).mp ht₂).le)).trans ?_
      have hj := measurePartitionProtocol_joint_dev_le H i hact.2.1 hTrip_sub Ppart shots hshots_pos ρ {e}
        (Finset.singleton_subset_iff.mpr hmemTrip)
        (fun e₁ h1 e₂ h2 hne => False.elim (hne ((Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm)))
        (τ := ηi) hη0.le
      simp only [Finset.card_singleton, pow_one] at hj
      exact hj.trans hexp_le
  · have hEq_halt : (tournIndexSched hn1 H I C ε a p_comp i).toIdeal = AdaptiveBatchProtocol.halt (fun _ => 0) := by
      unfold tournIndexSched; rw [dite_eq_right hact]; rfl
    rw [probEvent_protocol_eq hEq_halt _ Efail, probEvent_halt (E := Efail)]
    have hnot : ¬ Efail (fun _ => 0) := by
      dsimp only [Efail]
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
          nlinarith only [hsq, abs_nonneg (H.componentZ ρ i (c.wordSupp j₀))]
        have hmul := mul_le_mul_of_nonneg_left hz1 hui.le
        have hmul2 : H.commonWeight i ≤ a * ε / 8 := by
          have := mul_le_mul_of_nonneg_left hge1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hui.le)
          have hs : 8 * H.commonWeight i * (a * ε / (8 * H.commonWeight i)) = a * ε := by
            field_simp [hui.ne']
          linarith
        linarith
      · have hu0 : H.commonWeight i = 0 := le_antisymm (not_lt.mp hui) (H.commonWeight_nonneg i)
        rw [hu0, zero_mul]; linarith [mul_pos ha hε]
    rw [ite_eq_right hnot]
    exact hp0.le

private def tournRoundSched {n : ℕ} (hn1 : 1 ≤ n) {isOcc : Fin n → Bool}
    (H : FermionicObjective n) (I : Finset (Fin (2 * n)))
    (C : Finset (ExcitationCandidate n isOcc)) (ε a p_comp : ℝ) :
    Table3Schedule H (Finset (ExcitationCandidate n isOcc)) 1 :=
  if C.card ≤ 1 then .halt C 0
  else
    Table3Schedule.schedMap
      (fun est => keepTopK C (fun c => |c.estGrad H est|) ((C.card + 1) / 2))
      (32 * (2 * n) ^ 4)
      (Table3Schedule.schedSeqFin (tournIndexSched hn1 H I C ε a p_comp))

private def tournRoundCopies {n : ℕ} (hn1 : 1 ≤ n) {isOcc : Fin n → Bool}
    (H : FermionicObjective n) (I : Finset (Fin (2 * n)))
    (C : Finset (ExcitationCandidate n isOcc)) (ε a p_comp : ℝ) : ℕ :=
  if C.card ≤ 1 then 0 else ∑ i : Fin (2 * n), tournIndexCopies hn1 H I C ε a p_comp i

private lemma tournRoundSched_bounded {n : ℕ} (hn1 : 1 ≤ n) {isOcc : Fin n → Bool}
    (H : FermionicObjective n) (I : Finset (Fin (2 * n)))
    (C : Finset (ExcitationCandidate n isOcc)) (ε a p_comp : ℝ) :
    let Nr := tournRoundCopies hn1 H I C ε a p_comp
    (tournRoundSched hn1 H I C ε a p_comp).Bounded Nr ((2 * n) ^ 3 + 1) (64 * (2 * n) ^ 4 * (Nr + 1)) := by
  intro Nr
  unfold tournRoundSched
  dsimp only [Nr, tournRoundCopies]
  split_ifs with h1
  · exact Nat.zero_le _
  · have hseq := Table3Schedule.schedSeqFin_bounded
      (tournIndexSched hn1 H I C ε a p_comp)
      (tournIndexCopies hn1 H I C ε a p_comp)
      ((2 * n) ^ 3 + 1)
      (fun i => 32 * (2 * n) ^ 3 * (tournIndexCopies hn1 H I C ε a p_comp i + 1))
      (fun i => tournIndexSched_bounded hn1 H I C ε a p_comp i)
    refine (Table3Schedule.schedMap_bounded _ (32 * (2 * n) ^ 4) hseq).mono le_rfl le_rfl ?_
    set S := ∑ i : Fin (2 * n), tournIndexCopies hn1 H I C ε a p_comp i
    have hsum : ∑ i : Fin (2 * n), 32 * (2 * n) ^ 3 * (tournIndexCopies hn1 H I C ε a p_comp i + 1) =
        32 * (2 * n) ^ 3 * S + 32 * (2 * n) ^ 4 := by
      simp_rw [mul_add, mul_one]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have : 2 * n * (32 * (2 * n) ^ 3) = 32 * (2 * n) ^ 4 := by ring
      rw [this]
    rw [hsum]
    have h1n : 1 ≤ 2 * n := by omega
    have hle1 : 32 * (2 * n) ^ 3 * S ≤ 64 * (2 * n) ^ 4 * S := by
      calc 32 * (2 * n) ^ 3 * S = 32 * 1 * (2 * n) ^ 3 * S := by ring
        _ ≤ 64 * (2 * n) * (2 * n) ^ 3 * S :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) h1n))
        _ = 64 * (2 * n) ^ 4 * S := by ring
    have hr : 64 * (2 * n) ^ 4 * (S + 1) = 64 * (2 * n) ^ 4 * S + 64 * (2 * n) ^ 4 := by ring
    omega

private lemma tournRoundCopies_real_le {n : ℕ} (hn1 : 1 ≤ n) {isOcc : Fin n → Bool}
    (H : FermionicObjective n) (I : Finset (Fin (2 * n)))
    (C : Finset (ExcitationCandidate n isOcc)) {ε a p_comp : ℝ}
    (hε : 0 < ε) (ha : 0 < a) (hp0 : 0 < p_comp) (hp1 : p_comp < 1) :
    (tournRoundCopies hn1 H I C ε a p_comp : ℝ) ≤
      13000 * Real.sqrt ((n : ℝ) * (C.card : ℝ)) * a ^ (-2 : ℤ) * (Real.log (2 / p_comp) + 1) *
        ∑ i ∈ I, (H.commonWeight i / ε) ^ 2 := by
  unfold tournRoundCopies
  split_ifs with h1
  · rw [Nat.cast_zero]
    have hlog_nn : 0 ≤ Real.log (2 / p_comp) + 1 := by
      have := Real.log_nonneg (show 1 ≤ 2 / p_comp by rw [one_le_div hp0]; linarith)
      linarith
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
      (zpow_nonneg ha.le _)) hlog_nn) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · rw [Nat.cast_sum]
    calc ∑ i : Fin (2 * n), (tournIndexCopies hn1 H I C ε a p_comp i : ℝ)
        ≤ ∑ i : Fin (2 * n), if i ∈ I then
            13000 * Real.sqrt ((n : ℝ) * (C.card : ℝ)) * a ^ (-2 : ℤ) * (Real.log (2 / p_comp) + 1) *
              (H.commonWeight i / ε) ^ 2 else 0 :=
          Finset.sum_le_sum fun i _ => tournIndexCopies_real_le hn1 H I C hε ha hp0 hp1 i
      _ = _ := by rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.mul_sum]

private lemma tournRoundSched_out_spec {n : ℕ} (hn1 : 1 ≤ n) {isOcc : Fin n → Bool}
    (H : FermionicObjective n) (I : Finset (Fin (2 * n)))
    (C : Finset (ExcitationCandidate n isOcc)) (ε a p_comp : ℝ)
    (t : (tournRoundSched hn1 H I C ε a p_comp).toIdeal.Transcript) :
    AdaptiveBatchProtocol.transcriptOut t ⊆ C ∧
      (AdaptiveBatchProtocol.transcriptOut t).card =
        if C.card ≤ 1 then C.card else (C.card + 1) / 2 := by
  by_cases h1 : C.card ≤ 1
  · have hEq : (tournRoundSched hn1 H I C ε a p_comp).toIdeal = AdaptiveBatchProtocol.halt C := by
      unfold tournRoundSched; rw [ite_eq_left h1]; rfl
    obtain ⟨t', ht'⟩ := transcriptOut_protocol_eq' hEq t
    rw [ht', ite_eq_left h1]
    exact ⟨Finset.Subset.rfl, rfl⟩
  · have hEq : (tournRoundSched hn1 H I C ε a p_comp).toIdeal =
        protocolMap (fun est => keepTopK C (fun c => |c.estGrad H est|) ((C.card + 1) / 2))
          (protocolSeqFin fun i => (tournIndexSched hn1 H I C ε a p_comp i).toIdeal) := by
      unfold tournRoundSched
      rw [ite_eq_right h1, Table3Schedule.schedMap_toIdeal, Table3Schedule.schedSeqFin_toIdeal]
    obtain ⟨t', ht'⟩ := transcriptOut_protocol_eq' hEq t
    obtain ⟨ts, hts⟩ := transcriptOut_protocolMap' _ _ t'
    rw [ht', hts, ite_eq_right h1]
    exact ⟨keepTopK_subset _ _ _, keepTopK_card _ _ (by omega)⟩

private lemma tournRoundSched_fail_le {n : ℕ} (hn1 : 1 ≤ n) {isOcc : Fin n → Bool}
    (H : FermionicObjective n) (I : Finset (Fin (2 * n)))
    (C : Finset (ExcitationCandidate n isOcc))
    (hCI : ∀ c ∈ C, c.majoranaIndices ⊆ I)
    {ε a p_comp : ℝ} (hε : 0 < ε) (ha : 0 < a) (hp0 : 0 < p_comp) (hp1 : p_comp < 1)
    (ρ : MState (QubitVec n)) {cstar : ExcitationCandidate n isOcc} (hcstar : cstar ∈ C) :
    probEvent ((tournRoundSched hn1 H I C ε a p_comp).toIdeal.transcriptLaw
        (AdaptiveBatchProtocol.iidSupply ρ))
      (fun t => ¬ ∃ c' ∈ AdaptiveBatchProtocol.transcriptOut t,
        |cstar.grad H ρ| ≤ |c'.grad H ρ| + 2 * a * ε) ≤ 96 * p_comp := by
  classical
  let Efail : Finset (ExcitationCandidate n isOcc) → Prop := fun C' =>
    ¬ ∃ c' ∈ C', |cstar.grad H ρ| ≤ |c'.grad H ρ| + 2 * a * ε
  by_cases h1 : C.card ≤ 1
  · have hEq : (tournRoundSched hn1 H I C ε a p_comp).toIdeal = AdaptiveBatchProtocol.halt C := by
      unfold tournRoundSched; rw [ite_eq_left h1]; rfl
    rw [probEvent_protocol_eq hEq _ Efail, probEvent_halt (E := Efail)]
    have hex : ∃ c' ∈ C, |cstar.grad H ρ| ≤ |c'.grad H ρ| + 2 * a * ε :=
      ⟨cstar, hcstar, by linarith [mul_pos ha hε]⟩
    have hnot : ¬ Efail C := fun h => h hex
    rw [ite_eq_right hnot]; linarith
  · have hEq : (tournRoundSched hn1 H I C ε a p_comp).toIdeal =
        protocolMap (fun est => keepTopK C (fun c => |c.estGrad H est|) ((C.card + 1) / 2))
          (protocolSeqFin fun i => (tournIndexSched hn1 H I C ε a p_comp i).toIdeal) := by
      unfold tournRoundSched
      rw [ite_eq_right h1, Table3Schedule.schedMap_toIdeal, Table3Schedule.schedSeqFin_toIdeal]
    rw [probEvent_protocol_eq hEq _ Efail, probEvent_protocolMap (E := Efail)]
    let Pseq := protocolSeqFin fun i => (tournIndexSched hn1 H I C ε a p_comp i).toIdeal
    let law := AdaptiveBatchProtocol.transcriptLaw Pseq (AdaptiveBatchProtocol.iidSupply ρ)
    let badC : ExcitationCandidate n isOcc → AdaptiveBatchProtocol.Transcript Pseq → Prop :=
      fun c t => a * ε < |c.estGrad H (AdaptiveBatchProtocol.transcriptOut t) - c.grad H ρ|
    have hper_cand : ∀ c ∈ C, probEvent law (fun t => badC c t) ≤ 32 * p_comp := by
      intro c hcC
      have hsub : probEvent law (fun t => badC c t) ≤
          probEvent law (fun t => ∃ p ∈ c.components,
            a * ε / 8 < H.commonWeight p.1 * |(AdaptiveBatchProtocol.transcriptOut t) p.1 p.2 - H.componentZ ρ p.1 p.2|) := by
        apply probEvent_mono; intro t ht
        by_contra hall; push Not at hall
        exact not_le.mpr ht (c.estGrad_error_le H ρ (AdaptiveBatchProtocol.transcriptOut t) (mul_pos ha hε).le hall)
      refine hsub.trans ((probEvent_biUnion_le law c.components _).trans ?_)
      have hper_p : ∀ p ∈ c.components,
          probEvent law (fun t => a * ε / 8 < H.commonWeight p.1 *
            |(AdaptiveBatchProtocol.transcriptOut t) p.1 p.2 - H.componentZ ρ p.1 p.2|) ≤ p_comp := by
        intro p hp
        have hiI : p.1 ∈ I := by
          apply hCI c hcC
          rcases Finset.mem_biUnion.mp hp with ⟨T, hTw, hpair⟩
          rcases Finset.mem_image.mp hpair with ⟨i', hi'T, hEq⟩
          rw [(Prod.mk.inj hEq).1.symm]
          exact Finset.mem_biUnion.mpr ⟨T, hTw, hi'T⟩
        rw [probEvent_seqFin_coord (E := fun est : Finset (Fin (2 * n)) → ℝ =>
          a * ε / 8 < H.commonWeight p.1 * |est p.2 - H.componentZ ρ p.1 p.2|)]
        exact tournIndexSched_comp_fail_le hn1 H I C hε ha hp0 hp1 ρ hcC hiI hp
      calc ∑ p ∈ c.components, _ ≤ ∑ _p ∈ c.components, p_comp := Finset.sum_le_sum hper_p
        _ = (c.components.card : ℝ) * p_comp := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 32 * p_comp := mul_le_mul_of_nonneg_right (by exact_mod_cast c.card_components_le) hp0.le
    have hC2 : 2 ≤ C.card := by omega
    have hthr_pos : (0 : ℝ) < (C.card : ℝ) / 2 := by
      have : (2 : ℝ) ≤ (C.card : ℝ) := by exact_mod_cast hC2
      linarith
    have hmarkov := markov_card_filter_le' law C badC hthr_pos hper_cand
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

/-- Multi-round tournament `Table3Schedule` with explicit deterministic size guard on `Ccur`
    so `Table3Schedule.Bounded` holds uniformly across all branches while every reachable transcript
    satisfies the guard unconditionally. -/
private def tournRoundsSched {n : ℕ} (hn1 : 1 ≤ n) {isOcc : Fin n → Bool}
    (H : FermionicObjective n) (I : Finset (Fin (2 * n)))
    (C₀ : Finset (ExcitationCandidate n isOcc)) (ε δ : ℝ) :
    ℕ → Table3Schedule H (Finset (ExcitationCandidate n isOcc)) 1
  | 0 => .halt C₀ 0
  | r + 1 =>
      Table3Schedule.schedBind (tournRoundsSched hn1 H I C₀ ε δ r) fun Ccur =>
        if Ccur.card ≤ (C₀.card + 2 ^ r - 1) / 2 ^ r then
          tournRoundSched hn1 H I Ccur ε ((9 / 10 : ℝ) ^ r / 40) (δ * (2 : ℝ) ^ (-(r + 9 : ℤ)))
        else
          .halt Ccur 0

private def tournRoundCap {n : ℕ} {isOcc : Fin n → Bool}
    (H : FermionicObjective n) (I : Finset (Fin (2 * n)))
    (C₀ : Finset (ExcitationCandidate n isOcc)) (ε δ : ℝ) (b : ℕ) : ℕ :=
  Nat.floor (13000 * Real.sqrt ((n : ℝ) * (((C₀.card + 2 ^ b - 1) / 2 ^ b : ℕ) : ℝ)) *
    ((9 / 10 : ℝ) ^ b / 40) ^ (-2 : ℤ) *
    (Real.log (2 / (δ * (2 : ℝ) ^ (-(b + 9 : ℤ)))) + 1) *
    ∑ i ∈ I, (H.commonWeight i / ε) ^ 2)

private lemma tournRoundsSched_bounded {n : ℕ} (hn1 : 1 ≤ n) {isOcc : Fin n → Bool}
    (H : FermionicObjective n) (I : Finset (Fin (2 * n)))
    (C₀ : Finset (ExcitationCandidate n isOcc)) {ε δ : ℝ}
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∀ r : ℕ,
      (tournRoundsSched hn1 H I C₀ ε δ r).Bounded
        (∑ b ∈ Finset.range r, tournRoundCap H I C₀ ε δ b)
        ((2 * n) ^ 3 + 1)
        (∑ b ∈ Finset.range r, 64 * (2 * n) ^ 4 * (tournRoundCap H I C₀ ε δ b + 1))
  | 0 => by
      simp only [tournRoundsSched, Finset.range_zero, Finset.sum_empty]
      exact le_rfl
  | r + 1 => by
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      dsimp only [tournRoundsSched]
      have hstep : ∀ Ccur : Finset (ExcitationCandidate n isOcc),
          (if Ccur.card ≤ (C₀.card + 2 ^ r - 1) / 2 ^ r then
            tournRoundSched hn1 H I Ccur ε ((9 / 10 : ℝ) ^ r / 40) (δ * (2 : ℝ) ^ (-(r + 9 : ℤ)))
          else
            .halt Ccur 0).Bounded
            (tournRoundCap H I C₀ ε δ r) ((2 * n) ^ 3 + 1)
            (64 * (2 * n) ^ 4 * (tournRoundCap H I C₀ ε δ r + 1)) := by
        intro Ccur
        split_ifs with hcard
        · have ha : 0 < (9 / 10 : ℝ) ^ r / 40 := by positivity
          have hp0 : 0 < δ * (2 : ℝ) ^ (-(r + 9 : ℤ)) := by positivity
          have hp1 : δ * (2 : ℝ) ^ (-(r + 9 : ℤ)) < 1 := by
            have hpow : (2 : ℝ) ^ (-(r + 9 : ℤ)) ≤ 1 := by
              rw [show -(r + 9 : ℤ) = -((r + 9 : ℕ) : ℤ) by push_cast; rfl, _root_.zpow_neg, zpow_natCast]
              exact inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
            nlinarith only [hδ0, hδ1, hpow]
          have hN_le : tournRoundCopies hn1 H I Ccur ε ((9 / 10 : ℝ) ^ r / 40) (δ * (2 : ℝ) ^ (-(r + 9 : ℤ))) ≤
              tournRoundCap H I C₀ ε δ r := by
            apply Nat.le_floor
            refine (tournRoundCopies_real_le hn1 H I Ccur hε ha hp0 hp1).trans ?_
            have hsq : Real.sqrt ((n : ℝ) * (Ccur.card : ℝ)) ≤
                Real.sqrt ((n : ℝ) * (((C₀.card + 2 ^ r - 1) / 2 ^ r : ℕ) : ℝ)) :=
              Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (Nat.cast_nonneg n))
            have hlog_nn : 0 ≤ Real.log (2 / (δ * (2 : ℝ) ^ (-(r + 9 : ℤ)))) + 1 := by
              have := Real.log_nonneg (show 1 ≤ 2 / (δ * (2 : ℝ) ^ (-(r + 9 : ℤ))) by rw [one_le_div hp0]; linarith)
              linarith
            have hfac_nn : 0 ≤ ((9 / 10 : ℝ) ^ r / 40) ^ (-2 : ℤ) *
                (Real.log (2 / (δ * (2 : ℝ) ^ (-(r + 9 : ℤ)))) + 1) * ∑ i ∈ I, (H.commonWeight i / ε) ^ 2 :=
              mul_nonneg (mul_nonneg (zpow_nonneg ha.le _) hlog_nn) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            have h1 := mul_le_mul_of_nonneg_left hsq (show (0 : ℝ) ≤ 13000 by norm_num)
            have h2 := mul_le_mul_of_nonneg_right h1 hfac_nn
            linarith only [h2,
              show 13000 * Real.sqrt ((n : ℝ) * (Ccur.card : ℝ)) * ((9 / 10 : ℝ) ^ r / 40) ^ (-2 : ℤ) *
                  (Real.log (2 / (δ * (2 : ℝ) ^ (-(r + 9 : ℤ)))) + 1) * ∑ i ∈ I, (H.commonWeight i / ε) ^ 2 =
                (13000 * Real.sqrt ((n : ℝ) * (Ccur.card : ℝ))) * (((9 / 10 : ℝ) ^ r / 40) ^ (-2 : ℤ) *
                  (Real.log (2 / (δ * (2 : ℝ) ^ (-(r + 9 : ℤ)))) + 1) * ∑ i ∈ I, (H.commonWeight i / ε) ^ 2) by ring,
              show 13000 * Real.sqrt ((n : ℝ) * (((C₀.card + 2 ^ r - 1) / 2 ^ r : ℕ) : ℝ)) *
                  ((9 / 10 : ℝ) ^ r / 40) ^ (-2 : ℤ) *
                  (Real.log (2 / (δ * (2 : ℝ) ^ (-(r + 9 : ℤ)))) + 1) * ∑ i ∈ I, (H.commonWeight i / ε) ^ 2 =
                (13000 * Real.sqrt ((n : ℝ) * (((C₀.card + 2 ^ r - 1) / 2 ^ r : ℕ) : ℝ))) *
                  (((9 / 10 : ℝ) ^ r / 40) ^ (-2 : ℤ) *
                  (Real.log (2 / (δ * (2 : ℝ) ^ (-(r + 9 : ℤ)))) + 1) * ∑ i ∈ I, (H.commonWeight i / ε) ^ 2) by ring]
          refine (tournRoundSched_bounded hn1 H I Ccur ε _ _).mono hN_le le_rfl ?_
          exact Nat.mul_le_mul_left _ (Nat.add_le_add_right hN_le 1)
        · exact Nat.zero_le _
      simpa only [max_self] using Table3Schedule.schedBind_bounded
        (tournRoundsSched_bounded hn1 H I C₀ hε hδ0 hδ1 r) hstep

private lemma tournRoundsSched_out_spec {n : ℕ} (hn1 : 1 ≤ n) {isOcc : Fin n → Bool}
    (H : FermionicObjective n) (I : Finset (Fin (2 * n)))
    (C₀ : Finset (ExcitationCandidate n isOcc)) (hC₀ : C₀.Nonempty) (ε δ : ℝ) :
    ∀ (r : ℕ) (t : (tournRoundsSched hn1 H I C₀ ε δ r).toIdeal.Transcript),
      AdaptiveBatchProtocol.transcriptOut t ⊆ C₀ ∧
      (AdaptiveBatchProtocol.transcriptOut t).Nonempty ∧
      (AdaptiveBatchProtocol.transcriptOut t).card ≤ (C₀.card + 2 ^ r - 1) / 2 ^ r
  | 0, _ => by
      have hpos : 1 ≤ C₀.card := Finset.card_pos.mpr hC₀
      refine ⟨Finset.Subset.rfl, hC₀, ?_⟩
      change C₀.card ≤ (C₀.card + 2 ^ 0 - 1) / 2 ^ 0
      simp
  | r + 1, t => by
      have hEq : (tournRoundsSched hn1 H I C₀ ε δ (r + 1)).toIdeal =
          protocolBind (tournRoundsSched hn1 H I C₀ ε δ r).toIdeal fun Ccur =>
            (if Ccur.card ≤ (C₀.card + 2 ^ r - 1) / 2 ^ r then
              tournRoundSched hn1 H I Ccur ε ((9 / 10 : ℝ) ^ r / 40) (δ * (2 : ℝ) ^ (-(r + 9 : ℤ)))
            else .halt Ccur 0).toIdeal := by
        rw [tournRoundsSched, Table3Schedule.schedBind_toIdeal]
      obtain ⟨tb, htb⟩ := transcriptOut_protocol_eq' hEq t
      obtain ⟨t1, t2, ht2⟩ := transcriptOut_protocolBind' _ _ tb
      obtain ⟨hsub, hne, hcard⟩ := tournRoundsSched_out_spec hn1 H I C₀ hC₀ ε δ r t1
      have hEq2 : (if (AdaptiveBatchProtocol.transcriptOut t1).card ≤ (C₀.card + 2 ^ r - 1) / 2 ^ r then
            tournRoundSched hn1 H I (AdaptiveBatchProtocol.transcriptOut t1) ε ((9 / 10 : ℝ) ^ r / 40)
              (δ * (2 : ℝ) ^ (-(r + 9 : ℤ)))
          else .halt (AdaptiveBatchProtocol.transcriptOut t1) 0).toIdeal =
          (tournRoundSched hn1 H I (AdaptiveBatchProtocol.transcriptOut t1) ε ((9 / 10 : ℝ) ^ r / 40)
            (δ * (2 : ℝ) ^ (-(r + 9 : ℤ)))).toIdeal := by
        rw [ite_eq_left hcard]
      obtain ⟨ty, hty⟩ := transcriptOut_protocol_eq' hEq2 t2
      obtain ⟨hsub2, hcard2⟩ := tournRoundSched_out_spec hn1 H I (AdaptiveBatchProtocol.transcriptOut t1) ε _ _ ty
      rw [htb, ht2, hty]
      refine ⟨hsub2.trans hsub, ?_, ?_⟩
      · have hpos : 0 < (AdaptiveBatchProtocol.transcriptOut t1).card := Finset.card_pos.mpr hne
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
        · have hle : ((AdaptiveBatchProtocol.transcriptOut t1).card + 1) / 2 ≤
              ((C₀.card + 2 ^ r - 1) / 2 ^ r + 1) / 2 :=
            Nat.div_le_div_right (by omega)
          rwa [hdiv_step] at hle

private lemma tourn_copies_series_le' {n m : ℕ} {δ : ℝ} (_hn1 : 1 ≤ n) (_hm : 1 ≤ m)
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
    nlinarith only [hsq, hsq2_pos]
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
            have hsq2_le2 : Real.sqrt 2 ≤ 2 := by nlinarith only [Real.sq_sqrt zero_le_two, hsq2_pos]
            have hnn : 0 ≤ Real.sqrt ((n : ℝ) * (m : ℝ)) * (1 / Real.sqrt 2) ^ b := by positivity
            nlinarith only [hsq2_le2, hnn]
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
        nlinarith only [this, hln2, paperLog_pos (1 / δ)]
      push_cast
      nlinarith only [h1, hln2, hpl_ge1, Nat.cast_nonneg (α := ℝ) b]
    have hlog_le2 : Real.log (2 / (δ * (2 : ℝ) ^ (-(b + 9 : ℤ)))) + 1 ≤
        10 * paperLog (1 / δ) * (1 + (b : ℝ)) := by
      have h1 : (b : ℝ) ≤ 10 * paperLog (1 / δ) * (b : ℝ) := by nlinarith only [hpl_ge1, Nat.cast_nonneg (α := ℝ) b]
      linarith only [hlog_le, h1]
    have hlog_nn : 0 ≤ Real.log (2 / (δ * (2 : ℝ) ^ (-(b + 9 : ℤ)))) + 1 := by
      have hge1 : 1 ≤ 2 / (δ * (2 : ℝ) ^ (-(b + 9 : ℤ))) := by
        rw [one_le_div (by positivity)]
        have hpow : (2 : ℝ) ^ (-(b + 9 : ℤ)) ≤ 1 := by
          rw [show -(b + 9 : ℤ) = -((b + 9 : ℕ) : ℤ) by push_cast; rfl, _root_.zpow_neg, zpow_natCast]
          exact inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
        nlinarith only [hδ0, hδ1, hpow]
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
          mul_le_mul_of_nonneg_left hpow_le (by have := paperLog_pos (1 / δ); positivity)
      _ ≤ 10 ^ 9 * Real.sqrt ((n : ℝ) * (m : ℝ)) * paperLog (1 / δ) *
            ((9 / 10 : ℝ) ^ b + (b : ℝ) * (9 / 10 : ℝ) ^ b) := by
          have hnn : 0 ≤ Real.sqrt ((n : ℝ) * (m : ℝ)) * paperLog (1 / δ) *
              ((9 / 10 : ℝ) ^ b + (b : ℝ) * (9 / 10 : ℝ) ^ b) := by
            have := paperLog_pos (1 / δ); positivity
          linarith only [hnn,
            show (416000000 * Real.sqrt ((n : ℝ) * (m : ℝ)) * paperLog (1 / δ) * (1 + (b : ℝ))) *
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
          apply mul_le_mul_of_nonneg_left _ (by have := paperLog_pos (1 / δ); positivity)
          have h1 := geom_sum_le_inv_sub' (r := (9 / 10 : ℝ)) (by norm_num) (by norm_num) (Nat.clog 2 m)
          have h2 := weighted_geom_sum_le' (r := (9 / 10 : ℝ)) (by norm_num) (by norm_num) (Nat.clog 2 m)
          norm_num at h1 h2
          linarith
    _ ≤ 2 * 10 ^ 11 * Real.sqrt ((n : ℝ) * (m : ℝ)) * paperLog (1 / δ) := by
          have hnn : 0 ≤ Real.sqrt ((n : ℝ) * (m : ℝ)) * paperLog (1 / δ) := by
            have := paperLog_pos (1 / δ); positivity
          linarith only [hnn,
            show 10 ^ 9 * Real.sqrt ((n : ℝ) * (m : ℝ)) * paperLog (1 / δ) * (10 + 100) =
              (110 * 10 ^ 9 : ℝ) * (Real.sqrt ((n : ℝ) * (m : ℝ)) * paperLog (1 / δ)) by ring,
            show 2 * (10 : ℝ) ^ 11 * Real.sqrt ((n : ℝ) * (m : ℝ)) * paperLog (1 / δ) =
              (200 * 10 ^ 9 : ℝ) * (Real.sqrt ((n : ℝ) * (m : ℝ)) * paperLog (1 / δ)) by ring]

private lemma tournRoundsSched_fail_le {n : ℕ} (hn1 : 1 ≤ n) {isOcc : Fin n → Bool}
    (H : FermionicObjective n) (I : Finset (Fin (2 * n)))
    (C₀ : Finset (ExcitationCandidate n isOcc)) (hC₀ : C₀.Nonempty)
    (hCI : ∀ c ∈ C₀, c.majoranaIndices ⊆ I)
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (ρ : MState (QubitVec n)) {copt : ExcitationCandidate n isOcc} (hcopt : copt ∈ C₀) :
    ∀ r : ℕ,
      probEvent ((tournRoundsSched hn1 H I C₀ ε δ r).toIdeal.transcriptLaw
          (AdaptiveBatchProtocol.iidSupply ρ))
        (fun t => ¬ ∃ c' ∈ AdaptiveBatchProtocol.transcriptOut t,
          |copt.grad H ρ| ≤ |c'.grad H ρ| + ∑ b ∈ Finset.range r, 2 * ((9 / 10 : ℝ) ^ b / 40) * ε) ≤
        ∑ b ∈ Finset.range r, (3 / 16 : ℝ) * δ * (1 / 2 : ℝ) ^ b
  | 0 => by
      let E0 : Finset (ExcitationCandidate n isOcc) → Prop := fun C' =>
        ¬ ∃ c' ∈ C', |copt.grad H ρ| ≤ |c'.grad H ρ| + ∑ b ∈ Finset.range 0, 2 * ((9 / 10 : ℝ) ^ b / 40) * ε
      rw [probEvent_protocol_eq (show (tournRoundsSched hn1 H I C₀ ε δ 0).toIdeal =
            AdaptiveBatchProtocol.halt C₀ from rfl) _ E0,
          probEvent_halt (E := E0)]
      have hex : ∃ c' ∈ C₀, |copt.grad H ρ| ≤ |c'.grad H ρ| + ∑ b ∈ Finset.range 0, 2 * ((9 / 10 : ℝ) ^ b / 40) * ε :=
        ⟨copt, hcopt, by simp⟩
      have hnot : ¬ E0 C₀ := fun h => h hex
      rw [ite_eq_right hnot]; simp
  | r + 1 => by
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      set loss_r := ∑ b ∈ Finset.range r, 2 * ((9 / 10 : ℝ) ^ b / 40) * ε
      set step_r := 2 * ((9 / 10 : ℝ) ^ r / 40) * ε
      let Esucc : Finset (ExcitationCandidate n isOcc) → Prop := fun C' =>
        ¬ ∃ c' ∈ C', |copt.grad H ρ| ≤ |c'.grad H ρ| + (loss_r + step_r)
      have hEq : (tournRoundsSched hn1 H I C₀ ε δ (r + 1)).toIdeal =
          protocolBind (tournRoundsSched hn1 H I C₀ ε δ r).toIdeal fun Ccur =>
            (if Ccur.card ≤ (C₀.card + 2 ^ r - 1) / 2 ^ r then
              tournRoundSched hn1 H I Ccur ε ((9 / 10 : ℝ) ^ r / 40) (δ * (2 : ℝ) ^ (-(r + 9 : ℤ)))
            else .halt Ccur 0).toIdeal := by
        rw [tournRoundsSched, Table3Schedule.schedBind_toIdeal]
      rw [probEvent_protocol_eq hEq _ Esucc, probEvent_protocolBind (E := Esucc)]
      have hstep : ∀ t₁ : (tournRoundsSched hn1 H I C₀ ε δ r).toIdeal.Transcript,
          probEvent ((if (AdaptiveBatchProtocol.transcriptOut t₁).card ≤ (C₀.card + 2 ^ r - 1) / 2 ^ r then
                tournRoundSched hn1 H I (AdaptiveBatchProtocol.transcriptOut t₁) ε
                  ((9 / 10 : ℝ) ^ r / 40) (δ * (2 : ℝ) ^ (-(r + 9 : ℤ)))
              else .halt (AdaptiveBatchProtocol.transcriptOut t₁) 0).toIdeal.transcriptLaw
                (AdaptiveBatchProtocol.iidSupply ρ))
            (fun t₂ => Esucc (AdaptiveBatchProtocol.transcriptOut t₂)) ≤
            (if ¬ ∃ c₁ ∈ AdaptiveBatchProtocol.transcriptOut t₁, |copt.grad H ρ| ≤ |c₁.grad H ρ| + loss_r
              then (1 : ℝ) else 0) + (3 / 16 : ℝ) * δ * (1 / 2 : ℝ) ^ r := by
        intro t₁
        by_cases hbad1 : ¬ ∃ c₁ ∈ AdaptiveBatchProtocol.transcriptOut t₁, |copt.grad H ρ| ≤ |c₁.grad H ρ| + loss_r
        · rw [ite_eq_left hbad1]
          have hnn : 0 ≤ (3 / 16 : ℝ) * δ * (1 / 2 : ℝ) ^ r := by positivity
          have hle1 := probEvent_le_one
            ((if (AdaptiveBatchProtocol.transcriptOut t₁).card ≤ (C₀.card + 2 ^ r - 1) / 2 ^ r then
                tournRoundSched hn1 H I (AdaptiveBatchProtocol.transcriptOut t₁) ε
                  ((9 / 10 : ℝ) ^ r / 40) (δ * (2 : ℝ) ^ (-(r + 9 : ℤ)))
              else .halt (AdaptiveBatchProtocol.transcriptOut t₁) 0).toIdeal.transcriptLaw
                (AdaptiveBatchProtocol.iidSupply ρ))
            (fun t₂ => Esucc (AdaptiveBatchProtocol.transcriptOut t₂))
          linarith only [hle1, hnn]
        · rw [ite_eq_right hbad1, zero_add]
          push Not at hbad1
          rcases hbad1 with ⟨c₁, hc₁_mem, hc₁_le⟩
          obtain ⟨hCcur_sub, _, hcard⟩ := tournRoundsSched_out_spec hn1 H I C₀ hC₀ ε δ r t₁
          have hEq_step : (if (AdaptiveBatchProtocol.transcriptOut t₁).card ≤ (C₀.card + 2 ^ r - 1) / 2 ^ r then
                tournRoundSched hn1 H I (AdaptiveBatchProtocol.transcriptOut t₁) ε
                  ((9 / 10 : ℝ) ^ r / 40) (δ * (2 : ℝ) ^ (-(r + 9 : ℤ)))
              else .halt (AdaptiveBatchProtocol.transcriptOut t₁) 0).toIdeal =
              (tournRoundSched hn1 H I (AdaptiveBatchProtocol.transcriptOut t₁) ε
                ((9 / 10 : ℝ) ^ r / 40) (δ * (2 : ℝ) ^ (-(r + 9 : ℤ)))).toIdeal := by
            rw [ite_eq_left hcard]
          rw [probEvent_protocol_eq hEq_step _ Esucc]
          have ha : 0 < (9 / 10 : ℝ) ^ r / 40 := by positivity
          have hp0 : 0 < δ * (2 : ℝ) ^ (-(r + 9 : ℤ)) := by positivity
          have hp1 : δ * (2 : ℝ) ^ (-(r + 9 : ℤ)) < 1 := by
            have hpow : (2 : ℝ) ^ (-(r + 9 : ℤ)) ≤ 1 := by
              rw [show -(r + 9 : ℤ) = -((r + 9 : ℕ) : ℤ) by push_cast; rfl, _root_.zpow_neg, zpow_natCast]
              exact inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
            nlinarith only [hδ0, hδ1, hpow]
          have hmono := probEvent_mono
            ((tournRoundSched hn1 H I (AdaptiveBatchProtocol.transcriptOut t₁) ε
                ((9 / 10 : ℝ) ^ r / 40) (δ * (2 : ℝ) ^ (-(r + 9 : ℤ)))).toIdeal.transcriptLaw
              (AdaptiveBatchProtocol.iidSupply ρ))
            (E := fun t₂ => Esucc (AdaptiveBatchProtocol.transcriptOut t₂))
            (F := fun t₂ => ¬ ∃ c' ∈ AdaptiveBatchProtocol.transcriptOut t₂,
              |c₁.grad H ρ| ≤ |c'.grad H ρ| + step_r)
            (fun t₂ ht₂ hex => ht₂ (by rcases hex with ⟨c', hc', hle'⟩; exact ⟨c', hc', by linarith⟩))
          have hr_fail := tournRoundSched_fail_le hn1 H I (AdaptiveBatchProtocol.transcriptOut t₁)
            (fun c hc => hCI c (hCcur_sub hc)) hε ha hp0 hp1 ρ hc₁_mem
          have hconst : 96 * (δ * (2 : ℝ) ^ (-(r + 9 : ℤ))) = (3 / 16 : ℝ) * δ * (1 / 2 : ℝ) ^ r := by
            rw [show -(r + 9 : ℤ) = -((r + 9 : ℕ) : ℤ) by push_cast; rfl, _root_.zpow_neg, zpow_natCast,
              pow_add, one_div, inv_pow]; norm_num; ring
          exact (hmono.trans hr_fail).trans (le_of_eq hconst)
      have h1 := probExpect_mono ((tournRoundsSched hn1 H I C₀ ε δ r).toIdeal.transcriptLaw
          (AdaptiveBatchProtocol.iidSupply ρ)) hstep
      rw [probExpect_add, probExpect_const, ← probEvent_eq_expect] at h1
      linarith only [h1, tournRoundsSched_fail_le hn1 H I C₀ hC₀ hCI hε hδ0 hδ1 ρ hcopt r]

/-- **Compiled `Table3Schedule` Median-Elimination Tournament (`B = 1`):**
    Exact Clifford+dyadic schedule lift of `median_elimination_tournament` with uniform
    `Table3Schedule.Bounded` certificate. -/
theorem tournamentSched_exists {n : ℕ} (hn1 : 1 ≤ n) {isOcc : Fin n → Bool}
    (H : FermionicObjective n) (I : Finset (Fin (2 * n)))
    (C₀ : Finset (ExcitationCandidate n isOcc)) (hC₀ : C₀.Nonempty)
    (hCI : ∀ c ∈ C₀, c.majoranaIndices ⊆ I)
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ (N : ℕ) (S : Table3Schedule H (ExcitationCandidate n isOcc) 1),
      (N : ℝ) ≤ 4 * 10 ^ 11 * Real.sqrt ((n : ℝ) * (C₀.card : ℝ)) * paperLog (1 / δ) *
        (∑ i ∈ I, (H.commonWeight i / ε) ^ 2) ∧
      S.Bounded N ((2 * n) ^ 3 + 1) (256 * (2 * n) ^ 5 * (N + 1)) ∧
      ∀ ρ : MState (QubitVec n),
        probEvent (S.toIdeal.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => AdaptiveBatchProtocol.transcriptOut t ∈ C₀ ∧
            ∀ c ∈ C₀, |c.grad H ρ| ≤ |(AdaptiveBatchProtocol.transcriptOut t).grad H ρ| + ε / 2) ≥ 1 - δ := by
  classical
  let c₀ : ExcitationCandidate n isOcc := Classical.choose hC₀
  let R := Nat.clog 2 C₀.card
  let pickElem : Finset (ExcitationCandidate n isOcc) → ExcitationCandidate n isOcc := fun S =>
    if h : S.Nonempty then Classical.choose h else c₀
  let Stourn : Table3Schedule H (ExcitationCandidate n isOcc) 1 :=
    Table3Schedule.schedMap pickElem (8 * (2 * n) ^ 4) (tournRoundsSched hn1 H I C₀ ε δ R)
  let N : ℕ := ∑ b ∈ Finset.range R, tournRoundCap H I C₀ ε δ b
  have hC₀_pos : 1 ≤ C₀.card := Finset.card_pos.mpr hC₀
  have hR_le : R ≤ 4 * (2 * n) := card_excitationCandidate_subset_clog_le hn1 C₀
  have hN_le : (N : ℝ) ≤ 4 * 10 ^ 11 * Real.sqrt ((n : ℝ) * (C₀.card : ℝ)) * paperLog (1 / δ) *
      (∑ i ∈ I, (H.commonWeight i / ε) ^ 2) := by
    dsimp only [N]
    rw [Nat.cast_sum]
    have hfl_b : ∀ b ∈ Finset.range R, (tournRoundCap H I C₀ ε δ b : ℝ) ≤
        13000 * Real.sqrt ((n : ℝ) * (((C₀.card + 2 ^ b - 1) / 2 ^ b : ℕ) : ℝ)) *
          ((9 / 10 : ℝ) ^ b / 40) ^ (-2 : ℤ) *
          (Real.log (2 / (δ * (2 : ℝ) ^ (-(b + 9 : ℤ)))) + 1) *
          ∑ i ∈ I, (H.commonWeight i / ε) ^ 2 := by
      intro b _
      apply Nat.floor_le
      have hp0 : 0 < δ * (2 : ℝ) ^ (-(b + 9 : ℤ)) := by positivity
      have hp1 : δ * (2 : ℝ) ^ (-(b + 9 : ℤ)) < 1 := by
        have hpow : (2 : ℝ) ^ (-(b + 9 : ℤ)) ≤ 1 := by
          rw [show -(b + 9 : ℤ) = -((b + 9 : ℕ) : ℤ) by push_cast; rfl, _root_.zpow_neg, zpow_natCast]
          exact inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
        nlinarith only [hδ0, hδ1, hpow]
      have hlog_nn : 0 ≤ Real.log (2 / (δ * (2 : ℝ) ^ (-(b + 9 : ℤ)))) + 1 := by
        have := Real.log_nonneg (show 1 ≤ 2 / (δ * (2 : ℝ) ^ (-(b + 9 : ℤ))) by rw [one_le_div hp0]; linarith)
        linarith
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
        (by positivity)) hlog_nn) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hsum_le : ∑ b ∈ Finset.range R, (tournRoundCap H I C₀ ε δ b : ℝ) ≤
        (2 * 10 ^ 11 * Real.sqrt ((n : ℝ) * (C₀.card : ℝ)) * paperLog (1 / δ)) *
          ∑ i ∈ I, (H.commonWeight i / ε) ^ 2 := by
      calc ∑ b ∈ Finset.range R, (tournRoundCap H I C₀ ε δ b : ℝ)
          ≤ ∑ b ∈ Finset.range R,
              (13000 * Real.sqrt ((n : ℝ) * (((C₀.card + 2 ^ b - 1) / 2 ^ b : ℕ) : ℝ)) *
                ((9 / 10 : ℝ) ^ b / 40) ^ (-2 : ℤ) *
                (Real.log (2 / (δ * (2 : ℝ) ^ (-(b + 9 : ℤ)))) + 1)) *
                ∑ i ∈ I, (H.commonWeight i / ε) ^ 2 := Finset.sum_le_sum hfl_b
        _ = (∑ b ∈ Finset.range R,
              13000 * Real.sqrt ((n : ℝ) * (((C₀.card + 2 ^ b - 1) / 2 ^ b : ℕ) : ℝ)) *
                ((9 / 10 : ℝ) ^ b / 40) ^ (-2 : ℤ) *
                (Real.log (2 / (δ * (2 : ℝ) ^ (-(b + 9 : ℤ)))) + 1)) *
              ∑ i ∈ I, (H.commonWeight i / ε) ^ 2 := (Finset.sum_mul _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right (tourn_copies_series_le' hn1 hC₀_pos hδ0 hδ1)
            (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hnn : 0 ≤ Real.sqrt ((n : ℝ) * (C₀.card : ℝ)) * paperLog (1 / δ) * ∑ i ∈ I, (H.commonWeight i / ε) ^ 2 :=
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (paperLog_pos _).le) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    linarith only [hsum_le, hnn,
      show (2 * 10 ^ 11 * Real.sqrt ((n : ℝ) * (C₀.card : ℝ)) * paperLog (1 / δ)) * ∑ i ∈ I, (H.commonWeight i / ε) ^ 2 =
        (2 * 10 ^ 11 : ℝ) * (Real.sqrt ((n : ℝ) * (C₀.card : ℝ)) * paperLog (1 / δ) * ∑ i ∈ I, (H.commonWeight i / ε) ^ 2) by ring,
      show 4 * 10 ^ 11 * Real.sqrt ((n : ℝ) * (C₀.card : ℝ)) * paperLog (1 / δ) * ∑ i ∈ I, (H.commonWeight i / ε) ^ 2 =
        (4 * 10 ^ 11 : ℝ) * (Real.sqrt ((n : ℝ) * (C₀.card : ℝ)) * paperLog (1 / δ) * ∑ i ∈ I, (H.commonWeight i / ε) ^ 2) by ring]
  have hB : Stourn.Bounded N ((2 * n) ^ 3 + 1) (256 * (2 * n) ^ 5 * (N + 1)) := by
    have hBr := tournRoundsSched_bounded hn1 H I C₀ hε hδ0 hδ1 R
    refine (Table3Schedule.schedMap_bounded pickElem (8 * (2 * n) ^ 4) hBr).mono le_rfl le_rfl ?_
    have hsum : ∑ b ∈ Finset.range R, 64 * (2 * n) ^ 4 * (tournRoundCap H I C₀ ε δ b + 1) =
        64 * (2 * n) ^ 4 * N + 64 * (2 * n) ^ 4 * R := by
      simp_rw [mul_add, mul_one]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, smul_eq_mul]
      ring
    rw [hsum]
    have h1n : 2 ≤ 2 * n := by omega
    have hA : 64 * (2 * n) ^ 4 * N ≤ 256 * (2 * n) ^ 5 * N := by
      calc 64 * (2 * n) ^ 4 * N = 64 * 1 * (2 * n) ^ 4 * N := by ring
        _ ≤ 256 * (2 * n) * (2 * n) ^ 4 * N :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega)))
        _ = 256 * (2 * n) ^ 5 * N := by ring
    have hB1 : 64 * (2 * n) ^ 4 * R + 8 * (2 * n) ^ 4 ≤ 256 * (2 * n) ^ 5 := by
      have hR4 : 64 * (2 * n) ^ 4 * R ≤ 256 * (2 * n) ^ 5 := by
        calc 64 * (2 * n) ^ 4 * R ≤ 64 * (2 * n) ^ 4 * (4 * (2 * n)) := Nat.mul_le_mul_left _ hR_le
          _ = 256 * (2 * n) ^ 5 := by ring
      -- Wait: `256 + 8` could exceed `256` if `R = 4*(2n)`! Actually `R ≤ 4 * (2n)`? Let's check tighter:
      -- `C₀.card ≤ 4 * n^4 = (1/4) * (2n)^4`, so `R = clog 2 C₀.card ≤ 3 * (2n)` for `n ≥ 1`!
      -- Even simpler: `64 * R + 8 ≤ 256 * (2 * n)`? Wait: if `n = 1`, `C₀.card ≤ 4`, `R ≤ 2`, `64*2 + 8 = 136 ≤ 512`!
      -- For `n ≥ 2`: `2 * n ≥ 4`, `2 ^ (3 * (2*n)) = 64 ^ n ≥ (2n)^4`! Let's prove `R ≤ 3 * (2 * n)` directly!
      have hR3 : R ≤ 3 * (2 * n) := by
        have hsub : C₀ ⊆ Finset.univ.biUnion
            (fun j : Fin (2 * n) => Finset.univ.filter (fun c : ExcitationCandidate n isOcc => j ∈ c.majoranaIndices)) := by
          intro c _
          rcases c.majoranaIndices_nonempty with ⟨j, hj⟩
          exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hj⟩⟩
        have hc4 : C₀.card ≤ 4 * n ^ 4 := by
          calc C₀.card
              ≤ (Finset.univ.biUnion (fun j : Fin (2 * n) =>
                  Finset.univ.filter (fun c : ExcitationCandidate n isOcc => j ∈ c.majoranaIndices))).card :=
                Finset.card_le_card hsub
            _ ≤ ∑ j : Fin (2 * n), (Finset.univ.filter (fun c : ExcitationCandidate n isOcc => j ∈ c.majoranaIndices)).card :=
                Finset.card_biUnion_le
            _ ≤ ∑ _j : Fin (2 * n), (2 * n ^ 3) :=
                Finset.sum_le_sum fun j _ => ExcitationCandidate.card_candidates_touching_le hn1 isOcc j
            _ = 4 * n ^ 4 := by simp [Finset.sum_const, smul_eq_mul]; ring
        have hpow3 : 4 * n ^ 4 ≤ 2 ^ (3 * (2 * n)) := by
          have hk : ∀ m : ℕ, 1 ≤ m → 4 * m ^ 4 ≤ 64 ^ m := by
            intro m hm
            induction m with
            | zero => omega
            | succ k ih =>
                cases k with
                | zero => norm_num
                | succ j =>
                    have hih := ih (by omega)
                    have hstep : 4 * (j + 2) ^ 4 ≤ 64 * (4 * (j + 1) ^ 4) := by
                      have h2 : j + 2 ≤ 2 * (j + 1) := by omega
                      have h4 : (j + 2) ^ 4 ≤ (2 * (j + 1)) ^ 4 := Nat.pow_le_pow_left h2 4
                      have hr1 : (2 * (j + 1)) ^ 4 = 16 * (j + 1) ^ 4 := by ring
                      omega
                    calc 4 * (j + 2) ^ 4 ≤ 64 * (4 * (j + 1) ^ 4) := hstep
                      _ ≤ 64 * 64 ^ (j + 1) := Nat.mul_le_mul_left 64 hih
                      _ = 64 ^ (j + 2) := by ring
          have h64 : 2 ^ (3 * (2 * n)) = 64 ^ n := by
            rw [show 3 * (2 * n) = 6 * n by ring, pow_mul]; norm_num
          rw [h64]; exact hk n hn1
        exact (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr (hc4.trans hpow3)
      have h64R : 64 * (2 * n) ^ 4 * R ≤ 192 * (2 * n) ^ 5 := by
        calc 64 * (2 * n) ^ 4 * R ≤ 64 * (2 * n) ^ 4 * (3 * (2 * n)) := Nat.mul_le_mul_left _ hR3
          _ = 192 * (2 * n) ^ 5 := by ring
      have h8 : 8 * (2 * n) ^ 4 ≤ 64 * (2 * n) ^ 5 := by
        calc 8 * (2 * n) ^ 4 = 8 * 1 * (2 * n) ^ 4 := by ring
          _ ≤ 64 * (2 * n) * (2 * n) ^ 4 := Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
          _ = 64 * (2 * n) ^ 5 := by ring
      omega
    have hr : 256 * (2 * n) ^ 5 * (N + 1) = 256 * (2 * n) ^ 5 * N + 256 * (2 * n) ^ 5 := by ring
    omega
  refine ⟨N, Stourn, hN_le, hB, ?_⟩
  intro ρ
  rw [ge_iff_le]
  obtain ⟨copt, hcopt_mem, hcopt_max⟩ :=
    Finset.exists_max_image C₀ (fun c => |c.grad H ρ|) hC₀
  let Egood : ExcitationCandidate n isOcc → Prop := fun out =>
    out ∈ C₀ ∧ ∀ c ∈ C₀, |c.grad H ρ| ≤ |out.grad H ρ| + ε / 2
  have hcompl : 1 - probEvent (Stourn.toIdeal.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
      (fun t => Egood (AdaptiveBatchProtocol.transcriptOut t)) =
      probEvent (Stourn.toIdeal.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
        (fun t => ¬ Egood (AdaptiveBatchProtocol.transcriptOut t)) :=
    (probEvent_compl _ _).symm
  suffices hfail : probEvent (Stourn.toIdeal.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
      (fun t => ¬ Egood (AdaptiveBatchProtocol.transcriptOut t)) ≤ δ by
    linarith only [hcompl, hfail]
  have hEq : Stourn.toIdeal = protocolMap pickElem (tournRoundsSched hn1 H I C₀ ε δ R).toIdeal :=
    Table3Schedule.schedMap_toIdeal pickElem (8 * (2 * n) ^ 4) _
  rw [probEvent_protocol_eq hEq _ (fun out => ¬ Egood out), probEvent_protocolMap (E := fun out => ¬ Egood out)]
  have hloss_le : ∑ b ∈ Finset.range R, 2 * ((9 / 10 : ℝ) ^ b / 40) * ε ≤ ε / 2 := by
    have hpull : ∑ b ∈ Finset.range R, 2 * ((9 / 10 : ℝ) ^ b / 40) * ε =
        (ε / 20) * ∑ b ∈ Finset.range R, (9 / 10 : ℝ) ^ b := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
    rw [hpull]
    have hg := geom_sum_le_inv_sub' (r := (9 / 10 : ℝ)) (by norm_num) (by norm_num) R
    norm_num at hg
    linarith [mul_le_mul_of_nonneg_left hg (div_nonneg hε.le (by norm_num : (0 : ℝ) ≤ 20))]
  have hmono : probEvent ((tournRoundsSched hn1 H I C₀ ε δ R).toIdeal.transcriptLaw
        (AdaptiveBatchProtocol.iidSupply ρ))
      (fun t => ¬ Egood (pickElem (AdaptiveBatchProtocol.transcriptOut t))) ≤
      probEvent ((tournRoundsSched hn1 H I C₀ ε δ R).toIdeal.transcriptLaw
        (AdaptiveBatchProtocol.iidSupply ρ))
      (fun t => ¬ ∃ c' ∈ AdaptiveBatchProtocol.transcriptOut t,
        |copt.grad H ρ| ≤ |c'.grad H ρ| + ∑ b ∈ Finset.range R, 2 * ((9 / 10 : ℝ) ^ b / 40) * ε) := by
    apply probEvent_mono
    intro t hbad hex
    apply hbad
    obtain ⟨hsub, hne, hcard_le⟩ := tournRoundsSched_out_spec hn1 H I C₀ hC₀ ε δ R t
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
  refine hmono.trans ((tournRoundsSched_fail_le hn1 H I C₀ hC₀ hCI hε hδ0 hδ1 ρ hcopt_mem R).trans ?_)
  have hpull : ∑ b ∈ Finset.range R, (3 / 16 : ℝ) * δ * (1 / 2 : ℝ) ^ b =
      ((3 / 16 : ℝ) * δ) * ∑ b ∈ Finset.range R, (1 / 2 : ℝ) ^ b := (Finset.mul_sum _ _ _).symm
  rw [hpull]
  have hg := geom_sum_half_le R
  nlinarith only [hg, hδ0]

end TournamentSchedule

/-! ## Section 3: Table 3 Row 1 Dedicated Selection (`B = 1`, Compiled) -/

section Row1Selection

theorem row1SelectionSched_exists {n : ℕ} (hn : 2 ≤ n) {isOcc : Fin n → Bool}
    (hne : (Finset.univ : Finset (ExcitationCandidate n isOcc)).Nonempty)
    (H : FermionicObjective n) (hlam : 0 < H.lambdaH)
    {ε δ : ℝ} (hε : 0 < ε) (hL : 1 ≤ H.lambdaH / ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let L := H.lambdaH / ε
    ∃ (N : ℕ) (S : Table3Schedule H (ExcitationCandidate n isOcc) 1),
      (N : ℝ) ≤ 10 ^ 14 * (n : ℝ) ^ 2 * L ^ 2 * paperLog (1 / δ) ∧
      S.Bounded N ((2 * n) ^ 3 + 1) (512 * (2 * n) ^ 6 * (N + 1)) ∧
      ∀ ρ : MState (QubitVec n),
        probEvent (S.toIdeal.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => ∀ c : ExcitationCandidate n isOcc,
            |c.grad H ρ| ≤ |(AdaptiveBatchProtocol.transcriptOut t).grad H ρ| + ε) ≥ 1 - δ := by
  classical
  intro L
  have _ := hL
  have _ := hlam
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
  have hclass_sched : ∀ j : Fin (2 * n),
      ∃ (Nj : ℕ) (Sj : Table3Schedule H (ExcitationCandidate n isOcc) 1),
        (Nj : ℝ) ≤ (if (Class j).Nonempty then
          4 * 10 ^ 11 * Real.sqrt ((n : ℝ) * ((Class j).card : ℝ)) * paperLog (1 / (δ / 2)) *
            (∑ i ∈ Ij j, (H.commonWeight i / ε) ^ 2) else 0) ∧
        Sj.Bounded Nj ((2 * n) ^ 3 + 1) (256 * (2 * n) ^ 5 * (Nj + 1)) ∧
        (∀ _hneJ : (Class j).Nonempty, ∀ ρ : MState (QubitVec n),
          probEvent (Sj.toIdeal.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
            (fun t => AdaptiveBatchProtocol.transcriptOut t ∈ Class j ∧
              ∀ c ∈ Class j, |c.grad H ρ| ≤ |(AdaptiveBatchProtocol.transcriptOut t).grad H ρ| + ε / 2) ≥
            1 - δ / 2) := by
    intro j
    by_cases hneJ : (Class j).Nonempty
    · obtain ⟨Nj, Sj, hNj, hBj, hprob⟩ :=
        tournamentSched_exists hn1 H (Ij j) (Class j) hneJ (hClass_I j) hε hδ2_pos hδ2_lt1
      exact ⟨Nj, Sj, by simp only [hneJ, ↓reduceIte]; exact hNj, hBj, fun _ => hprob⟩
    · exact ⟨0, .halt cDefault 0, by simp [hneJ], Nat.zero_le _, fun h => False.elim (hneJ h)⟩
  choose Nj Sj hNj hBj hprob_j using hclass_sched
  let activeJ : Finset (Fin (2 * n)) := Finset.univ.filter (fun j => (Class j).Nonempty)
  have hactive_ne : activeJ.Nonempty := by
    refine ⟨maxIdx cDefault, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨cDefault, ?_⟩⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  let winSet (w : Fin (2 * n) → ExcitationCandidate n isOcc) : Finset (ExcitationCandidate n isOcc) :=
    activeJ.image w
  have hwin_ne : ∀ w, (winSet w).Nonempty := fun w => hactive_ne.image w
  have hwin_card : ∀ w, (winSet w).card ≤ 2 * n := fun w =>
    (Finset.card_image_le).trans ((Finset.card_le_univ activeJ).trans (by simp))
  have hfinal_sched : ∀ w : Fin (2 * n) → ExcitationCandidate n isOcc,
      ∃ (Nf : ℕ) (Sf : Table3Schedule H (ExcitationCandidate n isOcc) 1),
        (Nf : ℝ) ≤ 4 * 10 ^ 11 * Real.sqrt ((n : ℝ) * (2 * (n : ℝ))) * paperLog (1 / (δ / 2)) *
          (∑ i : Fin (2 * n), (H.commonWeight i / ε) ^ 2) ∧
        Sf.Bounded Nf ((2 * n) ^ 3 + 1) (256 * (2 * n) ^ 5 * (Nf + 1)) ∧
        ∀ ρ : MState (QubitVec n),
          probEvent (Sf.toIdeal.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
            (fun t => AdaptiveBatchProtocol.transcriptOut t ∈ winSet w ∧
              ∀ c ∈ winSet w, |c.grad H ρ| ≤ |(AdaptiveBatchProtocol.transcriptOut t).grad H ρ| + ε / 2) ≥
            1 - δ / 2 := by
    intro w
    obtain ⟨Nf, Sf, hNf, hBf, hprob⟩ :=
      tournamentSched_exists hn1 H Finset.univ (winSet w) (hwin_ne w)
        (fun _ _ => Finset.subset_univ _) hε hδ2_pos hδ2_lt1
    refine ⟨Nf, Sf, hNf.trans ?_, hBf, hprob⟩
    have hsq : Real.sqrt ((n : ℝ) * ((winSet w).card : ℝ)) ≤ Real.sqrt ((n : ℝ) * (2 * (n : ℝ))) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by exact_mod_cast hwin_card w) (Nat.cast_nonneg n))
    have h1 := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 4 * 10 ^ 11)
    have h2 := mul_le_mul_of_nonneg_right h1
      (mul_nonneg (paperLog_pos (1 / (δ / 2))).le
        (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (H.commonWeight i / ε)))
    linarith only [h2,
      show 4 * 10 ^ 11 * Real.sqrt ((n : ℝ) * ((winSet w).card : ℝ)) * paperLog (1 / (δ / 2)) *
            ∑ i : Fin (2 * n), (H.commonWeight i / ε) ^ 2 =
          (4 * 10 ^ 11 * Real.sqrt ((n : ℝ) * ((winSet w).card : ℝ))) *
            (paperLog (1 / (δ / 2)) * ∑ i : Fin (2 * n), (H.commonWeight i / ε) ^ 2) by ring,
      show 4 * 10 ^ 11 * Real.sqrt ((n : ℝ) * (2 * (n : ℝ))) * paperLog (1 / (δ / 2)) *
            ∑ i : Fin (2 * n), (H.commonWeight i / ε) ^ 2 =
          (4 * 10 ^ 11 * Real.sqrt ((n : ℝ) * (2 * (n : ℝ)))) *
            (paperLog (1 / (δ / 2)) * ∑ i : Fin (2 * n), (H.commonWeight i / ε) ^ 2) by ring]
  choose Nf Sf hNf hBf hprob_f using hfinal_sched
  let NfMax : ℕ := Nat.floor (4 * 10 ^ 11 * Real.sqrt ((n : ℝ) * (2 * (n : ℝ))) * paperLog (1 / (δ / 2)) *
    (∑ i : Fin (2 * n), (H.commonWeight i / ε) ^ 2))
  have hNf_le_max : ∀ w, Nf w ≤ NfMax := fun w => Nat.le_floor (hNf w)
  let Sfull : Table3Schedule H (ExcitationCandidate n isOcc) 1 :=
    Table3Schedule.schedBind (Table3Schedule.schedSeqFin Sj) Sf
  let Ntot : ℕ := (∑ j : Fin (2 * n), Nj j) + NfMax
  refine ⟨Ntot, Sfull, ?_, ?_, ?_⟩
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
        intro j; rw [Finset.mul_sum]
        refine (Finset.sum_le_sum fun i hi => ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
            mul_nonneg (div_nonneg (H.commonWeight_nonneg j) hε.le)
              (div_nonneg (H.commonWeight_nonneg i) hε.le))
        rw [sq]
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (Finset.mem_filter.mp hi).2 hε.le)
          (div_nonneg (H.commonWeight_nonneg i) hε.le)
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
          have hm := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) n)
          have hnn4 : 0 ≤ (n : ℝ) ^ 4 := pow_nonneg (Nat.cast_nonneg n) 4
          linarith only [hm, hnn4,
            show (n : ℝ) * (2 * (n : ℝ) ^ 3) = 2 * (n : ℝ) ^ 4 by ring,
            show (2 * (n : ℝ) ^ 2) ^ 2 = 4 * (n : ℝ) ^ 4 by ring]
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
          linarith only [h3,
            show 4 * 10 ^ 11 * Real.sqrt ((n : ℝ) * ((Class j).card : ℝ)) * paperLog (1 / (δ / 2)) *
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
            linarith only [hnn,
              show (16 * 10 ^ 11 * (n : ℝ) ^ 2 * paperLog (1 / δ)) * (16 * L ^ 2) =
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
          have h2le : (2 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [h2n]
          have hm := mul_le_mul_of_nonneg_right h2le (sq_nonneg (n : ℝ))
          linarith only [hm, show (n : ℝ) * (2 * (n : ℝ)) = 2 * (n : ℝ) ^ 2 by ring,
            show ((n : ℝ) ^ 2) ^ 2 = (n : ℝ) ^ 2 * (n : ℝ) ^ 2 by ring]
        calc Real.sqrt ((n : ℝ) * (2 * (n : ℝ))) ≤ Real.sqrt (((n : ℝ) ^ 2) ^ 2) := Real.sqrt_le_sqrt hle
          _ = (n : ℝ) ^ 2 := Real.sqrt_sq (sq_nonneg _)
      have h1 := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 4 * 10 ^ 11)
      have h2 := mul_le_mul h1 hpl2 hpl2_nn (by positivity)
      have h3 := mul_le_mul h2 hsum_sq (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (mul_nonneg (by positivity) (mul_nonneg zero_le_two (paperLog_pos (1 / δ)).le))
      have hnn : 0 ≤ (n : ℝ) ^ 2 * L ^ 2 * paperLog (1 / δ) :=
        mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (paperLog_pos _).le
      linarith only [hfl, h3, hnn,
        show 4 * 10 ^ 11 * (n : ℝ) ^ 2 * (2 * paperLog (1 / δ)) * (4 * L ^ 2) =
          (32 * 10 ^ 11 : ℝ) * ((n : ℝ) ^ 2 * L ^ 2 * paperLog (1 / δ)) by ring,
        show (10 : ℝ) ^ 13 * (n : ℝ) ^ 2 * L ^ 2 * paperLog (1 / δ) =
          (100 * 10 ^ 11 : ℝ) * ((n : ℝ) ^ 2 * L ^ 2 * paperLog (1 / δ)) by ring]
    dsimp only [Ntot]; rw [Nat.cast_add]
    have hnn : 0 ≤ (n : ℝ) ^ 2 * L ^ 2 * paperLog (1 / δ) :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (paperLog_pos _).le
    linarith only [hpart1, hpart2, hnn,
      show (10 : ℝ) ^ 14 * (n : ℝ) ^ 2 * L ^ 2 * paperLog (1 / δ) =
        (100 * 10 ^ 12 : ℝ) * ((n : ℝ) ^ 2 * L ^ 2 * paperLog (1 / δ)) by ring,
      show 4 * 10 ^ 13 * (n : ℝ) ^ 2 * L ^ 2 * paperLog (1 / δ) +
          10 ^ 13 * (n : ℝ) ^ 2 * L ^ 2 * paperLog (1 / δ) =
        (50 * 10 ^ 12 : ℝ) * ((n : ℝ) ^ 2 * L ^ 2 * paperLog (1 / δ)) by ring]
  · have hBseq := Table3Schedule.schedSeqFin_bounded Sj Nj ((2 * n) ^ 3 + 1)
      (fun j => 256 * (2 * n) ^ 5 * (Nj j + 1)) hBj
    have hBf_uni : ∀ w, (Sf w).Bounded NfMax ((2 * n) ^ 3 + 1) (256 * (2 * n) ^ 5 * (NfMax + 1)) := fun w =>
      (hBf w).mono (hNf_le_max w) le_rfl (Nat.mul_le_mul_left _ (Nat.add_le_add_right (hNf_le_max w) 1))
    refine (Table3Schedule.schedBind_bounded hBseq hBf_uni).mono le_rfl (by simp) ?_
    set S1 := ∑ j : Fin (2 * n), Nj j
    have hsum1 : ∑ j : Fin (2 * n), 256 * (2 * n) ^ 5 * (Nj j + 1) =
        256 * (2 * n) ^ 5 * S1 + 256 * (2 * n) ^ 6 := by
      simp_rw [mul_add, mul_one]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have : 2 * n * (256 * (2 * n) ^ 5) = 256 * (2 * n) ^ 6 := by ring
      rw [this]
    rw [hsum1]
    have h1n : 1 ≤ 2 * n := by omega
    have hA : 256 * (2 * n) ^ 5 * (S1 + NfMax) ≤ 512 * (2 * n) ^ 6 * (S1 + NfMax) := by
      calc 256 * (2 * n) ^ 5 * (S1 + NfMax) = 256 * 1 * (2 * n) ^ 5 * (S1 + NfMax) := by ring
        _ ≤ 512 * (2 * n) * (2 * n) ^ 5 * (S1 + NfMax) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) h1n))
        _ = 512 * (2 * n) ^ 6 * (S1 + NfMax) := by ring
    have hB2 : 256 * (2 * n) ^ 5 ≤ 256 * (2 * n) ^ 6 := by
      calc 256 * (2 * n) ^ 5 = 256 * 1 * (2 * n) ^ 5 := by ring
        _ ≤ 256 * (2 * n) * (2 * n) ^ 5 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1n)
        _ = 256 * (2 * n) ^ 6 := by ring
    have hr1 : 256 * (2 * n) ^ 5 * (NfMax + 1) = 256 * (2 * n) ^ 5 * NfMax + 256 * (2 * n) ^ 5 := by ring
    have hr2 : 256 * (2 * n) ^ 5 * S1 + 256 * (2 * n) ^ 5 * NfMax = 256 * (2 * n) ^ 5 * (S1 + NfMax) := by ring
    have hr3 : 512 * (2 * n) ^ 6 * (Ntot + 1) = 512 * (2 * n) ^ 6 * (S1 + NfMax) + 512 * (2 * n) ^ 6 := by
      dsimp only [Ntot, S1]; ring
    omega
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
    have hcompl : 1 - probEvent (Sfull.toIdeal.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
        (fun t => ∀ c : ExcitationCandidate n isOcc,
          |c.grad H ρ| ≤ |(AdaptiveBatchProtocol.transcriptOut t).grad H ρ| + ε) =
        probEvent (Sfull.toIdeal.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => badFinal (AdaptiveBatchProtocol.transcriptOut t)) :=
      (probEvent_compl _ _).symm
    suffices hfail : probEvent (Sfull.toIdeal.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
        (fun t => badFinal (AdaptiveBatchProtocol.transcriptOut t)) ≤ δ by linarith only [hcompl, hfail]
    have hEq : Sfull.toIdeal =
        protocolBind (protocolSeqFin fun j => (Sj j).toIdeal) (fun w => (Sf w).toIdeal) := by
      dsimp only [Sfull]
      rw [Table3Schedule.schedBind_toIdeal, Table3Schedule.schedSeqFin_toIdeal]
    rw [probEvent_protocol_eq hEq _ badFinal]
    have hS1 : probEvent (AdaptiveBatchProtocol.transcriptLaw (protocolSeqFin fun j => (Sj j).toIdeal)
          (AdaptiveBatchProtocol.iidSupply ρ))
        (fun t => badStage1 (AdaptiveBatchProtocol.transcriptOut t)) ≤ δ / 2 := by
      rw [probEvent_seqFin_coord (E := fun out : ExcitationCandidate n isOcc =>
        ¬ (out ∈ Class jopt ∧ |copt.grad H ρ| ≤ |out.grad H ρ| + ε / 2))]
      have hmono : probEvent ((Sj jopt).toIdeal.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => ¬ (AdaptiveBatchProtocol.transcriptOut t ∈ Class jopt ∧
            |copt.grad H ρ| ≤ |(AdaptiveBatchProtocol.transcriptOut t).grad H ρ| + ε / 2)) ≤
          probEvent ((Sj jopt).toIdeal.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => ¬ (AdaptiveBatchProtocol.transcriptOut t ∈ Class jopt ∧
            ∀ c ∈ Class jopt, |c.grad H ρ| ≤ |(AdaptiveBatchProtocol.transcriptOut t).grad H ρ| + ε / 2)) :=
        probEvent_mono _ fun t ht hgood => ht ⟨hgood.1, hgood.2 copt hcopt_class⟩
      have hfail_all : probEvent ((Sj jopt).toIdeal.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => ¬ (AdaptiveBatchProtocol.transcriptOut t ∈ Class jopt ∧
            ∀ c ∈ Class jopt, |c.grad H ρ| ≤ |(AdaptiveBatchProtocol.transcriptOut t).grad H ρ| + ε / 2)) ≤ δ / 2 := by
        rw [probEvent_compl]
        have := hprob_j jopt hjopt_ne ρ
        linarith
      exact hmono.trans hfail_all
    have hS2 : ∀ w, ¬ badStage1 w →
        probEvent ((Sf w).toIdeal.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => badFinal (AdaptiveBatchProtocol.transcriptOut t)) ≤ δ / 2 := by
      intro w hgood1
      push Not at hgood1
      have hw_mem : w jopt ∈ winSet w := Finset.mem_image_of_mem w hjopt_act
      have hmono : probEvent ((Sf w).toIdeal.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => badFinal (AdaptiveBatchProtocol.transcriptOut t)) ≤
          probEvent ((Sf w).toIdeal.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => ¬ (AdaptiveBatchProtocol.transcriptOut t ∈ winSet w ∧
            ∀ c ∈ winSet w, |c.grad H ρ| ≤ |(AdaptiveBatchProtocol.transcriptOut t).grad H ρ| + ε / 2)) :=
        probEvent_mono _ fun t hbad hok => hbad fun c => by
          have hc1 := hcopt_max c (Finset.mem_univ c)
          have hc2 := hgood1.2
          have hc3 := hok.2 (w jopt) hw_mem
          linarith only [hc1, hc2, hc3]
      have hfail_all : probEvent ((Sf w).toIdeal.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => ¬ (AdaptiveBatchProtocol.transcriptOut t ∈ winSet w ∧
            ∀ c ∈ winSet w, |c.grad H ρ| ≤ |(AdaptiveBatchProtocol.transcriptOut t).grad H ρ| + ε / 2)) ≤ δ / 2 := by
        rw [probEvent_compl]
        have := hprob_f w ρ
        linarith
      exact hmono.trans hfail_all
    have hcomb := probEvent_protocolBind_le (protocolSeqFin fun j => (Sj j).toIdeal)
      (fun w => (Sf w).toIdeal) (AdaptiveBatchProtocol.iidSupply ρ)
      badStage1 badFinal (div_nonneg hδ0.le zero_le_two) hS1 hS2
    linarith only [hcomb]

/-- **Compiled Table 3 Row 1 Dedicated Selection (`B = 1`):**
    Ancilla-free Clifford+T + dyadic-weight `CostedBatchProtocol` with `O(n^2 L^2 paperLog(1/δ))`
    copies, peak width `≤ n`, `0` oracle calls, polynomial work `≤ 10^39 * X^11`, and Born-rule
    accuracy `≥ 1 - δ` for `ε`-optimal gate selection. -/
theorem row1SelectionCompiled {n : ℕ} (hn : 2 ≤ n) {isOcc : Fin n → Bool}
    (hne : (Finset.univ : Finset (ExcitationCandidate n isOcc)).Nonempty)
    (H : FermionicObjective n) (hlam : 0 < H.lambdaH)
    {ε δ : ℝ} (hε : 0 < ε) (hL : 1 ≤ H.lambdaH / ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let L := H.lambdaH / ε
    let X : ℝ := (n : ℝ) + (Fintype.card H.ι : ℝ) + L + paperLog (1 / δ)
    ∃ P : CostedBatchProtocol (QubitVec n) (ExcitationCandidate n isOcc) 1,
      (∀ τ : P.Transcript, (P.transcriptCopies τ : ℝ) ≤ 2 * 10 ^ 14 * (n : ℝ) ^ 2 * L ^ 2 * paperLog (1 / δ)) ∧
      (∀ τ : P.Transcript, P.transcriptPeakQubits τ ≤ n) ∧
      (∀ τ : P.Transcript, P.transcriptOracleCalls τ = 0) ∧
      (∀ τ : P.Transcript, (P.transcriptWork τ : ℝ) ≤ 10 ^ 39 * X ^ 11) ∧
      ∀ ρ : MState (QubitVec n),
        1 - δ ≤ probEvent (P.toProtocol.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
          (fun τ => ∀ c : ExcitationCandidate n isOcc,
            |c.grad H ρ| ≤ |(AdaptiveBatchProtocol.transcriptOut τ).grad H ρ| + ε) := by
  intro L X
  have hδ2_pos : 0 < δ / 2 := div_pos hδ0 zero_lt_two
  have hδ2_lt1 : δ / 2 < 1 := by linarith
  obtain ⟨N, S, hN_raw, hB, hprob_ideal⟩ :=
    row1SelectionSched_exists hn hne H hlam hε hL hδ2_pos hδ2_lt1
  have hpl2 : paperLog (1 / (δ / 2)) ≤ 2 * paperLog (1 / δ) := by
    have heq : 1 / (δ / 2) = 2 * (1 / δ) := by field_simp [hδ0.ne']
    rw [heq]; unfold paperLog
    refine max_le (by linarith [le_max_left 1 (Real.logb 2 (1 / δ))]) ?_
    rw [Real.logb_mul (by norm_num) (div_pos one_pos hδ0).ne', Real.logb_self_eq_one (by norm_num)]
    linarith [le_max_right 1 (Real.logb 2 (1 / δ)), le_max_left 1 (Real.logb 2 (1 / δ))]
  have hN_bd : (N : ℝ) ≤ 2 * 10 ^ 14 * (n : ℝ) ^ 2 * L ^ 2 * paperLog (1 / δ) := by
    have hm := mul_le_mul_of_nonneg_left hpl2 (show (0 : ℝ) ≤ 10 ^ 14 * (n : ℝ) ^ 2 * L ^ 2 by positivity)
    linarith only [hN_raw, hm]
  have hX_ge1 : (1 : ℝ) ≤ X := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hpl := paperLog_ge_one (1 / δ)
    dsimp only [X]; linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card H.ι)]
  have hn_le_X : (n : ℝ) ≤ X := by
    dsimp only [X]; linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card H.ι), paperLog_pos (1 / δ)]
  have hL_le_X : L ≤ X := by
    dsimp only [X]; linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card H.ι), paperLog_pos (1 / δ)]
  have hpl_le_X : paperLog (1 / δ) ≤ X := by
    dsimp only [X]; linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card H.ι)]
  have hN_X5 : (N : ℝ) ≤ (2 * 10 ^ 14) * X ^ 5 := by
    have h1 : (n : ℝ) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by positivity) hn_le_X 2
    have h2 : L ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by positivity) hL_le_X 2
    have h12 : (n : ℝ) ^ 2 * L ^ 2 ≤ X ^ 4 := by
      have := mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)
      linarith only [this, show X ^ 2 * X ^ 2 = X ^ 4 by ring]
    have h123 : (n : ℝ) ^ 2 * L ^ 2 * paperLog (1 / δ) ≤ X ^ 5 := by
      have := mul_le_mul h12 hpl_le_X (paperLog_pos _).le (pow_nonneg (by linarith) 4)
      linarith only [this, show X ^ 4 * X = X ^ 5 by ring]
    have hm := mul_le_mul_of_nonneg_left h123 (by norm_num : (0 : ℝ) ≤ 2 * 10 ^ 14)
    linarith only [hN_bd, hm,
      show (2 * 10 ^ 14 : ℝ) * ((n : ℝ) ^ 2 * L ^ 2 * paperLog (1 / δ)) =
        2 * 10 ^ 14 * (n : ℝ) ^ 2 * L ^ 2 * paperLog (1 / δ) by ring]
  let pBits := Table3Schedule.dyadicPrecisionBits n (Fintype.card H.ι) N δ
  let P := S.toCompiled pBits
  have hcs := S.compile_sound pBits hB
  have hM_le : (2 * n) ^ 3 + 1 ≤ 2 * (2 * n) ^ 3 + 1 := by omega
  have hPost_le : 512 * (2 * n) ^ 6 * (N + 1) ≤ 4096 * (2 * n) ^ 6 * (N + 1) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  refine ⟨P,
    fun τ => (by exact_mod_cast hcs.1 τ : (P.transcriptCopies τ : ℝ) ≤ (N : ℝ)).trans hN_bd,
    fun τ => by simpa using hcs.2.1 τ,
    hcs.2.2.1,
    fun τ => ?_,
    fun ρ => ?_⟩
  · have hw := table3Schedule_compile_poly_work_sel hn H hL hδ0 hδ1 (by norm_num : (1 : ℝ) ≤ 2 * 10 ^ 14)
      S hB hN_X5 hM_le hPost_le τ
    have hX11 : 0 ≤ X ^ 11 := pow_nonneg (by linarith) 11
    linarith only [hw, hX11,
      show (10 ^ 9 * (2 * 10 ^ 14 : ℝ) ^ 2) * X ^ 11 = (4 * 10 ^ 37 : ℝ) * X ^ 11 by ring,
      show (10 : ℝ) ^ 39 * X ^ 11 = (100 * 10 ^ 37 : ℝ) * X ^ 11 by ring]
  · let Egood : ExcitationCandidate n isOcc → Prop := fun out =>
      ∀ c : ExcitationCandidate n isOcc, |c.grad H ρ| ≤ |out.grad H ρ| + ε
    have htv := hcs.2.2.2.2 ρ Egood
    have hslack := Table3Schedule.dyadicPrecisionBits_slack_le n (Fintype.card H.ι) N hδ0
    have hdiff : |(probEvent (P.toProtocol.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
          (fun τ => Egood (AdaptiveBatchProtocol.transcriptOut τ))) -
        (probEvent (S.toIdeal.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
          (fun τ => Egood (AdaptiveBatchProtocol.transcriptOut τ)))| ≤ δ / 2 :=
      htv.trans hslack
    have hlow := (abs_sub_le_iff.mp hdiff).2
    have hid := hprob_ideal ρ
    linarith only [hlow, hid]

end Row1Selection

/-! ## Section 4: Table 3 Row 2 Dedicated Selection (`B = 2`, Compiled) -/

section Row2Selection

private lemma pairsSel_stage2_cov_of_B0_le' {n : ℕ} (hn : 2 ≤ n)
    (H : FermionicObjective n) (i : Fin (2 * n))
    {ε L : ℝ} (hε : 0 < ε) (hL : 1 ≤ L) (_hLn : L < (n : ℝ))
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
  · let Sgood := Ssing.filter (fun T => ηi ^ 2 / 4 ≤ (H.componentZ ρ i T) ^ 2)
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
        have hne_j : j₁ ≠ j₂ := fun heq => hne (by rw [heq])
        have hinter : ({i, j₁} ∩ {i, j₂} : Finset (Fin (2 * n))) = {i} := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨h1 | h1, h2 | h2⟩
            · exact h1
            · exact h1
            · exact h2
            · exact False.elim (hne_j (h1.symm.trans h2))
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
  · let pick := pickHeavyMatching hn1 Strip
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
      have htot : ∑ e ∈ Strip, w e ≤ 25000 * L ^ 2 * W := by
        have hnn : 0 ≤ L ^ 2 * W := mul_nonneg (sq_nonneg L) hW_nn
        linarith only [hsum_split, hgood_w, hbad_w, hnn]
      rw [hW_eq, one_div, inv_mul_eq_div, div_le_iff₀ (by positivity : (0 : ℝ) < 25000 * L ^ 2)]
      linarith only [htot]
    · have hStrip_card : (Strip.card : ℝ) ≤ (2 * (n : ℝ)) ^ 3 := by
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

private def pairsSelIndexSched {n : ℕ} (hn1 : 1 ≤ n)
    (H : FermionicObjective n) (i : Fin (2 * n)) (ε L δ : ℝ) :
    Table3Schedule H ((Finset (Fin (2 * n)) → ℝ) × (Finset (Fin (2 * n)) → ℝ)) 2 :=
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
    let Sbell : Table3Schedule H (Finset (Fin (2 * n)) → ℝ) 2 :=
      Table3Schedule.schedMap
        (fun outcomes T =>
          if hT : T ∈ allSupps then
            (mBell : ℝ)⁻¹ * ∑ t : Fin mBell, shiftedBellSample H i Lbell (eAll.symm ⟨T, hT⟩) (outcomes t)
          else 0)
        (8 * (2 * n) ^ 3 * (mBell + 1))
        (Table3Schedule.schedSeqBellSteps H i hui Lbell mBell)
    Table3Schedule.schedBind Sbell fun bEst =>
      let Ssing := (singletonsAt n i).filter (fun T => ηi ^ 2 / 2 < bEst T)
      let Strip := (triplesAt n i).filter (fun e => ηi ^ 2 / 2 < bEst (insert i e))
      let pick := pickHeavyMatching hn1 Strip
      if Ssing.card ≤ singCap ∧
          ∀ e ∈ Strip, r_i ≤ (Finset.univ.filter (fun s : Fin Tcap => e ∈ halvingGroup pick s.val)).card then
        Table3Schedule.schedMap (fun est => (bEst, est)) (8 * (2 * n) ^ 3)
          (poolPairsStage2PosSched hn1 H i hui Ssing Strip (Finset.filter_subset _ _) r_i Tcap)
      else
        .halt (bEst, fun _ => 0) 0
  else
    .halt (fun _ => 0, fun _ => 0) 0

private def pairsSelIndexCopies {n : ℕ}
    (H : FermionicObjective n) (i : Fin (2 * n)) (ε L δ : ℝ) : ℕ :=
  if 1 / 32 < H.commonWeight i / ε ∧ 0 < ε ∧ 1 ≤ L ∧ L < (n : ℝ) ∧ 0 < δ ∧ δ < 1 ∧
      H.commonWeight i / ε ≤ L then
    let ηi := ε / (32 * H.commonWeight i)
    let li := H.commonWeight i / ε
    let pi := (1 / 100000 : ℝ) * δ * (li / (n : ℝ)) ^ 4
    let h := L ^ 4 / (n : ℝ)
    let mBell := Nat.ceil (32 * ηi ^ (-4 : ℤ) * Real.log (2 / pi))
    let r_i := Nat.ceil (2 * ηi ^ (-2 : ℤ) * Real.log (2 / pi))
    let singCap := Nat.floor (4 / ηi ^ 2) + min (Nat.floor h) (2 * n)
    let Tcap := Nat.ceil (50000 * L ^ 2 * ((r_i : ℝ) * Real.log 2 + 3 * Real.log (2 * (n : ℝ)) + 1))
    2 * mBell + (singCap * r_i + Tcap)
  else 0

private lemma pairsSelIndexSched_bounded {n : ℕ} (hn1 : 1 ≤ n)
    (H : FermionicObjective n) (i : Fin (2 * n)) (ε L δ : ℝ) :
    let Ni := pairsSelIndexCopies H i ε L δ
    (pairsSelIndexSched hn1 H i ε L δ).Bounded Ni (2 * (2 * n) ^ 3 + 1) (64 * (2 * n) ^ 3 * (Ni + 1)) := by
  intro Ni
  unfold pairsSelIndexSched
  dsimp only [Ni, pairsSelIndexCopies]
  split_ifs with hact
  · have hui : 0 < H.commonWeight i := by have := (lt_div_iff₀ hact.2.1).mp hact.1; linarith
    set ηi := ε / (32 * H.commonWeight i)
    set li := H.commonWeight i / ε
    set pi := (1 / 100000 : ℝ) * δ * (li / (n : ℝ)) ^ 4
    set h := L ^ 4 / (n : ℝ)
    set mBell := Nat.ceil (32 * ηi ^ (-4 : ℤ) * Real.log (2 / pi))
    set r_i := Nat.ceil (2 * ηi ^ (-2 : ℤ) * Real.log (2 / pi))
    set singCap := Nat.floor (4 / ηi ^ 2) + min (Nat.floor h) (2 * n)
    set Tcap := Nat.ceil (50000 * L ^ 2 * ((r_i : ℝ) * Real.log 2 + 3 * Real.log (2 * (n : ℝ)) + 1))
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hli_pos : 0 < li := by dsimp [li]; linarith [hact.1]
    have hη0 : 0 < ηi := div_pos hact.2.1 (mul_pos (by norm_num) hui)
    have hpi_pos : 0 < pi := by dsimp [pi]; have := hact.2.2.2.2.1; positivity
    have hpi_lt1 : pi < 1 := by
      dsimp only [pi]
      have hrat : li / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (hact.2.2.2.2.2.2.trans hact.2.2.2.1.le)
      have hpow : (li / (n : ℝ)) ^ 4 ≤ 1 := pow_le_one₀ (div_nonneg hli_pos.le hn_pos.le) hrat
      nlinarith only [hpow, hact.2.2.2.2.1, hact.2.2.2.2.2.1]
    have hr_pos : 0 < r_i := Nat.ceil_pos.mpr (mul_pos (mul_pos zero_lt_two (zpow_pos hη0 _))
      (Real.log_pos (by rw [one_lt_div hpi_pos]; linarith)))
    set allSupps := singletonsAt n i ∪ (triplesAt n i).image (insert i)
    have hall_le : allSupps.card ≤ 2 * (2 * n) ^ 3 + 1 := by
      have h1 : allSupps.card ≤ 2 * n + (2 * n) ^ 3 :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add (card_singletonsAt_le n i)
          (Finset.card_image_le.trans (card_triplesAt_le n i)))
      have h2 : 2 * n ≤ (2 * n) ^ 3 := by
        have hsq : 1 ≤ (2 * n) ^ 2 := Nat.one_le_pow 2 (2 * n) (by omega)
        calc 2 * n = 2 * n * 1 := by ring
          _ ≤ 2 * n * (2 * n) ^ 2 := Nat.mul_le_mul_left _ hsq
          _ = (2 * n) ^ 3 := by ring
      omega
    let eAll : Fin allSupps.card ≃ allSupps := (Fintype.equivFinOfCardEq (Fintype.card_coe allSupps)).symm
    let Lbell : Fin allSupps.card → Finset (Fin (2 * n)) := fun r => (eAll r).1
    let fBell : (Fin mBell → Fin (Fintype.card ((H.ι × H.ι) × (Fin allSupps.card → Bool)))) →
        Finset (Fin (2 * n)) → ℝ := fun outcomes T =>
      if hT : T ∈ allSupps then
        (mBell : ℝ)⁻¹ * ∑ t : Fin mBell, shiftedBellSample H i Lbell (eAll.symm ⟨T, hT⟩) (outcomes t)
      else 0
    have hB_bell := (Table3Schedule.schedMap_bounded fBell (8 * (2 * n) ^ 3 * (mBell + 1))
      (Table3Schedule.schedSeqBellSteps_bounded H i hui Lbell mBell)).mono
        le_rfl hall_le le_rfl
    have hB_stage2 : ∀ bEst : Finset (Fin (2 * n)) → ℝ,
        (let Ssing := (singletonsAt n i).filter (fun T => ηi ^ 2 / 2 < bEst T)
         let Strip := (triplesAt n i).filter (fun e => ηi ^ 2 / 2 < bEst (insert i e))
         let pick := pickHeavyMatching hn1 Strip
         if Ssing.card ≤ singCap ∧
             ∀ e ∈ Strip, r_i ≤ (Finset.univ.filter (fun s : Fin Tcap => e ∈ halvingGroup pick s.val)).card then
           Table3Schedule.schedMap (fun est => (bEst, est)) (8 * (2 * n) ^ 3)
             (poolPairsStage2PosSched hn1 H i hui Ssing Strip (Finset.filter_subset _ _) r_i Tcap)
         else .halt (bEst, fun _ => 0) 0).Bounded
          (singCap * r_i + Tcap) (2 * (2 * n) ^ 3 + 1)
          (singCap * (8 * (r_i + 1)) + (8 * (2 * n) ^ 3 * (Tcap + 1) + 8 * (2 * n) ^ 3) + 8 * (2 * n) ^ 3) := by
      intro bEst; dsimp only; split_ifs with hcov
      · refine (Table3Schedule.schedMap_bounded _ (8 * (2 * n) ^ 3)
          (poolPairsStage2PosSched_bounded hn1 H i hui _ _ _ r_i Tcap)).mono ?_ (by omega) ?_
        · exact Nat.add_le_add_right (Nat.mul_le_mul_right r_i hcov.1) Tcap
        · exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ hcov.1) _) _
      · exact Nat.zero_le _
    refine (Table3Schedule.schedBind_bounded hB_bell hB_stage2).mono le_rfl (by simp) ?_
    have h2n3_ge1 : 1 ≤ (2 * n) ^ 3 := Nat.one_le_pow 3 (2 * n) (by omega)
    have hr2 : r_i + 1 ≤ 2 * r_i := by omega
    have hP1 : 8 * (2 * n) ^ 3 * (mBell + 1) ≤ 8 * (2 * n) ^ 3 * (2 * mBell) + 8 * (2 * n) ^ 3 := by
      have hm : mBell ≤ 2 * mBell := by omega
      have h := Nat.mul_le_mul_left (8 * (2 * n) ^ 3) hm
      have h1 : 8 * (2 * n) ^ 3 * (mBell + 1) = 8 * (2 * n) ^ 3 * mBell + 8 * (2 * n) ^ 3 := by ring
      omega
    have hP2 : singCap * (8 * (r_i + 1)) ≤ 16 * (2 * n) ^ 3 * (singCap * r_i) := by
      calc singCap * (8 * (r_i + 1))
          ≤ singCap * (8 * (2 * r_i)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hr2)
        _ = 16 * 1 * (singCap * r_i) := by ring
        _ ≤ 16 * (2 * n) ^ 3 * (singCap * r_i) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2n3_ge1)
    have hP3 : 8 * (2 * n) ^ 3 * (Tcap + 1) = 8 * (2 * n) ^ 3 * Tcap + 8 * (2 * n) ^ 3 := by ring
    have h16_a : 8 * (2 * n) ^ 3 * (2 * mBell) ≤ 64 * (2 * n) ^ 3 * (2 * mBell) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    have h16_b : 16 * (2 * n) ^ 3 * (singCap * r_i) ≤ 64 * (2 * n) ^ 3 * (singCap * r_i) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    have h16_c : 8 * (2 * n) ^ 3 * Tcap ≤ 64 * (2 * n) ^ 3 * Tcap :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    have h16_d : 32 * (2 * n) ^ 3 ≤ 64 * (2 * n) ^ 3 := Nat.mul_le_mul_right _ (by omega)
    have hrew : 64 * (2 * n) ^ 3 * (2 * mBell + (singCap * r_i + Tcap) + 1) =
        64 * (2 * n) ^ 3 * (2 * mBell) + 64 * (2 * n) ^ 3 * (singCap * r_i) +
        64 * (2 * n) ^ 3 * Tcap + 64 * (2 * n) ^ 3 := by ring
    omega
  · exact Nat.zero_le _

private lemma pairsSel_index_copies_arith' {n : ℕ} (hn : 2 ≤ n) {li L δ : ℝ}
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
  have hli2_ge : (1 : ℝ) ≤ 1024 * li ^ 2 := by nlinarith only [hli_gt]
  have hpi_pos : 0 < pi := by dsimp [pi]; positivity
  have hpi_lt1 : pi < 1 / 100000 := by
    dsimp only [pi]
    have hrat : li / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (hli_le_L.trans hLn.le)
    have hpow : (li / (n : ℝ)) ^ 4 ≤ 1 := pow_le_one₀ (div_nonneg hli_pos.le hn_pos.le) hrat
    nlinarith only [hpow, hδ0, hδ1]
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
      nlinarith only [this, log_two_le_seven_tenths, paperLog_pos ((n : ℝ) / (L * δ))]
    have hlog_200k : Real.log 200000 ≤ 13 := by
      have hlt : (200000 : ℝ) ≤ (2 : ℝ) ^ 18 := by norm_num
      calc Real.log 200000 ≤ Real.log ((2 : ℝ) ^ 18) := Real.log_le_log (by norm_num) hlt
        _ = 18 * Real.log 2 := Real.log_pow _ 18
        _ ≤ 18 * (7 / 10) := mul_le_mul_of_nonneg_left log_two_le_seven_tenths (by norm_num)
        _ ≤ 13 := by norm_num
    have h1d : Real.log (1 / δ) ≤ Real.log ((n : ℝ) / (L * δ)) := by
      apply Real.log_le_log (div_pos one_pos hδ0)
      rw [div_le_div_iff₀ hδ0 (mul_pos hL_pos hδ0)]; nlinarith only [hLn, hδ0]
    have hnL : Real.log ((n : ℝ) / L) ≤ Real.log ((n : ℝ) / (L * δ)) := by
      apply Real.log_le_log (div_pos hn_pos hL_pos)
      rw [div_le_div_iff₀ hL_pos (mul_pos hL_pos hδ0)]
      have : 0 < (n : ℝ) * L := mul_pos hn_pos hL_pos
      nlinarith only [this, hδ0, hδ1]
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

private lemma pairsSelIndexCopies_real_le {n : ℕ} (hn : 2 ≤ n)
    (H : FermionicObjective n) {ε δ : ℝ}
    (hε : 0 < ε) (hL : 1 ≤ H.lambdaH / ε) (hLn : H.lambdaH / ε < (n : ℝ))
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (i : Fin (2 * n)) :
    let L := H.lambdaH / ε
    (pairsSelIndexCopies H i ε L δ : ℝ) ≤
      if 1 / 32 < H.commonWeight i / ε then
        5 * 10 ^ 10 * L ^ 2 * (H.commonWeight i / ε) ^ 2 *
          (paperLog ((n : ℝ) / (L * δ)) + Real.log (L / (H.commonWeight i / ε)))
      else 0 := by
  intro L
  have hli_le_L : H.commonWeight i / ε ≤ L :=
    div_le_div_of_nonneg_right (H.commonWeight_le_lambdaH i) hε.le
  unfold pairsSelIndexCopies
  split_ifs with hact hgt hgt'
  · have hui : 0 < H.commonWeight i := by have := (lt_div_iff₀ hε).mp hact.1; linarith
    have hη_eq : ε / (32 * H.commonWeight i) = 1 / (32 * (H.commonWeight i / ε)) := by
      field_simp [hε.ne', hui.ne']
    have harith := pairsSel_index_copies_arith' hn hL hLn hδ0 hδ1 hact.1 hli_le_L
    dsimp only at harith
    push_cast at harith ⊢
    rw [hη_eq]
    simpa only [L] using harith
  · exact False.elim (hgt hact.1)
  · exact False.elim (hact ⟨hgt', hε, hL, hLn, hδ0, hδ1, hli_le_L⟩)
  · simp

private lemma pairsSelIndexSched_comp_fail_le {n : ℕ} (hn : 2 ≤ n)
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
    let law := (pairsSelIndexSched hn1 H i ε L δ).toIdeal.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ)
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
    nlinarith only [hpow, hδ0, hδ1]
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
  let Pstage2 : (Finset (Fin (2 * n)) → ℝ) →
      AdaptiveBatchProtocol (QubitVec n) ((Finset (Fin (2 * n)) → ℝ) × (Finset (Fin (2 * n)) → ℝ)) 2 :=
    fun bEst =>
      let Ssing := (singletonsAt n i).filter (fun T' => ηi ^ 2 / 2 < bEst T')
      let Strip := (triplesAt n i).filter (fun e => ηi ^ 2 / 2 < bEst (insert i e))
      let pick := pickHeavyMatching hn1 Strip
      if Ssing.card ≤ singCap ∧
          ∀ e ∈ Strip, r_i ≤ (Finset.univ.filter (fun s : Fin Tcap => e ∈ halvingGroup pick s.val)).card then
        protocolMap (fun est => (bEst, est))
          (poolPairsStage2Pos hn1 H i hui Ssing Strip (Finset.filter_subset _ _) r_i Tcap)
      else .halt (bEst, fun _ => 0)
  have hEq : (pairsSelIndexSched hn1 H i ε L δ).toIdeal = protocolBind Pbell Pstage2 := by
    unfold pairsSelIndexSched
    rw [dite_eq_left hact, Table3Schedule.schedBind_toIdeal, Table3Schedule.schedMap_toIdeal,
      Table3Schedule.schedSeqBellSteps_toIdeal]
    congr 1; funext bEst; dsimp only [Pstage2]
    split_ifs
    · rw [Table3Schedule.schedMap_toIdeal, poolPairsStage2PosSched_toIdeal]
    · rfl
  constructor
  · let E1 : (Finset (Fin (2 * n)) → ℝ) × (Finset (Fin (2 * n)) → ℝ) → Prop := fun p =>
      ηi ^ 2 / 4 < |p.1 T - (H.componentZ ρ i T) ^ 2|
    rw [probEvent_protocol_eq hEq _ E1, probEvent_protocolBind (E := E1)]
    have hstep_bell : ∀ t₁ : AdaptiveBatchProtocol.Transcript Pbell,
        probEvent (AdaptiveBatchProtocol.transcriptLaw (Pstage2 (AdaptiveBatchProtocol.transcriptOut t₁))
            (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t₂ => E1 (AdaptiveBatchProtocol.transcriptOut t₂)) =
        if ηi ^ 2 / 4 < |(AdaptiveBatchProtocol.transcriptOut t₁) T - (H.componentZ ρ i T) ^ 2| then (1 : ℝ) else 0 := by
      intro t₁
      set bEst := AdaptiveBatchProtocol.transcriptOut t₁
      set Ssing := (singletonsAt n i).filter (fun T' => ηi ^ 2 / 2 < bEst T')
      set Strip := (triplesAt n i).filter (fun e => ηi ^ 2 / 2 < bEst (insert i e))
      dsimp only [Pstage2]
      by_cases hcov : Ssing.card ≤ singCap ∧
          ∀ e ∈ Strip, r_i ≤ (Finset.univ.filter (fun s : Fin Tcap =>
            e ∈ halvingGroup (pickHeavyMatching hn1 Strip) s.val)).card
      · rw [probEvent_ite_pos hcov (E := E1), probEvent_protocolMap (E := E1), probEvent_eq_expect]
        unfold probExpect; dsimp only [E1]
        by_cases hlt : ηi ^ 2 / 4 < |bEst T - (H.componentZ ρ i T) ^ 2|
        · simp only [hlt, ↓reduceIte, mul_one]; exact (AdaptiveBatchProtocol.transcriptLaw _ _).2
        · simp only [hlt, ↓reduceIte, mul_zero, Finset.sum_const_zero]
      · rw [probEvent_ite_neg hcov (E := E1), probEvent_halt (E := E1)]
    have heq_exp : probExpect (AdaptiveBatchProtocol.transcriptLaw Pbell (AdaptiveBatchProtocol.iidSupply ρ))
        (fun t₁ => probEvent (AdaptiveBatchProtocol.transcriptLaw (Pstage2 (AdaptiveBatchProtocol.transcriptOut t₁))
            (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t₂ => E1 (AdaptiveBatchProtocol.transcriptOut t₂))) =
        probExpect (AdaptiveBatchProtocol.transcriptLaw Pbell (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t₁ => if ηi ^ 2 / 4 < |(AdaptiveBatchProtocol.transcriptOut t₁) T - (H.componentZ ρ i T) ^ 2| then (1 : ℝ) else 0) := by
      unfold probExpect
      exact Finset.sum_congr rfl fun t₁ _ => congrArg _ (hstep_bell t₁)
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
  · let E2 : (Finset (Fin (2 * n)) → ℝ) × (Finset (Fin (2 * n)) → ℝ) → Prop := fun p =>
      let bEst := p.1
      let Ssing := (singletonsAt n i).filter (fun T' => ηi ^ 2 / 2 < bEst T')
      let Strip := (triplesAt n i).filter (fun e => ηi ^ 2 / 2 < bEst (insert i e))
      (Ssing.card ≤ singCap ∧
        ∀ e ∈ Strip, r_i ≤ (Finset.univ.filter (fun s : Fin Tcap =>
          e ∈ halvingGroup (pickHeavyMatching hn1 Strip) s.val)).card) ∧
      (T ∈ Ssing ∨ (T.erase i ∈ Strip ∧ T = insert i (T.erase i))) ∧
      ηi < |p.2 T - H.componentZ ρ i T|
    rw [probEvent_protocol_eq hEq _ E2, probEvent_protocolBind (E := E2)]
    refine (probExpect_mono _ fun t₁ => ?_).trans (le_of_eq (probExpect_const _ pi))
    set bEst := AdaptiveBatchProtocol.transcriptOut t₁
    set Ssing := (singletonsAt n i).filter (fun T' => ηi ^ 2 / 2 < bEst T')
    set Strip := (triplesAt n i).filter (fun e => ηi ^ 2 / 2 < bEst (insert i e))
    dsimp only [Pstage2]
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
      rw [ite_eq_right hff]
      exact hpi_pos.le

private lemma pairsSelIndexSched_inactive_zero {n : ℕ} (hn1 : 1 ≤ n)
    (H : FermionicObjective n) (i : Fin (2 * n)) (ε L δ : ℝ)
    (hnotact : ¬ (1 / 32 < H.commonWeight i / ε ∧ 0 < ε ∧ 1 ≤ L ∧ L < (n : ℝ) ∧ 0 < δ ∧ δ < 1 ∧
      H.commonWeight i / ε ≤ L))
    (tx : (pairsSelIndexSched hn1 H i ε L δ).toIdeal.Transcript) :
    (AdaptiveBatchProtocol.transcriptOut tx).2 = fun _ => 0 := by
  have hdef : (pairsSelIndexSched hn1 H i ε L δ).toIdeal = AdaptiveBatchProtocol.halt (fun _ => 0, fun _ => 0) := by
    unfold pairsSelIndexSched; rw [dite_eq_right hnotact]; rfl
  obtain ⟨ti', hti'⟩ := transcriptOut_protocol_eq' hdef tx
  rw [hti']; rfl

private lemma poolPairsStage2Pos_omitted_zero' {n : ℕ} (hn1 : 1 ≤ n)
    (H : FermionicObjective n) (i : Fin (2 * n)) (hi : 0 < H.commonWeight i)
    (Ssing Strip : Finset (Finset (Fin (2 * n)))) (hStrip : Strip ⊆ triplesAt n i)
    (sShots Tcap : ℕ)
    (t : AdaptiveBatchProtocol.Transcript (poolPairsStage2Pos hn1 H i hi Ssing Strip hStrip sShots Tcap))
    {T : Finset (Fin (2 * n))} (hns1 : T ∉ Ssing)
    (hns2 : ¬ (T.erase i ∈ Strip ∧ T = insert i (T.erase i))) :
    (AdaptiveBatchProtocol.transcriptOut t) T = 0 := by
  unfold poolPairsStage2Pos at t ⊢
  dsimp only at t ⊢
  obtain ⟨tsing, tm2, htm2⟩ := transcriptOut_protocolBind' _ _ t
  obtain ⟨ttrip, httrip⟩ := transcriptOut_protocolMap' _ _ tm2
  rw [htm2, httrip]
  dsimp only
  rw [dite_eq_right hns1, ite_eq_right hns2]

private lemma pairsSelIndexSched_omitted_zero {n : ℕ} (hn1 : 1 ≤ n)
    (H : FermionicObjective n) (i : Fin (2 * n)) {ε L δ : ℝ}
    (hact : 1 / 32 < H.commonWeight i / ε ∧ 0 < ε ∧ 1 ≤ L ∧ L < (n : ℝ) ∧ 0 < δ ∧ δ < 1 ∧
      H.commonWeight i / ε ≤ L)
    (tx : (pairsSelIndexSched hn1 H i ε L δ).toIdeal.Transcript)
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
  have hdef : (pairsSelIndexSched hn1 H i ε L δ).toIdeal =
      protocolBind Pbell (fun bEst =>
        let Ssing := (singletonsAt n i).filter (fun T' => ηi ^ 2 / 2 < bEst T')
        let Strip := (triplesAt n i).filter (fun e => ηi ^ 2 / 2 < bEst (insert i e))
        let pick := pickHeavyMatching hn1 Strip
        if Ssing.card ≤ singCap ∧
            ∀ e ∈ Strip, r_i ≤ (Finset.univ.filter (fun s : Fin Tcap => e ∈ halvingGroup pick s.val)).card then
          protocolMap (fun est => (bEst, est))
            (poolPairsStage2Pos hn1 H i hui Ssing Strip (Finset.filter_subset _ _) r_i Tcap)
        else .halt (bEst, fun _ => 0)) := by
    unfold pairsSelIndexSched
    rw [dite_eq_left hact, Table3Schedule.schedBind_toIdeal, Table3Schedule.schedMap_toIdeal,
      Table3Schedule.schedSeqBellSteps_toIdeal]
    congr 1; funext bEst; dsimp only
    split_ifs
    · rw [Table3Schedule.schedMap_toIdeal, poolPairsStage2PosSched_toIdeal]
    · rfl
  obtain ⟨tx1, htx1⟩ := transcriptOut_protocol_eq' hdef tx
  obtain ⟨tb, t2, ht2⟩ := transcriptOut_protocolBind' Pbell _ tx1
  let bEst := AdaptiveBatchProtocol.transcriptOut tb
  let Ssing := (singletonsAt n i).filter (fun T' => ηi ^ 2 / 2 < bEst T')
  let Strip := (triplesAt n i).filter (fun e => ηi ^ 2 / 2 < bEst (insert i e))
  by_cases hcv : Ssing.card ≤ singCap ∧
      ∀ e ∈ Strip, r_i ≤ (Finset.univ.filter (fun s : Fin Tcap =>
        e ∈ halvingGroup (pickHeavyMatching hn1 Strip) s.val)).card
  · obtain ⟨t2', ht2'⟩ := transcriptOut_protocol_eq' (ite_eq_left hcv) t2
    obtain ⟨tp2, htp2⟩ := transcriptOut_protocolMap' _ _ t2'
    have heq_out : AdaptiveBatchProtocol.transcriptOut tx = (bEst, AdaptiveBatchProtocol.transcriptOut tp2) := by
      rw [htx1, ht2, ht2', htp2]
    rw [heq_out] at hns ⊢
    dsimp only at hns ⊢
    exact poolPairsStage2Pos_omitted_zero' hn1 H i hui Ssing Strip (Finset.filter_subset _ _) r_i Tcap tp2
      (fun h1 => hns (Or.inl h1)) (fun h2 => hns (Or.inr h2))
  · obtain ⟨t2', ht2'⟩ := transcriptOut_protocol_eq' (ite_eq_right hcv) t2
    have heq_out : AdaptiveBatchProtocol.transcriptOut tx = (bEst, fun _ => 0) := by
      rw [htx1, ht2, ht2']; rfl
    rw [heq_out]

private lemma pairsSelSched_stage1_fail_le {n : ℕ} (hn : 2 ≤ n) {isOcc : Fin n → Bool}
    (H : FermionicObjective n)
    {ε δ : ℝ} (hε : 0 < ε) (hL : 1 ≤ H.lambdaH / ε) (hLn : H.lambdaH / ε < (n : ℝ))
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (ρ : MState (QubitVec n))
    (copt : ExcitationCandidate n isOcc) :
    let hn1 : 1 ≤ n := by omega
    let L := H.lambdaH / ε
    let h := L ^ 4 / (n : ℝ)
    let kShort : ℕ := min (Nat.floor h + 1) (Finset.univ : Finset (ExcitationCandidate n isOcc)).card
    let Pstage1 := protocolSeqFin (fun i => (pairsSelIndexSched hn1 H i ε L δ).toIdeal)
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
    have hboth := pairsSelIndexSched_comp_fail_le hn H i hε hL hLn hδ0 hδ1 hli_gt hli_le ρ hT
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
        have h1 : (allSuppsOf i).card ≤ 2 * n + (2 * n) ^ 3 :=
          (Finset.card_union_le _ _).trans (Nat.add_le_add (card_singletonsAt_le n i)
            (Finset.card_image_le.trans (card_triplesAt_le n i)))
        have h2 : 2 * n + (2 * n) ^ 3 ≤ 16 * n ^ 3 := by
          have hsq : 1 ≤ (2 * n) ^ 2 := Nat.one_le_pow 2 (2 * n) (by omega)
          have hle : 2 * n ≤ (2 * n) ^ 3 := by
            calc 2 * n = 2 * n * 1 := by ring
              _ ≤ 2 * n * (2 * n) ^ 2 := Nat.mul_le_mul_left _ hsq
              _ = (2 * n) ^ 3 := by ring
          have h8 : (2 * n) ^ 3 = 8 * n ^ 3 := by ring
          omega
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
            Finset.mem_image.mpr ⟨p.2, candidate_component_mem_allSupps' copt hp, Prod.mk.eta⟩⟩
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
          nlinarith only [hpow, hδ0]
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
    exact pairsSel_stage2_cov_of_B0_le' hn H i hε hL hLn hiAct hli_le ρ (out i).1 _ _ (Nat.le_ceil _) hB0i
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
      have hTsupp : p.2 ∈ allSuppsOf p.1 := candidate_component_mem_allSupps' c hp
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
            obtain ⟨ti, hti⟩ := transcriptOut_protocolSeqFin_coord'
              (fun k => (pairsSelIndexSched hn1 H k ε L δ).toIdeal) t p.1
            have hact_p : 1 / 32 < H.commonWeight p.1 / ε ∧ 0 < ε ∧ 1 ≤ L ∧ L < (n : ℝ) ∧ 0 < δ ∧ δ < 1 ∧
                H.commonWeight p.1 / ε ≤ L :=
              ⟨ha, hε, hL, hLn, hδ0, hδ1, div_le_div_of_nonneg_right (H.commonWeight_le_lambdaH p.1) hε.le⟩
            have h0 := pairsSelIndexSched_omitted_zero hn1 H p.1 hact_p ti p.2 (by rwa [hti])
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
        obtain ⟨ti, hti⟩ := transcriptOut_protocolSeqFin_coord'
          (fun k => (pairsSelIndexSched hn1 H k ε L δ).toIdeal) t p.1
        have hnotact : ¬ (1 / 32 < H.commonWeight p.1 / ε ∧ 0 < ε ∧ 1 ≤ L ∧ L < (n : ℝ) ∧ 0 < δ ∧ δ < 1 ∧
            H.commonWeight p.1 / ε ≤ L) := fun h => ha h.1
        have h0 := pairsSelIndexSched_inactive_zero hn1 H p.1 ε L δ hnotact ti
        rwa [hti] at h0
      rw [hout0, zero_sub, abs_neg]
      have hz1 : |H.componentZ ρ p.1 p.2| ≤ 1 := by
        have h1 := H.componentZ_anticomm_sum_sq_le_one ρ p.1 {p.2}
          (fun _ h1 _ h2 hne => False.elim (hne ((Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm)))
        simp only [Finset.sum_singleton] at h1
        have hsq : |H.componentZ ρ p.1 p.2| ^ 2 ≤ 1 ^ 2 := by rw [sq_abs]; linarith
        nlinarith only [hsq, abs_nonneg (H.componentZ ρ p.1 p.2)]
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
            Finset.mem_image.mpr ⟨p.2, candidate_component_mem_allSupps' c hp, Prod.mk.eta⟩⟩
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

theorem row2SelectionSched_exists {n : ℕ} (hn : 2 ≤ n) {isOcc : Fin n → Bool}
    (hne : (Finset.univ : Finset (ExcitationCandidate n isOcc)).Nonempty)
    (H : FermionicObjective n) (hlam : 0 < H.lambdaH)
    {ε δ : ℝ} (hε : 0 < ε) (hL : 1 ≤ H.lambdaH / ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let L := H.lambdaH / ε
    let s := min (n : ℝ) L
    ∃ (N : ℕ) (S : Table3Schedule H (ExcitationCandidate n isOcc) 2),
      (N : ℝ) ≤ 10 ^ 15 * s ^ 2 * L ^ 2 * paperLog ((n : ℝ) / (s * δ)) ∧
      S.Bounded N (2 * (2 * n) ^ 3 + 1) (512 * (2 * n) ^ 6 * (N + 1)) ∧
      ∀ ρ : MState (QubitVec n),
        probEvent (S.toIdeal.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => ∀ c : ExcitationCandidate n isOcc,
            |c.grad H ρ| ≤ |(AdaptiveBatchProtocol.transcriptOut t).grad H ρ| + ε) ≥ 1 - δ := by
  classical
  intro L s
  have hn1 : 1 ≤ n := by omega
  by_cases hLn : (n : ℝ) ≤ L
  · have hs : s = (n : ℝ) := min_eq_left hLn
    obtain ⟨N, S₁, hN, hB₁, hprob⟩ := row1SelectionSched_exists hn hne H hlam hε hL hδ0 hδ1
    refine ⟨N, Table3Schedule.schedLiftBatch (by omega : 1 ≤ 2) S₁, ?_,
      (Table3Schedule.schedLiftBatch_bounded (by omega : 1 ≤ 2) hB₁).mono le_rfl (by omega) le_rfl,
      fun ρ => by
        rw [probEvent_protocol_eq (Table3Schedule.schedLiftBatch_toIdeal (by omega : 1 ≤ 2) S₁) _
            (fun out : ExcitationCandidate n isOcc => ∀ c : ExcitationCandidate n isOcc, |c.grad H ρ| ≤ |out.grad H ρ| + ε),
          probEvent_protocolLiftBatch (E := fun out : ExcitationCandidate n isOcc =>
            ∀ c : ExcitationCandidate n isOcc, |c.grad H ρ| ≤ |out.grad H ρ| + ε)]
        exact hprob ρ⟩
    rw [hs]
    have hrew : (n : ℝ) / ((n : ℝ) * δ) = 1 / δ := by
      have hn_ne : (n : ℝ) ≠ 0 := by positivity
      field_simp [hn_ne, hδ0.ne']
    rw [hrew]
    have hnn : 0 ≤ (n : ℝ) ^ 2 * L ^ 2 * paperLog (1 / δ) :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (paperLog_pos _).le
    linarith only [hN, hnn,
      show (10 : ℝ) ^ 14 * (n : ℝ) ^ 2 * L ^ 2 * paperLog (1 / δ) =
        (10 ^ 14 : ℝ) * ((n : ℝ) ^ 2 * L ^ 2 * paperLog (1 / δ)) by ring,
      show (10 : ℝ) ^ 15 * (n : ℝ) ^ 2 * L ^ 2 * paperLog (1 / δ) =
        (10 ^ 15 : ℝ) * ((n : ℝ) ^ 2 * L ^ 2 * paperLog (1 / δ)) by ring]
  · push Not at hLn
    have hs : s = L := min_eq_right hLn.le
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hL_pos : (0 : ℝ) < L := by linarith
    have hδ2_pos : 0 < δ / 2 := div_pos hδ0 zero_lt_two
    have hδ2_lt1 : δ / 2 < 1 := by linarith
    let h := L ^ 4 / (n : ℝ)
    have hh_pos : 0 < h := div_pos (pow_pos hL_pos 4) hn_pos
    let kShort : ℕ := min (Nat.floor h + 1) (Finset.univ : Finset (ExcitationCandidate n isOcc)).card
    have hkShort_pos : 1 ≤ kShort := le_min (by omega) (Finset.card_pos.mpr hne)
    have hkShort_le : kShort ≤ (Finset.univ : Finset (ExcitationCandidate n isOcc)).card := Nat.min_le_right _ _
    let Sstage1 : Table3Schedule H (Fin (2 * n) → (Finset (Fin (2 * n)) → ℝ) × (Finset (Fin (2 * n)) → ℝ)) 2 :=
      Table3Schedule.schedSeqFin (fun i => pairsSelIndexSched hn1 H i ε L δ)
    let shortlistOf (out : Fin (2 * n) → (Finset (Fin (2 * n)) → ℝ) × (Finset (Fin (2 * n)) → ℝ)) :
        Finset (ExcitationCandidate n isOcc) :=
      keepTopK Finset.univ (fun c => |c.estGrad H (fun i => (out i).2)|) kShort
    have hshort_ne : ∀ out, (shortlistOf out).Nonempty := fun out =>
      Finset.card_pos.mp (by rw [keepTopK_card _ _ hkShort_le]; omega)
    have hshort_card : ∀ out, (shortlistOf out).card = kShort := fun out =>
      keepTopK_card _ _ hkShort_le
    have hstage2_ex : ∀ out : Fin (2 * n) → (Finset (Fin (2 * n)) → ℝ) × (Finset (Fin (2 * n)) → ℝ),
        ∃ (N₂ : ℕ) (S₂ : Table3Schedule H (ExcitationCandidate n isOcc) 2),
          (N₂ : ℝ) ≤ (if h < 1 then 0 else
            4 * 10 ^ 11 * Real.sqrt ((n : ℝ) * (2 * h)) * paperLog (1 / (δ / 2)) *
              ∑ i : Fin (2 * n), (H.commonWeight i / ε) ^ 2) ∧
          S₂.Bounded N₂ (2 * (2 * n) ^ 3 + 1) (256 * (2 * n) ^ 5 * (N₂ + 1)) ∧
          ∀ ρ : MState (QubitVec n),
            probEvent (S₂.toIdeal.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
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
        refine ⟨0, .halt c1 0, by simp [hh1], Nat.zero_le _, fun ρ => ?_⟩
        let Eshort : ExcitationCandidate n isOcc → Prop := fun x =>
          x ∈ shortlistOf out ∧ ∀ c ∈ shortlistOf out, |c.grad H ρ| ≤ |x.grad H ρ| + ε / 2
        have hok : Eshort c1 := by
          refine ⟨hc1_mem, fun c hc => ?_⟩
          rcases Finset.card_eq_one.mp hk1 with ⟨u, hu⟩
          have h1 : c = u := Finset.mem_singleton.mp (hu.subset hc)
          have h2 : c1 = u := Finset.mem_singleton.mp (hu.subset hc1_mem)
          rw [h1, h2]; linarith
        rw [ge_iff_le,
          probEvent_protocol_eq (show (Table3Schedule.halt (H := H) (B := 2) c1 0).toIdeal =
              AdaptiveBatchProtocol.halt c1 from rfl) _ Eshort,
          probEvent_halt (E := Eshort), ite_eq_left hok]
        linarith only [hδ2_pos]
      · push Not at hh1
        obtain ⟨N₂, S₂, hN₂, hB₂, hprob₂⟩ :=
          tournamentSched_exists hn1 H Finset.univ (shortlistOf out) (hshort_ne out)
            (fun _ _ => Finset.subset_univ _) hε hδ2_pos hδ2_lt1
        refine ⟨N₂, Table3Schedule.schedLiftBatch (by omega : 1 ≤ 2) S₂, ?_,
          (Table3Schedule.schedLiftBatch_bounded (by omega : 1 ≤ 2) hB₂).mono le_rfl (by omega) le_rfl,
          fun ρ => by
            rw [probEvent_protocol_eq (Table3Schedule.schedLiftBatch_toIdeal (by omega : 1 ≤ 2) S₂) _
                (fun x : ExcitationCandidate n isOcc =>
                  x ∈ shortlistOf out ∧ ∀ c ∈ shortlistOf out, |c.grad H ρ| ≤ |x.grad H ρ| + ε / 2),
              probEvent_protocolLiftBatch (E := fun x : ExcitationCandidate n isOcc =>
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
        linarith only [hN₂, hm2,
          show 4 * 10 ^ 11 * Real.sqrt ((n : ℝ) * ((shortlistOf out).card : ℝ)) * paperLog (1 / (δ / 2)) *
                ∑ i : Fin (2 * n), (H.commonWeight i / ε) ^ 2 =
              (4 * 10 ^ 11 * Real.sqrt ((n : ℝ) * ((shortlistOf out).card : ℝ))) *
                (paperLog (1 / (δ / 2)) * ∑ i : Fin (2 * n), (H.commonWeight i / ε) ^ 2) by ring,
          show 4 * 10 ^ 11 * Real.sqrt ((n : ℝ) * (2 * h)) * paperLog (1 / (δ / 2)) *
                ∑ i : Fin (2 * n), (H.commonWeight i / ε) ^ 2 =
              (4 * 10 ^ 11 * Real.sqrt ((n : ℝ) * (2 * h))) *
                (paperLog (1 / (δ / 2)) * ∑ i : Fin (2 * n), (H.commonWeight i / ε) ^ 2) by ring]
    choose N₂ S₂ hN₂ hB₂ hprob₂ using hstage2_ex
    let R1 : ℝ := ∑ i : Fin (2 * n), if 1 / 32 < H.commonWeight i / ε then
      5 * 10 ^ 10 * L ^ 2 * (H.commonWeight i / ε) ^ 2 *
        (paperLog ((n : ℝ) / (L * δ)) + Real.log (L / (H.commonWeight i / ε))) else 0
    let R2 : ℝ := 4 * 10 ^ 11 * Real.sqrt ((n : ℝ) * (2 * h)) * paperLog (1 / (δ / 2)) *
      ∑ i : Fin (2 * n), (H.commonWeight i / ε) ^ 2
    let N₁ : ℕ := ∑ i : Fin (2 * n), pairsSelIndexCopies H i ε L δ
    let N₂Max : ℕ := Nat.floor R2
    have hR1_le : R1 ≤ 5 * 10 ^ 12 * L ^ 4 * paperLog ((n : ℝ) / (L * δ)) := by
      have hterm : ∀ i : Fin (2 * n), (if 1 / 32 < H.commonWeight i / ε then
          5 * 10 ^ 10 * L ^ 2 * (H.commonWeight i / ε) ^ 2 *
            (paperLog ((n : ℝ) / (L * δ)) + Real.log (L / (H.commonWeight i / ε))) else 0) ≤
          5 * 10 ^ 10 * L ^ 2 * ((H.commonWeight i / ε) ^ 2 * paperLog ((n : ℝ) / (L * δ)) +
            L * (H.commonWeight i / ε)) := by
        intro i; split_ifs with hgt
        · have hli_pos : 0 < H.commonWeight i / ε := by linarith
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
          linarith only [hmul,
            show 5 * 10 ^ 10 * L ^ 2 * (H.commonWeight i / ε) ^ 2 *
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
            have h4L2 : L * (4 * L) ≤ (4 * L ^ 2) * paperLog ((n : ℝ) / (L * δ)) := by
              have hm := mul_le_mul_of_nonneg_left hpl_ge1 (show (0 : ℝ) ≤ 4 * L ^ 2 by positivity)
              linarith only [hm, show L * (4 * L) = 4 * L ^ 2 by ring]
            have hnn : 0 ≤ L ^ 4 * paperLog ((n : ℝ) / (L * δ)) :=
              mul_nonneg (pow_nonneg hL_pos.le 4) (paperLog_pos _).le
            linarith only [mul_le_mul_of_nonneg_left (show (4 * L ^ 2) * paperLog ((n : ℝ) / (L * δ)) + L * (4 * L) ≤
                8 * L ^ 2 * paperLog ((n : ℝ) / (L * δ)) by linarith only [h4L2])
                (show (0 : ℝ) ≤ 5 * 10 ^ 10 * L ^ 2 by positivity), hnn,
              show 5 * 10 ^ 10 * L ^ 2 * (8 * L ^ 2 * paperLog ((n : ℝ) / (L * δ))) =
                (4 * 10 ^ 11 : ℝ) * (L ^ 4 * paperLog ((n : ℝ) / (L * δ))) by ring,
              show 5 * (10 : ℝ) ^ 12 * L ^ 4 * paperLog ((n : ℝ) / (L * δ)) =
                (50 * 10 ^ 11 : ℝ) * (L ^ 4 * paperLog ((n : ℝ) / (L * δ))) by ring]
    have hR2_le : R2 ≤ 10 ^ 13 * L ^ 4 * paperLog ((n : ℝ) / (L * δ)) := by
      have hsq : Real.sqrt ((n : ℝ) * (2 * h)) ≤ 2 * L ^ 2 := by
        have heq : (n : ℝ) * (2 * h) = 2 * L ^ 4 := by dsimp [h]; field_simp [hn_pos.ne']
        rw [heq]
        calc Real.sqrt (2 * L ^ 4) ≤ Real.sqrt (4 * L ^ 4) := Real.sqrt_le_sqrt (by nlinarith only [pow_nonneg hL_pos.le 4])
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
            (by rw [div_le_div_iff₀ hδ0 (mul_pos hL_pos hδ0)]; nlinarith only [hLn, hδ0]))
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
      linarith only [hm3, hnn,
        show 4 * 10 ^ 11 * (2 * L ^ 2) * (2 * paperLog ((n : ℝ) / (L * δ))) * (4 * L ^ 2) =
          (64 * 10 ^ 11 : ℝ) * (L ^ 4 * paperLog ((n : ℝ) / (L * δ))) by ring,
        show (10 : ℝ) ^ 13 * L ^ 4 * paperLog ((n : ℝ) / (L * δ)) =
          (100 * 10 ^ 11 : ℝ) * (L ^ 4 * paperLog ((n : ℝ) / (L * δ))) by ring]
    have hR2_nn : 0 ≤ R2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _)) (paperLog_pos _).le)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    let Sfull : Table3Schedule H (ExcitationCandidate n isOcc) 2 :=
      Table3Schedule.schedBind Sstage1 S₂
    refine ⟨N₁ + N₂Max, Sfull, ?_, ?_, ?_⟩
    · rw [hs, Nat.cast_add]
      have hN1_le : (N₁ : ℝ) ≤ R1 := by
        dsimp only [N₁, R1]; rw [Nat.cast_sum]
        exact Finset.sum_le_sum fun i _ => pairsSelIndexCopies_real_le hn H hε hL hLn hδ0 hδ1 i
      have hfl2 : (N₂Max : ℝ) ≤ R2 := Nat.floor_le hR2_nn
      have hnn : 0 ≤ L ^ 4 * paperLog ((n : ℝ) / (L * δ)) :=
        mul_nonneg (pow_nonneg hL_pos.le 4) (paperLog_pos _).le
      linarith only [hN1_le, hfl2, hR1_le, hR2_le, hnn,
        show (10 : ℝ) ^ 15 * L ^ 2 * L ^ 2 * paperLog ((n : ℝ) / (L * δ)) =
          (1000 * 10 ^ 12 : ℝ) * (L ^ 4 * paperLog ((n : ℝ) / (L * δ))) by ring,
        show 5 * (10 : ℝ) ^ 12 * L ^ 4 * paperLog ((n : ℝ) / (L * δ)) +
            10 ^ 13 * L ^ 4 * paperLog ((n : ℝ) / (L * δ)) =
          (15 * 10 ^ 12 : ℝ) * (L ^ 4 * paperLog ((n : ℝ) / (L * δ))) by ring]
    · have hB1 := Table3Schedule.schedSeqFin_bounded
        (fun i => pairsSelIndexSched hn1 H i ε L δ)
        (fun i => pairsSelIndexCopies H i ε L δ)
        (2 * (2 * n) ^ 3 + 1)
        (fun i => 64 * (2 * n) ^ 3 * (pairsSelIndexCopies H i ε L δ + 1))
        (fun i => pairsSelIndexSched_bounded hn1 H i ε L δ)
      have hN2_le_max : ∀ out, N₂ out ≤ N₂Max := fun out => Nat.le_floor ((hN₂ out).trans (by
        split_ifs
        · exact hR2_nn
        · exact le_rfl))
      have hB2_uni : ∀ out, (S₂ out).Bounded N₂Max (2 * (2 * n) ^ 3 + 1) (256 * (2 * n) ^ 5 * (N₂Max + 1)) :=
        fun out => (hB₂ out).mono (hN2_le_max out) le_rfl
          (Nat.mul_le_mul_left _ (Nat.add_le_add_right (hN2_le_max out) 1))
      refine (Table3Schedule.schedBind_bounded hB1 hB2_uni).mono le_rfl (by simp) ?_
      have hsum1 : ∑ i : Fin (2 * n), 64 * (2 * n) ^ 3 * (pairsSelIndexCopies H i ε L δ + 1) =
          64 * (2 * n) ^ 3 * N₁ + 64 * (2 * n) ^ 4 := by
        simp_rw [mul_add, mul_one]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        have : 2 * n * (64 * (2 * n) ^ 3) = 64 * (2 * n) ^ 4 := by ring
        dsimp only [N₁]; rw [this]
      rw [hsum1]
      have h1n : 1 ≤ 2 * n := by omega
      have h1n3 : 1 ≤ (2 * n) ^ 3 := Nat.one_le_pow 3 (2 * n) (by omega)
      have h1n2 : 1 ≤ (2 * n) ^ 2 := Nat.one_le_pow 2 (2 * n) (by omega)
      have hA : 64 * (2 * n) ^ 3 * N₁ ≤ 512 * (2 * n) ^ 6 * N₁ := by
        calc 64 * (2 * n) ^ 3 * N₁ = 64 * 1 * (2 * n) ^ 3 * N₁ := by ring
          _ ≤ 512 * (2 * n) ^ 3 * (2 * n) ^ 3 * N₁ :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) h1n3))
          _ = 512 * (2 * n) ^ 6 * N₁ := by ring
      have hB_a : 64 * (2 * n) ^ 4 ≤ 256 * (2 * n) ^ 6 := by
        calc 64 * (2 * n) ^ 4 = 64 * 1 * (2 * n) ^ 4 := by ring
          _ ≤ 256 * (2 * n) ^ 2 * (2 * n) ^ 4 := Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) h1n2)
          _ = 256 * (2 * n) ^ 6 := by ring
      have hC_a : 256 * (2 * n) ^ 5 * N₂Max ≤ 512 * (2 * n) ^ 6 * N₂Max := by
        calc 256 * (2 * n) ^ 5 * N₂Max = 256 * 1 * (2 * n) ^ 5 * N₂Max := by ring
          _ ≤ 512 * (2 * n) * (2 * n) ^ 5 * N₂Max :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) h1n))
          _ = 512 * (2 * n) ^ 6 * N₂Max := by ring
      have hD_a : 256 * (2 * n) ^ 5 ≤ 256 * (2 * n) ^ 6 := by
        calc 256 * (2 * n) ^ 5 = 256 * 1 * (2 * n) ^ 5 := by ring
          _ ≤ 256 * (2 * n) * (2 * n) ^ 5 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1n)
          _ = 256 * (2 * n) ^ 6 := by ring
      have hr1 : 256 * (2 * n) ^ 5 * (N₂Max + 1) = 256 * (2 * n) ^ 5 * N₂Max + 256 * (2 * n) ^ 5 := by ring
      have hr2 : 512 * (2 * n) ^ 6 * (N₁ + N₂Max + 1) =
          512 * (2 * n) ^ 6 * N₁ + 512 * (2 * n) ^ 6 * N₂Max + 512 * (2 * n) ^ 6 := by ring
      omega
    · intro ρ
      rw [ge_iff_le]
      obtain ⟨copt, _, hcopt_max⟩ := Finset.exists_max_image (Finset.univ : Finset (ExcitationCandidate n isOcc))
        (fun c => |c.grad H ρ|) hne
      let badStage1 : (Fin (2 * n) → (Finset (Fin (2 * n)) → ℝ) × (Finset (Fin (2 * n)) → ℝ)) → Prop :=
        fun out => ¬ ∃ c' ∈ shortlistOf out, |copt.grad H ρ| ≤ |c'.grad H ρ| + ε / 2
      let badFinal : ExcitationCandidate n isOcc → Prop := fun x =>
        ¬ ∀ c : ExcitationCandidate n isOcc, |c.grad H ρ| ≤ |x.grad H ρ| + ε
      have hcompl : 1 - probEvent (Sfull.toIdeal.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => ∀ c : ExcitationCandidate n isOcc,
            |c.grad H ρ| ≤ |(AdaptiveBatchProtocol.transcriptOut t).grad H ρ| + ε) =
          probEvent (Sfull.toIdeal.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
            (fun t => badFinal (AdaptiveBatchProtocol.transcriptOut t)) :=
        (probEvent_compl _ _).symm
      suffices hfail : probEvent (Sfull.toIdeal.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => badFinal (AdaptiveBatchProtocol.transcriptOut t)) ≤ δ by linarith only [hcompl, hfail]
      have hEq : Sfull.toIdeal =
          protocolBind (protocolSeqFin fun i => (pairsSelIndexSched hn1 H i ε L δ).toIdeal)
            (fun out => (S₂ out).toIdeal) := by
        dsimp only [Sfull, Sstage1]
        rw [Table3Schedule.schedBind_toIdeal, Table3Schedule.schedSeqFin_toIdeal]
      rw [probEvent_protocol_eq hEq _ badFinal]
      have hS1_fail : probEvent (AdaptiveBatchProtocol.transcriptLaw
            (protocolSeqFin fun i => (pairsSelIndexSched hn1 H i ε L δ).toIdeal)
            (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => badStage1 (AdaptiveBatchProtocol.transcriptOut t)) ≤ δ / 2 := by
        convert pairsSelSched_stage1_fail_le hn H hε hL hLn hδ0 hδ1 ρ copt using 1
      have hS2_fail : ∀ out, ¬ badStage1 out →
          probEvent ((S₂ out).toIdeal.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
            (fun t => badFinal (AdaptiveBatchProtocol.transcriptOut t)) ≤ δ / 2 := by
        intro out hgood1
        dsimp only [badStage1] at hgood1
        push Not at hgood1
        rcases hgood1 with ⟨c', hc'_short, hc'_le⟩
        have hmono : probEvent ((S₂ out).toIdeal.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
            (fun t => badFinal (AdaptiveBatchProtocol.transcriptOut t)) ≤
            probEvent ((S₂ out).toIdeal.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
            (fun t => ¬ (AdaptiveBatchProtocol.transcriptOut t ∈ shortlistOf out ∧
              ∀ c ∈ shortlistOf out, |c.grad H ρ| ≤ |(AdaptiveBatchProtocol.transcriptOut t).grad H ρ| + ε / 2)) :=
          probEvent_mono _ fun t hbad hok => hbad fun c => by
            have h1 := hcopt_max c (Finset.mem_univ c)
            have h2 := hok.2 c' hc'_short
            linarith only [h1, hc'_le, h2]
        have hfail_all : probEvent ((S₂ out).toIdeal.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
            (fun t => ¬ (AdaptiveBatchProtocol.transcriptOut t ∈ shortlistOf out ∧
              ∀ c ∈ shortlistOf out, |c.grad H ρ| ≤ |(AdaptiveBatchProtocol.transcriptOut t).grad H ρ| + ε / 2)) ≤ δ / 2 := by
          rw [probEvent_compl]
          have := hprob₂ out ρ
          linarith
        exact hmono.trans hfail_all
      have hcomb := probEvent_protocolBind_le
        (protocolSeqFin fun i => (pairsSelIndexSched hn1 H i ε L δ).toIdeal)
        (fun out => (S₂ out).toIdeal) (AdaptiveBatchProtocol.iidSupply ρ)
        badStage1 badFinal (div_nonneg hδ0.le zero_le_two) hS1_fail hS2_fail
      linarith only [hcomb]

/-- **Compiled Table 3 Row 2 Dedicated Selection (`B = 2`):**
    Ancilla-free Clifford+T + Bell + dyadic-weight `CostedBatchProtocol` with
    `O(s^2 L^2 paperLog(n / (s * δ)))` copies (`s = min(n, L)`), peak width `≤ 2n`,
    `0` oracle calls, polynomial work `≤ 10^41 * X^11`, and Born-rule accuracy `≥ 1 - δ`
    for `ε`-optimal gate selection. -/
theorem row2SelectionCompiled {n : ℕ} (hn : 2 ≤ n) {isOcc : Fin n → Bool}
    (hne : (Finset.univ : Finset (ExcitationCandidate n isOcc)).Nonempty)
    (H : FermionicObjective n) (hlam : 0 < H.lambdaH)
    {ε δ : ℝ} (hε : 0 < ε) (hL : 1 ≤ H.lambdaH / ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let L := H.lambdaH / ε
    let s := min (n : ℝ) L
    let X : ℝ := (n : ℝ) + (Fintype.card H.ι : ℝ) + L + paperLog (1 / δ)
    ∃ P : CostedBatchProtocol (QubitVec n) (ExcitationCandidate n isOcc) 2,
      (∀ τ : P.Transcript, (P.transcriptCopies τ : ℝ) ≤ 2 * 10 ^ 15 * s ^ 2 * L ^ 2 * paperLog ((n : ℝ) / (s * δ))) ∧
      (∀ τ : P.Transcript, P.transcriptPeakQubits τ ≤ 2 * n) ∧
      (∀ τ : P.Transcript, P.transcriptOracleCalls τ = 0) ∧
      (∀ τ : P.Transcript, (P.transcriptWork τ : ℝ) ≤ 10 ^ 41 * X ^ 11) ∧
      ∀ ρ : MState (QubitVec n),
        1 - δ ≤ probEvent (P.toProtocol.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
          (fun τ => ∀ c : ExcitationCandidate n isOcc,
            |c.grad H ρ| ≤ |(AdaptiveBatchProtocol.transcriptOut τ).grad H ρ| + ε) := by
  intro L s X
  have hδ2_pos : 0 < δ / 2 := div_pos hδ0 zero_lt_two
  have hδ2_lt1 : δ / 2 < 1 := by linarith
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hs_ge1 : (1 : ℝ) ≤ s := le_min (by linarith) hL
  have hs_pos : 0 < s := by linarith
  obtain ⟨N, S, hN_raw, hB, hprob_ideal⟩ :=
    row2SelectionSched_exists hn hne H hlam hε hL hδ2_pos hδ2_lt1
  have hpl2 : paperLog ((n : ℝ) / (s * (δ / 2))) ≤ 2 * paperLog ((n : ℝ) / (s * δ)) := by
    have heq : (n : ℝ) / (s * (δ / 2)) = 2 * ((n : ℝ) / (s * δ)) := by field_simp [hs_pos.ne', hδ0.ne']
    rw [heq]; unfold paperLog
    refine max_le (by linarith [le_max_left 1 (Real.logb 2 ((n : ℝ) / (s * δ)))]) ?_
    rw [Real.logb_mul (by norm_num) (by positivity : (n : ℝ) / (s * δ) ≠ 0), Real.logb_self_eq_one (by norm_num)]
    linarith [le_max_right 1 (Real.logb 2 ((n : ℝ) / (s * δ))), le_max_left 1 (Real.logb 2 ((n : ℝ) / (s * δ)))]
  have hN_bd : (N : ℝ) ≤ 2 * 10 ^ 15 * s ^ 2 * L ^ 2 * paperLog ((n : ℝ) / (s * δ)) := by
    have hm := mul_le_mul_of_nonneg_left hpl2 (show (0 : ℝ) ≤ 10 ^ 15 * s ^ 2 * L ^ 2 by positivity)
    linarith only [hN_raw, hm]
  have hX_ge1 : (1 : ℝ) ≤ X := by
    have hpl := paperLog_ge_one (1 / δ)
    dsimp only [X]; linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card H.ι)]
  have hn_le_X : (n : ℝ) ≤ X := by
    dsimp only [X]; linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card H.ι), paperLog_pos (1 / δ)]
  have hL_le_X : L ≤ X := by
    dsimp only [X]; linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card H.ι), paperLog_pos (1 / δ)]
  have hpl_le_X : paperLog (1 / δ) ≤ X := by
    dsimp only [X]; linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card H.ι)]
  have hN_X5 : (N : ℝ) ≤ (6 * 10 ^ 15) * X ^ 5 := by
    have hs_le_n : s ≤ (n : ℝ) := min_le_left _ _
    have h1 : s ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ hs_pos.le (hs_le_n.trans hn_le_X) 2
    have h2 : L ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by linarith) hL_le_X 2
    have h12 : s ^ 2 * L ^ 2 ≤ X ^ 4 := by
      have := mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)
      linarith only [this, show X ^ 2 * X ^ 2 = X ^ 4 by ring]
    have hlog_le : paperLog ((n : ℝ) / (s * δ)) ≤ 3 * X := by
      have harg : (n : ℝ) / (s * δ) ≤ (n : ℝ) * (1 / δ) := by
        rw [mul_one_div]
        exact div_le_div_of_nonneg_left (by positivity) hδ0 (by nlinarith only [hs_ge1, hδ0])
      have hmono := paperLog_mono (by positivity) harg
      have hmul := paperLog_mul_le (by linarith : (1 : ℝ) ≤ (n : ℝ))
        (by rw [one_le_div hδ0]; exact hδ1.le : (1 : ℝ) ≤ 1 / δ)
      have hpn := paperLog_le_two_mul (by linarith : (1 : ℝ) ≤ (n : ℝ))
      linarith only [hmono, hmul, hpn, hn_le_X, hpl_le_X]
    have h123 : s ^ 2 * L ^ 2 * paperLog ((n : ℝ) / (s * δ)) ≤ 3 * X ^ 5 := by
      have := mul_le_mul h12 hlog_le (paperLog_pos _).le (pow_nonneg (by linarith) 4)
      linarith only [this, show X ^ 4 * (3 * X) = 3 * X ^ 5 by ring]
    have hm := mul_le_mul_of_nonneg_left h123 (by norm_num : (0 : ℝ) ≤ 2 * 10 ^ 15)
    linarith only [hN_bd, hm,
      show (2 * 10 ^ 15 : ℝ) * (s ^ 2 * L ^ 2 * paperLog ((n : ℝ) / (s * δ))) =
        2 * 10 ^ 15 * s ^ 2 * L ^ 2 * paperLog ((n : ℝ) / (s * δ)) by ring,
      show (2 * 10 ^ 15 : ℝ) * (3 * X ^ 5) = (6 * 10 ^ 15) * X ^ 5 by ring]
  let pBits := Table3Schedule.dyadicPrecisionBits n (Fintype.card H.ι) N δ
  let P := S.toCompiled pBits
  have hcs := S.compile_sound pBits hB
  have hPost_le : 512 * (2 * n) ^ 6 * (N + 1) ≤ 4096 * (2 * n) ^ 6 * (N + 1) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  refine ⟨P,
    fun τ => (by exact_mod_cast hcs.1 τ : (P.transcriptCopies τ : ℝ) ≤ (N : ℝ)).trans hN_bd,
    hcs.2.1,
    hcs.2.2.1,
    fun τ => ?_,
    fun ρ => ?_⟩
  · have hw := table3Schedule_compile_poly_work_sel hn H hL hδ0 hδ1 (by norm_num : (1 : ℝ) ≤ 6 * 10 ^ 15)
      S hB hN_X5 le_rfl hPost_le τ
    have hX11 : 0 ≤ X ^ 11 := pow_nonneg (by linarith) 11
    linarith only [hw, hX11,
      show (10 ^ 9 * (6 * 10 ^ 15 : ℝ) ^ 2) * X ^ 11 = (36 * 10 ^ 39 : ℝ) * X ^ 11 by ring,
      show (10 : ℝ) ^ 41 * X ^ 11 = (100 * 10 ^ 39 : ℝ) * X ^ 11 by ring]
  · let Egood : ExcitationCandidate n isOcc → Prop := fun out =>
      ∀ c : ExcitationCandidate n isOcc, |c.grad H ρ| ≤ |out.grad H ρ| + ε
    have htv := hcs.2.2.2.2 ρ Egood
    have hslack := Table3Schedule.dyadicPrecisionBits_slack_le n (Fintype.card H.ι) N hδ0
    have hdiff : |(probEvent (P.toProtocol.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
          (fun τ => Egood (AdaptiveBatchProtocol.transcriptOut τ))) -
        (probEvent (S.toIdeal.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
          (fun τ => Egood (AdaptiveBatchProtocol.transcriptOut τ)))| ≤ δ / 2 :=
      htv.trans hslack
    have hlow := (abs_sub_le_iff.mp hdiff).2
    have hid := hprob_ideal ρ
    linarith only [hlow, hid]

end Row2Selection

end WUP.FermionicPool
