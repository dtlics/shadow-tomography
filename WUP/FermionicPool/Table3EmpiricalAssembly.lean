import WUP.FermionicPool.Table3Empirical
import WUP.FermionicPool.Table3Row12FullList

namespace WUP.FermionicPool
open BigOperators Matrix WUP.Foundations
noncomputable section
set_option maxHeartbeats 1000000

variable {N n B : ℕ}

def indexRows (z : Fin (2*n) → Finset (Fin (2*n)) → EmpiricalScore N) : Rows12Scores N n :=
  fun T j => if h : j.val < T.val.card then
    z (T.val.orderEmbOfFin rfl ⟨j.val,h⟩) T.val else ⟨0,Nat.zero_le _,Fin.elim0⟩

lemma scoreEstimate_index (H : FermionicObjective n)
    (z : Fin (2*n) → Finset (Fin (2*n)) → EmpiricalScore N) (T : PreloadWord n) :
    scoreEstimate H false (indexRows z) T =
      ∑ i ∈ T.val, H.commonWeight i * (z i T.val).mean := by
  let f : Fin 4 → ℝ := fun j => scoreWeight H false T j * (indexRows z T j).mean
  let J := Finset.univ.filter (fun j : Fin 4 => j.val < T.val.card)
  have hsub : ∑ j ∈ J, f j = ∑ j, f j := by
    apply Finset.sum_subset (Finset.subset_univ J)
    intro j _ hj
    have h : ¬ j.val < T.val.card := fun hj' => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj'⟩)
    simp [f, scoreWeight, h]
  have ht : T.val.card ≤ 4 := by rcases T.property with h | h <;> omega
  let e := (T.val.orderIsoOfFin rfl).toEquiv
  have hs : (∑ j ∈ J, f j) = ∑ i : Fin T.val.card, H.commonWeight (e i).val * (z (e i).val T.val).mean := by
    symm
    apply Finset.sum_bij (fun i _ => (⟨i.val,lt_of_lt_of_le i.isLt ht⟩ : Fin 4))
    · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩
    · intro i _ j _ hij; exact Fin.ext (congrArg (@Fin.val 4) hij)
    · intro j hj
      exact ⟨⟨j.val,(Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _,rfl⟩
    · intro i _
      simp only [f, scoreWeight, indexRows, Bool.false_eq_true, ↓reduceIte, i.isLt, ↓reduceDIte]
      rfl
  refine hsub.symm.trans (hs.trans ?_)
  exact (Equiv.sum_comp e (fun i => H.commonWeight i.val * (z i.val T.val).mean)).trans
    (Finset.sum_attach T.val (fun i => H.commonWeight i * (z i T.val).mean))

def resizeRows {a b : ℕ} (h : a ≤ b) (v : Finset (Fin (2*n)) → EmpiricalScore a)
    (T : Finset (Fin (2*n))) : EmpiricalScore b :=
  ⟨(v T).count, (v T).le.trans h, (v T).pos⟩

def resizedSchedules {H : FermionicObjective n} (Ni : Fin (2*n) → ℕ)
    (Si : (i : Fin (2*n)) → Table3Schedule H (Finset (Fin (2*n)) → EmpiricalScore (2*Ni i)) B)
    (i : Fin (2*n)) :
    Table3Schedule H (Finset (Fin (2*n)) → EmpiricalScore (2*∑ i, Ni i)) B :=
  Table3Schedule.schedMap
    (resizeRows (Nat.mul_le_mul_left 2 (Finset.single_le_sum (f := Ni)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)))) 0 (Si i)

lemma resizedSchedules_bounded {H : FermionicObjective n} {M : ℕ} (Ni : Fin (2*n) → ℕ)
    (Si : (i : Fin (2*n)) → Table3Schedule H (Finset (Fin (2*n)) → EmpiricalScore (2*Ni i)) B)
    {post : Fin (2*n) → ℕ} (hb : ∀ i, (Si i).Bounded (Ni i) M (post i)) :
    ∀ i, (resizedSchedules Ni Si i).Bounded (Ni i) M (post i) := by
  intro i
  unfold resizedSchedules
  exact Table3Schedule.schedMap_bounded _ 0 (hb i)

lemma assembleEmpiricalSchedules_prob_ge (hn : 2 ≤ n) (H : FermionicObjective n)
    (hlam : 0 < H.lambdaH) {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ)
    (Ni : Fin (2*n) → ℕ)
    (Si : (i : Fin (2*n)) → Table3Schedule H (Finset (Fin (2*n)) → EmpiricalScore (2*Ni i)) B)
    (hprob_i : ∀ i : Fin (2 * n), ∀ ρ : MState (QubitVec n),
      probEvent ((Si i).toIdeal.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
        (fun t => ∀ T : Finset (Fin (2 * n)),
          (T ∈ singletonsAt n i ∨ ∃ e ∈ triplesAt n i, T = insert i e) →
          |((AdaptiveBatchProtocol.transcriptOut t) T).mean - H.componentZ ρ i T| ≤
            if 0 < H.commonWeight i then H.poolTol ε i else 0) ≥
        1 - H.poolFail δ i)
    (postCost : ℕ) (ρ : MState (QubitVec n)) :
    let Scomb := Table3Schedule.schedMap indexRows postCost
      (Table3Schedule.schedSeqFin (resizedSchedules Ni Si))
    probEvent (Scomb.toIdeal.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
      (fun t => ∀ T : PreloadWord n,
        |scoreEstimate H false (AdaptiveBatchProtocol.transcriptOut t) T -
          gradVal H.mat ρ (majoranaWordHerm n T.val)| ≤ ε / 2) ≥ 1 - δ := by
  intro Scomb
  let M := 2 * ∑ i, Ni i
  let Pi := fun i => (resizedSchedules Ni Si i).toIdeal
  let failI : Fin (2 * n) → (Finset (Fin (2 * n)) → EmpiricalScore M) → Prop := fun i est =>
    ¬ ∀ T : Finset (Fin (2 * n)),
      (T ∈ singletonsAt n i ∨ ∃ e ∈ triplesAt n i, T = insert i e) →
      |(est T).mean - H.componentZ ρ i T| ≤ if 0 < H.commonWeight i then H.poolTol ε i else 0
  have hfail : ∀ i, probEvent ((Pi i).transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
      (fun t => failI i (AdaptiveBatchProtocol.transcriptOut t)) ≤ H.poolFail δ i := by
    intro i
    unfold Pi resizedSchedules
    rw [probEvent_protocol_eq (Table3Schedule.schedMap_toIdeal _ _ _) _ (failI i),
      probEvent_protocolMap (E := failI i)]
    unfold failI
    rw [probEvent_compl]
    exact sub_le_comm.mp (hprob_i i ρ)
  have hu := (probEvent_seqFin_union_le (AdaptiveBatchProtocol.iidSupply ρ) Pi failI).trans
    ((Finset.sum_le_sum (fun i _ => hfail i)).trans (H.sum_poolFail_le (by omega) hδ0.le hlam))
  let E := fun s : Rows12Scores M n => ∀ T : PreloadWord n,
    |scoreEstimate H false s T - gradVal H.mat ρ (majoranaWordHerm n T.val)| ≤ ε / 2
  have he : Scomb.toIdeal = protocolMap indexRows (protocolSeqFin Pi) := by
    unfold Scomb Pi
    rw [Table3Schedule.schedMap_toIdeal, Table3Schedule.schedSeqFin_toIdeal]
  rw [ge_iff_le, probEvent_protocol_eq he _ E, probEvent_protocolMap (E := E)]
  refine (sub_le_sub_left hu 1).trans ?_
  rw [← probEvent_compl]
  refine probEvent_mono _ ?_
  intro t hgood
  push Not at hgood
  intro T'
  rcases T' with ⟨T, hTcard⟩
  rw [scoreEstimate_index]
  dsimp only
  rw [H.gradVal_eq_sum_commonIndex ρ T, ← Finset.sum_sub_distrib]
  have hrew : ∑ i ∈ T, (H.commonWeight i * ((AdaptiveBatchProtocol.transcriptOut t) i T).mean -
      H.commonWeight i * H.componentZ ρ i T) =
      ∑ i ∈ T, H.commonWeight i * (((AdaptiveBatchProtocol.transcriptOut t) i T).mean - H.componentZ ρ i T) :=
    Finset.sum_congr rfl fun _ _ => by ring
  rw [hrew]
  have hterm_le : ∀ i ∈ T,
      |H.commonWeight i * (((AdaptiveBatchProtocol.transcriptOut t) i T).mean - H.componentZ ρ i T)| ≤ ε / 8 := by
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
    have hgi : |((AdaptiveBatchProtocol.transcriptOut t) i T).mean - H.componentZ ρ i T| ≤
        if 0 < H.commonWeight i then H.poolTol ε i else 0 := by
      exact hgood i T hmem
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
  calc |∑ i ∈ T, H.commonWeight i * (((AdaptiveBatchProtocol.transcriptOut t) i T).mean - H.componentZ ρ i T)|
      ≤ ∑ i ∈ T, |H.commonWeight i * (((AdaptiveBatchProtocol.transcriptOut t) i T).mean - H.componentZ ρ i T)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ T, (ε / 8) := Finset.sum_le_sum hterm_le
    _ = (T.card : ℝ) * (ε / 8) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 4 * (ε / 8) := by nlinarith only [hTcard_le, hε]
    _ = ε / 2 := by ring

end
end WUP.FermionicPool
