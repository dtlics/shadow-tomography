import WUP.FermionicPool.Table3GreedyExplicit
import WUP.FermionicPool.Table3ScoreFusion
import WUP.FermionicPool.Table3ScoreSamples

/-! Row 2 with the actual sign observations retained at every leaf. Mapping each
score to its mean recovers the entire original schedule including post costs. -/

noncomputable section
namespace WUP.FermionicPool
open BigOperators Matrix WUP.Foundations Table3Schedule
open scoped ComplexOrder Kronecker RealInnerProductSpace Matrix.Norms.L2Operator

set_option maxHeartbeats 1200000


/- Reprove the conditional stage-two law of UpperFullList and Table3Row2Empirical
for the fixed-universe greedy scan. Sorting a different universe changes ties,
so equating its schedule with the existential maximum would be unsound. -/
lemma explicitTripleBound {n : ℕ} (hn : 1 ≤ n) (i : Fin (2*n))
    (E : Finset (Finset (Fin (2*n)))) (he : E ⊆ triplesAt n i)
    (w : Finset (Fin (2*n)) → ℝ) (hw : ∀ e ∈ E, 0 ≤ w e)
    (H : FermionicObjective n) (ρ : MState (QubitVec n)) :
    ∑ e ∈ E, w e * (H.componentZ ρ i (insert i e)) ^ 2 ≤
      6 * ∑ e ∈ pickHeavyExplicit hn (triplesAt n i) E w, w e := by
  rw [pickHeavyExplicit_weight_eq]
  refine le_trans ?_ ((lem_triple hn i (triplesAt n i) (fun e h => triplesAt_mem_iff.mp h)
    (fun _ => 1) (fun _ _ => Or.inl rfl) (fun e => if e ∈ E then w e else 0)
    (by intro e _; split <;> [exact hw e ‹_›; exact le_rfl])).2 H ρ)
  refine le_of_eq ?_
  symm
  refine (Finset.sum_subset he (fun e _ h => by simp [h])).symm.trans ?_
  exact Finset.sum_congr rfl fun e h => by simp [h]


/-- Stage-2 non-aborting measurement protocol for Bell-screened survivors (`Ssing`, `Strip`):
    measures each surviving singleton `sShots` times, then runs `Tcap` steps of the halving-weight
    greedy-matching schedule on `Strip` (1 shot per scheduled commuting group). -/
def explicitStage2 {n : ℕ} (hn1 : 1 ≤ n) (H : FermionicObjective n) (i : Fin (2 * n))
    (hi : 0 < H.commonWeight i)
    (Ssing Strip : Finset (Finset (Fin (2 * n)))) (hStrip : Strip ⊆ triplesAt n i)
    (sShots Tcap : ℕ) :
    AdaptiveBatchProtocol (QubitVec n) (Finset (Fin (2 * n)) → ℝ) 2 :=
  let pick := pickHeavyExplicit hn1 (triplesAt n i) Strip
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
            (halvingGroup_pickHeavyExplicit_comm hn1 i Strip hStrip s.val))))
  protocolBind Psing fun singEst =>
    protocolMap
      (fun tripEst T =>
        if hS : T ∈ Ssing then singEst (eSing.symm ⟨T, hS⟩)
        else if (T.erase i) ∈ Strip ∧ T = insert i (T.erase i) then tripEst (T.erase i)
        else 0)
      Ptrip

lemma explicitStage2_fail_singleton {n : ℕ} (hn1 : 1 ≤ n) (H : FermionicObjective n)
    (i : Fin (2 * n)) (hi : 0 < H.commonWeight i)
    (Ssing Strip : Finset (Finset (Fin (2 * n)))) (hStrip : Strip ⊆ triplesAt n i)
    {sShots Tcap : ℕ} (hsShots : 0 < sShots)
    (ρ : MState (QubitVec n)) {T : Finset (Fin (2 * n))} (hTS : T ∈ Ssing)
    {η : ℝ} (hη0 : 0 ≤ η) :
    probEvent (AdaptiveBatchProtocol.transcriptLaw
        (explicitStage2 hn1 H i hi Ssing Strip hStrip sShots Tcap)
        (AdaptiveBatchProtocol.iidSupply ρ))
      (fun t => η < |(AdaptiveBatchProtocol.transcriptOut t) T - H.componentZ ρ i T|) ≤
      2 * Real.exp (-(sShots : ℝ) * η ^ 2 / 2) := by
  unfold explicitStage2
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

lemma explicitStage2_fail_triple {n : ℕ} (hn1 : 1 ≤ n) (H : FermionicObjective n)
    (i : Fin (2 * n)) (hi : 0 < H.commonWeight i)
    (Ssing Strip : Finset (Finset (Fin (2 * n)))) (hStrip : Strip ⊆ triplesAt n i)
    {sShots Tcap : ℕ} (hsShots : 0 < sShots)
    (ρ : MState (QubitVec n)) {T : Finset (Fin (2 * n))} (hTS : T ∉ Ssing)
    (hTT : (T.erase i) ∈ Strip ∧ T = insert i (T.erase i))
    (hcov : sShots ≤ (Finset.univ.filter (fun s : Fin Tcap =>
      T.erase i ∈ halvingGroup (pickHeavyExplicit hn1 (triplesAt n i) Strip) s.val)).card)
    {η : ℝ} (hη0 : 0 ≤ η) :
    probEvent (AdaptiveBatchProtocol.transcriptLaw
        (explicitStage2 hn1 H i hi Ssing Strip hStrip sShots Tcap)
        (AdaptiveBatchProtocol.iidSupply ρ))
      (fun t => η < |(AdaptiveBatchProtocol.transcriptOut t) T - H.componentZ ρ i T|) ≤
      2 * Real.exp (-(sShots : ℝ) * η ^ 2 / 2) := by
  unfold explicitStage2
  dsimp only
  set pick := pickHeavyExplicit hn1 (triplesAt n i) Strip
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
      Fin (Fintype.card (H.ι × (Fin (halvingGroup (pickHeavyExplicit hn1 (triplesAt n i) Strip) s.val).card → Bool))) =>
      η < |(if e ∈ Strip then
          ((Finset.univ.filter (fun s : Fin Tcap => e ∈ halvingGroup (pickHeavyExplicit hn1 (triplesAt n i) Strip) s.val)).card : ℝ)⁻¹ *
            ∑ s ∈ Finset.univ.filter (fun s : Fin Tcap => e ∈ halvingGroup (pickHeavyExplicit hn1 (triplesAt n i) Strip) s.val),
            if hm : e ∈ halvingGroup (pickHeavyExplicit hn1 (triplesAt n i) Strip) s.val then
              shiftedGroupSample H i
                (fun r => insert i (((Fintype.equivFinOfCardEq
                  (Fintype.card_coe (halvingGroup (pickHeavyExplicit hn1 (triplesAt n i) Strip) s.val))).symm r).1))
                ((Fintype.equivFinOfCardEq (Fintype.card_coe (halvingGroup (pickHeavyExplicit hn1 (triplesAt n i) Strip) s.val))).symm.symm ⟨e, hm⟩)
                (outs s)
            else 0
        else 0) - H.componentZ ρ i T|)]
  let Lgrp (s : Fin Tcap) : Fin (halvingGroup (pickHeavyExplicit hn1 (triplesAt n i) Strip) s.val).card → Finset (Fin (2 * n)) :=
    fun r => insert i (((Fintype.equivFinOfCardEq
      (Fintype.card_coe (halvingGroup (pickHeavyExplicit hn1 (triplesAt n i) Strip) s.val))).symm r).1)
  have hmono : probEvent (probProdPi (fun s : Fin Tcap =>
        (shiftedGroupPOVM H i hi (Lgrp s) (halvingGroup_pickHeavyExplicit_comm hn1 i Strip hStrip s.val)).measure (ρ ⊗ᴹ^ 1)))
      (fun outs => η < |(if e ∈ Strip then
          (hits.card : ℝ)⁻¹ * ∑ s ∈ hits,
            if hm : e ∈ halvingGroup pick s.val then
              shiftedGroupSample H i (Lgrp s)
                ((Fintype.equivFinOfCardEq (Fintype.card_coe (halvingGroup pick s.val))).symm.symm ⟨e, hm⟩)
                (outs s)
            else 0
        else 0) - H.componentZ ρ i T|) ≤
      probEvent (probProdPi (fun s : Fin Tcap =>
        (shiftedGroupPOVM H i hi (Lgrp s) (halvingGroup_pickHeavyExplicit_comm hn1 i Strip hStrip s.val)).measure (ρ ⊗ᴹ^ 1)))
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
      (shiftedGroupPOVM H i hi (Lgrp s) (halvingGroup_pickHeavyExplicit_comm hn1 i Strip hStrip s.val)).measure (ρ ⊗ᴹ^ 1))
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

lemma explicitStage2_fail_omitted {n : ℕ} (hn1 : 1 ≤ n) (H : FermionicObjective n)
    (i : Fin (2 * n)) (hi : 0 < H.commonWeight i)
    (Ssing Strip : Finset (Finset (Fin (2 * n)))) (hStrip : Strip ⊆ triplesAt n i)
    (sShots Tcap : ℕ) (ρ : MState (QubitVec n)) {T : Finset (Fin (2 * n))}
    (hTS : T ∉ Ssing) (hTT : ¬ ((T.erase i) ∈ Strip ∧ T = insert i (T.erase i)))
    {η : ℝ} (hz_le : |H.componentZ ρ i T| ≤ η) :
    probEvent (AdaptiveBatchProtocol.transcriptLaw
        (explicitStage2 hn1 H i hi Ssing Strip hStrip sShots Tcap)
        (AdaptiveBatchProtocol.iidSupply ρ))
      (fun t => η < |(AdaptiveBatchProtocol.transcriptOut t) T - H.componentZ ρ i T|) = 0 := by
  unfold explicitStage2
  dsimp only
  rw [probEvent_protocolBind (E := fun est : Finset (Fin (2 * n)) → ℝ => η < |est T - H.componentZ ρ i T|)]
  refine (congrArg (probExpect _) (funext fun t₁ => ?_)).trans (probExpect_const _ 0)
  rw [probEvent_protocolMap (E := fun est : Finset (Fin (2 * n)) → ℝ => η < |est T - H.componentZ ρ i T|)]
  simp only [hTS, hTT, ↓reduceDIte, ↓reduceIte, zero_sub, abs_neg]
  have hf : ¬ (η < |H.componentZ ρ i T|) := not_lt.mpr hz_le
  simp [probEvent, hf]

def explicitStage2Sched {n : ℕ} (hn1 : 1 ≤ n) (H : FermionicObjective n) (i : Fin (2 * n))
    (hi : 0 < H.commonWeight i)
    (Ssing Strip : Finset (Finset (Fin (2 * n)))) (hStrip : Strip ⊆ triplesAt n i)
    (sShots Tcap : ℕ) :
    Table3Schedule H (Finset (Fin (2 * n)) → ℝ) 2 :=
  let pick := pickHeavyExplicit hn1 (triplesAt n i) Strip
  let eSing : Fin Ssing.card ≃ Ssing := (Fintype.equivFinOfCardEq (Fintype.card_coe Ssing)).symm
  let Psing : Table3Schedule H (Fin Ssing.card → ℝ) 2 :=
    Table3Schedule.schedLiftBatch (by omega : 1 ≤ 2)
      (Table3Schedule.schedSeqFin fun idx : Fin Ssing.card =>
        let T := (eSing idx).1
        let G1 : Fin 1 → Finset (Fin (2 * n)) := fun _ => T
        Table3Schedule.schedMap
          (fun outs => (sShots : ℝ)⁻¹ * ∑ t : Fin sShots, shiftedGroupSample H i G1 0 (outs t))
          (8 * (sShots + 1))
          (Table3Schedule.schedSeqGroupSteps H i hi (fun _ => 1) (fun _ => G1) (fun _ _ _ => rfl)))
  let grpFn (step : Fin Tcap) : Fin (halvingGroup pick step.val).card → Finset (Fin (2 * n)) :=
    fun r => insert i (((Fintype.equivFinOfCardEq
      (Fintype.card_coe (halvingGroup pick step.val))).symm r).1)
  let Ptrip : Table3Schedule H (Finset (Fin (2 * n)) → ℝ) 2 :=
    Table3Schedule.schedLiftBatch (by omega : 1 ≤ 2)
      (Table3Schedule.schedMap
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
        (8 * (2 * n) ^ 3 * (Tcap + 1))
        (Table3Schedule.schedSeqGroupSteps H i hi
          (fun s => (halvingGroup pick s.val).card) grpFn
          (fun s => halvingGroup_pickHeavyExplicit_comm hn1 i Strip hStrip s.val)))
  Table3Schedule.schedBind Psing fun singEst =>
    Table3Schedule.schedMap
      (fun tripEst T =>
        if hS : T ∈ Ssing then singEst (eSing.symm ⟨T, hS⟩)
        else if (T.erase i) ∈ Strip ∧ T = insert i (T.erase i) then tripEst (T.erase i)
        else 0)
      (8 * (2 * n) ^ 3) Ptrip

lemma explicitStage2Sched_toIdeal {n : ℕ} (hn1 : 1 ≤ n) (H : FermionicObjective n)
    (i : Fin (2 * n)) (hi : 0 < H.commonWeight i)
    (Ssing Strip : Finset (Finset (Fin (2 * n)))) (hStrip : Strip ⊆ triplesAt n i)
    (sShots Tcap : ℕ) :
    (explicitStage2Sched hn1 H i hi Ssing Strip hStrip sShots Tcap).toIdeal =
      explicitStage2 hn1 H i hi Ssing Strip hStrip sShots Tcap := by
  unfold explicitStage2Sched explicitStage2
  dsimp only
  rw [Table3Schedule.schedBind_toIdeal]
  congr 1
  · rw [Table3Schedule.schedLiftBatch_toIdeal, Table3Schedule.schedSeqFin_toIdeal]
    congr 2; funext idx
    rw [Table3Schedule.schedMap_toIdeal, Table3Schedule.schedSeqGroupSteps_toIdeal]
  · funext singEst
    rw [Table3Schedule.schedMap_toIdeal, Table3Schedule.schedLiftBatch_toIdeal,
      Table3Schedule.schedMap_toIdeal, Table3Schedule.schedSeqGroupSteps_toIdeal]

private lemma scores_sum_hits {α : Type} (s : Finset α) (f : ↥s → ℝ) (g : α → ℝ)
    (h : ∀ x, f x = g x.val) : ∑ x, f x = ∑ x ∈ s, g x := by
  rw [← Finset.sum_attach s g]
  exact Finset.sum_congr rfl fun x _ => h x

def pairsStage2Scores {n : ℕ} (hn1 : 1 ≤ n) (H : FermionicObjective n) (i : Fin (2 * n))
    (hi : 0 < H.commonWeight i)
    (Ssing Strip : Finset (Finset (Fin (2 * n)))) (hStrip : Strip ⊆ triplesAt n i)
    (sShots Tcap N : ℕ) (hs : sShots ≤ N) (ht : Tcap ≤ N) :
    Table3Schedule H (Finset (Fin (2 * n)) → EmpiricalScore (2 * N)) 2 :=
  let pick := pickHeavyExplicit hn1 (triplesAt n i) Strip
  let eSing : Fin Ssing.card ≃ Ssing := (Fintype.equivFinOfCardEq (Fintype.card_coe Ssing)).symm
  let Psing : Table3Schedule H (Fin Ssing.card → EmpiricalScore (2 * N)) 2 :=
    Table3Schedule.schedLiftBatch (by omega : 1 ≤ 2)
      (Table3Schedule.schedSeqFin fun idx : Fin Ssing.card =>
        let T := (eSing idx).1
        let G1 : Fin 1 → Finset (Fin (2 * n)) := fun _ => T
        Table3Schedule.schedMap
          (fun outs => shiftScore (α := Fin sShots) H i G1 0 outs (by simpa using hs))
          (8 * (sShots + 1))
          (Table3Schedule.schedSeqGroupSteps H i hi (fun _ => 1) (fun _ => G1) (fun _ _ _ => rfl)))
  let grpFn (step : Fin Tcap) : Fin (halvingGroup pick step.val).card → Finset (Fin (2 * n)) :=
    fun r => insert i (((Fintype.equivFinOfCardEq
      (Fintype.card_coe (halvingGroup pick step.val))).symm r).1)
  let Ptrip : Table3Schedule H (Finset (Fin (2 * n)) → EmpiricalScore (2 * N)) 2 :=
    Table3Schedule.schedLiftBatch (by omega : 1 ≤ 2)
      (Table3Schedule.schedMap
        (fun outcomes e =>
          if e ∈ Strip then
            let hits := Finset.univ.filter (fun s : Fin Tcap => e ∈ halvingGroup pick s.val)
            shiftScoreDep (α := ↥hits) H i
              (fun s => (halvingGroup pick s.val.val).card)
              (fun s => grpFn s.val)
              (fun s => (Fintype.equivFinOfCardEq (Fintype.card_coe
                (halvingGroup pick s.val.val))) ⟨e, (Finset.mem_filter.mp s.property).2⟩)
              (fun s => outcomes s.val)
              (by
                have hc : hits.card ≤ Tcap := by
                  simpa using (Finset.card_le_univ hits)
                simpa using hc.trans ht)
          else emptyScore)
        (8 * (2 * n) ^ 3 * (Tcap + 1))
        (Table3Schedule.schedSeqGroupSteps H i hi
          (fun s => (halvingGroup pick s.val).card) grpFn
          (fun s => halvingGroup_pickHeavyExplicit_comm hn1 i Strip hStrip s.val)))
  Table3Schedule.schedBind Psing fun singEst =>
    Table3Schedule.schedMap
      (fun tripEst T =>
        if hS : T ∈ Ssing then singEst (eSing.symm ⟨T, hS⟩)
        else if (T.erase i) ∈ Strip ∧ T = insert i (T.erase i) then tripEst (T.erase i)
        else emptyScore)
      (8 * (2 * n) ^ 3) Ptrip


private lemma schedMap_after_score {n b : ℕ} {H : FermionicObjective n} {A B C : Type}
    (f : B → C) (g : A → B) (p : ℕ) (S : Table3Schedule H A b) :
    schedMap f p (schedMap g 0 S) = schedMap (fun x => f (g x)) p S :=
  scoreBind_map g S (fun x => .halt (f x) p)

lemma pairsStage2Scores_exact {n : ℕ} (hn1 : 1 ≤ n) (H : FermionicObjective n) (i : Fin (2 * n))
    (hi : 0 < H.commonWeight i)
    (Ssing Strip : Finset (Finset (Fin (2 * n)))) (hStrip : Strip ⊆ triplesAt n i)
    (sShots Tcap N : ℕ) (hs : sShots ≤ N) (ht : Tcap ≤ N) :
    schedMap (fun est T => (est T).mean) 0 (pairsStage2Scores hn1 H i hi Ssing Strip hStrip sShots Tcap N hs ht) =
      explicitStage2Sched hn1 H i hi Ssing Strip hStrip sShots Tcap := by
  let pick := pickHeavyExplicit hn1 (triplesAt n i) Strip
  let eSing : Fin Ssing.card ≃ Ssing := (Fintype.equivFinOfCardEq (Fintype.card_coe Ssing)).symm
  let Psing : Table3Schedule H (Fin Ssing.card → EmpiricalScore (2 * N)) 2 :=
    Table3Schedule.schedLiftBatch (by omega : 1 ≤ 2)
      (Table3Schedule.schedSeqFin fun idx : Fin Ssing.card =>
        let T := (eSing idx).1
        let G1 : Fin 1 → Finset (Fin (2 * n)) := fun _ => T
        Table3Schedule.schedMap
          (fun outs => shiftScore (α := Fin sShots) H i G1 0 outs (by simpa using hs))
          (8 * (sShots + 1))
          (Table3Schedule.schedSeqGroupSteps H i hi (fun _ => 1) (fun _ => G1) (fun _ _ _ => rfl)))
  let grpFn (step : Fin Tcap) : Fin (halvingGroup pick step.val).card → Finset (Fin (2 * n)) :=
    fun r => insert i (((Fintype.equivFinOfCardEq
      (Fintype.card_coe (halvingGroup pick step.val))).symm r).1)
  let Ptrip : Table3Schedule H (Finset (Fin (2 * n)) → EmpiricalScore (2 * N)) 2 :=
    Table3Schedule.schedLiftBatch (by omega : 1 ≤ 2)
      (Table3Schedule.schedMap
        (fun outcomes e =>
          if e ∈ Strip then
            let hits := Finset.univ.filter (fun s : Fin Tcap => e ∈ halvingGroup pick s.val)
            shiftScoreDep (α := ↥hits) H i
              (fun s => (halvingGroup pick s.val.val).card)
              (fun s => grpFn s.val)
              (fun s => (Fintype.equivFinOfCardEq (Fintype.card_coe
                (halvingGroup pick s.val.val))) ⟨e, (Finset.mem_filter.mp s.property).2⟩)
              (fun s => outcomes s.val)
              (by
                have hc : hits.card ≤ Tcap := by
                  simpa using (Finset.card_le_univ hits)
                simpa using hc.trans ht)
          else emptyScore)
        (8 * (2 * n) ^ 3 * (Tcap + 1))
        (Table3Schedule.schedSeqGroupSteps H i hi
          (fun s => (halvingGroup pick s.val).card) grpFn
          (fun s => halvingGroup_pickHeavyExplicit_comm hn1 i Strip hStrip s.val)))
  let Rsing : Table3Schedule H (Fin Ssing.card → ℝ) 2 :=
    Table3Schedule.schedLiftBatch (by omega : 1 ≤ 2)
      (Table3Schedule.schedSeqFin fun idx : Fin Ssing.card =>
        let T := (eSing idx).1
        let G1 : Fin 1 → Finset (Fin (2 * n)) := fun _ => T
        Table3Schedule.schedMap
          (fun outs => (sShots : ℝ)⁻¹ * ∑ t : Fin sShots, shiftedGroupSample H i G1 0 (outs t))
          (8 * (sShots + 1))
          (Table3Schedule.schedSeqGroupSteps H i hi (fun _ => 1) (fun _ => G1) (fun _ _ _ => rfl)))
  let Rtrip : Table3Schedule H (Finset (Fin (2 * n)) → ℝ) 2 :=
    Table3Schedule.schedLiftBatch (by omega : 1 ≤ 2)
      (Table3Schedule.schedMap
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
        (8 * (2 * n) ^ 3 * (Tcap + 1))
        (Table3Schedule.schedSeqGroupSteps H i hi
          (fun s => (halvingGroup pick s.val).card) grpFn
          (fun s => halvingGroup_pickHeavyExplicit_comm hn1 i Strip hStrip s.val)))

  have hsing : schedMap (fun x j => (x j).mean) 0 Psing = Rsing := by
    dsimp only [Psing, Rsing]
    rw [scoreMap_lift, scoreMap_seqFin EmpiricalScore.mean]
    congr 2
    funext idx
    rw [scoreMap_map]
    simp only [shiftScore_mean, Fintype.card_fin]
  have htrip : schedMap (fun x j => (x j).mean) 0 Ptrip = Rtrip := by
    dsimp only [Ptrip, Rtrip]
    rw [scoreMap_lift, scoreMap_map]
    congr 2
    funext outcomes e
    by_cases he : e ∈ Strip
    · simp only [he, ite_true, shiftScoreDep_mean, Fintype.card_coe]
      congr 1
      refine scores_sum_hits _ _ _ fun s => ?_
      simp only [dite_eq_left (Finset.mem_filter.mp s.property).2, Equiv.symm_symm]
    · simp only [he, ite_false, emptyScore_mean]
  dsimp only [pairsStage2Scores, explicitStage2Sched]
  dsimp only [Rsing, Rtrip, Psing, Ptrip, eSing, grpFn, pick] at hsing htrip
  rw [scoreMap_bind, ← hsing, ← htrip, scoreBind_map]
  congr 1
  funext sing
  rw [scoreMap_map, schedMap_after_score]
  congr 1
  funext trip T
  dsimp only
  split_ifs <;> simp only [emptyScore_mean]

lemma stage2_fail_allSupps_empirical {n : ℕ} (hn1 : 1 ≤ n)
    (H : FermionicObjective n) (i : Fin (2 * n)) (hi : 0 < H.commonWeight i)
    (bEst : Finset (Fin (2 * n)) → ℝ) {η : ℝ} (hη0 : 0 < η)
    {sShots Tcap : ℕ} (hsShots : 0 < sShots) (ρ : MState (QubitVec n))
    (hbell_ok : ∀ T ∈ singletonsAt n i ∪ (triplesAt n i).image (insert i),
      |bEst T - (H.componentZ ρ i T) ^ 2| ≤ η ^ 2 / 4)
    (htrip_cov : ∀ e ∈ (triplesAt n i).filter (fun e => η ^ 2 / 2 < bEst (insert i e)),
      sShots ≤ (Finset.univ.filter (fun s : Fin Tcap =>
        e ∈ halvingGroup (pickHeavyExplicit hn1 (triplesAt n i)
          ((triplesAt n i).filter (fun e => η ^ 2 / 2 < bEst (insert i e)))) s.val)).card) :
    let allSupps := singletonsAt n i ∪ (triplesAt n i).image (insert i)
    let Ssing := (singletonsAt n i).filter (fun T => η ^ 2 / 2 < bEst T)
    let Strip := (triplesAt n i).filter (fun e => η ^ 2 / 2 < bEst (insert i e))
    probEvent (AdaptiveBatchProtocol.transcriptLaw
        (explicitStage2 hn1 H i hi Ssing Strip (Finset.filter_subset _ _) sShots Tcap)
        (AdaptiveBatchProtocol.iidSupply ρ))
      (fun t => ∃ T ∈ allSupps, η < |(AdaptiveBatchProtocol.transcriptOut t) T - H.componentZ ρ i T|) ≤
      (allSupps.card : ℝ) * (2 * Real.exp (-(sShots : ℝ) * η ^ 2 / 2)) := by
  intro allSupps Ssing Strip
  refine (probEvent_biUnion_le _ allSupps _).trans ?_
  have hper : ∀ T ∈ allSupps,
      probEvent (AdaptiveBatchProtocol.transcriptLaw
          (explicitStage2 hn1 H i hi Ssing Strip (Finset.filter_subset _ _) sShots Tcap)
          (AdaptiveBatchProtocol.iidSupply ρ))
        (fun t => η < |(AdaptiveBatchProtocol.transcriptOut t) T - H.componentZ ρ i T|) ≤
        2 * Real.exp (-(sShots : ℝ) * η ^ 2 / 2) := by
    intro T hT
    rcases Finset.mem_union.mp hT with hS | hImg
    · by_cases hsurv : T ∈ Ssing
      · exact explicitStage2_fail_singleton hn1 H i hi Ssing Strip (Finset.filter_subset _ _)
          hsShots ρ hsurv hη0.le
      · have hnot_big : ¬ (η ^ 2 / 2 < bEst T) := fun h => hsurv (Finset.mem_filter.mpr ⟨hS, h⟩)
        have hnot_trip : ¬ (T.erase i ∈ Strip ∧ T = insert i (T.erase i)) := by
          rintro ⟨he, _⟩
          rcases Finset.mem_image.mp hS with ⟨j, hj, rfl⟩
          have h1 : (({i, j} : Finset (Fin (2 * n))).erase i).card = 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_insert_self i _),
              Finset.card_pair (Finset.mem_erase.mp hj).1.symm]
          have h2 := (triplesAt_mem_iff.mp (Finset.mem_filter.mp he).1).1
          omega
        have hz_le : |H.componentZ ρ i T| ≤ η := by
          have h1 := abs_sub_le_iff.mp (hbell_ok T (Finset.mem_union_left _ hS))
          have hsq : |H.componentZ ρ i T| ^ 2 ≤ η ^ 2 := by rw [sq_abs]; linarith [not_lt.mp hnot_big]
          nlinarith [abs_nonneg (H.componentZ ρ i T)]
        rw [explicitStage2_fail_omitted hn1 H i hi Ssing Strip (Finset.filter_subset _ _)
          sShots Tcap ρ hsurv hnot_trip hz_le]
        exact mul_nonneg zero_le_two (Real.exp_pos _).le
    · rcases Finset.mem_image.mp hImg with ⟨e, heT, rfl⟩
      have hnotS : insert i e ∉ Ssing := by
        intro hmem
        rcases Finset.mem_image.mp (Finset.mem_filter.mp hmem).1 with ⟨j, hj, heq⟩
        have h1 : (insert i e).card = 4 := by
          rw [Finset.card_insert_of_notMem (triplesAt_mem_iff.mp heT).2, (triplesAt_mem_iff.mp heT).1]
        have h2 : ({i, j} : Finset (Fin (2 * n))).card = 2 :=
          Finset.card_pair (Finset.mem_erase.mp hj).1.symm
        rw [← heq] at h1; omega
      by_cases hsurv : e ∈ Strip
      · have her : (insert i e).erase i = e := Finset.erase_insert (triplesAt_mem_iff.mp heT).2
        have hTT : (insert i e).erase i ∈ Strip ∧ insert i e = insert i ((insert i e).erase i) :=
          ⟨by rw [her]; exact hsurv, by rw [her]⟩
        exact explicitStage2_fail_triple hn1 H i hi Ssing Strip (Finset.filter_subset _ _)
          hsShots ρ hnotS hTT (by rw [her]; exact htrip_cov e hsurv) hη0.le
      · have hnot_big : ¬ (η ^ 2 / 2 < bEst (insert i e)) := fun h => hsurv (Finset.mem_filter.mpr ⟨heT, h⟩)
        have hnot_trip : ¬ ((insert i e).erase i ∈ Strip ∧ insert i e = insert i ((insert i e).erase i)) := by
          rintro ⟨he, _⟩; rw [Finset.erase_insert (triplesAt_mem_iff.mp heT).2] at he; exact hsurv he
        have hz_le : |H.componentZ ρ i (insert i e)| ≤ η := by
          have h1 := abs_sub_le_iff.mp (hbell_ok (insert i e) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ heT)))
          have hsq : |H.componentZ ρ i (insert i e)| ^ 2 ≤ η ^ 2 := by rw [sq_abs]; linarith [not_lt.mp hnot_big]
          nlinarith [abs_nonneg (H.componentZ ρ i (insert i e))]
        rw [explicitStage2_fail_omitted hn1 H i hi Ssing Strip (Finset.filter_subset _ _)
          sShots Tcap ρ hnotS hnot_trip hz_le]
        exact mul_nonneg zero_le_two (Real.exp_pos _).le
  calc ∑ T ∈ allSupps, _ ≤ ∑ _T ∈ allSupps, (2 * Real.exp (-(sShots : ℝ) * η ^ 2 / 2)) := Finset.sum_le_sum hper
    _ = (allSupps.card : ℝ) * (2 * Real.exp (-(sShots : ℝ) * η ^ 2 / 2)) := by rw [Finset.sum_const, nsmul_eq_mul]


end WUP.FermionicPool
end

