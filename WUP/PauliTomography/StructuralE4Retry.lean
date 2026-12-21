import WUP.PauliTomography.StructuralE4Bridge
import WUP.PauliTomography.PairNoCap

set_option maxHeartbeats 5000000

/-!
# Proposition E.4 — deterministic PairNoCap retry and round
The retry tree carries rational Bell estimates, dyadic strength exponents and saved
verification circuits. The induction controls every transcript and couples the erased
output to the ideal tree. The final bound includes the initial Bell shots.
-/

noncomputable section

namespace WUP.PauliTomography

open BigOperators Matrix MeasureTheory Set WUP.Foundations WUP.InfoGain WUP.WeakMeasurement
  WUP.FeedbackInfo
open scoped ComplexOrder Kronecker HermitianMat RealInnerProductSpace Matrix.Norms.L2Operator
open WUP.GeneralTomography

private lemma pairMapCopies {d α β : Type} [Fintype d] [DecidableEq d] {B C : ℕ}
    (g : α → β) (P : AdaptiveBatchProtocol d α B)
    (h : ∀ τ : P.Transcript, AdaptiveBatchProtocol.transcriptCopies τ ≤ C)
    (τ : (protoMap g P).Transcript) : AdaptiveBatchProtocol.transcriptCopies τ ≤ C := by
  rw [protoMap_transcriptCopies]
  exact h _

private lemma pairBindCopies {d α β : Type} [Fintype d] [DecidableEq d] {B C₁ C₂ : ℕ}
    (P : AdaptiveBatchProtocol d α B) (f : α → AdaptiveBatchProtocol d β B)
    (h₁ : ∀ τ, AdaptiveBatchProtocol.transcriptCopies (P := P) τ ≤ C₁)
    (h₂ : ∀ (τ₁ : AdaptiveBatchProtocol.Transcript P)
        (τ₂ : AdaptiveBatchProtocol.Transcript (f (AdaptiveBatchProtocol.transcriptOut τ₁))),
        AdaptiveBatchProtocol.transcriptCopies τ₂ ≤ C₂)
    (τ : AdaptiveBatchProtocol.Transcript (protoBind P f)) :
    AdaptiveBatchProtocol.transcriptCopies τ ≤ C₁ + C₂ := by
  rw [protoBind_transcriptCopies]
  exact Nat.add_le_add (h₁ _) (h₂ _ _)

private lemma detPairTranscriptOut_of_eq {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    {P₁ P₂ : AdaptiveBatchProtocol d Out B} (h : P₁ = P₂)
    (Φ : Out → Prop) (h₂ : ∀ τ : P₂.Transcript, Φ (AdaptiveBatchProtocol.transcriptOut τ)) :
    ∀ τ : P₁.Transcript, Φ (AdaptiveBatchProtocol.transcriptOut τ) := by
  subst h; exact h₂

private lemma detPairTranscriptCopies_le_of_eq {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    {P₁ P₂ : AdaptiveBatchProtocol d Out B} (h : P₁ = P₂) (C : ℕ)
    (h₂ : ∀ τ : P₂.Transcript, AdaptiveBatchProtocol.transcriptCopies τ ≤ C) :
    ∀ τ : P₁.Transcript, AdaptiveBatchProtocol.transcriptCopies τ ≤ C := by
  subst h; exact h₂

lemma detPair_pauliV_le_mul_one {a : ℝ} (E : ℕ) (hE : 1 ≤ E) :
    pauliV a E ≤ E * pauliV a 1 := by
  unfold pauliV
  refine max_le (by
    have h1 : 1 ≤ max 1 (Nat.ceil (4096 * ((1 : ℕ) : ℝ) / ((pauliC1 * a) * a) ^ 2)) := le_max_left 1 _
    nlinarith) ?_
  have h1 : 4096 * (E : ℝ) / ((pauliC1 * a) * a) ^ 2 =
      (E : ℝ) * (4096 * ((1 : ℕ) : ℝ) / ((pauliC1 * a) * a) ^ 2) := by
    push_cast; ring
  rw [h1]
  refine Nat.ceil_le.mpr ?_
  have h2 : 4096 * ((1 : ℕ) : ℝ) / ((pauliC1 * a) * a) ^ 2 ≤
      (max 1 (Nat.ceil (4096 * ((1 : ℕ) : ℝ) / ((pauliC1 * a) * a) ^ 2)) : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
  push_cast at h2 ⊢
  exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg E)

private lemma pair_pauliS_ge_one {a : ℝ} (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8)
    (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ))) : 1 ≤ pauliS a := by
  have hR := (pairParams_bounds ha_pos ha_le ha_pow).2.1
  have hR1 : 1 ≤ pauliR a := by
    have : (1 : ℝ) ≤ (pauliR a : ℝ) := by
      rw [hR, one_le_div (sq_pos_of_pos ha_pos)]; nlinarith [ha_pos, ha_le]
    exact_mod_cast this
  unfold pauliS rotStep
  rw [div_one, Nat.ceil_natCast]
  omega

private lemma pauliStartStrength_antitone_m {H m₀ m_max : ℕ} {a : ℝ}
    (hH : 1 ≤ H) (hm₀ : 1 ≤ m₀) (hle : m₀ ≤ m_max) (ha : 0 < a) :
    pauliStartStrength H m_max a ≤ pauliStartStrength H m₀ a := by
  have hm_max : 1 ≤ m_max := le_trans hm₀ hle
  have hspec_max := pauliStartStrength_spec hH hm_max ha
  have hspec_0 := pauliStartStrength_spec hH hm₀ ha
  obtain ⟨e_max, he_max⟩ := hspec_max.2.2.2.1
  obtain ⟨e₀, he₀⟩ := hspec_0.2.2.2.1
  have hsqrt_le : Real.sqrt (m₀ : ℝ) ≤ Real.sqrt (m_max : ℝ) :=
    Real.sqrt_le_sqrt (Nat.cast_le.mpr hle)
  have hsqrt0_pos : 0 < Real.sqrt (m₀ : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm₀)
  have hdiv_le : 1 / Real.sqrt (m_max : ℝ) ≤ 1 / Real.sqrt (m₀ : ℝ) :=
    one_div_le_one_div_of_le hsqrt0_pos hsqrt_le
  have hmin_le : min (a * (2 : ℝ) ^ (-(H : ℤ))) (1 / Real.sqrt (m_max : ℝ)) ≤
      min (a * (2 : ℝ) ^ (-(H : ℤ))) (1 / Real.sqrt (m₀ : ℝ)) :=
    min_le_min_left _ hdiv_le
  have htarget_le : pauliC1 * min (a * (2 : ℝ) ^ (-(H : ℤ))) (1 / Real.sqrt (m_max : ℝ)) ≤
      pauliC1 * min (a * (2 : ℝ) ^ (-(H : ℤ))) (1 / Real.sqrt (m₀ : ℝ)) :=
    mul_le_mul_of_nonneg_left hmin_le pauliC1_pos.le
  have hlt : (2 : ℝ) ^ (-(e_max : ℤ)) < (2 : ℝ) ^ (1 - (e₀ : ℤ)) := by
    have h1 : (2 : ℝ) ^ (-(e_max : ℤ)) < 2 * (2 : ℝ) ^ (-(e₀ : ℤ)) := by
      rw [← he_max, ← he₀]; linarith [hspec_max.2.1, htarget_le, hspec_0.2.2.1]
    have h2 : 2 * (2 : ℝ) ^ (-(e₀ : ℤ)) = (2 : ℝ) ^ (1 - (e₀ : ℤ)) := by
      rw [show (1 : ℤ) - (e₀ : ℤ) = 1 + -(e₀ : ℤ) by ring, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
    linarith
  have hexp : -(e_max : ℤ) < 1 - (e₀ : ℤ) := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hlt
  rw [he_max, he₀]
  exact zpow_le_zpow_right₀ one_le_two (by omega)

lemma detPairScheduleStrength_bounds {H m₀ m_max : ℕ} {a : ℝ}
    (hH : 1 ≤ H) (hm₀ : 1 ≤ m₀) (hle : m₀ ≤ m_max) (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8) (idx : ℕ) :
    pauliStartStrength H m_max a ≤ pauliScheduleStrength H m₀ a idx ∧
    pauliScheduleStrength H m₀ a idx ≤ 1 := by
  have hspec := pauliStartStrength_spec hH hm₀ ha_pos
  have hanti := pauliStartStrength_antitone_m hH hm₀ hle ha_pos
  have hca_le1 : pauliC1 * a ≤ 1 := by unfold pauliC1; linarith only [ha_le]
  unfold pauliScheduleStrength
  split_ifs with hlt
  · constructor
    · have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ idx := one_le_pow₀ (by norm_num)
      nlinarith [hspec.1, hanti]
    · have h2 : (2 : ℝ) ^ idx ≤ (2 : ℝ) ^ H := pow_le_pow_right₀ (by norm_num) hlt.le
      have h1 : (2 : ℝ) ^ idx * pauliStartStrength H m₀ a ≤ (2 : ℝ) ^ H * pauliStartStrength H m₀ a :=
        mul_le_mul_of_nonneg_right h2 hspec.1.le
      linarith [h1, hspec.2.2.2.2.2, hca_le1]
  · constructor
    · have h2H : (1 : ℝ) ≤ (2 : ℝ) ^ H := one_le_pow₀ (by norm_num)
      nlinarith [hspec.1, hspec.2.2.2.2.2, hanti]
    · exact hca_le1

/-- Compiled classical state carried between quarters of the PairNoCap 4-quarter retry tree. -/
structure DetPairRetryState (n m₀ : ℕ) where
  active : Finset (Fin m₀)
  groups : List (Σ m_g : ℕ, DetPairVerifCircuit n m_g)
  assign : ∀ i : Fin m₀, i ∈ active → Σ gIdx : Fin groups.length, Fin (groups.get gIdx).1
  zPrev : Fin m₀ → RatPair

/-- Exact erasure to the ideal `PairRetryState n m₀`. -/
def DetPairRetryState.toIdeal {n m₀ : ℕ} (cst : DetPairRetryState n m₀) :
    PairRetryState n m₀ where
  active := cst.active
  groups := cst.groups.map fun g => ⟨g.1, g.2.toIdeal⟩
  assign := fun i hi =>
    let a := cst.assign i hi
    have hlen : a.1.val < (cst.groups.map fun g => (⟨g.1, g.2.toIdeal⟩ : Σ m_g : ℕ, PairVerifCircuit n m_g)).length := by
      rw [List.length_map]; exact a.1.isLt
    have hget : ((cst.groups.map fun g => (⟨g.1, g.2.toIdeal⟩ : Σ m_g : ℕ, PairVerifCircuit n m_g)).get ⟨a.1.val, hlen⟩).1 =
        (cst.groups.get a.1).1 := by
      rw [List.get_eq_getElem, List.getElem_map, List.get_eq_getElem]
    ⟨⟨a.1.val, hlen⟩, hget.symm ▸ a.2⟩
  zPrev := fun i => (cst.zPrev i).toReal

/-- Restrict a `DetPairRetryState` to a subset of active positions (keeping identical saved groups). -/
def DetPairRetryState.restrict {n m₀ : ℕ} (cst : DetPairRetryState n m₀)
    (S : Finset (Fin m₀)) (hS : S ⊆ cst.active) : DetPairRetryState n m₀ where
  active := S
  groups := cst.groups
  assign := fun i hi => cst.assign i (hS hi)
  zPrev := cst.zPrev

/-- Merge two disjoint-active `DetPairRetryState`s (forwarding first-try passes + retry passes). -/
def DetPairRetryState.merge {n m₀ : ℕ} (cst₁ cst₂ : DetPairRetryState n m₀) :
    DetPairRetryState n m₀ where
  active := cst₁.active ∪ cst₂.active
  groups := cst₁.groups ++ cst₂.groups
  assign := fun i hi =>
    if h1 : i ∈ cst₁.active then
      let a₁ := cst₁.assign i h1
      ⟨⟨a₁.1.val, by rw [List.length_append]; omega⟩, by
        have hget : (cst₁.groups ++ cst₂.groups).get ⟨a₁.1.val, by rw [List.length_append]; omega⟩ =
            cst₁.groups.get a₁.1 := List.getElem_append_left a₁.1.isLt
        exact hget ▸ a₁.2⟩
    else
      have h2 : i ∈ cst₂.active := (Finset.mem_union.mp hi).resolve_left h1
      let a₂ := cst₂.assign i h2
      ⟨⟨cst₁.groups.length + a₂.1.val, by rw [List.length_append]; omega⟩, by
        have hget : (cst₁.groups ++ cst₂.groups).get ⟨cst₁.groups.length + a₂.1.val, by rw [List.length_append]; omega⟩ =
            cst₂.groups.get a₂.1 := by simp [List.getElem_append_right]
        exact hget ▸ a₂.2⟩
  zPrev := fun i => if i ∈ cst₁.active then cst₁.zPrev i else cst₂.zPrev i

/-- Convert a well-formed `DetPairRetryState` into a `DetPairSavedBundle`. -/
def DetPairRetryState.toBundle {n m₀ : ℕ} (P_pos : Fin m₀ → PauliString n)
    (tExp : ℕ) (cst : DetPairRetryState n m₀)
    (hne : cst.active.Nonempty)
    (hu : ∀ g : Fin cst.groups.length, (cst.groups.get g).2.uExp = tExp)
    (hP_ok : ∀ i (hi : i ∈ cst.active),
      (cst.groups.get (cst.assign i hi).1).2.P_pos (cst.assign i hi).2 = P_pos i)
    (hinj : ∀ i₁ (h₁ : i₁ ∈ cst.active) i₂ (h₂ : i₂ ∈ cst.active)
      (hg : (cst.assign i₁ h₁).1 = (cst.assign i₂ h₂).1),
      hg ▸ (cst.assign i₁ h₁).2 = (cst.assign i₂ h₂).2 → i₁ = i₂) :
    DetPairSavedBundle n cst.active.card cst.groups.length :=
  let eA := cst.active.pauliActiveOrder
  { tExp := tExp
    P_pos := fun idx => P_pos (eA.symm idx).1
    mGrp := fun g => (cst.groups.get g).1
    circ := fun g => (cst.groups.get g).2
    grp := fun idx => (cst.assign (eA.symm idx).1 (eA.symm idx).2).1
    posInGrp := fun idx => (cst.assign (eA.symm idx).1 (eA.symm idx).2).2
    hP_eq := fun idx => hP_ok (eA.symm idx).1 (eA.symm idx).2
    ht_eq := hu
    hG_pos := by obtain ⟨i, hi⟩ := hne; have := (cst.assign i hi).1.isLt; omega
    hpos_inj := fun idx₁ idx₂ hg hpos => by
      have hi := hinj _ (eA.symm idx₁).2 _ (eA.symm idx₂).2 hg hpos
      exact eA.symm.injective (Subtype.ext hi) }

/-- Well-formedness invariant preserved by `detPairRetrySubProto`: every saved group has
    width `≤ m_max`, mixture size `≤ pauliS a`, linear verification-field `L¹` norm
    `≤ pairVerifFieldBound`, and every active position satisfies `p_pos i / 2 ≤ |zPrev i|`. -/
def DetPairRetryState.WF {n m₀ : ℕ}
    (p_pos : Fin m₀ → ℝ) (a : ℝ) (m_max : ℕ) (t_min u_max : ℝ)
    (cst : DetPairRetryState n m₀) : Prop :=
  (∀ g : Fin cst.groups.length, (cst.groups.get g).1 ≤ m_max) ∧
  (∀ g : Fin cst.groups.length, (cst.groups.get g).2.L_mix ≤ pauliS a) ∧
  (∀ g : Fin cst.groups.length, ∀ l : Fin (cst.groups.get g).2.L_mix,
    ∑ i : Fin (cst.groups.get g).1, |((cst.groups.get g).2.cF l i).toReal| ≤
      pairVerifFieldBound a m_max t_min u_max) ∧
  (∀ i ∈ cst.active, p_pos i / 2 ≤ |(cst.zPrev i).toReal|)

private lemma DetPairRetryState.WF_empty {n m₀ : ℕ}
    (p_pos : Fin m₀ → ℝ) (a : ℝ) (m_max : ℕ) (t_min u_max : ℝ) (z : Fin m₀ → RatPair) :
    DetPairRetryState.WF p_pos a m_max t_min u_max
      ({ active := ∅, groups := [], assign := fun _ h => False.elim (Finset.notMem_empty _ h), zPrev := z } :
        DetPairRetryState n m₀) :=
  ⟨fun g => Fin.elim0 g, fun g => Fin.elim0 g, fun g => Fin.elim0 g,
   fun _ h => False.elim (Finset.notMem_empty _ h)⟩

private lemma DetPairRetryState.WF_restrict {n m₀ : ℕ}
    {p_pos : Fin m₀ → ℝ} {a : ℝ} {m_max : ℕ} {t_min u_max : ℝ}
    {cst : DetPairRetryState n m₀} (h : cst.WF p_pos a m_max t_min u_max)
    (S : Finset (Fin m₀)) (hS : S ⊆ cst.active) :
    (cst.restrict S hS).WF p_pos a m_max t_min u_max :=
  ⟨h.1, h.2.1, h.2.2.1, fun i hi => h.2.2.2 i (hS hi)⟩

private lemma DetPairRetryState.WF_merge {n m₀ : ℕ}
    {p_pos : Fin m₀ → ℝ} {a : ℝ} {m_max : ℕ} {t_min u_max : ℝ}
    {cst₁ cst₂ : DetPairRetryState n m₀}
    (h₁ : cst₁.WF p_pos a m_max t_min u_max) (h₂ : cst₂.WF p_pos a m_max t_min u_max) :
    (cst₁.merge cst₂).WF p_pos a m_max t_min u_max := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g
    have hgis : g.val < (cst₁.groups ++ cst₂.groups).length := g.isLt
    change ((cst₁.groups ++ cst₂.groups)[g.val]'hgis).1 ≤ m_max
    by_cases hlt : g.val < cst₁.groups.length
    · rw [List.getElem_append_left hlt]; exact h₁.1 ⟨g.val, hlt⟩
    · have hge : cst₁.groups.length ≤ g.val := Nat.le_of_not_lt hlt
      rw [List.getElem_append_right hge]
      exact h₂.1 ⟨g.val - cst₁.groups.length, by rw [List.length_append] at hgis; omega⟩
  · intro g
    have hgis : g.val < (cst₁.groups ++ cst₂.groups).length := g.isLt
    change ((cst₁.groups ++ cst₂.groups)[g.val]'hgis).2.L_mix ≤ pauliS a
    by_cases hlt : g.val < cst₁.groups.length
    · rw [List.getElem_append_left hlt]; exact h₁.2.1 ⟨g.val, hlt⟩
    · have hge : cst₁.groups.length ≤ g.val := Nat.le_of_not_lt hlt
      rw [List.getElem_append_right hge]
      exact h₂.2.1 ⟨g.val - cst₁.groups.length, by rw [List.length_append] at hgis; omega⟩
  · intro g l
    have hgis : g.val < (cst₁.groups ++ cst₂.groups).length := g.isLt
    by_cases hlt : g.val < cst₁.groups.length
    · have hget : (cst₁.merge cst₂).groups.get g = cst₁.groups.get ⟨g.val, hlt⟩ := by
        change (cst₁.groups ++ cst₂.groups)[g.val]'hgis = cst₁.groups[g.val]'hlt
        exact List.getElem_append_left hlt
      have hcast : ∀ (x y : Σ m_g : ℕ, DetPairVerifCircuit n m_g) (hxy : x = y)
          (l' : Fin x.2.L_mix),
          (∀ l₀ : Fin y.2.L_mix, ∑ i : Fin y.1, |(y.2.cF l₀ i).toReal| ≤ pairVerifFieldBound a m_max t_min u_max) →
          ∑ i : Fin x.1, |(x.2.cF l' i).toReal| ≤ pairVerifFieldBound a m_max t_min u_max := by
        intro x y hxy l' hy; subst hxy; exact hy l'
      exact hcast _ _ hget l (h₁.2.2.1 ⟨g.val, hlt⟩)
    · have hge : cst₁.groups.length ≤ g.val := Nat.le_of_not_lt hlt
      have hidx : g.val - cst₁.groups.length < cst₂.groups.length := by
        rw [List.length_append] at hgis; omega
      have hget : (cst₁.merge cst₂).groups.get g = cst₂.groups.get ⟨g.val - cst₁.groups.length, hidx⟩ := by
        change (cst₁.groups ++ cst₂.groups)[g.val]'hgis = cst₂.groups[g.val - cst₁.groups.length]'hidx
        exact List.getElem_append_right hge
      have hcast : ∀ (x y : Σ m_g : ℕ, DetPairVerifCircuit n m_g) (hxy : x = y)
          (l' : Fin x.2.L_mix),
          (∀ l₀ : Fin y.2.L_mix, ∑ i : Fin y.1, |(y.2.cF l₀ i).toReal| ≤ pairVerifFieldBound a m_max t_min u_max) →
          ∑ i : Fin x.1, |(x.2.cF l' i).toReal| ≤ pairVerifFieldBound a m_max t_min u_max := by
        intro x y hxy l' hy; subst hxy; exact hy l'
      exact hcast _ _ hget l (h₂.2.2.1 ⟨g.val - cst₁.groups.length, hidx⟩)
  · intro i hi
    change p_pos i / 2 ≤ |(if i ∈ cst₁.active then cst₁.zPrev i else cst₂.zPrev i).toReal|
    by_cases h1 : i ∈ cst₁.active
    · rw [ite_eq_left h1]; exact h₁.2.2.2 i h1
    · rw [ite_eq_right h1]; exact h₂.2.2.2 i ((Finset.mem_union.mp hi).resolve_left h1)

private lemma pairRetryState_ext_eq {n m₀ : ℕ} {st₁ st₂ : PairRetryState n m₀}
    (hact : st₁.active = st₂.active) (hgrp : st₁.groups = st₂.groups)
    (hassign : ∀ i (h₁ : i ∈ st₁.active) (h₂ : i ∈ st₂.active),
      (st₁.assign i h₁).1.val = (st₂.assign i h₂).1.val ∧
      HEq (st₁.assign i h₁).2 (st₂.assign i h₂).2)
    (hz : st₁.zPrev = st₂.zPrev) : st₁ = st₂ := by
  cases st₁ with
  | mk a₁ g₁ as₁ z₁ =>
    cases st₂ with
    | mk a₂ g₂ as₂ z₂ =>
      dsimp only at hact hgrp hassign hz
      subst hact; subst hgrp; subst hz
      congr 1; funext i hi
      obtain ⟨hv, h2⟩ := hassign i hi hi
      cases h1 : as₁ i hi with
      | mk idx₁ pos₁ =>
        cases h2' : as₂ i hi with
        | mk idx₂ pos₂ =>
          rw [h1, h2'] at hv h2
          have hg : idx₁ = idx₂ := Fin.ext hv
          subst hg
          exact Sigma.ext rfl (heq_iff_eq.mpr (eq_of_heq h2))

private lemma DetPairRetryState.restrict_toIdeal {n m₀ : ℕ}
    (cst : DetPairRetryState n m₀) (S : Finset (Fin m₀)) (hS : S ⊆ cst.active) :
    (cst.restrict S hS).toIdeal = cst.toIdeal.restrict S hS := by
  refine pairRetryState_ext_eq rfl rfl (fun i hi _ => ⟨rfl, HEq.rfl⟩) rfl

private lemma fin_heq_of_eq_rec {G : ℕ} {f : Fin G → ℕ} {g₁ g₂ : Fin G}
    (hg : g₁ = g₂) {x₁ : Fin (f g₁)} {x₂ : Fin (f g₂)} (h : hg ▸ x₁ = x₂) : HEq x₁ x₂ := by
  subst hg; exact heq_iff_eq.mpr h

private lemma fin_eq_rec_of_heq {G : ℕ} {f : Fin G → ℕ} {g₁ g₂ : Fin G}
    (hg : g₁ = g₂) {x₁ : Fin (f g₁)} {x₂ : Fin (f g₂)} (h : HEq x₁ x₂) : hg ▸ x₁ = x₂ := by
  subst hg; exact eq_of_heq h

private lemma heq_dite_pos {p : Prop} [Decidable p] {α : Type*} {β : α → Type*}
    (hp : p) (a : p → Sigma β) (b : ¬ p → Sigma β) :
    HEq (dite p a b).2 (a hp).2 := by
  have h : ∀ (x y : Sigma β), x = y → HEq x.2 y.2 := fun x y hxy => by subst hxy; rfl
  exact h _ _ (dite_eq_left hp)

private lemma heq_dite_neg {p : Prop} [Decidable p] {α : Type*} {β : α → Type*}
    (hp : ¬ p) (a : p → Sigma β) (b : ¬ p → Sigma β) :
    HEq (dite p a b).2 (b hp).2 := by
  have h : ∀ (x y : Sigma β), x = y → HEq x.2 y.2 := fun x y hxy => by subst hxy; rfl
  exact h _ _ (dite_eq_right hp)

private lemma cast_sigma_fin_heq {F : ℕ → Type*} {x y : Σ m, F m} (h : x = y) (z : Fin y.1) :
    HEq (h ▸ z) z := by
  subst h; rfl

private lemma DetPairRetryState.merge_toIdeal {n m₀ : ℕ}
    (cst₁ cst₂ : DetPairRetryState n m₀) :
    (cst₁.merge cst₂).toIdeal = cst₁.toIdeal.merge cst₂.toIdeal := by
  refine pairRetryState_ext_eq rfl List.map_append (fun i h₁ h₂ => ?_) (by
    funext i; dsimp only [DetPairRetryState.toIdeal, DetPairRetryState.merge, PairRetryState.merge]
    split <;> rfl)
  constructor
  · dsimp only [DetPairRetryState.merge, DetPairRetryState.toIdeal, PairRetryState.merge]
    by_cases ha : i ∈ cst₁.active
    · simp only [ha, ↓reduceDIte]
    · simp only [ha, ↓reduceDIte, List.length_map]
  · by_cases ha : i ∈ cst₁.active
    · have hL : HEq (((cst₁.merge cst₂).toIdeal.assign i h₁).2) (cst₁.assign i ha).2 := by
        dsimp only [DetPairRetryState.toIdeal, DetPairRetryState.merge]
        refine (eqRec_heq _ _).trans ?_
        refine (heq_dite_pos ha _ _).trans ?_
        dsimp only
        have hget : (cst₁.groups ++ cst₂.groups).get
            ⟨(cst₁.assign i ha).1.val, by rw [List.length_append]; omega⟩ =
            cst₁.groups.get (cst₁.assign i ha).1 := List.getElem_append_left (cst₁.assign i ha).1.isLt
        exact cast_sigma_fin_heq hget _
      have hR : HEq (((cst₁.toIdeal.merge cst₂.toIdeal).assign i h₂).2) (cst₁.assign i ha).2 := by
        dsimp only [DetPairRetryState.toIdeal, PairRetryState.merge]
        refine (heq_dite_pos ha _ _).trans ?_
        dsimp only
        have hget : (cst₁.toIdeal.groups ++ cst₂.toIdeal.groups).get
            ⟨(cst₁.toIdeal.assign i ha).1.val, by rw [List.length_append]; omega⟩ =
            cst₁.toIdeal.groups.get (cst₁.toIdeal.assign i ha).1 :=
          List.getElem_append_left (cst₁.toIdeal.assign i ha).1.isLt
        refine (cast_sigma_fin_heq hget _).trans ?_
        exact eqRec_heq _ _
      exact hL.trans hR.symm
    · have hb : i ∈ cst₂.active := (Finset.mem_union.mp h₁).resolve_left ha
      have hL : HEq (((cst₁.merge cst₂).toIdeal.assign i h₁).2) (cst₂.assign i hb).2 := by
        dsimp only [DetPairRetryState.toIdeal, DetPairRetryState.merge]
        refine (eqRec_heq _ _).trans ?_
        refine (heq_dite_neg ha _ _).trans ?_
        dsimp only
        have hget : (cst₁.groups ++ cst₂.groups).get
            ⟨cst₁.groups.length + (cst₂.assign i hb).1.val, by rw [List.length_append]; omega⟩ =
            cst₂.groups.get (cst₂.assign i hb).1 := by simp [List.getElem_append_right]
        exact cast_sigma_fin_heq hget _
      have hR : HEq (((cst₁.toIdeal.merge cst₂.toIdeal).assign i h₂).2) (cst₂.assign i hb).2 := by
        dsimp only [DetPairRetryState.toIdeal, PairRetryState.merge]
        refine (heq_dite_neg ha _ _).trans ?_
        dsimp only
        have hget : (cst₁.toIdeal.groups ++ cst₂.toIdeal.groups).get
            ⟨cst₁.toIdeal.groups.length + (cst₂.toIdeal.assign i hb).1.val, by rw [List.length_append]; omega⟩ =
            cst₂.toIdeal.groups.get (cst₂.toIdeal.assign i hb).1 := by simp [List.getElem_append_right]
        refine (cast_sigma_fin_heq hget _).trans ?_
        exact eqRec_heq _ _
      exact hL.trans hR.symm

private lemma pairTransitionProto_bundle_congr {n m G₁ G₂ : ℕ}
    (a u : ℝ) (hu : 0 < u) (E : ℕ) (isFinal : Bool)
    (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8) (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (b₁ : PairSavedBundle n m G₁) (b₂ : PairSavedBundle n m G₂)
    (hG : G₁ = G₂) (ht : b₁.t = b₂.t) (hP : b₁.P_pos = b₂.P_pos)
    (hmGrp : ∀ g : Fin G₁, b₁.mGrp g = b₂.mGrp (Fin.cast hG g))
    (hcirc : ∀ g : Fin G₁, HEq (b₁.circ g) (b₂.circ (Fin.cast hG g)))
    (hgrp : ∀ i : Fin m, (b₁.grp i).val = (b₂.grp i).val)
    (hpos : ∀ i : Fin m, HEq (b₁.posInGrp i) (b₂.posInGrp i))
    (p_pos z_prev : Fin m → ℝ) :
    pairTransitionProto a u hu E isFinal ha_pos ha_le ha_pow b₁ p_pos z_prev =
      pairTransitionProto a u hu E isFinal ha_pos ha_le ha_pow b₂ p_pos z_prev := by
  subst hG
  have hb : b₁ = b₂ := by
    cases b₁ with
    | mk t₁ ht₁ P₁ m₁ c₁ g₁ p₁ _ _ _ _ =>
      cases b₂ with
      | mk t₂ ht₂ P₂ m₂ c₂ g₂ p₂ _ _ _ _ =>
        dsimp only at ht hP hmGrp hcirc hgrp hpos
        subst ht; subst hP
        have hm : m₁ = m₂ := funext fun g => hmGrp g
        subst hm
        have hc : c₁ = c₂ := funext fun g => eq_of_heq (hcirc g)
        subst hc
        have hg : g₁ = g₂ := funext fun i => Fin.ext (hgrp i)
        subst hg
        have hp : p₁ = p₂ := funext fun i => eq_of_heq (hpos i)
        subst hp
        rfl
  rw [hb]

/-- Outcome of a compiled scale-`2^r` PairNoCap retry-tree call. -/
structure DetPairRetryOut (n m₀ : ℕ) where
  passedState : DetPairRetryState n m₀
  missed : Finset (Fin m₀)
  voteSign : Fin m₀ → Option Bool

/-- Exact erasure to the ideal `PairRetryOut n m₀`. -/
def DetPairRetryOut.toIdeal {n m₀ : ℕ} (out : DetPairRetryOut n m₀) :
    PairRetryOut n m₀ where
  passedState := out.passedState.toIdeal
  missed := out.missed
  voteSign := out.voteSign

/-- Retry the missed positions once and merge both sets of passes. -/
noncomputable def detPairRetryQuarter {n m₀ : ℕ}
    (sub : ℕ → Bool → ℕ → DetPairRetryState n m₀ →
      AdaptiveBatchProtocol (QubitVec n) (DetPairRetryOut n m₀) 2)
    (qIdx : ℕ) (qFin : Bool) (qE : ℕ) (curSt : DetPairRetryState n m₀) :
    AdaptiveBatchProtocol (QubitVec n) (DetPairRetryOut n m₀) 2 :=
  if curSt.active.Nonempty then
    protoBind (sub qIdx qFin qE curSt) fun out₁ =>
      let missSt : DetPairRetryState n m₀ :=
        if hsub : out₁.missed ⊆ curSt.active then curSt.restrict out₁.missed hsub
        else ⟨∅, [], fun _ h => False.elim (Finset.notMem_empty _ h), curSt.zPrev⟩
      protoMap (fun out₂ : DetPairRetryOut n m₀ =>
        { passedState := out₁.passedState.merge out₂.passedState
          missed := out₂.missed
          voteSign := fun i => match out₁.voteSign i with
            | some v => some v
            | none => out₂.voteSign i })
        (sub qIdx qFin qE missSt)
  else
    .halt { passedState := ⟨∅, [], fun _ h => False.elim (Finset.notMem_empty _ h), curSt.zPrev⟩,
            missed := ∅, voteSign := fun _ => none }

lemma detPairRetryQuarter_pos {n m₀ : ℕ}
    (sub : ℕ → Bool → ℕ → DetPairRetryState n m₀ →
      AdaptiveBatchProtocol (QubitVec n) (DetPairRetryOut n m₀) 2)
    (qIdx : ℕ) (qFin : Bool) (qE : ℕ) (curSt : DetPairRetryState n m₀)
    (hne : curSt.active.Nonempty) :
    detPairRetryQuarter sub qIdx qFin qE curSt =
      protoBind (sub qIdx qFin qE curSt) (fun out₁ =>
        protoMap (fun out₂ : DetPairRetryOut n m₀ =>
          { passedState := out₁.passedState.merge out₂.passedState
            missed := out₂.missed
            voteSign := fun i => match out₁.voteSign i with
              | some v => some v
              | none => out₂.voteSign i })
          (sub qIdx qFin qE
            (if hsub : out₁.missed ⊆ curSt.active then curSt.restrict out₁.missed hsub
             else ⟨∅, [], fun _ h => False.elim (Finset.notMem_empty _ h), curSt.zPrev⟩))) := by
  unfold detPairRetryQuarter; exact ite_eq_left hne

lemma detPairRetryQuarter_neg {n m₀ : ℕ}
    (sub : ℕ → Bool → ℕ → DetPairRetryState n m₀ →
      AdaptiveBatchProtocol (QubitVec n) (DetPairRetryOut n m₀) 2)
    (qIdx : ℕ) (qFin : Bool) (qE : ℕ) (curSt : DetPairRetryState n m₀)
    (hne : ¬ curSt.active.Nonempty) :
    detPairRetryQuarter sub qIdx qFin qE curSt =
      .halt { passedState := ⟨∅, [], fun _ h => False.elim (Finset.notMem_empty _ h), curSt.zPrev⟩,
              missed := ∅, voteSign := fun _ => none } := by
  unfold detPairRetryQuarter; exact ite_eq_right hne

/-- Deterministic PairNoCap retry tree with four recursive quarters. -/
noncomputable def detPairRetrySubProto (synth : UniformFiniteSynth1)
    {n m₀ : ℕ} (P_pos : Fin m₀ → PauliString n)
    (R aExp : ℕ) (ha_le : (2 : ℝ) ^ (-(aExp : ℤ)) ≤ 1 / 8)
    (hm₀ : 1 ≤ m₀) (p_pos_rat : Fin m₀ → RatPair)
    (R_trot p_sk p_bits : ℕ) :
    (r : ℕ) → (idx : ℕ) → (isFinal : Bool) → (E_end : ℕ) →
      DetPairRetryState n m₀ →
      AdaptiveBatchProtocol (QubitVec n) (DetPairRetryOut n m₀) 2
  | 0, idx, isFinal, E_end, cst =>
      if hne : cst.active.Nonempty then
        let H := (2 ^ R) ^ 2
        let t_cur := pauliScheduleStrengthExp H m₀ aExp idx
        let t_next := pauliScheduleStrengthExp H m₀ aExp (idx + 1)
        if hwf : (∀ g : Fin cst.groups.length, (cst.groups.get g).2.uExp = t_cur) ∧
            (∀ i (hi : i ∈ cst.active), (cst.groups.get (cst.assign i hi).1).2.P_pos (cst.assign i hi).2 = P_pos i) ∧
            (∀ i₁ (h₁ : i₁ ∈ cst.active) i₂ (h₂ : i₂ ∈ cst.active)
              (hg : (cst.assign i₁ h₁).1 = (cst.assign i₂ h₂).1),
              hg ▸ (cst.assign i₁ h₁).2 = (cst.assign i₂ h₂).2 → i₁ = i₂) then
          let cbun := cst.toBundle P_pos t_cur hne hwf.1 hwf.2.1 hwf.2.2
          let eA := cst.active.pauliActiveOrder
          have hm_act : 1 ≤ cst.active.card := Finset.card_pos.mpr hne
          let p_sub : Fin cst.active.card → RatPair := fun q => p_pos_rat (eA.symm q).1
          let z_sub : Fin cst.active.card → RatPair := fun q => cst.zPrev (eA.symm q).1
          protoMap (fun out : DetPairTransitionOut n cst.active.card =>
            let passedSet : Finset (Fin m₀) :=
              cst.active.filter fun i => if hi : i ∈ cst.active then out.passed (eA ⟨i, hi⟩) = true else false
            let missedSet : Finset (Fin m₀) := cst.active \ passedSet
            let newState : DetPairRetryState n m₀ :=
              { active := passedSet
                groups := [⟨cst.active.card, out.outVerif⟩]
                assign := fun i hi =>
                  have hiA : i ∈ cst.active := (Finset.mem_filter.mp hi).1
                  ⟨⟨0, by simp⟩, eA ⟨i, hiA⟩⟩
                zPrev := fun i => if hi : i ∈ cst.active then out.zNew (eA ⟨i, hi⟩) else cst.zPrev i }
            { passedState := newState
              missed := missedSet
              voteSign := fun i => if hi : i ∈ cst.active then out.voteSign (eA ⟨i, hi⟩) else none })
            (detPairTransitionProto synth hm_act aExp t_next E_end isFinal
              ha_le cbun p_sub z_sub R_trot p_sk p_bits)
        else
          .halt { passedState := ⟨∅, [], fun _ h => False.elim (Finset.notMem_empty _ h), cst.zPrev⟩,
                  missed := cst.active, voteSign := fun _ => none }
      else
        .halt { passedState := ⟨∅, [], fun _ h => False.elim (Finset.notMem_empty _ h), cst.zPrev⟩,
                missed := ∅, voteSign := fun _ => none }
  | r + 1, idx, isFinal, E_end, cst =>
      let qLen := 4 ^ r
      let kScale := 2 ^ (r + 1)
      let sub := detPairRetrySubProto synth P_pos R aExp ha_le hm₀ p_pos_rat R_trot p_sk p_bits r
      protoBind (detPairRetryQuarter sub idx false kScale cst) fun o0 =>
      protoBind (detPairRetryQuarter sub (idx + qLen) false kScale o0.passedState) fun o1 =>
      protoBind (detPairRetryQuarter sub (idx + 2 * qLen) false kScale o1.passedState) fun o2 =>
      protoMap (fun o3 : DetPairRetryOut n m₀ =>
        { passedState := o3.passedState
          missed := o0.missed ∪ o1.missed ∪ o2.missed ∪ o3.missed
          voteSign := o3.voteSign })
        (detPairRetryQuarter sub (idx + 3 * qLen) isFinal E_end o2.passedState)

lemma detPairRetrySubProto_zero_pos (synth : UniformFiniteSynth1)
    {n m₀ : ℕ} (P_pos : Fin m₀ → PauliString n)
    (R aExp : ℕ) (ha_le : (2 : ℝ) ^ (-(aExp : ℤ)) ≤ 1 / 8)
    (hm₀ : 1 ≤ m₀) (p_pos_rat : Fin m₀ → RatPair)
    (R_trot p_sk p_bits : ℕ)
    (idx : ℕ) (isFinal : Bool) (E_end : ℕ) (cst : DetPairRetryState n m₀)
    (hne : cst.active.Nonempty)
    (hwf : (∀ g : Fin cst.groups.length, (cst.groups.get g).2.uExp = pauliScheduleStrengthExp ((2 ^ R) ^ 2) m₀ aExp idx) ∧
      (∀ i (hi : i ∈ cst.active), (cst.groups.get (cst.assign i hi).1).2.P_pos (cst.assign i hi).2 = P_pos i) ∧
      (∀ i₁ (h₁ : i₁ ∈ cst.active) i₂ (h₂ : i₂ ∈ cst.active)
        (hg : (cst.assign i₁ h₁).1 = (cst.assign i₂ h₂).1),
        hg ▸ (cst.assign i₁ h₁).2 = (cst.assign i₂ h₂).2 → i₁ = i₂)) :
    detPairRetrySubProto synth P_pos R aExp ha_le hm₀ p_pos_rat R_trot p_sk p_bits 0 idx isFinal E_end cst =
      protoMap (fun out : DetPairTransitionOut n cst.active.card =>
        let passedSet : Finset (Fin m₀) :=
          cst.active.filter fun i => if hi : i ∈ cst.active then out.passed (cst.active.pauliActiveOrder ⟨i, hi⟩) = true else false
        let missedSet : Finset (Fin m₀) := cst.active \ passedSet
        let newState : DetPairRetryState n m₀ :=
          { active := passedSet
            groups := [⟨cst.active.card, out.outVerif⟩]
            assign := fun i hi => ⟨⟨0, by simp⟩, cst.active.pauliActiveOrder ⟨i, (Finset.mem_filter.mp hi).1⟩⟩
            zPrev := fun i => if hi : i ∈ cst.active then out.zNew (cst.active.pauliActiveOrder ⟨i, hi⟩) else cst.zPrev i }
        { passedState := newState
          missed := missedSet
          voteSign := fun i => if hi : i ∈ cst.active then out.voteSign (cst.active.pauliActiveOrder ⟨i, hi⟩) else none })
        (detPairTransitionProto synth (Finset.card_pos.mpr hne) aExp
          (pauliScheduleStrengthExp ((2 ^ R) ^ 2) m₀ aExp (idx + 1)) E_end isFinal ha_le
          (cst.toBundle P_pos (pauliScheduleStrengthExp ((2 ^ R) ^ 2) m₀ aExp idx) hne hwf.1 hwf.2.1 hwf.2.2)
          (fun q => p_pos_rat (cst.active.pauliActiveOrder.symm q).1)
          (fun q => cst.zPrev (cst.active.pauliActiveOrder.symm q).1) R_trot p_sk p_bits) := by
  dsimp only [detPairRetrySubProto]; rw [dite_eq_left hne, dite_eq_left hwf]

lemma detPairRetrySubProto_zero_neg_wf (synth : UniformFiniteSynth1)
    {n m₀ : ℕ} (P_pos : Fin m₀ → PauliString n)
    (R aExp : ℕ) (ha_le : (2 : ℝ) ^ (-(aExp : ℤ)) ≤ 1 / 8)
    (hm₀ : 1 ≤ m₀) (p_pos_rat : Fin m₀ → RatPair)
    (R_trot p_sk p_bits : ℕ)
    (idx : ℕ) (isFinal : Bool) (E_end : ℕ) (cst : DetPairRetryState n m₀)
    (hne : cst.active.Nonempty)
    (hwf : ¬ ((∀ g : Fin cst.groups.length, (cst.groups.get g).2.uExp = pauliScheduleStrengthExp ((2 ^ R) ^ 2) m₀ aExp idx) ∧
      (∀ i (hi : i ∈ cst.active), (cst.groups.get (cst.assign i hi).1).2.P_pos (cst.assign i hi).2 = P_pos i) ∧
      (∀ i₁ (h₁ : i₁ ∈ cst.active) i₂ (h₂ : i₂ ∈ cst.active)
        (hg : (cst.assign i₁ h₁).1 = (cst.assign i₂ h₂).1),
        hg ▸ (cst.assign i₁ h₁).2 = (cst.assign i₂ h₂).2 → i₁ = i₂))) :
    detPairRetrySubProto synth P_pos R aExp ha_le hm₀ p_pos_rat R_trot p_sk p_bits 0 idx isFinal E_end cst =
      .halt { passedState := ⟨∅, [], fun _ h => False.elim (Finset.notMem_empty _ h), cst.zPrev⟩,
              missed := cst.active, voteSign := fun _ => none } := by
  dsimp only [detPairRetrySubProto]; rw [dite_eq_left hne, dite_eq_right hwf]

lemma detPairRetrySubProto_zero_neg_ne (synth : UniformFiniteSynth1)
    {n m₀ : ℕ} (P_pos : Fin m₀ → PauliString n)
    (R aExp : ℕ) (ha_le : (2 : ℝ) ^ (-(aExp : ℤ)) ≤ 1 / 8)
    (hm₀ : 1 ≤ m₀) (p_pos_rat : Fin m₀ → RatPair)
    (R_trot p_sk p_bits : ℕ)
    (idx : ℕ) (isFinal : Bool) (E_end : ℕ) (cst : DetPairRetryState n m₀)
    (hne : ¬ cst.active.Nonempty) :
    detPairRetrySubProto synth P_pos R aExp ha_le hm₀ p_pos_rat R_trot p_sk p_bits 0 idx isFinal E_end cst =
      .halt { passedState := ⟨∅, [], fun _ h => False.elim (Finset.notMem_empty _ h), cst.zPrev⟩,
              missed := ∅, voteSign := fun _ => none } := by
  dsimp only [detPairRetrySubProto]; exact dite_eq_right hne

private lemma detPair_fourQuarters_inv {n m₀ : ℕ}
    (p_pos : Fin m₀ → ℝ) (a : ℝ) (m_max : ℕ) (t_min : ℝ)
    (Q : ℕ → Bool → ℕ → DetPairRetryState n m₀ →
      AdaptiveBatchProtocol (QubitVec n) (DetPairRetryOut n m₀) 2)
    (C₀ C₁ C₃ G_mid G_in : ℕ)
    (r idx : ℕ) (isFinal : Bool) (E_end : ℕ) (cst : DetPairRetryState n m₀)
    (hG : cst.groups.length ≤ G_in)
    (hWF : cst.WF p_pos a m_max t_min 1)
    (hQ₀ : ∀ curSt, curSt.groups.length ≤ G_in → curSt.WF p_pos a m_max t_min 1 →
      ∀ τ : (Q idx false (2 ^ (r + 1)) curSt).Transcript,
        let o := AdaptiveBatchProtocol.transcriptOut τ
        o.passedState.groups.length ≤ G_mid ∧
        o.passedState.active ⊆ curSt.active ∧
        o.passedState.WF p_pos a m_max t_min 1 ∧
        o.missed ⊆ curSt.active ∧
        AdaptiveBatchProtocol.transcriptCopies τ ≤ C₀)
    (hQ₁ : ∀ qIdx curSt, curSt.groups.length ≤ G_mid → curSt.WF p_pos a m_max t_min 1 →
      ∀ τ : (Q qIdx false (2 ^ (r + 1)) curSt).Transcript,
        let o := AdaptiveBatchProtocol.transcriptOut τ
        o.passedState.groups.length ≤ G_mid ∧
        o.passedState.active ⊆ curSt.active ∧
        o.passedState.WF p_pos a m_max t_min 1 ∧
        o.missed ⊆ curSt.active ∧
        AdaptiveBatchProtocol.transcriptCopies τ ≤ C₁)
    (hQ₃ : ∀ curSt, curSt.groups.length ≤ G_mid → curSt.WF p_pos a m_max t_min 1 →
      ∀ τ : (Q (idx + 3 * 4 ^ r) isFinal E_end curSt).Transcript,
        let o := AdaptiveBatchProtocol.transcriptOut τ
        o.passedState.groups.length ≤ G_mid ∧
        o.passedState.active ⊆ curSt.active ∧
        o.passedState.WF p_pos a m_max t_min 1 ∧
        o.missed ⊆ curSt.active ∧
        AdaptiveBatchProtocol.transcriptCopies τ ≤ C₃)
    (τ : (protoBind (Q idx false (2 ^ (r + 1)) cst) fun o0 =>
      protoBind (Q (idx + 4 ^ r) false (2 ^ (r + 1)) o0.passedState) fun o1 =>
      protoBind (Q (idx + 2 * 4 ^ r) false (2 ^ (r + 1)) o1.passedState) fun o2 =>
      protoMap (fun o3 : DetPairRetryOut n m₀ =>
        DetPairRetryOut.mk o3.passedState (o0.missed ∪ o1.missed ∪ o2.missed ∪ o3.missed) o3.voteSign)
        (Q (idx + 3 * 4 ^ r) isFinal E_end o2.passedState)).Transcript) :
    let o := AdaptiveBatchProtocol.transcriptOut τ
    o.passedState.groups.length ≤ G_mid ∧
    o.passedState.active ⊆ cst.active ∧
    o.passedState.WF p_pos a m_max t_min 1 ∧
    o.missed ⊆ cst.active ∧
    AdaptiveBatchProtocol.transcriptCopies τ ≤ C₀ + 2 * C₁ + C₃ := by
  let P_all :=
    protoBind (Q idx false (2 ^ (r + 1)) cst) fun o0 =>
    protoBind (Q (idx + 4 ^ r) false (2 ^ (r + 1)) o0.passedState) fun o1 =>
    protoBind (Q (idx + 2 * 4 ^ r) false (2 ^ (r + 1)) o1.passedState) fun o2 =>
    protoMap (fun o3 : DetPairRetryOut n m₀ =>
      DetPairRetryOut.mk o3.passedState (o0.missed ∪ o1.missed ∪ o2.missed ∪ o3.missed) o3.voteSign)
      (Q (idx + 3 * 4 ^ r) isFinal E_end o2.passedState)
  change let o := AdaptiveBatchProtocol.transcriptOut τ; _
  have hout :
      (AdaptiveBatchProtocol.transcriptOut τ).passedState.groups.length ≤ G_mid ∧
      (AdaptiveBatchProtocol.transcriptOut τ).passedState.active ⊆ cst.active ∧
      (AdaptiveBatchProtocol.transcriptOut τ).passedState.WF p_pos a m_max t_min 1 ∧
      (AdaptiveBatchProtocol.transcriptOut τ).missed ⊆ cst.active := by
    obtain ⟨τ₀, r0, h0⟩ := protoBind_transcriptOut_exists _ _ τ
    obtain ⟨τ₁, r1, h1⟩ := protoBind_transcriptOut_exists _ _ r0
    obtain ⟨τ₂, r2, h2⟩ := protoBind_transcriptOut_exists _ _ r1
    obtain ⟨τ₃, h3⟩ := protoMap_transcriptOut_exists _ _ r2
    rw [h0, h1, h2, h3]
    have s0 := hQ₀ cst hG hWF τ₀
    have s1 := hQ₁ (idx + 4 ^ r) _ s0.1 s0.2.2.1 τ₁
    have s2 := hQ₁ (idx + 2 * 4 ^ r) _ s1.1 s1.2.2.1 τ₂
    have s3 := hQ₃ _ s2.1 s2.2.2.1 τ₃
    have hact1 : (AdaptiveBatchProtocol.transcriptOut τ₁).passedState.active ⊆ cst.active := s1.2.1.trans s0.2.1
    have hact2 : (AdaptiveBatchProtocol.transcriptOut τ₂).passedState.active ⊆ cst.active := s2.2.1.trans hact1
    exact ⟨s3.1, s3.2.1.trans hact2, s3.2.2.1,
      Finset.union_subset (Finset.union_subset (Finset.union_subset s0.2.2.2.1
        (s1.2.2.2.1.trans s0.2.1)) (s2.2.2.2.1.trans hact1)) (s3.2.2.2.1.trans hact2)⟩
  have hcop : AdaptiveBatchProtocol.transcriptCopies τ ≤ C₀ + 2 * C₁ + C₃ := by
    refine (pairBindCopies (C₁ := C₀) (C₂ := C₁ + (C₁ + C₃)) _ _
      (fun τ₀ => (hQ₀ cst hG hWF τ₀).2.2.2.2)
      (fun τ₀ r0 => by
        have s0 := hQ₀ cst hG hWF τ₀
        refine pairBindCopies (C₁ := C₁) (C₂ := C₁ + C₃) _ _
          (fun τ₁ => (hQ₁ (idx + 4 ^ r) _ s0.1 s0.2.2.1 τ₁).2.2.2.2)
          (fun τ₁ r1 => by
            have s1 := hQ₁ (idx + 4 ^ r) _ s0.1 s0.2.2.1 τ₁
            refine pairBindCopies (C₁ := C₁) (C₂ := C₃) _ _
              (fun τ₂ => (hQ₁ (idx + 2 * 4 ^ r) _ s1.1 s1.2.2.1 τ₂).2.2.2.2)
              (fun τ₂ r2 => by
                have s2 := hQ₁ (idx + 2 * 4 ^ r) _ s1.1 s1.2.2.1 τ₂
                exact pairMapCopies _ _
                  (fun τ₃ => (hQ₃ _ s2.1 s2.2.2.1 τ₃).2.2.2.2) r2) r1) r0) τ).trans_eq (by omega)
  exact ⟨hout.1, hout.2.1, hout.2.2.1, hout.2.2.2, hcop⟩

/-- Compose the four adaptive TV bounds using the saved-circuit invariant. -/
private lemma detPair_fourQuarters_tv {n m₀ : ℕ}
    (p_pos : Fin m₀ → ℝ) (a : ℝ) (m_max : ℕ) (t_min : ℝ)
    (Q : ℕ → Bool → ℕ → DetPairRetryState n m₀ →
      AdaptiveBatchProtocol (QubitVec n) (DetPairRetryOut n m₀) 2)
    (Q_id : ℕ → Bool → ℕ → PairRetryState n m₀ →
      AdaptiveBatchProtocol (QubitVec n) (PairRetryOut n m₀) 2)
    (C₀ C₁ C₃ G_mid G_in : ℕ) (err_copy : ℝ)
    (r idx : ℕ) (isFinal : Bool) (E_end : ℕ) (cst : DetPairRetryState n m₀)
    (hG : cst.groups.length ≤ G_in)
    (hWF : cst.WF p_pos a m_max t_min 1)
    (sup : AdaptiveBatchProtocol.BatchSupply (QubitVec n) 2)
    (hQ₀_inv : ∀ curSt, curSt.groups.length ≤ G_in → curSt.WF p_pos a m_max t_min 1 →
      ∀ τ : (Q idx false (2 ^ (r + 1)) curSt).Transcript,
        (AdaptiveBatchProtocol.transcriptOut τ).passedState.groups.length ≤ G_mid ∧
        (AdaptiveBatchProtocol.transcriptOut τ).passedState.WF p_pos a m_max t_min 1)
    (hQ₁_inv : ∀ qIdx curSt, curSt.groups.length ≤ G_mid → curSt.WF p_pos a m_max t_min 1 →
      ∀ τ : (Q qIdx false (2 ^ (r + 1)) curSt).Transcript,
        (AdaptiveBatchProtocol.transcriptOut τ).passedState.groups.length ≤ G_mid ∧
        (AdaptiveBatchProtocol.transcriptOut τ).passedState.WF p_pos a m_max t_min 1)
    (hQ₀_tv : ∀ curSt, curSt.groups.length ≤ G_in → curSt.WF p_pos a m_max t_min 1 →
      ProtoOutTVLe DetPairRetryOut.toIdeal
        (Q idx false (2 ^ (r + 1)) curSt)
        (Q_id idx false (2 ^ (r + 1)) curSt.toIdeal) sup ((C₀ : ℝ) * err_copy))
    (hQ₁_tv : ∀ qIdx curSt, curSt.groups.length ≤ G_mid → curSt.WF p_pos a m_max t_min 1 →
      ProtoOutTVLe DetPairRetryOut.toIdeal
        (Q qIdx false (2 ^ (r + 1)) curSt)
        (Q_id qIdx false (2 ^ (r + 1)) curSt.toIdeal) sup ((C₁ : ℝ) * err_copy))
    (hQ₃_tv : ∀ curSt, curSt.groups.length ≤ G_mid → curSt.WF p_pos a m_max t_min 1 →
      ProtoOutTVLe DetPairRetryOut.toIdeal
        (Q (idx + 3 * 4 ^ r) isFinal E_end curSt)
        (Q_id (idx + 3 * 4 ^ r) isFinal E_end curSt.toIdeal) sup ((C₃ : ℝ) * err_copy)) :
    ProtoOutTVLe DetPairRetryOut.toIdeal
      (protoBind (Q idx false (2 ^ (r + 1)) cst) fun o0 =>
        protoBind (Q (idx + 4 ^ r) false (2 ^ (r + 1)) o0.passedState) fun o1 =>
        protoBind (Q (idx + 2 * 4 ^ r) false (2 ^ (r + 1)) o1.passedState) fun o2 =>
        protoMap (fun o3 : DetPairRetryOut n m₀ =>
          DetPairRetryOut.mk o3.passedState (o0.missed ∪ o1.missed ∪ o2.missed ∪ o3.missed) o3.voteSign)
          (Q (idx + 3 * 4 ^ r) isFinal E_end o2.passedState))
      (protoBind (Q_id idx false (2 ^ (r + 1)) cst.toIdeal) fun o0 =>
        protoBind (Q_id (idx + 4 ^ r) false (2 ^ (r + 1)) o0.passedState) fun o1 =>
        protoBind (Q_id (idx + 2 * 4 ^ r) false (2 ^ (r + 1)) o1.passedState) fun o2 =>
        protoMap (fun o3 : PairRetryOut n m₀ =>
          PairRetryOut.mk o3.passedState (o0.missed ∪ o1.missed ∪ o2.missed ∪ o3.missed) o3.voteSign)
          (Q_id (idx + 3 * 4 ^ r) isFinal E_end o2.passedState))
      sup (((C₀ + 2 * C₁ + C₃ : ℕ) : ℝ) * err_copy) := by
  refine ProtoOutTVLe.mono
    (ε₁ := (C₀ : ℝ) * err_copy + ((C₁ : ℝ) * err_copy + ((C₁ : ℝ) * err_copy + (C₃ : ℝ) * err_copy))) ?_
    (by push_cast; ring_nf; exact le_rfl)
  refine ProtoOutTVLe.protoBind (hQ₀_tv cst hG hWF) (fun τ₀ => ?_)
  have s0 := hQ₀_inv cst hG hWF τ₀
  refine ProtoOutTVLe.protoBind (hQ₁_tv (idx + 4 ^ r) _ s0.1 s0.2) (fun τ₁ => ?_)
  have s1 := hQ₁_inv (idx + 4 ^ r) _ s0.1 s0.2 τ₁
  refine ProtoOutTVLe.protoBind (hQ₁_tv (idx + 2 * 4 ^ r) _ s1.1 s1.2) (fun τ₂ => ?_)
  have s2 := hQ₁_inv (idx + 2 * 4 ^ r) _ s1.1 s1.2 τ₂
  exact ProtoOutTVLe.protoMap (π' := DetPairRetryOut.toIdeal)
    (hQ₃_tv _ s2.1 s2.2) (fun _ => rfl)

/-- The retry tree preserves the saved-circuit invariant and charges TV error per copy. -/
private lemma detPairRetrySubProto_spec (synth : UniformFiniteSynth1)
    {n m₀ m_max : ℕ} (P_pos : Fin m₀ → PauliString n)
    (R : ℕ) (aExp : ℕ) (ha_le : (2 : ℝ) ^ (-(aExp : ℤ)) ≤ 1 / 8)
    (hm₀ : 1 ≤ m₀) (hm₀_le : m₀ ≤ m_max)
    (p_pos_rat : Fin m₀ → RatPair) (hp_pos : ∀ i : Fin m₀, 0 < (p_pos_rat i).toReal)
    {α_pulse : ℝ} (hα : 0 < α_pulse) (R_trot p_sk p_bits : ℕ) (hR_trot : 1 ≤ R_trot) (hp_sk : 1 ≤ p_sk)
    (hD2 : (pairPulseD ((2 : ℝ) ^ (-(aExp : ℤ))) m_max
      (pauliStartStrength ((2 ^ R) ^ 2) m_max ((2 : ℝ) ^ (-(aExp : ℤ)))) 1) ^ 2 /
        (2 * (R_trot : ℝ)) ≤ α_pulse / 2)
    (hsyn : (R_trot : ℝ) * ((6 * m_max : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_sk : ℝ)) ≤ α_pulse / 2) :
    let a := (2 : ℝ) ^ (-(aExp : ℤ))
    let p_pos := fun i => (p_pos_rat i).toReal
    let ha_pos : 0 < a := by positivity
    let ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)) := ⟨aExp, rfl⟩
    let H := (2 ^ R) ^ 2
    let t_min := pauliStartStrength H m_max a
    let err_copy := pairCopyTVErr a m_max t_min 1 α_pulse p_bits
    ∀ (r idx : ℕ) (isFinal : Bool) (E_end : ℕ), 1 ≤ E_end → ∀ (G_in : ℕ)
      (cst : DetPairRetryState n m₀),
      cst.groups.length ≤ G_in →
      cst.WF p_pos a m_max t_min 1 →
      let subCap : ℕ :=
        2 ^ r * G_in * pairN a + (9 * (2 ^ r) ^ 3 - 6 * (2 ^ r) ^ 2) * pairN a +
          (if isFinal then 5 else 2) * 2 ^ r * E_end * pauliV a 1
      let P_sub := detPairRetrySubProto synth P_pos R aExp ha_le hm₀ p_pos_rat R_trot p_sk p_bits
        r idx isFinal E_end cst
      (∀ τ : P_sub.Transcript,
        let o := AdaptiveBatchProtocol.transcriptOut τ
        o.passedState.groups.length ≤ 2 ^ r ∧
        o.passedState.active ⊆ cst.active ∧
        o.passedState.WF p_pos a m_max t_min 1 ∧
        o.missed ⊆ cst.active ∧
        AdaptiveBatchProtocol.transcriptCopies τ ≤ subCap) ∧
      (∀ ρ : MState (QubitVec n),
        ProtoOutTVLe DetPairRetryOut.toIdeal P_sub
          (pairRetrySubProto P_pos R a ha_pos ha_le ha_pow hm₀ p_pos r idx isFinal E_end cst.toIdeal)
          (AdaptiveBatchProtocol.iidSupply ρ) ((subCap : ℝ) * err_copy)) := by
  intro a p_pos ha_pos ha_pow H t_min err_copy
  have hH1 : 1 ≤ H := Nat.one_le_pow 2 _ (Nat.one_le_pow R 2 (by norm_num))
  have hm_max_pos : 1 ≤ m_max := le_trans hm₀ hm₀_le
  have ht_min_pos : 0 < t_min := (pauliStartStrength_spec hH1 hm_max_pos ha_pos).1
  have h2V : 2 * pauliV a 1 ≤ pairN a := (pairParams_bounds ha_pos ha_le ha_pow).2.2.2.2.1
  have herr_nn : 0 ≤ err_copy := by
    dsimp only [err_copy, pairCopyTVErr, pairVerifFieldBound]; positivity
  intro r; induction r with
  | zero =>
      intro idx isFinal E_end hE G_in cst hG hWF subCap P_sub
      have ht_cur_bds := detPairScheduleStrength_bounds hH1 hm₀ hm₀_le ha_pos ha_le idx
      have ht_next_bds := detPairScheduleStrength_bounds hH1 hm₀ hm₀_le ha_pos ha_le (idx + 1)
      have ht_cur_pos : 0 < pauliScheduleStrength H m₀ a idx := lt_of_lt_of_le ht_min_pos ht_cur_bds.1
      have ht_next_pos : 0 < pauliScheduleStrength H m₀ a (idx + 1) := lt_of_lt_of_le ht_min_pos ht_next_bds.1
      have hsubCap_eq : subCap = (G_in + 3) * pairN a + (if isFinal then 5 else 2) * E_end * pauliV a 1 := by
        dsimp only [subCap]; simp only [pow_zero, one_pow, mul_one, one_mul]; ring
      have hV_le : pauliV a E_end ≤ E_end * pauliV a 1 := detPair_pauliV_le_mul_one E_end hE
      by_cases hne : cst.active.Nonempty
      · have hne_id : cst.toIdeal.active.Nonempty := hne
        have hwf_iff :
            ((∀ g : Fin cst.groups.length, (cst.groups.get g).2.uExp = pauliScheduleStrengthExp H m₀ aExp idx) ∧
              (∀ i (hi : i ∈ cst.active), (cst.groups.get (cst.assign i hi).1).2.P_pos (cst.assign i hi).2 = P_pos i) ∧
              (∀ i₁ (h₁ : i₁ ∈ cst.active) i₂ (h₂ : i₂ ∈ cst.active)
                (hg : (cst.assign i₁ h₁).1 = (cst.assign i₂ h₂).1),
                hg ▸ (cst.assign i₁ h₁).2 = (cst.assign i₂ h₂).2 → i₁ = i₂)) ↔
            ((∀ g : Fin cst.toIdeal.groups.length, (cst.toIdeal.groups.get g).2.u = pauliScheduleStrength H m₀ a idx) ∧
              (∀ i (hi : i ∈ cst.toIdeal.active), (cst.toIdeal.groups.get (cst.toIdeal.assign i hi).1).2.P_pos (cst.toIdeal.assign i hi).2 = P_pos i) ∧
              (∀ i₁ (h₁ : i₁ ∈ cst.toIdeal.active) i₂ (h₂ : i₂ ∈ cst.toIdeal.active)
                (hg : (cst.toIdeal.assign i₁ h₁).1 = (cst.toIdeal.assign i₂ h₂).1),
                hg ▸ (cst.toIdeal.assign i₁ h₁).2 = (cst.toIdeal.assign i₂ h₂).2 → i₁ = i₂)) := by
          have hget_map : ∀ (g : Fin cst.groups.length) (hg' : g.val < cst.toIdeal.groups.length),
              cst.toIdeal.groups.get ⟨g.val, hg'⟩ = ⟨(cst.groups.get g).1, (cst.groups.get g).2.toIdeal⟩ := by
            intro g hg'
            have hgis : g.val < (cst.groups.map fun x => (⟨x.1, x.2.toIdeal⟩ : Σ m_g, PairVerifCircuit n m_g)).length := hg'
            change (cst.groups.map fun x => (⟨x.1, x.2.toIdeal⟩ : Σ m_g, PairVerifCircuit n m_g))[g.val]'hgis = _
            rw [List.getElem_map, List.get_eq_getElem]
          have hP_eq_assign : ∀ i (hi : i ∈ cst.active),
              (cst.toIdeal.groups.get (cst.toIdeal.assign i hi).1).2.P_pos (cst.toIdeal.assign i hi).2 =
              (cst.groups.get (cst.assign i hi).1).2.P_pos (cst.assign i hi).2 := by
            intro i hi
            have hcast : ∀ (x : Σ m_g, PairVerifCircuit n m_g) (y : Σ m_g, DetPairVerifCircuit n m_g)
                (hxy : x = ⟨y.1, y.2.toIdeal⟩) (p : Fin y.1),
                x.2.P_pos ((congrArg Sigma.fst hxy).symm ▸ p) = y.2.P_pos p := by
              intro x y hxy p; subst hxy; rfl
            have hg_eq := hget_map (cst.assign i hi).1 (by dsimp only [DetPairRetryState.toIdeal]; rw [List.length_map]; exact (cst.assign i hi).1.isLt)
            exact hcast _ _ hg_eq (cst.assign i hi).2
          have hassign_heq : ∀ i (hi : i ∈ cst.active),
              HEq (cst.toIdeal.assign i hi).2 (cst.assign i hi).2 := fun i hi => eqRec_heq _ _
          have hinj_iff : ∀ i₁ (h₁ : i₁ ∈ cst.active) i₂ (h₂ : i₂ ∈ cst.active),
              (∃ hg : (cst.assign i₁ h₁).1 = (cst.assign i₂ h₂).1, hg ▸ (cst.assign i₁ h₁).2 = (cst.assign i₂ h₂).2) ↔
              (∃ hg : (cst.toIdeal.assign i₁ h₁).1 = (cst.toIdeal.assign i₂ h₂).1, hg ▸ (cst.toIdeal.assign i₁ h₁).2 = (cst.toIdeal.assign i₂ h₂).2) := by
            intro i₁ h₁ i₂ h₂
            constructor
            · rintro ⟨hg, hpos⟩
              have hval : (cst.assign i₁ h₁).1.val = (cst.assign i₂ h₂).1.val := congrArg Fin.val hg
              have hg' : (cst.toIdeal.assign i₁ h₁).1 = (cst.toIdeal.assign i₂ h₂).1 := Fin.ext hval
              refine ⟨hg', ?_⟩
              have hpos_heq : HEq (cst.assign i₁ h₁).2 (cst.assign i₂ h₂).2 :=
                fin_heq_of_eq_rec (f := fun g => (cst.groups.get g).1) hg hpos
              exact fin_eq_rec_of_heq (f := fun g => (cst.toIdeal.groups.get g).1) hg'
                (((hassign_heq i₁ h₁).trans hpos_heq).trans (hassign_heq i₂ h₂).symm)
            · rintro ⟨hg, hpos⟩
              have hval : (cst.toIdeal.assign i₁ h₁).1.val = (cst.toIdeal.assign i₂ h₂).1.val := congrArg Fin.val hg
              have hg' : (cst.assign i₁ h₁).1 = (cst.assign i₂ h₂).1 := Fin.ext hval
              refine ⟨hg', ?_⟩
              have hpos_heq : HEq (cst.toIdeal.assign i₁ h₁).2 (cst.toIdeal.assign i₂ h₂).2 :=
                fin_heq_of_eq_rec (f := fun g => (cst.toIdeal.groups.get g).1) hg hpos
              exact fin_eq_rec_of_heq (f := fun g => (cst.groups.get g).1) hg'
                (((hassign_heq i₁ h₁).symm.trans hpos_heq).trans (hassign_heq i₂ h₂))
          constructor
          · rintro ⟨hu, hP, hinj⟩
            refine ⟨fun g => ?_, fun i hi => by rw [hP_eq_assign i hi]; exact hP i hi,
              fun i₁ h₁ i₂ h₂ hg hpos => by
                obtain ⟨hg', hpos'⟩ := (hinj_iff i₁ h₁ i₂ h₂).mpr ⟨hg, hpos⟩
                exact hinj i₁ h₁ i₂ h₂ hg' hpos'⟩
            have hlt : g.val < cst.groups.length := by have := g.isLt; simp [DetPairRetryState.toIdeal] at this; exact this
            have h1 := hget_map ⟨g.val, hlt⟩ g.isLt
            have hfin : (⟨g.val, g.isLt⟩ : Fin cst.toIdeal.groups.length) = g := Fin.ext rfl
            rw [hfin] at h1; rw [h1]; change (2 : ℝ) ^ (-((cst.groups.get ⟨g.val, hlt⟩).2.uExp : ℤ)) = _
            rw [hu, pauliScheduleStrength_eq_pow_neg_exp hm₀]
          · rintro ⟨hu, hP, hinj⟩
            refine ⟨fun g => ?_, fun i hi => by rw [← hP_eq_assign i hi]; exact hP i hi,
              fun i₁ h₁ i₂ h₂ hg hpos => by
                obtain ⟨hg', hpos'⟩ := (hinj_iff i₁ h₁ i₂ h₂).mp ⟨hg, hpos⟩
                exact hinj i₁ h₁ i₂ h₂ hg' hpos'⟩
            have hg' : g.val < cst.toIdeal.groups.length := by simp [DetPairRetryState.toIdeal, g.isLt]
            have h1 := hget_map g hg'
            have hu' := hu ⟨g.val, hg'⟩
            rw [h1] at hu'; change (2 : ℝ) ^ (-((cst.groups.get g).2.uExp : ℤ)) = _ at hu'
            rw [pauliScheduleStrength_eq_pow_neg_exp hm₀] at hu'
            have he := (zpow_right_strictMono₀ (show (1 : ℝ) < 2 by norm_num)).injective hu'
            omega
        by_cases hwf : (∀ g : Fin cst.groups.length, (cst.groups.get g).2.uExp = pauliScheduleStrengthExp H m₀ aExp idx) ∧
            (∀ i (hi : i ∈ cst.active), (cst.groups.get (cst.assign i hi).1).2.P_pos (cst.assign i hi).2 = P_pos i) ∧
            (∀ i₁ (h₁ : i₁ ∈ cst.active) i₂ (h₂ : i₂ ∈ cst.active)
              (hg : (cst.assign i₁ h₁).1 = (cst.assign i₂ h₂).1),
              hg ▸ (cst.assign i₁ h₁).2 = (cst.assign i₂ h₂).2 → i₁ = i₂)
        · have hwf_id := hwf_iff.mp hwf
          have hc_eq := detPairRetrySubProto_zero_pos synth P_pos R aExp ha_le hm₀ p_pos_rat R_trot p_sk p_bits
            idx isFinal E_end cst hne hwf
          have hi_eq := pairRetrySubProto_zero_pos P_pos R a ha_pos ha_le ha_pow hm₀ p_pos
            idx isFinal E_end cst.toIdeal hne_id hwf_id ht_cur_pos ht_next_pos
          let cbun := cst.toBundle P_pos (pauliScheduleStrengthExp H m₀ aExp idx) hne hwf.1 hwf.2.1 hwf.2.2
          let p_sub : Fin cst.active.card → ℝ := fun q => p_pos (cst.active.pauliActiveOrder.symm q).1
          let z_sub : Fin cst.active.card → ℝ := fun q => (cst.zPrev (cst.active.pauliActiveOrder.symm q).1).toReal
          have hd0 : ∀ q : Fin cst.active.card, |p_sub q / z_sub q| ≤ 2 := fun q => by
            let i := (cst.active.pauliActiveOrder.symm q).1
            have hi : i ∈ cst.active := (cst.active.pauliActiveOrder.symm q).2
            have hp0 : 0 < p_pos i := hp_pos i
            have hz : p_pos i / 2 ≤ |(cst.zPrev i).toReal| := hWF.2.2.2 i hi
            have hz_pos : 0 < |(cst.zPrev i).toReal| := by linarith
            change |p_pos i / (cst.zPrev i).toReal| ≤ 2
            rw [abs_div, abs_of_pos hp0, div_le_iff₀ hz_pos]
            linarith
          have hm_act_le : cst.active.card ≤ m_max :=
            (cst.active.card_le_univ.trans_eq (Fintype.card_fin m₀)).trans hm₀_le
          have ht_cur_eq : cbun.toIdeal.t = pauliScheduleStrength H m₀ a idx :=
            (pauliScheduleStrength_eq_pow_neg_exp hm₀ idx).symm
          have ht_next_eq := pauliScheduleStrength_eq_pow_neg_exp (H := H) (aExp := aExp) hm₀ (idx + 1)
          have htr := detPairTransitionProto_spec synth (Finset.card_pos.mpr hne) aExp
            (pauliScheduleStrengthExp H m₀ aExp (idx + 1)) E_end isFinal ha_le cbun
            (fun q => p_pos_rat (cst.active.pauliActiveOrder.symm q).1)
            (fun q => cst.zPrev (cst.active.pauliActiveOrder.symm q).1)
            R_trot p_sk p_bits hR_trot hp_sk hα hd0 hm_act_le hWF.1 ht_min_pos
            (ht_cur_bds.1.trans_eq ht_cur_eq.symm) (ht_next_bds.1.trans_eq ht_next_eq)
            (u_max := 1) (ht_cur_eq.le.trans ht_cur_bds.2) (ht_next_eq.ge.trans ht_next_bds.2)
            hWF.2.1 hWF.2.2.1 hD2 hsyn
          have hcap_le : (cst.groups.length + 3) * pairN a + (if isFinal then 5 else 2) * pauliV a E_end ≤ subCap := by
            rw [hsubCap_eq]
            have h1 : (cst.groups.length + 3) * pairN a ≤ (G_in + 3) * pairN a := Nat.mul_le_mul_right _ (by omega)
            have h2 : (if isFinal then 5 else 2) * pauliV a E_end ≤ (if isFinal then 5 else 2) * E_end * pauliV a 1 := by
              rw [mul_assoc]; exact Nat.mul_le_mul_left _ hV_le
            omega
          constructor
          · intro τ
            have hout_all :
                (AdaptiveBatchProtocol.transcriptOut τ).passedState.groups.length ≤ 2 ^ 0 ∧
                (AdaptiveBatchProtocol.transcriptOut τ).passedState.active ⊆ cst.active ∧
                (AdaptiveBatchProtocol.transcriptOut τ).passedState.WF p_pos a m_max t_min 1 ∧
                (AdaptiveBatchProtocol.transcriptOut τ).missed ⊆ cst.active := by
              refine detPairTranscriptOut_of_eq hc_eq (fun o : DetPairRetryOut n m₀ =>
                o.passedState.groups.length ≤ 2 ^ 0 ∧ o.passedState.active ⊆ cst.active ∧
                o.passedState.WF p_pos a m_max t_min 1 ∧ o.missed ⊆ cst.active) (fun τ' => ?_) τ
              obtain ⟨τ₁, heq⟩ := protoMap_transcriptOut_exists _ _ τ'
              rw [heq]
              have hof := htr.2.1 τ₁
              refine ⟨by simp, Finset.filter_subset _ _, ?_, Finset.sdiff_subset⟩
              refine ⟨fun g => by fin_cases g; exact hm_act_le,
                fun g => by fin_cases g; exact hof.2.2.1,
                fun g l => by fin_cases g; exact hof.2.2.2.1 l,
                fun i hi => ?_⟩
              have hiA : i ∈ cst.active := (Finset.mem_filter.mp hi).1
              have hpass : (AdaptiveBatchProtocol.transcriptOut τ₁).passed (cst.active.pauliActiveOrder ⟨i, hiA⟩) = true := by
                have hfilt := (Finset.mem_filter.mp hi).2
                rwa [dite_eq_left hiA] at hfilt
              change p_pos i / 2 ≤ |(if hi' : i ∈ cst.active then (AdaptiveBatchProtocol.transcriptOut τ₁).zNew (cst.active.pauliActiveOrder ⟨i, hi'⟩) else cst.zPrev i).toReal|
              rw [dite_eq_left hiA]
              have hz_ok := hof.2.2.2.2.2.1 (cst.active.pauliActiveOrder ⟨i, hiA⟩) hpass
              simpa [p_sub] using hz_ok
            have hcop : AdaptiveBatchProtocol.transcriptCopies τ ≤ subCap :=
              detPairTranscriptCopies_le_of_eq hc_eq subCap (fun τ' =>
                (pairMapCopies _ _ htr.1 τ').trans hcap_le) τ
            exact ⟨hout_all.1, hout_all.2.1, hout_all.2.2.1, hout_all.2.2.2, hcop⟩
          · intro ρ
            refine ProtoOutTVLe.of_proto_eq hc_eq hi_eq ?_
            have htr_proto : pairTransitionProto a (pauliScheduleStrength H m₀ a (idx + 1)) ht_next_pos
                  E_end isFinal ha_pos ha_le ha_pow cbun.toIdeal p_sub z_sub =
                pairTransitionProto a (pauliScheduleStrength H m₀ a (idx + 1)) ht_next_pos
                  E_end isFinal ha_pos ha_le ha_pow
                  (cst.toIdeal.toBundle P_pos (pauliScheduleStrength H m₀ a idx) ht_cur_pos hne_id hwf_id.1 hwf_id.2.1 hwf_id.2.2)
                  p_sub z_sub := by
              have hG_len : cst.groups.length = cst.toIdeal.groups.length := (List.length_map _).symm
              refine pairTransitionProto_bundle_congr a _ ht_next_pos E_end isFinal ha_pos ha_le ha_pow
                cbun.toIdeal _ hG_len ht_cur_eq rfl (fun g => ?_) (fun g => ?_) (fun i => rfl) (fun i => ?_) p_sub z_sub
              · change (cst.groups.get g).1 = (cst.toIdeal.groups.get ⟨g.val, _⟩).1
                have hgis : g.val < (cst.groups.map fun x => (⟨x.1, x.2.toIdeal⟩ : Σ m_g, PairVerifCircuit n m_g)).length := by
                  rw [List.length_map]; exact g.isLt
                change (cst.groups.get g).1 = ((cst.groups.map fun x => (⟨x.1, x.2.toIdeal⟩ : Σ m_g, PairVerifCircuit n m_g))[g.val]'hgis).1
                rw [List.getElem_map, List.get_eq_getElem]
              · change HEq (cst.groups.get g).2.toIdeal (cst.toIdeal.groups.get ⟨g.val, _⟩).2
                have hgis : g.val < (cst.groups.map fun x => (⟨x.1, x.2.toIdeal⟩ : Σ m_g, PairVerifCircuit n m_g)).length := by
                  rw [List.length_map]; exact g.isLt
                have hget : cst.toIdeal.groups.get ⟨g.val, hgis⟩ =
                    ⟨(cst.groups.get g).1, (cst.groups.get g).2.toIdeal⟩ := by
                  change (cst.groups.map fun x => (⟨x.1, x.2.toIdeal⟩ : Σ m_g, PairVerifCircuit n m_g))[g.val]'hgis = _
                  rw [List.getElem_map, List.get_eq_getElem]
                rw [hget]
              · exact (eqRec_heq _ _).symm
            have htr_tv := htr.2.2 ρ
            have heq_next : pairTransitionProto a ((2 : ℝ) ^ (-(pauliScheduleStrengthExp H m₀ aExp (idx + 1) : ℤ)))
                (by positivity) E_end isFinal ha_pos ha_le ha_pow cbun.toIdeal p_sub z_sub =
                pairTransitionProto a (pauliScheduleStrength H m₀ a (idx + 1)) ht_next_pos
                  E_end isFinal ha_pos ha_le ha_pow cbun.toIdeal p_sub z_sub := by
              congr 1
              exact ht_next_eq.symm
            rw [heq_next] at htr_tv
            rw [htr_proto] at htr_tv
            refine ProtoOutTVLe.mono (ProtoOutTVLe.protoMap (π' := DetPairRetryOut.toIdeal) htr_tv (fun out => ?_)) ?_
            · refine congrArg (fun st => PairRetryOut.mk st _ _) ?_
              refine pairRetryState_ext_eq rfl rfl (fun i hi _ => ?_) (by
                funext i
                dsimp only [DetPairRetryState.toIdeal, DetPairTransitionOut.toIdeal]
                by_cases hi : i ∈ cst.active <;> simp [hi]; rfl)
              dsimp only [DetPairRetryState.toIdeal]
              exact ⟨rfl, HEq.rfl⟩
            · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcap_le) herr_nn
        · have hwf_id : ¬ _ := fun h => hwf (hwf_iff.mpr h)
          have hc_eq := detPairRetrySubProto_zero_neg_wf synth P_pos R aExp ha_le hm₀ p_pos_rat R_trot p_sk p_bits
            idx isFinal E_end cst hne hwf
          have hi_eq := pairRetrySubProto_zero_neg_wf P_pos R a ha_pos ha_le ha_pow hm₀ p_pos
            idx isFinal E_end cst.toIdeal hne_id hwf_id
          constructor
          · intro τ
            have hout_all :
                (AdaptiveBatchProtocol.transcriptOut τ).passedState.groups.length ≤ 2 ^ 0 ∧
                (AdaptiveBatchProtocol.transcriptOut τ).passedState.active ⊆ cst.active ∧
                (AdaptiveBatchProtocol.transcriptOut τ).passedState.WF p_pos a m_max t_min 1 ∧
                (AdaptiveBatchProtocol.transcriptOut τ).missed ⊆ cst.active :=
              detPairTranscriptOut_of_eq hc_eq (fun o : DetPairRetryOut n m₀ =>
                o.passedState.groups.length ≤ 2 ^ 0 ∧ o.passedState.active ⊆ cst.active ∧
                o.passedState.WF p_pos a m_max t_min 1 ∧ o.missed ⊆ cst.active) (fun ⟨⟩ =>
                ⟨Nat.zero_le _, Finset.empty_subset _, DetPairRetryState.WF_empty _ _ _ _ _ _, Finset.Subset.rfl⟩) τ
            exact ⟨hout_all.1, hout_all.2.1, hout_all.2.2.1, hout_all.2.2.2,
              detPairTranscriptCopies_le_of_eq hc_eq subCap (fun _ => Nat.zero_le _) τ⟩
          · intro ρ
            refine ProtoOutTVLe.of_proto_eq hc_eq hi_eq ?_
            intro f _ _


            rw [halt_probExpect (f := fun o : DetPairRetryOut n m₀ => f o.toIdeal), halt_probExpect (f := f)]
            have heq : (DetPairRetryOut.mk (n := n) ⟨∅, [], fun _ h => False.elim (Finset.notMem_empty _ h), cst.zPrev⟩ cst.active (fun _ => none)).toIdeal =
                PairRetryOut.mk (n := n) ⟨∅, [], fun _ h => False.elim (Finset.notMem_empty _ h), cst.toIdeal.zPrev⟩ cst.toIdeal.active (fun _ => none) := by
              refine congrArg (fun st => PairRetryOut.mk st _ _) ?_
              exact pairRetryState_ext_eq rfl rfl (fun _ h _ => False.elim (Finset.notMem_empty _ h)) rfl
            rw [heq, sub_self, abs_zero]
            exact mul_nonneg (Nat.cast_nonneg _) herr_nn
      · have hne_id : ¬ cst.toIdeal.active.Nonempty := hne
        have hc_eq := detPairRetrySubProto_zero_neg_ne synth P_pos R aExp ha_le hm₀ p_pos_rat R_trot p_sk p_bits
          idx isFinal E_end cst hne
        have hi_eq := pairRetrySubProto_zero_neg_ne P_pos R a ha_pos ha_le ha_pow hm₀ p_pos
          idx isFinal E_end cst.toIdeal hne_id
        constructor
        · intro τ
          have hout_all :
              (AdaptiveBatchProtocol.transcriptOut τ).passedState.groups.length ≤ 2 ^ 0 ∧
              (AdaptiveBatchProtocol.transcriptOut τ).passedState.active ⊆ cst.active ∧
              (AdaptiveBatchProtocol.transcriptOut τ).passedState.WF p_pos a m_max t_min 1 ∧
              (AdaptiveBatchProtocol.transcriptOut τ).missed ⊆ cst.active :=
            detPairTranscriptOut_of_eq hc_eq (fun o : DetPairRetryOut n m₀ =>
              o.passedState.groups.length ≤ 2 ^ 0 ∧ o.passedState.active ⊆ cst.active ∧
              o.passedState.WF p_pos a m_max t_min 1 ∧ o.missed ⊆ cst.active) (fun ⟨⟩ =>
              ⟨Nat.zero_le _, Finset.empty_subset _, DetPairRetryState.WF_empty _ _ _ _ _ _, Finset.empty_subset _⟩) τ
          exact ⟨hout_all.1, hout_all.2.1, hout_all.2.2.1, hout_all.2.2.2,
            detPairTranscriptCopies_le_of_eq hc_eq subCap (fun _ => Nat.zero_le _) τ⟩
        · intro ρ
          refine ProtoOutTVLe.of_proto_eq hc_eq hi_eq ?_
          intro f _ _


          rw [halt_probExpect (f := fun o : DetPairRetryOut n m₀ => f o.toIdeal), halt_probExpect (f := f)]
          have heq : (DetPairRetryOut.mk (n := n) ⟨∅, [], fun _ h => False.elim (Finset.notMem_empty _ h), cst.zPrev⟩ ∅ (fun _ => none)).toIdeal =
              PairRetryOut.mk (n := n) ⟨∅, [], fun _ h => False.elim (Finset.notMem_empty _ h), cst.toIdeal.zPrev⟩ ∅ (fun _ => none) := by
            refine congrArg (fun st => PairRetryOut.mk st _ _) ?_
            exact pairRetryState_ext_eq rfl rfl (fun _ h _ => False.elim (Finset.notMem_empty _ h)) rfl
          rw [heq, sub_self, abs_zero]
          exact mul_nonneg (Nat.cast_nonneg _) herr_nn
  | succ r ih =>
      intro idx isFinal E_end hE G_in cst hG hWF subCap P_sub
      set k := 2 ^ r
      have hk1 : 1 ≤ k := Nat.one_le_pow r 2 (by norm_num)
      have h2k_eq : 2 ^ (r + 1) = 2 * k := pow_succ' 2 r
      have h2k_pos : 1 ≤ 2 ^ (r + 1) := by omega
      let cSub := detPairRetrySubProto synth P_pos R aExp ha_le hm₀ p_pos_rat R_trot p_sk p_bits r
      let iSub := pairRetrySubProto P_pos R a ha_pos ha_le ha_pow hm₀ p_pos r
      let cQ := detPairRetryQuarter cSub
      let iQ := pairRetryQuarter iSub
      have hQ_all : ∀ (qIdx : ℕ) (qFin : Bool) (qE : ℕ), 1 ≤ qE → ∀ (G_q : ℕ)
          (curSt : DetPairRetryState n m₀),
          curSt.groups.length ≤ G_q → curSt.WF p_pos a m_max t_min 1 →
          let qCap : ℕ := 2 * (k * G_q * pairN a + (9 * k ^ 3 - 6 * k ^ 2) * pairN a +
            (if qFin then 5 else 2) * k * qE * pauliV a 1)
          (∀ τq : (cQ qIdx qFin qE curSt).Transcript,
            let o := AdaptiveBatchProtocol.transcriptOut τq
            o.passedState.groups.length ≤ 2 * k ∧
            o.passedState.active ⊆ curSt.active ∧
            o.passedState.WF p_pos a m_max t_min 1 ∧
            o.missed ⊆ curSt.active ∧
            AdaptiveBatchProtocol.transcriptCopies τq ≤ qCap) ∧
          (∀ ρ : MState (QubitVec n),
            ProtoOutTVLe DetPairRetryOut.toIdeal (cQ qIdx qFin qE curSt)
              (iQ qIdx qFin qE curSt.toIdeal) (AdaptiveBatchProtocol.iidSupply ρ) ((qCap : ℝ) * err_copy)) := by
        intro qIdx qFin qE hqE G_q curSt hGq hWFq qCap
        let cap1 : ℕ := k * G_q * pairN a + (9 * k ^ 3 - 6 * k ^ 2) * pairN a +
          (if qFin then 5 else 2) * k * qE * pauliV a 1
        have hqCap_eq : qCap = cap1 + cap1 := by dsimp only [qCap, cap1]; omega
        by_cases hne : curSt.active.Nonempty
        · have hne_id : curSt.toIdeal.active.Nonempty := hne
          have hc_eq := detPairRetryQuarter_pos cSub qIdx qFin qE curSt hne
          have hi_eq := pairRetryQuarter_pos iSub qIdx qFin qE curSt.toIdeal hne_id
          have h1 := ih qIdx qFin qE hqE G_q curSt hGq hWFq
          have hmiss_wf : ∀ out₁ : DetPairRetryOut n m₀,
              let missSt : DetPairRetryState n m₀ :=
                if hsub : out₁.missed ⊆ curSt.active then curSt.restrict out₁.missed hsub
                else ⟨∅, [], fun _ h => False.elim (Finset.notMem_empty _ h), curSt.zPrev⟩
              missSt.groups.length ≤ G_q ∧ missSt.WF p_pos a m_max t_min 1 ∧ missSt.active ⊆ curSt.active := by
            intro out₁ missSt
            dsimp only [missSt]
            split_ifs with hsub
            · exact ⟨hGq, DetPairRetryState.WF_restrict hWFq out₁.missed hsub, hsub⟩
            · exact ⟨by simp, DetPairRetryState.WF_empty _ _ _ _ _ _, Finset.empty_subset _⟩
          constructor
          · intro τq
            have hout_all :
                (AdaptiveBatchProtocol.transcriptOut τq).passedState.groups.length ≤ 2 * k ∧
                (AdaptiveBatchProtocol.transcriptOut τq).passedState.active ⊆ curSt.active ∧
                (AdaptiveBatchProtocol.transcriptOut τq).passedState.WF p_pos a m_max t_min 1 ∧
                (AdaptiveBatchProtocol.transcriptOut τq).missed ⊆ curSt.active := by
              refine detPairTranscriptOut_of_eq hc_eq (fun o : DetPairRetryOut n m₀ =>
                o.passedState.groups.length ≤ 2 * k ∧ o.passedState.active ⊆ curSt.active ∧
                o.passedState.WF p_pos a m_max t_min 1 ∧ o.missed ⊆ curSt.active) (fun τ' => ?_) τq
              obtain ⟨τ₁, τ₂, heq1⟩ := protoBind_transcriptOut_exists _ _ τ'
              obtain ⟨τ₂', heq2⟩ := protoMap_transcriptOut_exists _ _ τ₂
              rw [heq1, heq2]
              have s1 := h1.1 τ₁
              have hm := hmiss_wf (AdaptiveBatchProtocol.transcriptOut τ₁)
              have s2 := (ih qIdx qFin qE hqE G_q _ hm.1 hm.2.1).1 τ₂'
              refine ⟨?_, Finset.union_subset s1.2.1 (s2.2.1.trans hm.2.2),
                DetPairRetryState.WF_merge s1.2.2.1 s2.2.2.1,
                s2.2.2.2.1.trans hm.2.2⟩
              dsimp only [DetPairRetryState.merge]
              rw [List.length_append]
              have g1 := s1.1; have g2 := s2.1; omega
            have hcop : AdaptiveBatchProtocol.transcriptCopies τq ≤ qCap := by
              refine detPairTranscriptCopies_le_of_eq hc_eq qCap (fun τ' => ?_) τq
              rw [hqCap_eq]
              exact pairBindCopies _ _ (fun τ₁ => (h1.1 τ₁).2.2.2.2)
                (fun τ₁ τ₂ => by
                  have hm := hmiss_wf (AdaptiveBatchProtocol.transcriptOut τ₁)
                  exact pairMapCopies _ _
                    (fun τ₂' => ((ih qIdx qFin qE hqE G_q _ hm.1 hm.2.1).1 τ₂').2.2.2.2) τ₂) τ'
            exact ⟨hout_all.1, hout_all.2.1, hout_all.2.2.1, hout_all.2.2.2, hcop⟩
          · intro ρ
            refine ProtoOutTVLe.of_proto_eq hc_eq hi_eq ?_
            refine ProtoOutTVLe.mono (ε₁ := (cap1 : ℝ) * err_copy + (cap1 : ℝ) * err_copy) ?_
              (by rw [hqCap_eq]; push_cast; ring_nf; exact le_rfl)
            refine ProtoOutTVLe.protoBind (h1.2 ρ) (fun τ₁ => ?_)
            have hm := hmiss_wf (AdaptiveBatchProtocol.transcriptOut τ₁)
            have h2 := (ih qIdx qFin qE hqE G_q _ hm.1 hm.2.1).2 ρ
            have hmiss_id :
                (if hsub : (AdaptiveBatchProtocol.transcriptOut τ₁).missed ⊆ curSt.active then
                    curSt.restrict (AdaptiveBatchProtocol.transcriptOut τ₁).missed hsub
                  else ⟨∅, [], fun _ h => False.elim (Finset.notMem_empty _ h), curSt.zPrev⟩).toIdeal =
                (if hsub : (AdaptiveBatchProtocol.transcriptOut τ₁).toIdeal.missed ⊆ curSt.toIdeal.active then
                    curSt.toIdeal.restrict (AdaptiveBatchProtocol.transcriptOut τ₁).toIdeal.missed hsub
                  else ⟨∅, [], fun _ h => False.elim (Finset.notMem_empty _ h), curSt.toIdeal.zPrev⟩) := by
              by_cases hsub : (AdaptiveBatchProtocol.transcriptOut τ₁).missed ⊆ curSt.active
              · have hsub' : (AdaptiveBatchProtocol.transcriptOut τ₁).toIdeal.missed ⊆ curSt.toIdeal.active := hsub
                rw [dite_eq_left hsub, dite_eq_left hsub']
                exact curSt.restrict_toIdeal _ hsub
              · have hsub' : ¬ (AdaptiveBatchProtocol.transcriptOut τ₁).toIdeal.missed ⊆ curSt.toIdeal.active := hsub
                rw [dite_eq_right hsub, dite_eq_right hsub']
                exact pairRetryState_ext_eq rfl rfl (fun _ h _ => False.elim (Finset.notMem_empty _ h)) rfl
            rw [hmiss_id] at h2
            exact ProtoOutTVLe.protoMap (π' := DetPairRetryOut.toIdeal) h2 (fun out₂ => by
              unfold DetPairRetryOut.toIdeal
              dsimp only
              rw [DetPairRetryState.merge_toIdeal]; rfl)
        · have hne_id : ¬ curSt.toIdeal.active.Nonempty := hne
          have hc_eq := detPairRetryQuarter_neg cSub qIdx qFin qE curSt hne
          have hi_eq := pairRetryQuarter_neg iSub qIdx qFin qE curSt.toIdeal hne_id
          constructor
          · intro τq
            have hout_all :
                (AdaptiveBatchProtocol.transcriptOut τq).passedState.groups.length ≤ 2 * k ∧
                (AdaptiveBatchProtocol.transcriptOut τq).passedState.active ⊆ curSt.active ∧
                (AdaptiveBatchProtocol.transcriptOut τq).passedState.WF p_pos a m_max t_min 1 ∧
                (AdaptiveBatchProtocol.transcriptOut τq).missed ⊆ curSt.active :=
              detPairTranscriptOut_of_eq hc_eq (fun o : DetPairRetryOut n m₀ =>
                o.passedState.groups.length ≤ 2 * k ∧ o.passedState.active ⊆ curSt.active ∧
                o.passedState.WF p_pos a m_max t_min 1 ∧ o.missed ⊆ curSt.active) (fun ⟨⟩ =>
                ⟨Nat.zero_le _, Finset.empty_subset _, DetPairRetryState.WF_empty _ _ _ _ _ _, Finset.empty_subset _⟩) τq
            exact ⟨hout_all.1, hout_all.2.1, hout_all.2.2.1, hout_all.2.2.2,
              detPairTranscriptCopies_le_of_eq hc_eq qCap (fun _ => Nat.zero_le _) τq⟩
          · intro ρ
            refine ProtoOutTVLe.of_proto_eq hc_eq hi_eq ?_
            intro f _ _


            rw [halt_probExpect (f := fun o : DetPairRetryOut n m₀ => f o.toIdeal), halt_probExpect (f := f)]
            have heq : (DetPairRetryOut.mk (n := n) ⟨∅, [], fun _ h => False.elim (Finset.notMem_empty _ h), curSt.zPrev⟩ ∅ (fun _ => none)).toIdeal =
                PairRetryOut.mk (n := n) ⟨∅, [], fun _ h => False.elim (Finset.notMem_empty _ h), curSt.toIdeal.zPrev⟩ ∅ (fun _ => none) := by
              refine congrArg (fun st => PairRetryOut.mk st _ _) ?_
              exact pairRetryState_ext_eq rfl rfl (fun _ h _ => False.elim (Finset.notMem_empty _ h)) rfl
            rw [heq, sub_self, abs_zero]
            exact mul_nonneg (Nat.cast_nonneg _) herr_nn
      -- Apply the abstract 4-quarter combinators with exact caps `C₀`, `C₁`, `C₃`!
      let C₀ : ℕ := 2 * (k * G_in * pairN a + (9 * k ^ 3 - 6 * k ^ 2) * pairN a +
        2 * k * 2 ^ (r + 1) * pauliV a 1)
      let C₁ : ℕ := 2 * (k * (2 * k) * pairN a + (9 * k ^ 3 - 6 * k ^ 2) * pairN a +
        2 * k * 2 ^ (r + 1) * pauliV a 1)
      let C₃ : ℕ := 2 * (k * (2 * k) * pairN a + (9 * k ^ 3 - 6 * k ^ 2) * pairN a +
        (if isFinal then 5 else 2) * k * E_end * pauliV a 1)
      have hsum_cap : C₀ + 2 * C₁ + C₃ ≤ subCap := by
        have h69 : 6 * k ^ 2 ≤ 9 * k ^ 3 := by nlinarith [hk1]
        have h69n : 6 * k ^ 2 * pairN a ≤ 9 * k ^ 3 * pairN a := Nat.mul_le_mul_right _ h69
        have h4kv : 2 * k * 2 ^ (r + 1) * pauliV a 1 ≤ 2 * k ^ 2 * pairN a := by
          rw [h2k_eq]; nlinarith [h2V]
        have hsub : (9 * k ^ 3 - 6 * k ^ 2) * pairN a = 9 * k ^ 3 * pairN a - 6 * k ^ 2 * pairN a :=
          Nat.sub_mul _ _ _
        have h2kG : 2 * (k * G_in * pairN a) = 2 * k * G_in * pairN a := by ring
        have h2k2 : k * (2 * k) * pairN a = 2 * k ^ 2 * pairN a := by ring
        have h2_9 : 2 * (9 * k ^ 3 * pairN a) = 18 * k ^ 3 * pairN a := by ring
        have h2_6 : 2 * (6 * k ^ 2 * pairN a) = 12 * k ^ 2 * pairN a := by ring
        have h12 : 12 * k ^ 2 * pairN a = 4 * k ^ 2 * pairN a + 8 * k ^ 2 * pairN a := by ring
        have h8eq : 8 * k ^ 2 * pairN a = 4 * k ^ 2 * pairN a + 4 * k ^ 2 * pairN a := by ring
        have h2_2 : 2 * (2 * k ^ 2 * pairN a) = 4 * k ^ 2 * pairN a := by ring
        have hC₀_le : C₀ + 8 * k ^ 2 * pairN a ≤ 2 * k * G_in * pairN a + 18 * k ^ 3 * pairN a := by
          dsimp only [C₀]; rw [hsub]
          have hd : 2 * (k * G_in * pairN a + (9 * k ^ 3 * pairN a - 6 * k ^ 2 * pairN a) + 2 * k * 2 ^ (r + 1) * pauliV a 1) =
              2 * (k * G_in * pairN a) + (2 * (9 * k ^ 3 * pairN a) - 2 * (6 * k ^ 2 * pairN a)) + 2 * (2 * k * 2 ^ (r + 1) * pauliV a 1) := by
            rw [Nat.mul_add, Nat.mul_add, Nat.mul_sub_left_distrib]
          rw [hd, h2kG, h2_9, h2_6]; omega
        have hC₁_le : C₁ + 4 * k ^ 2 * pairN a ≤ 18 * k ^ 3 * pairN a := by
          dsimp only [C₁]; rw [hsub, h2k2]
          have hd : 2 * (2 * k ^ 2 * pairN a + (9 * k ^ 3 * pairN a - 6 * k ^ 2 * pairN a) + 2 * k * 2 ^ (r + 1) * pauliV a 1) =
              2 * (2 * k ^ 2 * pairN a) + (2 * (9 * k ^ 3 * pairN a) - 2 * (6 * k ^ 2 * pairN a)) + 2 * (2 * k * 2 ^ (r + 1) * pauliV a 1) := by
            rw [Nat.mul_add, Nat.mul_add, Nat.mul_sub_left_distrib]
          rw [hd, h2_2, h2_9, h2_6]; omega
        have hC₃_le : C₃ + 8 * k ^ 2 * pairN a ≤ 18 * k ^ 3 * pairN a +
            (if isFinal then 5 else 2) * (2 * k) * E_end * pauliV a 1 := by
          dsimp only [C₃]; rw [hsub, h2k2]
          have hfin : 2 * ((if isFinal then 5 else 2) * k * E_end * pauliV a 1) =
              (if isFinal then 5 else 2) * (2 * k) * E_end * pauliV a 1 := by ring
          have hd : 2 * (2 * k ^ 2 * pairN a + (9 * k ^ 3 * pairN a - 6 * k ^ 2 * pairN a) + (if isFinal then 5 else 2) * k * E_end * pauliV a 1) =
              2 * (2 * k ^ 2 * pairN a) + (2 * (9 * k ^ 3 * pairN a) - 2 * (6 * k ^ 2 * pairN a)) + 2 * ((if isFinal then 5 else 2) * k * E_end * pauliV a 1) := by
            rw [Nat.mul_add, Nat.mul_add, Nat.mul_sub_left_distrib]
          rw [hd, h2_2, h2_9, h2_6, hfin]; omega
        have hsubCap_2 : subCap + 24 * k ^ 2 * pairN a =
            2 * k * G_in * pairN a + 72 * k ^ 3 * pairN a +
              (if isFinal then 5 else 2) * (2 * k) * E_end * pauliV a 1 := by
          dsimp only [subCap]; rw [h2k_eq]
          have hsub2 : (9 * (2 * k) ^ 3 - 6 * (2 * k) ^ 2) * pairN a =
              72 * k ^ 3 * pairN a - 24 * k ^ 2 * pairN a := by
            rw [Nat.sub_mul]; congr 1 <;> ring
          have h2472 : 24 * k ^ 2 * pairN a ≤ 72 * k ^ 3 * pairN a :=
            Nat.mul_le_mul_right _ (by nlinarith [hk1])
          rw [hsub2]; omega
        have h24eq : 8 * k ^ 2 * pairN a + 2 * (4 * k ^ 2 * pairN a) + 8 * k ^ 2 * pairN a = 24 * k ^ 2 * pairN a := by ring
        have h72eq : 18 * k ^ 3 * pairN a + 2 * (18 * k ^ 3 * pairN a) + 18 * k ^ 3 * pairN a = 72 * k ^ 3 * pairN a := by ring
        omega
      have hQ₀_spec := fun curSt hcur hwf => by
        simpa only [Bool.false_eq_true, ↓reduceIte] using hQ_all idx false (2 ^ (r + 1)) h2k_pos G_in curSt hcur hwf
      have hQ₁_spec := fun qIdx curSt hcur hwf => by
        simpa only [Bool.false_eq_true, ↓reduceIte] using hQ_all qIdx false (2 ^ (r + 1)) h2k_pos (2 * k) curSt hcur hwf
      have hQ₃_spec := fun curSt hcur hwf => hQ_all (idx + 3 * 4 ^ r) isFinal E_end hE (2 * k) curSt hcur hwf
      constructor
      · intro τ
        have hinv := detPair_fourQuarters_inv p_pos a m_max t_min cQ C₀ C₁ C₃
          (2 * k) G_in r idx isFinal E_end cst hG hWF
          (fun curSt hcur hwf => (hQ₀_spec curSt hcur hwf).1)
          (fun qIdx curSt hcur hwf => (hQ₁_spec qIdx curSt hcur hwf).1)
          (fun curSt hcur hwf => (hQ₃_spec curSt hcur hwf).1) τ
        exact ⟨hinv.1.trans_eq h2k_eq.symm, hinv.2.1, hinv.2.2.1, hinv.2.2.2.1,
          hinv.2.2.2.2.trans hsum_cap⟩
      · intro ρ
        have htv := detPair_fourQuarters_tv p_pos a m_max t_min cQ iQ C₀ C₁ C₃ (2 * k) G_in err_copy
          r idx isFinal E_end cst hG hWF (AdaptiveBatchProtocol.iidSupply ρ)
          (fun curSt hcur hwf τq => let s := (hQ₀_spec curSt hcur hwf).1 τq; ⟨s.1, s.2.2.1⟩)
          (fun qIdx curSt hcur hwf τq => let s := (hQ₁_spec qIdx curSt hcur hwf).1 τq; ⟨s.1, s.2.2.1⟩)
          (fun curSt hcur hwf => (hQ₀_spec curSt hcur hwf).2 ρ)
          (fun qIdx curSt hcur hwf => (hQ₁_spec qIdx curSt hcur hwf).2 ρ)
          (fun curSt hcur hwf => (hQ₃_spec curSt hcur hwf).2 ρ)
        exact htv.mono (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hsum_cap) herr_nn)

/-- Exact integer comparison used in the initial Bell screening step. -/
def detPairInitialPass (p z : RatPair) : Bool :=
  (p.mul ⟨1, 2, by norm_num⟩).leCheck z.abs

private lemma detPairInitialPass_iff (p z : RatPair) :
    detPairInitialPass p z = true ↔ p.toReal / 2 ≤ |z.toReal| := by
  rw [detPairInitialPass, RatPair.leCheck_eq_decide, decide_eq_true_eq, RatPair.toReal_mul, RatPair.toReal_abs]
  have hh : (⟨1, 2, by norm_num⟩ : RatPair).toReal = 1 / 2 := by simp [RatPair.toReal]
  rw [hh, mul_one_div]

/-- Initial Bell screening and all four-quarter retries of one PairNoCap round. -/

noncomputable def detPairRoundProto (synth : UniformFiniteSynth1)
    {n m₀ : ℕ} (P_pos : Fin m₀ → PauliString n)
    (R aExp : ℕ) (ha_le : (2 : ℝ) ^ (-(aExp : ℤ)) ≤ 1 / 8)
    (hm₀ : 1 ≤ m₀) (p_pos_rat : Fin m₀ → RatPair)
    (R_trot p_sk p_bits : ℕ) :
    AdaptiveBatchProtocol (QubitVec n) (DetPairRetryOut n m₀) 2 :=
  let ν := 2 ^ R
  let H := ν ^ 2
  let a := (2 : ℝ) ^ (-(aExp : ℤ))
  let C₀ := detPairColdStartCircuit P_pos H aExp
  let V_ν := pauliV a ν
  protoBind
    (protoRepeat V_ν (C₀.detPairBellCompareProto synth R_trot p_sk p_bits))
    fun bellOuts =>
      let z₀ : Fin m₀ → RatPair := fun i => bellTallyRat (le_max_left 1 _) (P_pos i) bellOuts
      let initActive : Finset (Fin m₀) := Finset.univ.filter fun i => detPairInitialPass (p_pos_rat i) (z₀ i) = true
      let initMiss : Finset (Fin m₀) := Finset.univ \ initActive
      let initState : DetPairRetryState n m₀ :=
        { active := initActive
          groups := [⟨m₀, C₀⟩]
          assign := fun i _ => ⟨⟨0, by simp⟩, i⟩
          zPrev := z₀ }
      protoMap (fun out : DetPairRetryOut n m₀ =>
        { passedState := out.passedState
          missed := initMiss ∪ out.missed
          voteSign := out.voteSign })
        (detPairRetrySubProto synth P_pos R aExp ha_le hm₀ p_pos_rat R_trot p_sk p_bits R 0 true ν initState)

/-- Copies and uniform TV error for one deterministic round, including Bell screening. -/

theorem detPairRoundProto_spec (synth : UniformFiniteSynth1)
    {n m₀ m_max : ℕ} (P_pos : Fin m₀ → PauliString n)
    (R : ℕ) (hR : 2 ≤ R) (aExp : ℕ) (ha_le : (2 : ℝ) ^ (-(aExp : ℤ)) ≤ 1 / 8)
    (hm₀ : 1 ≤ m₀) (hm₀_le : m₀ ≤ m_max)
    (p_pos_rat : Fin m₀ → RatPair) (hp_pos : ∀ i : Fin m₀, 0 < (p_pos_rat i).toReal)
    {α_pulse : ℝ} (hα : 0 < α_pulse) (R_trot p_sk p_bits : ℕ) (hR_trot : 1 ≤ R_trot) (hp_sk : 1 ≤ p_sk)
    (hD2 : (pairPulseD ((2 : ℝ) ^ (-(aExp : ℤ))) m_max
      (pauliStartStrength ((2 ^ R) ^ 2) m_max ((2 : ℝ) ^ (-(aExp : ℤ)))) 1) ^ 2 /
        (2 * (R_trot : ℝ)) ≤ α_pulse / 2)
    (hsyn : (R_trot : ℝ) * ((6 * m_max : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_sk : ℝ)) ≤ α_pulse / 2) :
    let a := (2 : ℝ) ^ (-(aExp : ℤ))
    let p_pos := fun i => (p_pos_rat i).toReal
    let ha_pos : 0 < a := by positivity
    let ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)) := ⟨aExp, rfl⟩
    let ν := 2 ^ R
    let H := ν ^ 2
    let t_min := pauliStartStrength H m_max a
    let err_copy := pairCopyTVErr a m_max t_min 1 α_pulse p_bits
    let P_rd := detPairRoundProto synth P_pos R aExp ha_le hm₀ p_pos_rat R_trot p_sk p_bits
    (∀ τ : P_rd.Transcript, AdaptiveBatchProtocol.transcriptCopies τ ≤ 9 * pairN a * ν ^ 3) ∧
    (∀ ρ : MState (QubitVec n),
      ProtoOutTVLe DetPairRetryOut.toIdeal P_rd
        (pairRoundProto P_pos R a ha_pos ha_le ha_pow hm₀ p_pos)
        (AdaptiveBatchProtocol.iidSupply ρ) (((9 * pairN a * ν ^ 3 : ℕ) : ℝ) * err_copy)) := by
  intro a p_pos ha_pos ha_pow ν H t_min err_copy P_rd
  have hν4 : 4 ≤ ν := by
    dsimp only [ν]; calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ R := Nat.pow_le_pow_right (by norm_num) hR
  have hH1 : 1 ≤ H := Nat.one_le_pow 2 _ (Nat.one_le_pow R 2 (by norm_num))
  have hm_max_pos : 1 ≤ m_max := le_trans hm₀ hm₀_le
  have ht_min_pos : 0 < t_min := (pauliStartStrength_spec hH1 hm_max_pos ha_pos).1
  have h2V : 2 * pauliV a 1 ≤ pairN a := (pairParams_bounds ha_pos ha_le ha_pow).2.2.2.2.1
  have hS1 : 1 ≤ pauliS a := pair_pauliS_ge_one ha_pos ha_le ha_pow
  have hVν_le : pauliV a ν ≤ ν * pauliV a 1 := detPair_pauliV_le_mul_one ν (by omega)
  let C₀ := detPairColdStartCircuit P_pos H aExp
  have hC0_u_le1 : C₀.u ≤ 1 := by
    have h0 := detPairScheduleStrength_bounds hH1 hm₀ hm₀_le ha_pos ha_le 0
    have hEq : pauliScheduleStrength H m₀ a 0 = C₀.u := by
      change _ = C₀.toIdeal.u
      rw [detPairColdStartCircuit_toIdeal P_pos H aExp hH1 hm₀]
      unfold pauliScheduleStrength; rw [ite_eq_left (by omega : 0 < H)]
      simp [pairColdStartCircuit, a]
    linarith [h0.2]
  have hC0_cF : ∀ l : Fin C₀.L_mix, ∑ i : Fin m₀, |(C₀.cF l i).toReal| ≤ 0 := fun _ => by
    simp [C₀, detPairColdStartCircuit, RatPair.toReal, RatPair.ofNat]
  have hDf_nn : 0 ≤ pairVerifFieldBound a m_max t_min 1 := by unfold pairVerifFieldBound; positivity
  have hC0_tv : ∀ ρ : MState (QubitVec n),
      ProtoOutTVLe id (C₀.detPairBellCompareProto synth R_trot p_sk p_bits)
        (pairColdStartCircuit P_pos H a hH1 hm₀ ha_pos).bellCompareProto
        (AdaptiveBatchProtocol.iidSupply ρ) (2 * err_copy) := fun ρ => by
    have htv := C₀.detPairBellCompareProto_tv synth R_trot p_sk p_bits hR_trot hp_sk
      (a := a) ht_min_pos hm₀_le hC0_u_le1 (fun l => (hC0_cF l).trans hDf_nn) hD2 hsyn ρ
    rw [detPairColdStartCircuit_toIdeal P_pos H aExp hH1 hm₀] at htv
    refine htv.mono ?_
    dsimp only [err_copy, pairCopyTVErr]
    have hL_eq : (C₀.L_mix : ℝ) = 1 := Nat.cast_one
    have hS_ge1 : (1 : ℝ) ≤ (pauliS a : ℝ) := Nat.one_le_cast.mpr hS1
    have hm_le_r : (m₀ : ℝ) ≤ (m_max : ℝ) := Nat.cast_le.mpr hm₀_le
    have hu_abs : |C₀.u| ≤ 1 := by rw [abs_of_pos (show 0 < C₀.u by unfold DetPairVerifCircuit.u; positivity)]; exact hC0_u_le1
    have hum : |C₀.u| * (m₀ : ℝ) / 2 ≤ 1 * (m_max : ℝ) / 2 := by
      have := mul_le_mul hu_abs hm_le_r (Nat.cast_nonneg _) zero_le_one; linarith
    have h2p : (0 : ℝ) ≤ (2 : ℝ) ^ (-(p_bits : ℝ)) := by positivity
    have hnn1 : 0 ≤ (m_max : ℝ) * (max 1 (Nat.ceil (1 / t_min)) : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ)) := by positivity
    have herr0 : 0 ≤ ((pauliS a : ℝ) + (m_max : ℝ) * (max 1 (Nat.ceil (1 / t_min)) : ℝ) +
        pairVerifFieldBound a m_max t_min 1 + 1 * (m_max : ℝ) / 2) * (2 : ℝ) ^ (-(p_bits : ℝ)) + α_pulse := by positivity
    rw [hL_eq]; nlinarith
  let subCapR : ℕ :=
    ν * 1 * pairN a + (9 * ν ^ 3 - 6 * ν ^ 2) * pairN a + 5 * ν * ν * pauliV a 1
  have htot_cap : 2 * pauliV a ν + subCapR ≤ 9 * pairN a * ν ^ 3 := by
    have h1 : 2 * pauliV a ν ≤ 2 * (ν * pauliV a 1) := Nat.mul_le_mul_left 2 hVν_le
    have h2V_1 : 2 * (ν * pauliV a 1) ≤ ν * pairN a := by nlinarith [h2V]
    have h2V_2 : 5 * ν * ν * pauliV a 1 ≤ 3 * ν ^ 2 * pairN a := by nlinarith [h2V]
    have hν2 : 2 * ν * pairN a ≤ 3 * ν ^ 2 * pairN a :=
      Nat.mul_le_mul_right _ (by nlinarith [hν4])
    have hsub6 : (9 * ν ^ 3 - 6 * ν ^ 2) * pairN a = 9 * ν ^ 3 * pairN a - 6 * ν ^ 2 * pairN a :=
      Nat.sub_mul _ _ _
    have h69 : 6 * ν ^ 2 * pairN a ≤ 9 * ν ^ 3 * pairN a :=
      Nat.mul_le_mul_right _ (by nlinarith [hν4])
    dsimp only [subCapR]; rw [hsub6]
    have hcomm : 9 * pairN a * ν ^ 3 = 9 * ν ^ 3 * pairN a := by ring
    have h1m : ν * 1 * pairN a = ν * pairN a := by ring
    have h2v : ν * pairN a + ν * pairN a = 2 * ν * pairN a := by ring
    have h6eq : 3 * ν ^ 2 * pairN a + 3 * ν ^ 2 * pairN a = 6 * ν ^ 2 * pairN a := by ring
    rw [hcomm, h1m]; omega
  have hinit_wf : ∀ bellOuts : Fin (pauliV a ν) → (Fin n → Qubit × Qubit),
      let z₀ : Fin m₀ → RatPair := fun i => bellTallyRat (V := pauliV a ν) (le_max_left 1 _) (P_pos i) bellOuts
      let initActive : Finset (Fin m₀) := Finset.univ.filter fun i => detPairInitialPass (p_pos_rat i) (z₀ i) = true
      DetPairRetryState.WF p_pos a m_max t_min 1
        ⟨initActive, [⟨m₀, C₀⟩], fun i _ => ⟨⟨0, by simp⟩, i⟩, z₀⟩ := fun bellOuts => by
    refine ⟨fun g => by fin_cases g; exact hm₀_le,
      fun g => by fin_cases g; exact hS1,
      fun g l => by fin_cases g; exact (hC0_cF l).trans hDf_nn,
      fun i hi => (detPairInitialPass_iff _ _).mp (Finset.mem_filter.mp hi).2⟩
  have hsub_spec := fun bellOuts =>
    detPairRetrySubProto_spec synth P_pos R aExp ha_le hm₀ hm₀_le p_pos_rat hp_pos hα R_trot p_sk p_bits hR_trot hp_sk hD2 hsyn
      R 0 true ν (by omega) 1 _ (by simp) (hinit_wf bellOuts)
  constructor
  · intro τ
    refine (protoBind_transcriptCopies_le (C₁ := 2 * pauliV a ν) (C₂ := subCapR) _ _
      (fun τ1 => (protoRepeat_copies_le (pauliV a ν) _
        (fun τc => C₀.detPairBellCompareProto_copies synth R_trot p_sk p_bits τc) τ1).trans_eq (by ring))
      (fun bellOuts τ2 => pairMapCopies _ _
        (fun τs => ((hsub_spec bellOuts).1 τs).2.2.2.2) τ2) τ).trans htot_cap
  · intro ρ
    dsimp only [P_rd, detPairRoundProto, pairRoundProto]
    have herr_nn : 0 ≤ err_copy := by dsimp only [err_copy, pairCopyTVErr, pairVerifFieldBound]; positivity
    refine ProtoOutTVLe.mono (ε₁ := ((pauliV a ν : ℝ) * (2 * err_copy)) + (subCapR : ℝ) * err_copy) ?_ ?_
    · refine ProtoOutTVLe.protoBindVal (πα := id) (πβ := DetPairRetryOut.toIdeal)
        (ProtoOutTVLe.protoRepeat (hC0_tv ρ) (pauliV a ν)) (fun bellOuts => ?_)
      have hsub_tv := (hsub_spec bellOuts).2 ρ
      let z₀ : Fin m₀ → RatPair := fun i => bellTallyRat (V := pauliV a ν) (le_max_left 1 _) (P_pos i) bellOuts
      have hz (i : Fin m₀) : (z₀ i).toReal =
          (pauliV a ν : ℝ)⁻¹ * ∑ s' : Fin (pauliV a ν), bellPauliSign (P_pos i) (bellOuts s') / 4 :=
        bellTallyRat_toReal (V := pauliV a ν) (le_max_left 1 _) (P_pos i) bellOuts
      have hpass_eq : (Finset.univ.filter fun i : Fin m₀ => detPairInitialPass (p_pos_rat i) (z₀ i) = true) =
          (Finset.univ.filter fun i : Fin m₀ =>
            p_pos i / 2 ≤ |(pauliV a ν : ℝ)⁻¹ * ∑ s' : Fin (pauliV a ν), bellPauliSign (P_pos i) (bellOuts s') / 4|) := by
        ext i
        simp only [Finset.mem_filter, detPairInitialPass_iff, hz, p_pos]
      have hinit_id :
          ({ active := Finset.univ.filter fun i : Fin m₀ => detPairInitialPass (p_pos_rat i) (z₀ i) = true,
             groups := [⟨m₀, C₀⟩],
             assign := fun i _ => ⟨⟨0, by simp⟩, i⟩,
             zPrev := z₀ } :
            DetPairRetryState n m₀).toIdeal =
          { active := Finset.univ.filter fun i : Fin m₀ =>
                p_pos i / 2 ≤ |(pauliV a ν : ℝ)⁻¹ * ∑ s' : Fin (pauliV a ν), bellPauliSign (P_pos i) (bellOuts s') / 4|,
            groups := [⟨m₀, pairColdStartCircuit P_pos H a hH1 hm₀ ha_pos⟩],
            assign := fun i _ => ⟨⟨0, by simp⟩, i⟩,
            zPrev := fun i => (pauliV a ν : ℝ)⁻¹ * ∑ s' : Fin (pauliV a ν), bellPauliSign (P_pos i) (bellOuts s') / 4 } := by
        refine pairRetryState_ext_eq hpass_eq ?_ (fun i hi _ => by
          dsimp only [DetPairRetryState.toIdeal]; exact ⟨rfl, HEq.rfl⟩) (funext hz)
        change ([⟨m₀, C₀.toIdeal⟩] : List (Σ m_g, PairVerifCircuit n m_g)) =
          [⟨m₀, pairColdStartCircuit P_pos H a hH1 hm₀ ha_pos⟩]
        rw [detPairColdStartCircuit_toIdeal P_pos H aExp hH1 hm₀]
      rw [hinit_id] at hsub_tv
      refine ProtoOutTVLe.protoMap (π' := DetPairRetryOut.toIdeal) hsub_tv (fun o => ?_)
      change PairRetryOut.mk _ ((_ \ _) ∪ _) _ = _
      rw [hpass_eq]
      rfl
    · have hle : ((2 * pauliV a ν + subCapR : ℕ) : ℝ) ≤ ((9 * pairN a * ν ^ 3 : ℕ) : ℝ) :=
        Nat.cast_le.mpr htot_cap
      have hrew : (pauliV a ν : ℝ) * (2 * err_copy) + (subCapR : ℝ) * err_copy =
          ((2 * pauliV a ν + subCapR : ℕ) : ℝ) * err_copy := by push_cast; ring
      rw [hrew]; exact mul_le_mul_of_nonneg_right hle herr_nn

end WUP.PauliTomography
