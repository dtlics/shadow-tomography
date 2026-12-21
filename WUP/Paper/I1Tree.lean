import WUP.Paper.I1Finite

/-! Lemma I.1 for finite trees with an arbitrary hidden prior. -/

noncomputable section
namespace WUP.LowerBounds.MeasurableAdaptiveProtocol
open WUP.Foundations Finset Classical MeasureTheory
open scoped ENNReal

variable {d Out ι α : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    [MeasurableSpace ι] [Fintype α]

lemma measurable_extendedDiscreteKL (p : ProbDistribution α) (q : ι → ProbDistribution α)
    (hm : ∀ y, Measurable (fun i => (q i y : ℝ))) :
    Measurable (fun i => extendedDiscreteKL p (q i)) := by
  have hs : MeasurableSet {i | AbsCont p (q i)} := by
    unfold AbsCont
    rw [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro y
    by_cases hy : (p y : ℝ) = 0
    · simp [hy]
    · simp only [hy, imp_false]
      exact (measurableSet_eq_fun (hm y) (measurable_const (a := (0 : ℝ)))).compl
  unfold extendedDiscreteKL
  refine Measurable.ite hs (Measurable.ennreal_ofReal ?_) measurable_const
  unfold klDiv
  refine Finset.measurable_fun_sum _ fun y _ => ?_
  by_cases hy : (p y : ℝ) = 0
  · simp only [hy, ↓reduceIte]
    exact measurable_const
  · simp only [hy, ↓reduceIte]
    exact measurable_const.mul (measurable_const.div (hm y)).log

lemma ae_absCont_of_extendedDiscreteKL_le (μ : Measure ι) (p : ProbDistribution α)
    (q : ι → ProbDistribution α) (hm : ∀ y, Measurable (fun i => (q i y : ℝ)))
    {h : ℝ} (hb : (∫⁻ i, extendedDiscreteKL p (q i) ∂μ) ≤ ENNReal.ofReal h) :
    ∀ᵐ i ∂μ, AbsCont p (q i) := by
  filter_upwards [ae_lt_top (measurable_extendedDiscreteKL p q hm)
    (lt_of_le_of_lt hb ENNReal.ofReal_lt_top).ne] with i hi
  by_contra hn
  simp [extendedDiscreteKL, hn] at hi

lemma measurable_tree_law (Q : AdaptiveBatchProtocol d Out B) (alt : ι → MState d)
    (hm : ∀ (k m : ℕ) (Λ : POVM (Fin m) (Fin k → d)) (y : Fin m),
      Measurable (fun i => (Λ.measure (alt i ⊗ᴹ^ k) y : ℝ))) (t : Q.Transcript) :
    Measurable (fun i => (Q.transcriptLaw (AdaptiveBatchProtocol.iidSupply (alt i)) t : ℝ)) := by
  induction Q with
  | halt out =>
    change Measurable (fun _ : ι => (ProbDistribution.constant PUnit.unit t : ℝ))
    exact measurable_const
  | step k hk m hm' Λ next ih =>
    rcases t with ⟨y,t⟩
    exact (hm k m Λ y).mul (ih y t)

private lemma extKL_self (p : ProbDistribution α) : extendedDiscreteKL p p = 0 := by
  have hk : klDiv p p = 0 := by
    refine sum_eq_zero fun y _ => ?_
    split_ifs with hp
    · rfl
    · rw [div_self hp, Real.log_one, mul_zero]
  simp [extendedDiscreteKL, absCont_refl, hk]

private lemma extKL_expect (p : ProbDistribution α) (f : α → ℝ) (hf : ∀ y, 0 ≤ f y) :
    ENNReal.ofReal (probExpect p f) = ∑ y, ENNReal.ofReal (p y : ℝ) * ENNReal.ofReal (f y) := by
  unfold probExpect
  rw [ENNReal.ofReal_sum_of_nonneg (fun y _ => mul_nonneg (prob_nonneg p y) (hf y))]
  exact sum_congr rfl fun y _ => ENNReal.ofReal_mul (prob_nonneg p y)


private lemma extKL_padded (ρ σ : MState d) {k m : ℕ} (hk1 : 1 ≤ k)
    (hk : k ≤ B) (Λ : POVM (Fin m) (Fin k → d))
    (hs : AbsCont ((padRepeatPOVM hk1 hk Λ).measure (ρ ⊗ᴹ^ (2 * B)))
      ((padRepeatPOVM hk1 hk Λ).measure (σ ⊗ᴹ^ (2 * B)))) :
    let r := (B + k - 1) / k
    extendedDiscreteKL (Λ.measure (ρ ⊗ᴹ^ k)) (Λ.measure (σ ⊗ᴹ^ k)) =
      ENNReal.ofReal (1 / (r : ℝ)) * extendedDiscreteKL
        ((padRepeatPOVM hk1 hk Λ).measure (ρ ⊗ᴹ^ (2 * B)))
        ((padRepeatPOVM hk1 hk Λ).measure (σ ⊗ᴹ^ (2 * B))) := by
  intro r
  have hr : 0 < r := Nat.div_pos (by omega) hk1
  let e : Fin (m ^ r) ≃ (Fin r → Fin m) :=
    (Fintype.equivFinOfCardEq (by simp : Fintype.card (Fin r → Fin m) = m ^ r)).symm
  have hac : AbsCont (Λ.measure (ρ ⊗ᴹ^ k)) (Λ.measure (σ ⊗ᴹ^ k)) := by
    intro y hy
    obtain ⟨z,hz⟩ := e.surjective (fun _ => y)
    have hw (τ : MState d) :
        ((padRepeatPOVM hk1 hk Λ).measure (τ ⊗ᴹ^ (2 * B)) z : ℝ) =
          (Λ.measure (τ ⊗ᴹ^ k) y : ℝ) ^ r := by
      rw [padRepeatPOVM_measure_eq hk1 hk Λ τ z]
      change (probProdPi (fun _ : Fin r => Λ.measure (τ ⊗ᴹ^ k)) (e z) : ℝ) = _
      rw [hz, probProdPi_apply]
      simp
    have ht := hs z
    rw [hw σ, hw ρ, hy, zero_pow hr.ne'] at ht
    exact eq_zero_of_pow_eq_zero (ht rfl)
  have hrew : klDiv ((padRepeatPOVM hk1 hk Λ).measure (ρ ⊗ᴹ^ (2 * B)))
      ((padRepeatPOVM hk1 hk Λ).measure (σ ⊗ᴹ^ (2 * B))) =
      klDiv (probProdPi (fun _ : Fin r => Λ.measure (ρ ⊗ᴹ^ k)))
        (probProdPi (fun _ : Fin r => Λ.measure (σ ⊗ᴹ^ k))) := by
    unfold klDiv
    rw [← Equiv.sum_comp e]
    refine sum_congr rfl fun z _ => ?_
    rw [padRepeatPOVM_measure_eq hk1 hk Λ ρ z, padRepeatPOVM_measure_eq hk1 hk Λ σ z]
  have hr' : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  unfold extendedDiscreteKL
  rw [ite_eq_left hac, ite_eq_left hs, hrew, klDiv_probProdPi _ _ (fun _ => hac),
    ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 / (r : ℝ))]
  simp [hr'.ne']

private lemma step_average_kl (ρ : MState d) (μ : Measure ι) (alt : ι → MState d)
    (hB : 0 < B)
    (hm : ∀ (k m : ℕ) (Λ : POVM (Fin m) (Fin k → d)) (y : Fin m),
      Measurable (fun i => (Λ.measure (alt i ⊗ᴹ^ k) y : ℝ)))
    {h : ℝ} (hh : 0 ≤ h)
    (h2B : ∀ (m : ℕ) (Λ : POVM (Fin m) (Fin (2 * B) → d)),
      (∫⁻ i, extendedDiscreteKL (Λ.measure (ρ ⊗ᴹ^ (2 * B)))
        (Λ.measure (alt i ⊗ᴹ^ (2 * B))) ∂μ) ≤ ENNReal.ofReal h)
    (k : ℕ) (hk : k ≤ B) (m : ℕ) (Λ : POVM (Fin m) (Fin k → d)) :
    (∫⁻ i, extendedDiscreteKL (Λ.measure (ρ ⊗ᴹ^ k)) (Λ.measure (alt i ⊗ᴹ^ k)) ∂μ) ≤
      ENNReal.ofReal ((h / B) * k) := by
  by_cases hk0 : k = 0
  · subst k
    have he : ∀ i, alt i ⊗ᴹ^ 0 = ρ ⊗ᴹ^ 0 := fun _ => Subsingleton.allEq _ _
    simp [he, extKL_self]
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
  let r := (B + k - 1) / k
  have hr : 0 < r := Nat.div_pos (by omega) hk1
  have hB_le_rk : B ≤ r * k := by
    have hdm : k * r + (B + k - 1) % k = B + k - 1 := Nat.div_add_mod (B + k - 1) k
    have hmod : (B + k - 1) % k < k := Nat.mod_lt _ hk1
    rw [mul_comm]
    omega
  let L := padRepeatPOVM hk1 hk Λ
  let p := L.measure (ρ ⊗ᴹ^ (2 * B))
  let q := fun i => L.measure (alt i ⊗ᴹ^ (2 * B))
  have hac := ae_absCont_of_extendedDiscreteKL_le μ p q (hm _ _ L) (h2B _ L)
  have hm' := measurable_extendedDiscreteKL p q (hm _ _ L)
  refine le_trans (b := ∫⁻ i, ENNReal.ofReal (1 / (r : ℝ)) * extendedDiscreteKL p (q i) ∂μ)
    (le_of_eq (lintegral_congr_ae ?_)) ?_
  · filter_upwards [hac] with i hi
    exact extKL_padded ρ (alt i) hk1 hk Λ hi
  · rw [lintegral_const_mul _ hm']
    refine le_trans (mul_le_mul_right (h2B _ L) _) ?_
    rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 / (r : ℝ))]
    apply ENNReal.ofReal_le_ofReal
    have hB' : (0 : ℝ) < B := Nat.cast_pos.mpr hB
    have hr' : (0 : ℝ) < r := Nat.cast_pos.mpr hr
    have hle : (B : ℝ) ≤ (r : ℝ) * (k : ℝ) := by exact_mod_cast hB_le_rk
    rw [div_mul_eq_mul_div, one_mul, div_mul_eq_mul_div, div_le_div_iff₀ hr' hB']
    nlinarith [mul_le_mul_of_nonneg_left hle hh]


private lemma extKL_nonneg {p q : ProbDistribution α} (hac : AbsCont p q) :
    0 ≤ klDiv p q := (show 0 ≤ 2 * (tvDist p q) ^ 2 by positivity).trans (pinsker_ineq hac)

open AdaptiveBatchProtocol in
private lemma extKL_step (k : ℕ) (hk : k ≤ B) (m : ℕ) (hm : 0 < m)
    (Λ : POVM (Fin m) (Fin k → d)) (next : Fin m → AdaptiveBatchProtocol d Out B)
    (s t : BatchSupply d B)
    (hs : AbsCont (Λ.measure (s k hk)) (Λ.measure (t k hk)))
    (hc : ∀ y, AbsCont ((next y).transcriptLaw s) ((next y).transcriptLaw t)) :
    extendedDiscreteKL (transcriptLaw (.step k hk m hm Λ next) s)
        (transcriptLaw (.step k hk m hm Λ next) t) =
      extendedDiscreteKL (Λ.measure (s k hk)) (Λ.measure (t k hk)) +
        ∑ y, ENNReal.ofReal (Λ.measure (s k hk) y : ℝ) *
          extendedDiscreteKL ((next y).transcriptLaw s) ((next y).transcriptLaw t) := by
  have ha : AbsCont (transcriptLaw (.step k hk m hm Λ next) s)
      (transcriptLaw (.step k hk m hm Λ next) t) := by
    intro ⟨y,u⟩ h0
    change (Λ.measure (t k hk) y : ℝ) * ((next y).transcriptLaw t u : ℝ) = 0 at h0
    change (Λ.measure (s k hk) y : ℝ) * ((next y).transcriptLaw s u : ℝ) = 0
    rcases mul_eq_zero.mp h0 with hy | hu
    · rw [hs y hy, zero_mul]
    · rw [hc y u hu, mul_zero]
  unfold extendedDiscreteKL
  rw [ite_eq_left ha, ite_eq_left hs, klDiv_transcriptLaw_step k hk m hm Λ next s t hs hc,
    ENNReal.ofReal_add (extKL_nonneg hs) (probExpect_nonneg _ fun y => extKL_nonneg (hc y)),
    extKL_expect _ _ (fun y => extKL_nonneg (hc y))]
  congr 1
  refine sum_congr rfl fun y _ => ?_
  rw [ite_eq_left (hc y)]

private lemma lintegral_weighted_sum (μ : Measure ι) (p : ProbDistribution α)
    (f : α → ι → ℝ≥0∞) (hm : ∀ y, Measurable (f y))
    (r : ℝ) (hr : 0 ≤ r) (c : α → ℝ) (hc : ∀ y, 0 ≤ c y)
    (hb : ∀ y, (∫⁻ i, f y i ∂μ) ≤ ENNReal.ofReal (r * c y)) :
    (∫⁻ i, ∑ y, ENNReal.ofReal (p y : ℝ) * f y i ∂μ) ≤
      ENNReal.ofReal (r * probExpect p c) := by
  rw [lintegral_finsetSum _ (f := fun y i => ENNReal.ofReal (p y : ℝ) * f y i)
      (fun y _ => measurable_const.mul (hm y)),
    ← probExpect_smul, extKL_expect _ _ (fun y => mul_nonneg hr (hc y))]
  refine sum_le_sum fun y _ => ?_
  rw [lintegral_const_mul _ (hm y)]
  exact mul_le_mul_right (hb y) _


/-- The reference law weights the continuation charges independently of the hidden
parameter. The exceptional null set for absolute continuity can vary by measurement. -/
theorem tree_average_kl (Q : AdaptiveBatchProtocol d Out B) (ρ : MState d)
    {ι : Type} [MeasurableSpace ι] (μ : Measure ι) [IsProbabilityMeasure μ]
    (alt : ι → MState d) (hB : 0 < B)
    (hm : ∀ (k m : ℕ) (Λ : POVM (Fin m) (Fin k → d)) (y : Fin m),
      Measurable (fun i => (Λ.measure (alt i ⊗ᴹ^ k) y : ℝ)))
    {h : ℝ} (hh : 0 ≤ h)
    (h2B : ∀ (m : ℕ) (Λ : POVM (Fin m) (Fin (2 * B) → d)),
      (∫⁻ i, extendedDiscreteKL (Λ.measure (ρ ⊗ᴹ^ (2 * B)))
        (Λ.measure (alt i ⊗ᴹ^ (2 * B))) ∂μ) ≤ ENNReal.ofReal h) :
    (∫⁻ i, extendedDiscreteKL (Q.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
      (Q.transcriptLaw (AdaptiveBatchProtocol.iidSupply (alt i))) ∂μ) ≤
      ENNReal.ofReal ((h / B) * Q.expectedCopies ρ) := by
  induction Q with
  | halt out =>
    have he : ∀ i, (AdaptiveBatchProtocol.halt out : AdaptiveBatchProtocol d Out B).transcriptLaw
        (AdaptiveBatchProtocol.iidSupply (alt i)) =
        (AdaptiveBatchProtocol.halt out : AdaptiveBatchProtocol d Out B).transcriptLaw
        (AdaptiveBatchProtocol.iidSupply ρ) := fun _ => rfl
    simp only [he, extKL_self, lintegral_zero, zero_le]
  | step k hk m hm' Λ next ih =>
    let s := AdaptiveBatchProtocol.iidSupply (B := B) ρ
    let t := fun i => AdaptiveBatchProtocol.iidSupply (B := B) (alt i)
    let p := Λ.measure (s k hk)
    let q := fun i => Λ.measure (t i k hk)
    let F := fun y i => extendedDiscreteKL ((next y).transcriptLaw s) ((next y).transcriptLaw (t i))
    let c := fun y => (next y).expectedCopies ρ
    let r := h / (B : ℝ)
    have hr : 0 ≤ r := by unfold r; positivity
    have hc : ∀ y, 0 ≤ c y :=
      fun y => probExpect_nonneg ((next y).transcriptLaw s)
        (f := fun u => (AdaptiveBatchProtocol.transcriptCopies u : ℝ)) (fun _ => Nat.cast_nonneg _)
    have hf : ∀ y, Measurable (F y) := fun y =>
      measurable_extendedDiscreteKL _ (fun i => (next y).transcriptLaw (t i))
        (measurable_tree_law (next y) alt hm)
    have hstep := step_average_kl ρ μ alt hB hm hh h2B k hk m Λ
    have ha := ae_absCont_of_extendedDiscreteKL_le μ p q (hm k m Λ) hstep
    have hb : ∀ᵐ i ∂μ, ∀ y, AbsCont ((next y).transcriptLaw s) ((next y).transcriptLaw (t i)) :=
      ae_all_iff.mpr fun y => ae_absCont_of_extendedDiscreteKL_le μ _ (fun i =>
        (next y).transcriptLaw (t i)) (measurable_tree_law (next y) alt hm) (ih y)
    refine le_trans (b := ∫⁻ i, extendedDiscreteKL p (q i) +
      ∑ y, ENNReal.ofReal (p y : ℝ) * F y i ∂μ) (le_of_eq (lintegral_congr_ae ?_)) ?_
    · filter_upwards [ha, hb] with i hi hj
      exact extKL_step k hk m hm' Λ next s (t i) hi hj
    · rw [lintegral_add_left (measurable_extendedDiscreteKL p q (hm k m Λ)),
        AdaptiveBatchProtocol.expectedCopies, AdaptiveBatchProtocol.expectedCopiesSupply_step]
      change _ ≤ ENNReal.ofReal (r * ((k : ℝ) + probExpect p c))
      rw [mul_add, ENNReal.ofReal_add (mul_nonneg hr (Nat.cast_nonneg k))
        (mul_nonneg hr (probExpect_nonneg p hc))]
      exact add_le_add hstep (lintegral_weighted_sum μ p F hf r hr c hc ih)

end WUP.LowerBounds.MeasurableAdaptiveProtocol
