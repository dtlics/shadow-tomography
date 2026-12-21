import WUP.GeneralTomography.StructuralGateSpace
import WUP.GeneralTomography.StructuralSynthesisTracedFresh
import WUP.GeneralTomography.StructuralMain2Polynomial

noncomputable section
namespace WUP.GeneralTomography
open WUP.Foundations WUP.BlockEncoding SynthesisWork FeedbackWords
open WUP.Foundations.CostedBatchProtocol WUP.WeakMeasurement
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def spaceTracedGeneration (U v V w : ℕ) (t : ℝ) :=
  16 * (t * (U * (t+1)^v)) + t + t * (V * (t+1)^w)

def spaceTracedPoly (C : ℝ) (d : ℕ) (A : ℝ) (b U v V w : ℕ) (n M S x y : ℝ) :=
  main2WorkPoly unconditionalFiniteSynthSpec C d n M S x y +
  11 * (M+y) * spaceTracedGeneration U v V w (A * ((n+1)*M*S*(2*x))^b)

theorem spaceTracedPoly_bound {n M S d b U v V w : ℕ} {ε δ C A cost gen : ℝ}
    (hM : 1 ≤ M) (he : 0 < ε) (he1 : ε ≤ 1) (hd : 0 < δ) (hd1 : δ ≤ 1)
    (hC : 1 ≤ C) (hA : 1 ≤ A) (hg : 0 ≤ gen)
    (ha : gen ≤ spaceTracedGeneration U v V w
      (A * (((n:ℝ)+1)*M*S/min ε (1/2))^b))
    (hc : let η := min ε (1/2)
          let L := C * (((n:ℝ)+1)*M*S/η)^d
          cost ≤ 11 * paperLog ((M:ℝ)/δ) * (L + peelingDispatchCost M (peelingLevels η) L) +
            structuralAmpPost M (8 * paperLog ((M:ℝ)/ε)) δ) :
    cost + ((2 * structuralAmpIndex M δ + 1 : ℕ) : ℝ) * gen ≤
      spaceTracedPoly C d A b U v V w n M S (1/ε) (paperLog (1/δ)) := by
  have hm : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hη : 0 < min ε (1/2) := lt_min he (by norm_num)
  have hclamp : 1/min ε (1/2) ≤ 2 * (1/ε) := by
    rw [← mul_div_assoc, div_le_div_iff₀ hη he]
    rcases min_choice ε (1/2) with e|e <;> rw [e] <;> linarith
  have hconf : paperLog ((M : ℝ) / δ) ≤ M + paperLog (1 / δ) := by
    have hlog := paperLog_le_self_of_ge_one hm
    unfold paperLog at hlog ⊢
    rw [Real.logb_div (by positivity) hd.ne', Real.logb_div (by norm_num) hd.ne', Real.logb_one]
    refine max_le (by linarith [show 1 ≤ max (1 : ℝ) (0 - Real.logb 2 δ) from le_max_left _ _]) ?_
    linarith [(le_max_right (1 : ℝ) (Real.logb 2 M)).trans hlog,
      le_max_right (1 : ℝ) (0 - Real.logb 2 δ)]
  have hp : 0 ≤ paperLog ((M : ℝ) / δ) := zero_le_one.trans (paperLog_ge_one _)
  have hr : ((2*structuralAmpIndex M δ+1 : ℕ) : ℝ) ≤
      11 * paperLog ((M : ℝ) / δ) / paperLog M := by
    have hzero : probEvent (ProbDistribution.constant (0 : Fin 1))
        (fun _ => ∃ i : Fin M, (1 : ℝ) < |(0 : ℝ) - 0|) = 0 := by
      unfold probEvent
      refine Finset.sum_eq_zero fun x hx => ?_
      rcases (Finset.mem_filter.mp hx).2 with ⟨_, hi⟩
      norm_num at hi
    exact (median_amp_runs_of_inv_sq (ε := 1) hM hd hd1 (ProbDistribution.constant (0 : Fin 1))
      (fun _ _ => 0) (fun _ => 0) (by rw [hzero]; positivity)).2
  have hr' := hr.trans (div_le_self (by positivity) (paperLog_ge_one _))
  have hw := (main2WorkPoly_joint (n:=n) (S:=S) (d:=d) unconditionalFiniteSynthSpec hM he he1 hd hC).2
  refine add_le_add (hc.trans hw) (mul_le_mul (hr'.trans
    (mul_le_mul_of_nonneg_left hconf (by norm_num))) (ha.trans ?_) hg
      (by have := paperLog_ge_one (1/δ); linarith))
  have hA' : 0 ≤ A := by linarith
  have hu : ((n:ℝ)+1)*M*S/min ε (1/2) ≤ ((n:ℝ)+1)*M*S*(2*(1/ε)) := by
    rw [← mul_one_div]
    exact mul_le_mul_of_nonneg_left hclamp (by positivity)
  unfold spaceTracedGeneration
  gcongr

def spaceCacheExtra {n M a S : ℕ} (C : Fin M → LocalGateCircuitDesc a n S) (k : ℕ) (η : ℝ) :=
  ∑ j : Fin (peelingLevels η), levelExtra C k j

lemma spaceCacheExtra_le : ∃ V w : ℕ, ∀ {n M a S k : ℕ} {η : ℝ}
    {C : Fin M → LocalGateCircuitDesc a n S} {O : Fin M → HermitianMat (QubitVec n) ℂ}
    (s : (j : Fin (peelingLevels η)) → SpaceFiniteLevel (ε:=η) C O k j) (t : ℝ),
    (sourceFreshTables s:ℝ) ≤ t → (spaceCacheExtra C k η:ℝ) ≤ t * (V * (t+1)^w) := by
  obtain ⟨V,w,h⟩ := levelExtra_le
  refine ⟨V,w,?_⟩
  intro n M a S k η C O s t ht
  have hu : (∑ j : Fin (peelingLevels η), levelCacheCost C k j) ≤ sourceFreshTables s :=
    Finset.sum_le_sum fun j _ => Nat.le_add_right _ _
  have hx : spaceCacheExtra C k η ≤ sourceFreshTables s * (V * (sourceFreshTables s+1)^w) :=
    (sum_scale hu fun j hj => h C k j hj).trans (Nat.mul_le_mul_right _ hu)
  have hy := (Nat.cast_le (α:=ℝ)).mpr hx
  push_cast at hy
  refine hy.trans ?_
  have ht' := (Nat.cast_nonneg _).trans ht
  gcongr

lemma scaleStageWork {J U v : ℕ} (count : Fin J → ℕ) {z t : ℝ}
    (ht : 0 ≤ t) (hz : z ≤ t) (hs : (∑ j, (count j:ℝ)*z) ≤ t) :
    0 ≤ max 0 z * (U * (max 0 z+1)^v) ∧
    (∑ j, (count j:ℝ) * (max 0 z * (U * (max 0 z+1)^v))) ≤ t * (U * (t+1)^v) := by
  have hu := max_le ht hz
  have hx : 0 ≤ max 0 z := le_max_left _ _
  have hy : (∑ j, (count j:ℝ) * max 0 z) ≤ t := by
    rcases le_total z 0 with h|h
    · simpa [max_eq_left h] using ht
    · rwa [max_eq_right h]
  refine ⟨by positivity,?_⟩
  rw [← Finset.sum_mul] at hy
  simp only [← mul_assoc, ← Finset.sum_mul]
  gcongr

end WUP.GeneralTomography

