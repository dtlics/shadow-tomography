import WUP.GeneralTomography.StructuralRetainedTracedH3
import WUP.GeneralTomography.StructuralMain2Polynomial

noncomputable section
namespace WUP.GeneralTomography
open WUP.Foundations WUP.BlockEncoding SynthesisWork RetainedReplay
open WUP.Foundations.CostedBatchProtocol WUP.WeakMeasurement
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

/-- Polynomial in the public sizes, inverse accuracy and log confidence. -/
def retainedTracedPoly (A d : ℕ) (n M S x y : ℝ) :=
  main2WorkPoly unconditionalFiniteSynthSpec 1 1 n M S x y +
    11 * (M+y) * (A * (4 + M*(n+1)*S*(2*x))^d)

/-- Rebuild all tapes and all adaptive stage words even on repeated runs.
The median's transcript already charges its postprocessing. -/
lemma retainedTracedPoly_bound {n M S A d g : ℕ} {ε δ t : ℝ}
    (hM : 1 ≤ M) (he : 0 < ε) (he1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hg : g ≤ A * (h3Size M n S (min ε (1/2)) + 1)^d)
    (ht : t ≤ 11 * paperLog ((M:ℝ)/δ) * retainedRunCost unconditionalFiniteSynthSpec n M S (min ε (1/2))
      + structuralAmpPost M (8 * paperLog ((M:ℝ)/ε)) δ) :
    t + (((2 * structuralAmpIndex M δ + 1) * g : ℕ) : ℝ) ≤
      retainedTracedPoly A d n M S (1/ε) (paperLog (1/δ)) := by
  let k := structuralAmpIndex M δ
  let η := min ε (1/2)
  have hd := hδ0
  have hm : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hη : 0 < η := lt_min he (by norm_num)
  have hclamp : 1/η ≤ 2 * (1/ε) := by
    rw [← mul_div_assoc, div_le_div_iff₀ hη he]
    unfold η
    rcases min_choice ε (1/2) with e|e <;> rw [e] <;> linarith
  have hconf : paperLog ((M : ℝ) / δ) ≤ M + paperLog (1 / δ) := by
    have hlog := paperLog_le_self_of_ge_one hm
    have hdlog := paperLog_ge_one (1/δ)
    unfold paperLog at hlog hdlog ⊢
    rw [Real.logb_div (by positivity) hd.ne', Real.logb_div (by norm_num) hd.ne', Real.logb_one]
    refine max_le (by linarith [show 1 ≤ max (1 : ℝ) (0 - Real.logb 2 δ) from le_max_left _ _]) ?_
    linarith [(le_max_right (1 : ℝ) (Real.logb 2 M)).trans hlog,
      le_max_right (1 : ℝ) (0 - Real.logb 2 δ)]

  have hp : 0 ≤ paperLog ((M : ℝ) / δ) := zero_le_one.trans (paperLog_ge_one _)
  have hr : ((2*k+1 : ℕ) : ℝ) ≤ 11 * paperLog ((M : ℝ) / δ) / paperLog M := by
    have hzero : probEvent (ProbDistribution.constant (0 : Fin 1))
        (fun _ => ∃ i : Fin M, (1 : ℝ) < |(0 : ℝ) - 0|) = 0 := by
      unfold probEvent
      refine Finset.sum_eq_zero fun x hx => ?_
      rcases (Finset.mem_filter.mp hx).2 with ⟨_, hi⟩
      norm_num at hi
    exact (median_amp_runs_of_inv_sq (ε := 1) hM hδ0 hδ1 (ProbDistribution.constant (0 : Fin 1))
      (fun _ _ => 0) (fun _ => 0) (by rw [hzero]; positivity)).2
  have hr' := hr.trans (div_le_self (by positivity) (paperLog_ge_one _))

  have hb : ((h3Size M n S η : ℕ) : ℝ) + 1 ≤ 4 + M*((n:ℝ)+1)*S*(2*(1/ε)) := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ max 2 ((M:ℝ)*((n+1:ℕ):ℝ)*S/η) by positivity)
    unfold h3Size
    push_cast at h ⊢
    have hi := mul_le_mul_of_nonneg_left hclamp (show 0 ≤ (M:ℝ)*(n+1)*S by positivity)
    have hn : 0 ≤ (M:ℝ)*(n+1)*S*(2*(1/ε)) := by positivity
    rw [mul_one_div] at hi
    rcases le_total (2:ℝ) (M*(n+1)*S/η) with h'|h'
    · rw [max_eq_right h'] at h ⊢
      linarith
    · rw [max_eq_left h'] at h ⊢
      linarith
  have hw := (main2WorkPoly_joint (n:=n) (S:=S) (d:=1) unconditionalFiniteSynthSpec hM he he1 hd
    (le_refl (1:ℝ))).1
  refine add_le_add (ht.trans hw) ?_
  rw [Nat.cast_mul]
  refine mul_le_mul (hr'.trans (mul_le_mul_of_nonneg_left hconf (by norm_num))) ?_
    (Nat.cast_nonneg _) (by have := paperLog_ge_one (1/δ); linarith)
  have hg' := (Nat.cast_le (α:=ℝ)).mpr hg
  push_cast at hg'
  exact hg'.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb _) (Nat.cast_nonneg _))

theorem thm_traced_source_retained_main (D : InputModel) :
    ∃ A d : ℕ, ∀ {n M S : ℕ} {a : Fin M → ℕ} {ε δ : ℝ},
      1 ≤ n → 1 ≤ M → 1 ≤ S → 0 < ε → ε ≤ 1 → 0 < δ → δ ≤ 1 →
      ∀ (c : (i : Fin M) → SourceCircuit (a i) n S)
        (C : (i : Fin M) → LocalGateCircuitDesc (a i) n S)
        (O : Fin M → HermitianMat (QubitVec n) ℂ),
      D.Supplies c C (min ε (1/2)) → (∀ i, zeroBlock (evalLocalCircuit (C i)) = (O i).mat) →
      let η := min ε (1/2)
      let F := fun i => (C i).padToBudget
      StructuralRetainedResult unconditionalFiniteSynthSpec S O ε δ (fun B P =>
        StructuralRetainedRun (ε:=η) P ∧ UniformRetainedRun F O η P ∧
        ∃ (s : FiniteH3Samplers F O η) (stages : H3Stages n M B η),
          P = h3Protocol (ε:=η) stages ∧
          (∀ j, IsSourceSampler D.machine (fun i => (c i).pad) j (s j) ∧
            IsFiniteSamplerWithZ j (s j) ∧ LevelCacheReady M n S 1 j ∧ LevelRuns F 1 j ∧ H3AcceptanceReady j (s j) ∧
            ∀ hist k σ, H3PhysicalStage σ (stages j hist k σ) ∧
              FiniteH3At j (s j) hist k.val σ (stages j hist k σ) ∧
              TracedAt (factor (h3Size M n S η)) j (s j) hist k.val σ (stages j hist k σ)) ∧
          (∀ τ : P.Transcript, transcriptWork τ + h3GenerationWork s + extraWork s + D.work c 1 η ≤
            A * (h3Size M n S η + 1)^d) ∧
          let k := structuralAmpIndex M δ
          let amp := costedMedianAmp k P (structuralMedianCost M (peelingLevels η) k)
          ∀ τ : amp.Transcript, (transcriptWork τ : ℝ) +
            (((2*k+1) * (h3GenerationWork s + extraWork s + D.work c 1 η) : ℕ) : ℝ) ≤
              retainedTracedPoly A d n M S (1/ε) (paperLog (1/δ))) := by
  obtain ⟨A,d,h⟩ := thm_traced_source_retained_H3 D
  refine ⟨A,d,?_⟩
  intro n M S a ε δ hn hM hS he he1 hd hd1 c C O hs hz η F
  obtain ⟨hp,hp1,hm⟩ := structural_eps_min hM he
  obtain ⟨B,q,u,P,⟨hphys,hgen,s,stages,heq,hst,hwork⟩,hb,hq,ha,hamp⟩ :=
    structural_retained_amplified hM he he1 hd hd1 unconditionalFiniteSynthSpec O _
      (h hn hM hS hp hp1 hm c C O hs hz)
  refine ⟨B,q,u,P,⟨hphys,hgen,s,stages,heq,hst,hwork,?_⟩,hb,hq,ha,hamp⟩
  intro k amp τ
  obtain ⟨t⟩ := costed_transcript_nonempty P
  exact retainedTracedPoly_bound hM he he1 hd hd1 (A:=A) (d:=d) (by have := hwork t; unfold η; omega)
    (hamp.2.2.2.2.1 τ)

end WUP.GeneralTomography

namespace WUP.GeneralTomography.RetainedReplay
open WUP.Foundations WUP.BlockEncoding SynthesisWork WUP.PauliTomography.UniformPair

def overhead (T : ℕ) :=
  levelExtra_le.choose * (T + 1)^levelExtra_le.choose_spec.choose +
   (tariff.choose * (T + 1)^tariff.choose_spec.choose +
    prepExtra_le.choose * (T + 1)^prepExtra_le.choose_spec.choose)

private lemma scale_stage {u x R T : ℕ}
    (h : u * (x + h3GenerationStageCap (h3PulseBound unconditionalFiniteSynthSpec R)) ≤ T) :
    u * (h3GenerationStageCap (h3PulseBound unconditionalFiniteSynthSpec R) * factor R) ≤
      u * (x + h3GenerationStageCap (h3PulseBound unconditionalFiniteSynthSpec R)) * overhead T := by
  let V := h3PulseBound unconditionalFiniteSynthSpec R
  by_cases hz : u = 0
  · simp [hz]
  by_cases hv : V = 0
  · change u * (h3GenerationStageCap V * factor R) ≤ _
    simp [h3GenerationStageCap,hv]
  have hb : pulseBudget R ≤ T :=
    (Nat.le_add_left _ _).trans ((Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hv)).trans
      ((Nat.le_add_left _ _).trans ((Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hz)).trans h)))
  rw [mul_assoc u (x + _)]
  refine Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.le_add_left _ _) ?_)
  unfold overhead
  exact le_trans (Nat.add_le_add
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hb) _))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hb) _))) (Nat.le_add_left _ _)

/-- Direct transfer in the previous controller charge. The number of repeats
and all external work, including the median, are unrestricted. -/
theorem upgrade_total :
    ∃ A d : ℕ, ∀ {n M a S : ℕ} {ε : ℝ} {C : Fin M → LocalGateCircuitDesc a n S}
      {O : Fin M → HermitianMat (QubitVec n) ℂ} (s : FiniteH3Samplers C O ε) (N other : ℕ),
      other + N * (h3GenerationWork s + extraWork s) ≤
        A * (other + N * h3GenerationWork s + 1)^d := by
  have hp : Poly (fun T => T + T * overhead T) := by unfold overhead; keep3_poly
  obtain ⟨A,d,hpoly⟩ := hp
  refine ⟨A,d,?_⟩
  intro n M a S ε C O s N other
  let T := other + N * h3GenerationWork s
  refine le_trans ?_ (hpoly T)
  rw [mul_add,← add_assoc]
  refine Nat.add_le_add le_rfl ?_
  by_cases hz : N = 0
  · rw [hz,zero_mul]; exact Nat.zero_le _
  have ht : h3GenerationWork s ≤ T :=
    (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hz)).trans (Nat.le_add_left _ _)
  refine le_trans ?_ (Nat.mul_le_mul_right _ (show N * h3GenerationWork s ≤ T from Nat.le_add_left _ _))
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  unfold h3GenerationWork at ht ⊢
  unfold extraWork
  apply sum_scale ht
  intro j hj
  rw [add_mul]
  exact Nat.add_le_add ((levelExtra_le.choose_spec.choose_spec C 1 j
    ((Nat.le_add_right _ _).trans hj)).trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)))
    (scale_stage ((Nat.le_add_left _ _).trans hj))

end WUP.GeneralTomography.RetainedReplay
