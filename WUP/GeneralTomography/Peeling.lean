/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

WUP.GeneralTomography.Peeling:
General Shadow Tomography Protocol Combinators, Zero-Oracle Engine Interfaces,
Direct Certified `thm_keep` Integration, Mistake Contraction & Single-Pass Peeling (Prop. H.3):
- Section 0: Compositional `AdaptiveBatchProtocol` combinators, continuous-seed `avgOutputLaw`
  combinators (`avgBox_append`), and direct quantum `keepSeedProto` wrapper for certified
  `WUP.WeakMeasurement.RetainedBatch.thm_keep`.
- Section 1: Zero-oracle quantum engine interfaces (`FreshReplayChannel`, `FreshL2EngineProtocol` /
  `FreshL2EngineSpec`, `HashedFeedbackRateProtocol` / `HashedFeedbackRateSpec`) matching
  Theorem A.1 (`thm_l2_engine_fresh_single_probe`) and Proposition C.2 + CountSketch, plus
  operator variance and compiled-effect bridge lemmas.
- Section 2: `mistake_contraction_step` (`eq:mistake-contract`, `sec_general_st.tex:100-115`)
  for both fresh (`FreshL2EngineSpec`) and retained (certified `thm_keep` Part (d)) engines.
- Section 3: Non-vacuous `∃ P, ... ∧ ∀ ρ` `prop_single_pass_peeling_ideal_of_engine` &
  `prop_single_pass_peeling_of_engine` (Proposition H.3 / `prop:single-pass-peeling` / `cor:keep`),
  plus state-independent `CompiledLevelSampler` / `compiled_peeling_level_sampler`.
-/

import WUP.Foundations
import WUP.WeakMeasurement.Core
import WUP.WeakMeasurement.CountSketch
import WUP.WeakMeasurement.RetainedBatch
import WUP.BlockEncoding
import WUP.GeneralTomography.Core

set_option linter.unusedVariables false
set_option maxHeartbeats 400000

open scoped BigOperators Matrix ComplexOrder RealInnerProductSpace
open WUP.Foundations WUP.WeakMeasurement WUP.BlockEncoding

namespace WUP.GeneralTomography

noncomputable section

/-! ## Section 0: `AdaptiveBatchProtocol` Combinators, `avgOutputLaw`, and Certified `thm_keep` Wrapper -/

section ProtocolCombinators

/-- Finite Markov chain distribution after `L` transitions from initial state `s₀`. -/
def markovChainLaw {α : Type*} [Fintype α] [DecidableEq α] (s₀ : α) :
    (L : ℕ) → (Fin L → α → ProbDistribution α) → ProbDistribution α
  | 0, _ => ProbDistribution.constant s₀
  | L + 1, K =>
      probMap Prod.snd (probBind (markovChainLaw s₀ L (fun k => K k.castSucc)) (K (Fin.last L)))

lemma probExpect_markovChainLaw_succ {α : Type*} [Fintype α] [DecidableEq α] (s₀ : α) (L : ℕ)
    (K : Fin (L + 1) → α → ProbDistribution α) (f : α → ℝ) :
    probExpect (markovChainLaw s₀ (L + 1) K) f =
      probExpect (markovChainLaw s₀ L (fun k => K k.castSucc))
        (fun s => probExpect (K (Fin.last L) s) f) := by
  change probExpect (probMap Prod.snd (probBind (markovChainLaw s₀ L (fun k => K k.castSucc))
    (K (Fin.last L)))) f = _
  rw [probExpect_map, probExpect_bind]

/-- Helper: if `f i ≤ C` for all `i` in a finite type and `0 ≤ C`, then `(Finset.univ.sup f : ℝ) ≤ C`. -/
lemma nat_sup_cast_le {ι : Type*} [Fintype ι] (f : ι → ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ i, (f i : ℝ) ≤ C) : ((Finset.univ.sup f : ℕ) : ℝ) ≤ C := by
  by_cases hne : (Finset.univ : Finset ι).Nonempty
  · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ hne f
    rw [hi]; exact hf i
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sup_empty]; simpa using hC

/-- Pullback of a POVM across a basis equivalence `e : d₁ ≃ d₂`. -/
def pullbackPOVM_equiv {ι d₁ d₂ : Type} [Fintype ι] [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂] (e : d₁ ≃ d₂) (Λ : POVM ι d₂) : POVM ι d₁ :=
  let M_of : ι → HermitianMat d₁ ℂ := fun m =>
    ⟨Matrix.of fun x y => (Λ.mats m).mat (e x) (e y), by
      show (Matrix.of fun x y => (Λ.mats m).mat (e x) (e y))ᴴ =
        Matrix.of fun x y => (Λ.mats m).mat (e x) (e y)
      ext x y
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
      exact congrFun₂ (Λ.mats m).H (e x) (e y)⟩
  { mats := M_of
    nonneg := fun m => by
      rw [HermitianMat.zero_le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨(M_of m).H, fun v => ?_⟩
      have hpsd := (Matrix.posSemidef_iff_dotProduct_mulVec.mp
        (HermitianMat.zero_le_iff.mp (Λ.nonneg m))).2 (v ∘ e.symm)
      have heq : star v ⬝ᵥ ((M_of m).mat *ᵥ v) =
          star (v ∘ e.symm) ⬝ᵥ ((Λ.mats m).mat *ᵥ (v ∘ e.symm)) := by
        simp only [M_of, dotProduct, Matrix.mulVec, Pi.star_apply, Function.comp_apply]
        rw [← Equiv.sum_comp e]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Equiv.symm_apply_apply]
        congr 1
        rw [← Equiv.sum_comp e]
        refine Finset.sum_congr rfl fun y _ => by rw [Equiv.symm_apply_apply]; rfl
      rw [heq]; exact hpsd
    normalized := by
      change (∑ m : ι, M_of m) = 1
      apply Subtype.ext
      change (∑ m : ι, M_of m).mat = (1 : HermitianMat d₁ ℂ).mat
      rw [HermitianMat.mat_finset_sum, HermitianMat.mat_one]
      ext x y
      rw [Matrix.sum_apply, Matrix.one_apply]
      have hnorm := congrFun₂ (congrArg HermitianMat.mat Λ.normalized) (e x) (e y)
      rw [HermitianMat.mat_finset_sum, Matrix.sum_apply, HermitianMat.mat_one, Matrix.one_apply] at hnorm
      change (∑ m : ι, (Λ.mats m).mat (e x) (e y)) = _
      rw [hnorm]
      simp [e.injective.eq_iff] }

lemma pullbackPOVM_equiv_measure {ι d₁ d₂ : Type} [Fintype ι] [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂] (e : d₁ ≃ d₂) (Λ : POVM ι d₂)
    (ρ₁ : MState d₁) (ρ₂ : MState d₂)
    (hρ : ∀ x y, ρ₁.m x y = ρ₂.m (e x) (e y)) :
    (pullbackPOVM_equiv e Λ).measure ρ₁ = Λ.measure ρ₂ := by
  ext m
  change Complex.re ((Matrix.of fun x y => (Λ.mats m).mat (e x) (e y)) * ρ₁.m).trace =
    Complex.re ((Λ.mats m).mat * ρ₂.m).trace
  congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply]
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun y _ => by rw [hρ y x]

/-- Reindex the outcome set of a POVM across an equivalence `e : ι₁ ≃ ι₂`. -/
def reindexPOVM {ι₁ ι₂ d : Type} [Fintype ι₁] [Fintype ι₂] [Fintype d] [DecidableEq d]
    (e : ι₁ ≃ ι₂) (Λ : POVM ι₂ d) : POVM ι₁ d where
  mats i := Λ.mats (e i)
  nonneg i := Λ.nonneg (e i)
  normalized := (Equiv.sum_comp e Λ.mats).trans Λ.normalized

lemma reindexPOVM_measure {ι₁ ι₂ d : Type} [Fintype ι₁] [Fintype ι₂] [Fintype d] [DecidableEq d]
    (e : ι₁ ≃ ι₂) (Λ : POVM ι₂ d) (ρ : MState d) (i : ι₁) :
    ((reindexPOVM e Λ).measure ρ i : ℝ) = (Λ.measure ρ (e i) : ℝ) := rfl

/-- Genuine POVM on `d₁` obtained by tensoring with ancilla ket `ψ₀ : Ket Anc`, evolving by
    unitary `U ∈ U(d₁ × Anc)`, and measuring `Λ : POVM ι (d₁ × Anc)`. -/
def ancillaUnitaryPullbackPOVM {ι d₁ Anc : Type} [Fintype ι] [Fintype d₁] [DecidableEq d₁]
    [Fintype Anc] [DecidableEq Anc]
    (U : Matrix (d₁ × Anc) (d₁ × Anc) ℂ) (hU : U ∈ Matrix.unitaryGroup (d₁ × Anc) ℂ)
    (ψ₀ : Ket Anc) (Λ : POVM ι (d₁ × Anc)) : POVM ι d₁ :=
  let K₀ : Matrix (d₁ × Anc) d₁ ℂ := Matrix.of fun p y => if p.1 = y then ψ₀.vec p.2 else 0
  let V : Matrix (d₁ × Anc) d₁ ℂ := U * K₀
  have hK₀ : K₀ᴴ * K₀ = 1 := by
    ext x y
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, K₀, Matrix.of_apply,
      Fintype.sum_prod_type, Matrix.one_apply]
    by_cases hxy : x = y
    · subst hxy
      rw [Finset.sum_eq_single x]
      · simp only [↓reduceIte]
        have hnorm : (∑ a : Anc, ‖ψ₀.vec a‖ ^ 2 : ℝ) = 1 := ψ₀.normalized'
        have hnormC : ∑ a : Anc, star (ψ₀.vec a) * ψ₀.vec a = (1 : ℂ) := by
          have hterm : ∀ a : Anc, star (ψ₀.vec a) * ψ₀.vec a = ((‖ψ₀.vec a‖ ^ 2 : ℝ) : ℂ) := fun a => by
            rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          simp_rw [hterm, ← Complex.ofReal_sum, hnorm, Complex.ofReal_one]
        exact hnormC
      · intro z _ hz; simp [hz]
      · simp
    · simp only [hxy, ↓reduceIte]
      refine Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun a _ => ?_
      by_cases hzx : z = x
      · subst hzx; simp [hxy]
      · simp [hzx]
  have hVV : Vᴴ * V = 1 := by
    have hUU : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hU
    calc Vᴴ * V = (K₀ᴴ * Uᴴ) * (U * K₀) := by dsimp only [V]; rw [Matrix.conjTranspose_mul]
      _ = K₀ᴴ * (Uᴴ * U) * K₀ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hUU, Matrix.mul_one, hK₀]
  let M_of : ι → HermitianMat d₁ ℂ := fun m =>
    ⟨Vᴴ * (Λ.mats m).mat * V, by
      show (Vᴴ * (Λ.mats m).mat * V)ᴴ = Vᴴ * (Λ.mats m).mat * V
      generalize V = W
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        (Λ.mats m).H, Matrix.mul_assoc]⟩
  { mats := M_of
    nonneg := fun m => by
      rw [HermitianMat.zero_le_iff]
      simpa [M_of, Matrix.conjTranspose_conjTranspose] using
        (HermitianMat.zero_le_iff.mp (Λ.nonneg m)).mul_mul_conjTranspose_same Vᴴ
    normalized := by
      change (∑ m : ι, M_of m) = 1
      apply Subtype.ext
      change (∑ m : ι, M_of m).mat = (1 : HermitianMat d₁ ℂ).mat
      rw [HermitianMat.mat_finset_sum, HermitianMat.mat_one]
      have hsum : (∑ m : ι, Vᴴ * (Λ.mats m).mat * V) = Vᴴ * (∑ m : ι, (Λ.mats m).mat) * V := by
        rw [Matrix.mul_sum, Matrix.sum_mul]
      have hnorm : (∑ m : ι, (Λ.mats m).mat) = 1 := by
        simpa [HermitianMat.mat_finset_sum, HermitianMat.mat_one] using
          congrArg HermitianMat.mat Λ.normalized
      change (∑ m : ι, Vᴴ * (Λ.mats m).mat * V) = 1
      rw [hsum, hnorm, Matrix.mul_one, hVV] }

lemma ancillaUnitaryPullbackPOVM_measure {ι d₁ Anc : Type} [Fintype ι] [Fintype d₁] [DecidableEq d₁]
    [Fintype Anc] [DecidableEq Anc]
    (U : Matrix (d₁ × Anc) (d₁ × Anc) ℂ) (hU : U ∈ Matrix.unitaryGroup (d₁ × Anc) ℂ)
    (ψ₀ : Ket Anc) (Λ : POVM ι (d₁ × Anc)) (ρ : MState d₁) (m : ι) :
    ((ancillaUnitaryPullbackPOVM U hU ψ₀ Λ).measure ρ m : ℝ) =
      (Λ.measure (mstateConj U hU (ρ ⊗ᴹ MState.pure ψ₀)) m : ℝ) := by
  let K₀ : Matrix (d₁ × Anc) d₁ ℂ := Matrix.of fun p y => if p.1 = y then ψ₀.vec p.2 else 0
  let V : Matrix (d₁ × Anc) d₁ ℂ := U * K₀
  have hKρK : K₀ * ρ.m * K₀ᴴ = (ρ ⊗ᴹ MState.pure ψ₀).m := by
    ext ⟨x₁, a₁⟩ ⟨x₂, a₂⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, K₀, Matrix.of_apply]
    rw [Finset.sum_eq_single x₂]
    · rw [Finset.sum_eq_single x₁]
      · simp only [↓reduceIte]
        change (ψ₀.vec a₁ * ρ.m x₁ x₂) * star (ψ₀.vec a₂) =
          ρ.m x₁ x₂ * (ψ₀.vec a₁ * star (ψ₀.vec a₂))
        ring
      · intro z _ hz; simp [Ne.symm hz]
      · simp
    · intro w _ hw; simp [Ne.symm hw]
    · simp
  have hVρV : V * ρ.m * Vᴴ = (mstateConj U hU (ρ ⊗ᴹ MState.pure ψ₀)).m := by
    change (U * K₀) * ρ.m * (U * K₀)ᴴ = U * (ρ ⊗ᴹ MState.pure ψ₀).m * Uᴴ
    rw [Matrix.conjTranspose_mul, ← hKρK]
    simp only [Matrix.mul_assoc]
  change Complex.re ((Vᴴ * (Λ.mats m).mat * V) * ρ.m).trace =
    Complex.re ((Λ.mats m).mat * (mstateConj U hU (ρ ⊗ᴹ MState.pure ψ₀)).m).trace
  congr 1
  rw [← hVρV]
  calc (Vᴴ * (Λ.mats m).mat * V * ρ.m).trace
      = (Vᴴ * ((Λ.mats m).mat * V * ρ.m)).trace := by simp only [Matrix.mul_assoc]
    _ = ((Λ.mats m).mat * V * ρ.m * Vᴴ).trace := Matrix.trace_mul_comm _ _
    _ = ((Λ.mats m).mat * (V * ρ.m * Vᴴ)).trace := by simp only [Matrix.mul_assoc]

/-- Single-step `AdaptiveBatchProtocol` measuring `Λ` on `k ≤ B` copies and applying `f`. -/
def protoSingleStep {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (k : ℕ) (hk : k ≤ B) (m : ℕ) (hm : 0 < m)
    (Λ : POVM (Fin m) (Fin k → d)) (f : Fin m → Out) :
    AdaptiveBatchProtocol d Out B :=
  .step k hk m hm Λ (fun y => .halt (f y))

lemma transcriptCopies_protoSingleStep {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (k : ℕ) (hk : k ≤ B) (m : ℕ) (hm : 0 < m)
    (Λ : POVM (Fin m) (Fin k → d)) (f : Fin m → Out)
    (tr : AdaptiveBatchProtocol.Transcript (protoSingleStep k hk m hm Λ f)) :
    AdaptiveBatchProtocol.transcriptCopies tr = k := by
  rcases tr with ⟨y, ⟨⟩⟩
  rfl

lemma probExpect_transcriptLaw_protoSingleStep {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (k : ℕ) (hk : k ≤ B) (m : ℕ) (hm : 0 < m)
    (Λ : POVM (Fin m) (Fin k → d)) (f : Fin m → Out)
    (s : AdaptiveBatchProtocol.BatchSupply d B) (h : Out → ℝ) :
    probExpect (AdaptiveBatchProtocol.transcriptLaw (protoSingleStep k hk m hm Λ f) s)
      (fun tr => h (AdaptiveBatchProtocol.transcriptOut tr)) =
      probExpect (Λ.measure (s k hk)) (fun y => h (f y)) := by
  unfold probExpect protoSingleStep
  rw [AdaptiveBatchProtocol.sum_transcript_step]
  refine Finset.sum_congr rfl fun y _ => ?_
  change ∑ _u : PUnit, ((Λ.measure (s k hk) y : ℝ) * (ProbDistribution.constant PUnit.unit PUnit.unit : ℝ)) * h (f y) = _
  simp [ProbDistribution.constant]

/-- Classical output post-processing `g : Out₁ → Out₂` on an `AdaptiveBatchProtocol`. -/
def protoMapOut {d Out₁ Out₂ : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (g : Out₁ → Out₂) :
    AdaptiveBatchProtocol d Out₁ B → AdaptiveBatchProtocol d Out₂ B
  | .halt o => .halt (g o)
  | .step k hk m hm Λ next => .step k hk m hm Λ (fun y => protoMapOut g (next y))

lemma transcriptCopies_protoMapOut_real_le {d Out₁ Out₂ : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (g : Out₁ → Out₂) :
    ∀ (P : AdaptiveBatchProtocol d Out₁ B) {C : ℝ},
      (∀ tr : AdaptiveBatchProtocol.Transcript P, (AdaptiveBatchProtocol.transcriptCopies tr : ℝ) ≤ C) →
      ∀ tr : AdaptiveBatchProtocol.Transcript (protoMapOut g P),
        (AdaptiveBatchProtocol.transcriptCopies tr : ℝ) ≤ C
  | .halt _, _, hC, ⟨⟩ => hC PUnit.unit
  | .step k hk m hm Λ next, C, hC, ⟨y, t⟩ => by
      have ih := transcriptCopies_protoMapOut_real_le g (next y) (C := C - (k : ℝ))
        (fun t' => by
          have h := hC ⟨y, t'⟩
          change ((k + AdaptiveBatchProtocol.transcriptCopies t' : ℕ) : ℝ) ≤ C at h
          push_cast at h; linarith) t
      change ((k + AdaptiveBatchProtocol.transcriptCopies t : ℕ) : ℝ) ≤ C
      push_cast; linarith

lemma probExpect_transcriptLaw_protoMapOut {d Out₁ Out₂ : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (g : Out₁ → Out₂) :
    ∀ (P : AdaptiveBatchProtocol d Out₁ B) (s : AdaptiveBatchProtocol.BatchSupply d B) (h : Out₂ → ℝ),
      probExpect (AdaptiveBatchProtocol.transcriptLaw (protoMapOut g P) s)
        (fun tr => h (AdaptiveBatchProtocol.transcriptOut tr)) =
      probExpect (AdaptiveBatchProtocol.transcriptLaw P s)
        (fun tr => h (g (AdaptiveBatchProtocol.transcriptOut tr)))
  | .halt o, s, h => by
      change probExpect (ProbDistribution.constant PUnit.unit) (fun _ => h (g o)) =
        probExpect (ProbDistribution.constant PUnit.unit) (fun _ => h (g o))
      rfl
  | .step k hk m hm Λ next, s, h => by
      change probExpect (AdaptiveBatchProtocol.transcriptLaw
            (.step k hk m hm Λ (fun y => protoMapOut g (next y))) s)
          (fun tr => h (AdaptiveBatchProtocol.transcriptOut tr)) = _
      unfold probExpect
      rw [AdaptiveBatchProtocol.sum_transcript_step, AdaptiveBatchProtocol.sum_transcript_step]
      refine Finset.sum_congr rfl fun y _ => ?_
      have ih := probExpect_transcriptLaw_protoMapOut g (next y) s h
      unfold probExpect at ih
      calc ∑ t : AdaptiveBatchProtocol.Transcript (protoMapOut g (next y)),
              ((Λ.measure (s k hk) y : ℝ) *
                (AdaptiveBatchProtocol.transcriptLaw (protoMapOut g (next y)) s t : ℝ)) *
                h (AdaptiveBatchProtocol.transcriptOut t)
          = (Λ.measure (s k hk) y : ℝ) *
              ∑ t : AdaptiveBatchProtocol.Transcript (protoMapOut g (next y)),
                (AdaptiveBatchProtocol.transcriptLaw (protoMapOut g (next y)) s t : ℝ) *
                  h (AdaptiveBatchProtocol.transcriptOut t) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ = (Λ.measure (s k hk) y : ℝ) *
              ∑ t : AdaptiveBatchProtocol.Transcript (next y),
                (AdaptiveBatchProtocol.transcriptLaw (next y) s t : ℝ) *
                  h (g (AdaptiveBatchProtocol.transcriptOut t)) := by rw [ih]
        _ = ∑ t : AdaptiveBatchProtocol.Transcript (next y),
              ((Λ.measure (s k hk) y : ℝ) * (AdaptiveBatchProtocol.transcriptLaw (next y) s t : ℝ)) *
                h (g (AdaptiveBatchProtocol.transcriptOut t)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring

lemma probEvent_transcriptLaw_protoMapOut {d Out₁ Out₂ : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (g : Out₁ → Out₂) (P : AdaptiveBatchProtocol d Out₁ B) (s : AdaptiveBatchProtocol.BatchSupply d B)
    (Pred : Out₂ → Prop) [DecidablePred Pred] :
    probEvent (AdaptiveBatchProtocol.transcriptLaw (protoMapOut g P) s)
      (fun tr => Pred (AdaptiveBatchProtocol.transcriptOut tr)) =
    probEvent (AdaptiveBatchProtocol.transcriptLaw P s)
      (fun tr => Pred (g (AdaptiveBatchProtocol.transcriptOut tr))) := by
  rw [probEvent_eq_expect, probEvent_eq_expect]
  exact probExpect_transcriptLaw_protoMapOut g P s (fun o => if Pred o then (1 : ℝ) else 0)

lemma outputLaw_protoMapOut {d Out₁ Out₂ : Type} [Fintype d] [DecidableEq d]
    [Fintype Out₁] [DecidableEq Out₁] [Fintype Out₂] [DecidableEq Out₂] {B : ℕ}
    (g : Out₁ → Out₂) (P : AdaptiveBatchProtocol d Out₁ B) (s : AdaptiveBatchProtocol.BatchSupply d B) :
    AdaptiveBatchProtocol.outputLaw (protoMapOut g P) s =
      probMap g (AdaptiveBatchProtocol.outputLaw P s) := by
  ext o₂
  have h1 : (AdaptiveBatchProtocol.outputLaw (protoMapOut g P) s o₂ : ℝ) =
      probExpect (AdaptiveBatchProtocol.transcriptLaw (protoMapOut g P) s)
        (fun tr => if AdaptiveBatchProtocol.transcriptOut tr = o₂ then (1 : ℝ) else 0) := by
    unfold AdaptiveBatchProtocol.outputLaw probMap probExpect
    change ∑ tr ∈ Finset.univ.filter (fun tr => AdaptiveBatchProtocol.transcriptOut tr = o₂),
      (AdaptiveBatchProtocol.transcriptLaw (protoMapOut g P) s tr : ℝ) = _
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun tr _ => by split_ifs with h <;> simp [h]
  have h2 : (probMap g (AdaptiveBatchProtocol.outputLaw P s) o₂ : ℝ) =
      probExpect (AdaptiveBatchProtocol.transcriptLaw P s)
        (fun tr => if g (AdaptiveBatchProtocol.transcriptOut tr) = o₂ then (1 : ℝ) else 0) := by
    have hmap : probExpect (probMap g (AdaptiveBatchProtocol.outputLaw P s))
        (fun x => if x = o₂ then (1 : ℝ) else 0) =
        (probMap g (AdaptiveBatchProtocol.outputLaw P s) o₂ : ℝ) := by
      unfold probExpect
      rw [Finset.sum_eq_single o₂]
      · simp
      · intro x _ hx; simp [hx]
      · simp
    rw [← hmap, probExpect_map]
    unfold AdaptiveBatchProtocol.outputLaw
    rw [probExpect_map]
  rw [h1, h2]
  exact probExpect_transcriptLaw_protoMapOut g P s (fun o => if o = o₂ then (1 : ℝ) else 0)

/-- Adaptive sequential composition (`bind`) of `AdaptiveBatchProtocol`s. -/
def protoBind {d Out₁ Out₂ : Type} [Fintype d] [DecidableEq d] {B : ℕ} :
    AdaptiveBatchProtocol d Out₁ B → (Out₁ → AdaptiveBatchProtocol d Out₂ B) →
    AdaptiveBatchProtocol d Out₂ B
  | .halt o, F => F o
  | .step k hk m hm Λ next, F => .step k hk m hm Λ (fun y => protoBind (next y) F)

lemma transcriptCopies_protoBind_real_le {d Out₁ Out₂ : Type} [Fintype d] [DecidableEq d] {B : ℕ} :
    ∀ (P : AdaptiveBatchProtocol d Out₁ B) (F : Out₁ → AdaptiveBatchProtocol d Out₂ B) {C₁ C₂ : ℝ},
      (∀ tr : AdaptiveBatchProtocol.Transcript P, (AdaptiveBatchProtocol.transcriptCopies tr : ℝ) ≤ C₁) →
      (∀ o (tr : AdaptiveBatchProtocol.Transcript (F o)), (AdaptiveBatchProtocol.transcriptCopies tr : ℝ) ≤ C₂) →
      ∀ tr : AdaptiveBatchProtocol.Transcript (protoBind P F),
        (AdaptiveBatchProtocol.transcriptCopies tr : ℝ) ≤ C₁ + C₂
  | .halt o, F, C₁, C₂, hC₁, hC₂, tr => by
      have h0 : (0 : ℝ) ≤ C₁ := by simpa [AdaptiveBatchProtocol.transcriptCopies] using hC₁ PUnit.unit
      change (AdaptiveBatchProtocol.transcriptCopies (P := F o) tr : ℝ) ≤ C₁ + C₂
      linarith [hC₂ o tr]
  | .step k hk m hm Λ next, F, C₁, C₂, hC₁, hC₂, ⟨y, t⟩ => by
      have ih := transcriptCopies_protoBind_real_le (next y) F (C₁ := C₁ - (k : ℝ)) (C₂ := C₂)
        (fun t' => by
          have h := hC₁ ⟨y, t'⟩
          change ((k + AdaptiveBatchProtocol.transcriptCopies t' : ℕ) : ℝ) ≤ C₁ at h
          push_cast at h; linarith) hC₂ t
      change ((k + AdaptiveBatchProtocol.transcriptCopies t : ℕ) : ℝ) ≤ C₁ + C₂
      push_cast; linarith

lemma probExpect_transcriptLaw_protoBind {d Out₁ Out₂ : Type} [Fintype d] [DecidableEq d] {B : ℕ} :
    ∀ (P : AdaptiveBatchProtocol d Out₁ B) (F : Out₁ → AdaptiveBatchProtocol d Out₂ B)
      (s : AdaptiveBatchProtocol.BatchSupply d B) (h : Out₂ → ℝ),
      probExpect (AdaptiveBatchProtocol.transcriptLaw (protoBind P F) s)
        (fun tr => h (AdaptiveBatchProtocol.transcriptOut tr)) =
      probExpect (AdaptiveBatchProtocol.transcriptLaw P s)
        (fun tr₁ => probExpect (AdaptiveBatchProtocol.transcriptLaw (F (AdaptiveBatchProtocol.transcriptOut tr₁)) s)
          (fun tr₂ => h (AdaptiveBatchProtocol.transcriptOut tr₂)))
  | .halt o, F, s, h => by
      change probExpect (AdaptiveBatchProtocol.transcriptLaw (F o) s) _ =
        ∑ u : PUnit, (ProbDistribution.constant PUnit.unit u : ℝ) *
          probExpect (AdaptiveBatchProtocol.transcriptLaw (F o) s) _
      rw [Fintype.sum_unique]
      simp [ProbDistribution.constant]
      rfl
  | .step k hk m hm Λ next, F, s, h => by
      change probExpect (AdaptiveBatchProtocol.transcriptLaw
            (.step k hk m hm Λ (fun y => protoBind (next y) F)) s)
          (fun tr => h (AdaptiveBatchProtocol.transcriptOut tr)) = _
      unfold probExpect
      rw [AdaptiveBatchProtocol.sum_transcript_step, AdaptiveBatchProtocol.sum_transcript_step]
      refine Finset.sum_congr rfl fun y _ => ?_
      have ih := probExpect_transcriptLaw_protoBind (next y) F s h
      unfold probExpect at ih
      calc ∑ t : AdaptiveBatchProtocol.Transcript (protoBind (next y) F),
              ((Λ.measure (s k hk) y : ℝ) *
                (AdaptiveBatchProtocol.transcriptLaw (protoBind (next y) F) s t : ℝ)) *
                h (AdaptiveBatchProtocol.transcriptOut t)
          = (Λ.measure (s k hk) y : ℝ) *
              ∑ t : AdaptiveBatchProtocol.Transcript (protoBind (next y) F),
                (AdaptiveBatchProtocol.transcriptLaw (protoBind (next y) F) s t : ℝ) *
                  h (AdaptiveBatchProtocol.transcriptOut t) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ = (Λ.measure (s k hk) y : ℝ) *
              ∑ t₁ : AdaptiveBatchProtocol.Transcript (next y),
                (AdaptiveBatchProtocol.transcriptLaw (next y) s t₁ : ℝ) *
                  ∑ t₂ : AdaptiveBatchProtocol.Transcript (F (AdaptiveBatchProtocol.transcriptOut t₁)),
                    (AdaptiveBatchProtocol.transcriptLaw (F (AdaptiveBatchProtocol.transcriptOut t₁)) s t₂ : ℝ) *
                      h (AdaptiveBatchProtocol.transcriptOut t₂) := by rw [ih]
        _ = ∑ t₁ : AdaptiveBatchProtocol.Transcript (next y),
              ((Λ.measure (s k hk) y : ℝ) * (AdaptiveBatchProtocol.transcriptLaw (next y) s t₁ : ℝ)) *
                ∑ t₂ : AdaptiveBatchProtocol.Transcript (F (AdaptiveBatchProtocol.transcriptOut t₁)),
                  (AdaptiveBatchProtocol.transcriptLaw (F (AdaptiveBatchProtocol.transcriptOut t₁)) s t₂ : ℝ) *
                    h (AdaptiveBatchProtocol.transcriptOut t₂) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring

lemma outputLaw_protoBind {d Out₁ Out₂ : Type} [Fintype d] [DecidableEq d]
    [Fintype Out₁] [DecidableEq Out₁] [Fintype Out₂] [DecidableEq Out₂] {B : ℕ}
    (P : AdaptiveBatchProtocol d Out₁ B) (F : Out₁ → AdaptiveBatchProtocol d Out₂ B)
    (s : AdaptiveBatchProtocol.BatchSupply d B) :
    AdaptiveBatchProtocol.outputLaw (protoBind P F) s =
      probMap Prod.snd (probBind (AdaptiveBatchProtocol.outputLaw P s)
        (fun o => AdaptiveBatchProtocol.outputLaw (F o) s)) := by
  ext o₂
  have hL : (AdaptiveBatchProtocol.outputLaw (protoBind P F) s o₂ : ℝ) =
      probExpect (AdaptiveBatchProtocol.transcriptLaw (protoBind P F) s)
        (fun tr => if AdaptiveBatchProtocol.transcriptOut tr = o₂ then (1 : ℝ) else 0) := by
    unfold AdaptiveBatchProtocol.outputLaw probMap probExpect
    change ∑ tr ∈ Finset.univ.filter (fun tr => AdaptiveBatchProtocol.transcriptOut tr = o₂),
      (AdaptiveBatchProtocol.transcriptLaw (protoBind P F) s tr : ℝ) = _
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun tr _ => by split_ifs with h <;> simp [h]
  have hR : (probMap Prod.snd (probBind (AdaptiveBatchProtocol.outputLaw P s)
        (fun o => AdaptiveBatchProtocol.outputLaw (F o) s)) o₂ : ℝ) =
      probExpect (AdaptiveBatchProtocol.transcriptLaw P s)
        (fun tr₁ => probExpect (AdaptiveBatchProtocol.transcriptLaw (F (AdaptiveBatchProtocol.transcriptOut tr₁)) s)
          (fun tr₂ => if AdaptiveBatchProtocol.transcriptOut tr₂ = o₂ then (1 : ℝ) else 0)) := by
    have hpt : ∀ {α : Type} [Fintype α] [DecidableEq α] (μ : ProbDistribution α) (a : α),
        (μ a : ℝ) = probExpect μ (fun x => if x = a then (1 : ℝ) else 0) := by
      intro α _ _ μ a; unfold probExpect
      rw [Finset.sum_eq_single a]
      · simp
      · intro x _ hx; simp [hx]
      · simp
    rw [hpt, probExpect_map, probExpect_bind]
    unfold AdaptiveBatchProtocol.outputLaw
    rw [probExpect_map]
    refine Finset.sum_congr rfl fun tr₁ _ => ?_
    congr 1
    dsimp only
    rw [probExpect_map]
  rw [hL, hR]
  exact probExpect_transcriptLaw_protoBind P F s (fun o => if o = o₂ then (1 : ℝ) else 0)

/-- Lift a protocol on `K`-copy block states `Fin K → d` (batch size `≤ B_blk`) to a protocol on
    single-copy states `d` (batch size `≤ B_tot`, where `B_blk * K ≤ B_tot`). -/
def protoLiftBlock {d Out : Type} [Fintype d] [DecidableEq d]
    (K : ℕ) {B_blk B_tot : ℕ} (hB : B_blk * K ≤ B_tot) :
    AdaptiveBatchProtocol (Fin K → d) Out B_blk → AdaptiveBatchProtocol d Out B_tot
  | .halt o => .halt o
  | .step k hk m hm Λ next =>
      let e : (Fin (k * K) → d) ≃ (Fin k → Fin K → d) :=
        { toFun := fun x a b => x (finProdFinEquiv (a, b))
          invFun := fun f idx => f (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
          left_inv := fun x => funext fun idx => congrArg x (finProdFinEquiv.apply_symm_apply idx)
          right_inv := fun f => funext fun a => funext fun b => by simp [finProdFinEquiv.symm_apply_apply] }
      .step (k * K) ((Nat.mul_le_mul_right K hk).trans hB) m hm
        (pullbackPOVM_equiv e Λ) (fun y => protoLiftBlock K hB (next y))

lemma transcriptCopies_protoLiftBlock_real_le {d Out : Type} [Fintype d] [DecidableEq d]
    (K : ℕ) {B_blk B_tot : ℕ} (hB : B_blk * K ≤ B_tot) :
    ∀ (P : AdaptiveBatchProtocol (Fin K → d) Out B_blk) {C : ℝ},
      (∀ tr : AdaptiveBatchProtocol.Transcript P, (AdaptiveBatchProtocol.transcriptCopies tr : ℝ) ≤ C) →
      ∀ tr : AdaptiveBatchProtocol.Transcript (protoLiftBlock K hB P),
        (AdaptiveBatchProtocol.transcriptCopies tr : ℝ) ≤ C * (K : ℝ)
  | .halt o, C, hC, ⟨⟩ => by
      have h0 : (0 : ℝ) ≤ C := by simpa [AdaptiveBatchProtocol.transcriptCopies] using hC PUnit.unit
      have htr0 : AdaptiveBatchProtocol.transcriptCopies (P := protoLiftBlock (d := d) K hB (.halt o)) PUnit.unit = 0 := rfl
      rw [htr0, Nat.cast_zero]; positivity
  | .step k hk m hm Λ next, C, hC, ⟨y, t⟩ => by
      have ih := transcriptCopies_protoLiftBlock_real_le K hB (next y) (C := C - (k : ℝ))
        (fun t' => by
          have h := hC ⟨y, t'⟩
          change ((k + AdaptiveBatchProtocol.transcriptCopies t' : ℕ) : ℝ) ≤ C at h
          push_cast at h; linarith) t
      change ((k * K + AdaptiveBatchProtocol.transcriptCopies t : ℕ) : ℝ) ≤ C * (K : ℝ)
      push_cast; linarith

lemma tensorPow_block_entry {d : Type} [Fintype d] [DecidableEq d]
    (ρ : MState d) (k K : ℕ)
    (x y : Fin (k * K) → d) :
    (ρ ⊗ᴹ^ (k * K)).m x y =
      ((ρ ⊗ᴹ^ K) ⊗ᴹ^ k).m (fun a b => x (finProdFinEquiv (a, b)))
        (fun a b => y (finProdFinEquiv (a, b))) := by
  change (∏ idx : Fin (k * K), ρ.m (x idx) (y idx)) =
    ∏ a : Fin k, ∏ b : Fin K, ρ.m (x (finProdFinEquiv (a, b))) (y (finProdFinEquiv (a, b)))
  rw [← Fintype.prod_prod_type (f := fun p : Fin k × Fin K => ρ.m (x (finProdFinEquiv p)) (y (finProdFinEquiv p)))]
  exact (Equiv.prod_comp finProdFinEquiv (fun idx => ρ.m (x idx) (y idx))).symm

lemma probExpect_transcriptLaw_protoLiftBlock {d Out : Type} [Fintype d] [DecidableEq d]
    (K : ℕ) {B_blk B_tot : ℕ} (hB : B_blk * K ≤ B_tot) :
    ∀ (P : AdaptiveBatchProtocol (Fin K → d) Out B_blk) (ρ : MState d) (h : Out → ℝ),
      probExpect (AdaptiveBatchProtocol.transcriptLaw (protoLiftBlock K hB P)
        (AdaptiveBatchProtocol.iidSupply ρ))
        (fun tr => h (AdaptiveBatchProtocol.transcriptOut tr)) =
      probExpect (AdaptiveBatchProtocol.transcriptLaw P
        (AdaptiveBatchProtocol.iidSupply (ρ ⊗ᴹ^ K)))
        (fun tr => h (AdaptiveBatchProtocol.transcriptOut tr))
  | .halt o, ρ, h => by
      change probExpect (ProbDistribution.constant PUnit.unit) (fun _ => h o) =
        probExpect (ProbDistribution.constant PUnit.unit) (fun _ => h o)
      rfl
  | .step k hk m hm Λ next, ρ, h => by
      let e : (Fin (k * K) → d) ≃ (Fin k → Fin K → d) :=
        { toFun := fun x a b => x (finProdFinEquiv (a, b))
          invFun := fun f idx => f (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
          left_inv := fun x => funext fun idx => congrArg x (finProdFinEquiv.apply_symm_apply idx)
          right_inv := fun f => funext fun a => funext fun b => by simp [finProdFinEquiv.symm_apply_apply] }
      change probExpect (AdaptiveBatchProtocol.transcriptLaw
            (.step (k * K) ((Nat.mul_le_mul_right K hk).trans hB) m hm
              (pullbackPOVM_equiv e Λ) (fun y => protoLiftBlock K hB (next y)))
            (AdaptiveBatchProtocol.iidSupply ρ))
          (fun tr => h (AdaptiveBatchProtocol.transcriptOut tr)) = _
      unfold probExpect
      rw [AdaptiveBatchProtocol.sum_transcript_step, AdaptiveBatchProtocol.sum_transcript_step]
      have hmeas : (pullbackPOVM_equiv e Λ).measure (ρ ⊗ᴹ^ (k * K)) = Λ.measure ((ρ ⊗ᴹ^ K) ⊗ᴹ^ k) :=
        pullbackPOVM_equiv_measure e Λ (ρ ⊗ᴹ^ (k * K)) ((ρ ⊗ᴹ^ K) ⊗ᴹ^ k)
          (fun x y => tensorPow_block_entry ρ k K x y)
      refine Finset.sum_congr rfl fun y _ => ?_
      have ih := probExpect_transcriptLaw_protoLiftBlock K hB (next y) ρ h
      unfold probExpect at ih
      have hstep_y : (((pullbackPOVM_equiv e Λ).measure (ρ ⊗ᴹ^ (k * K)) y : ℝ)) =
          ((Λ.measure ((ρ ⊗ᴹ^ K) ⊗ᴹ^ k) y : ℝ)) := by rw [hmeas]
      calc ∑ t : AdaptiveBatchProtocol.Transcript (protoLiftBlock K hB (next y)),
              (((pullbackPOVM_equiv e Λ).measure (ρ ⊗ᴹ^ (k * K)) y : ℝ) *
                (AdaptiveBatchProtocol.transcriptLaw (protoLiftBlock K hB (next y))
                  (AdaptiveBatchProtocol.iidSupply ρ) t : ℝ)) *
                h (AdaptiveBatchProtocol.transcriptOut t)
          = (((pullbackPOVM_equiv e Λ).measure (ρ ⊗ᴹ^ (k * K)) y : ℝ)) *
              ∑ t : AdaptiveBatchProtocol.Transcript (protoLiftBlock K hB (next y)),
                (AdaptiveBatchProtocol.transcriptLaw (protoLiftBlock K hB (next y))
                  (AdaptiveBatchProtocol.iidSupply ρ) t : ℝ) *
                  h (AdaptiveBatchProtocol.transcriptOut t) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ = ((Λ.measure ((ρ ⊗ᴹ^ K) ⊗ᴹ^ k) y : ℝ)) *
              ∑ t : AdaptiveBatchProtocol.Transcript (next y),
                (AdaptiveBatchProtocol.transcriptLaw (next y)
                  (AdaptiveBatchProtocol.iidSupply (ρ ⊗ᴹ^ K)) t : ℝ) *
                  h (AdaptiveBatchProtocol.transcriptOut t) := by rw [hstep_y, ih]
        _ = ∑ t : AdaptiveBatchProtocol.Transcript (next y),
              ((Λ.measure ((ρ ⊗ᴹ^ K) ⊗ᴹ^ k) y : ℝ) *
                (AdaptiveBatchProtocol.transcriptLaw (next y)
                  (AdaptiveBatchProtocol.iidSupply (ρ ⊗ᴹ^ K)) t : ℝ)) *
                h (AdaptiveBatchProtocol.transcriptOut t) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring

lemma protocolLaw_protoLiftBlock {d Out : Type} [Fintype d] [DecidableEq d]
    [Fintype Out] [DecidableEq Out]
    (K : ℕ) {B_blk B_tot : ℕ} (hB : B_blk * K ≤ B_tot)
    (P : AdaptiveBatchProtocol (Fin K → d) Out B_blk) (ρ : MState d) :
    AdaptiveBatchProtocol.protocolLaw (protoLiftBlock K hB P) ρ =
      AdaptiveBatchProtocol.protocolLaw P (ρ ⊗ᴹ^ K) := by
  ext o
  have hpt : ∀ {d' : Type} [Fintype d'] [DecidableEq d'] {B' : ℕ}
      (Q : AdaptiveBatchProtocol d' Out B') (σ : MState d'),
      (AdaptiveBatchProtocol.protocolLaw Q σ o : ℝ) =
        probExpect (AdaptiveBatchProtocol.transcriptLaw Q (AdaptiveBatchProtocol.iidSupply σ))
          (fun tr => if AdaptiveBatchProtocol.transcriptOut tr = o then (1 : ℝ) else 0) := by
    intro d' _ _ B' Q σ
    unfold AdaptiveBatchProtocol.protocolLaw AdaptiveBatchProtocol.outputLaw probMap probExpect
    change ∑ tr ∈ Finset.univ.filter (fun tr => AdaptiveBatchProtocol.transcriptOut tr = o),
      (AdaptiveBatchProtocol.transcriptLaw Q (AdaptiveBatchProtocol.iidSupply σ) tr : ℝ) = _
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun tr _ => by split_ifs with h <;> simp [h]
  rw [hpt, hpt]
  exact probExpect_transcriptLaw_protoLiftBlock K hB P ρ (fun x => if x = o then (1 : ℝ) else 0)

/-- Iterate `L` adaptive stage protocols starting from `s₀ : α`. -/
def protoIterStage {d α : Type} [Fintype d] [DecidableEq d] {B : ℕ} (s₀ : α) :
    (L : ℕ) → (Fin L → α → AdaptiveBatchProtocol d α B) → AdaptiveBatchProtocol d α B
  | 0, _ => .halt s₀
  | L + 1, step => protoBind (protoIterStage s₀ L (fun k => step k.castSucc)) (step (Fin.last L))

lemma transcriptCopies_protoIterStage_real_le {d α : Type} [Fintype d] [DecidableEq d] {B : ℕ} (s₀ : α) :
    ∀ (L : ℕ) (step : Fin L → α → AdaptiveBatchProtocol d α B) (C : Fin L → ℝ),
      (∀ k s (tr : AdaptiveBatchProtocol.Transcript (step k s)),
        (AdaptiveBatchProtocol.transcriptCopies tr : ℝ) ≤ C k) →
      ∀ tr : AdaptiveBatchProtocol.Transcript (protoIterStage s₀ L step),
        (AdaptiveBatchProtocol.transcriptCopies tr : ℝ) ≤ ∑ k : Fin L, C k
  | 0, step, _, _, ⟨⟩ => by
      have h0 : AdaptiveBatchProtocol.transcriptCopies (P := protoIterStage s₀ 0 step) PUnit.unit = 0 := rfl
      rw [h0]; simp
  | L + 1, step, C, hC, tr => by
      rw [Fin.sum_univ_castSucc]
      change (AdaptiveBatchProtocol.transcriptCopies
        (P := protoBind (protoIterStage s₀ L (fun k => step k.castSucc)) (step (Fin.last L))) tr : ℝ) ≤ _
      exact transcriptCopies_protoBind_real_le
        (protoIterStage s₀ L (fun k => step k.castSucc)) (step (Fin.last L))
        (transcriptCopies_protoIterStage_real_le s₀ L (fun k => step k.castSucc)
          (fun k => C k.castSucc) (fun k => hC k.castSucc))
        (hC (Fin.last L)) tr

lemma outputLaw_protoIterStage {d α : Type} [Fintype d] [DecidableEq d]
    [Fintype α] [DecidableEq α] {B : ℕ} (s₀ : α) :
    ∀ (L : ℕ) (step : Fin L → α → AdaptiveBatchProtocol d α B)
      (s : AdaptiveBatchProtocol.BatchSupply d B),
      AdaptiveBatchProtocol.outputLaw (protoIterStage s₀ L step) s =
        markovChainLaw s₀ L (fun k a => AdaptiveBatchProtocol.outputLaw (step k a) s)
  | 0, _, s => by
      ext a
      change (AdaptiveBatchProtocol.outputLaw (.halt s₀) s a : ℝ) =
        (ProbDistribution.constant s₀ a : ℝ)
      unfold AdaptiveBatchProtocol.outputLaw probMap
      change ∑ tr ∈ Finset.univ.filter (fun _ : PUnit => s₀ = a),
        (ProbDistribution.constant PUnit.unit tr : ℝ) = _
      by_cases h : s₀ = a
      · subst h; simp [ProbDistribution.constant]
      · simp [ProbDistribution.constant, h]
  | L + 1, step, s => by
      change AdaptiveBatchProtocol.outputLaw
          (protoBind (protoIterStage s₀ L (fun k => step k.castSucc)) (step (Fin.last L))) s = _
      rw [outputLaw_protoBind, outputLaw_protoIterStage s₀ L (fun k => step k.castSucc) s]
      rfl

/-- Iterate `J` adaptive levels where level `j` sees the history `Fin j → α`. -/
def protoIterLevels {d α : Type} [Fintype d] [DecidableEq d] {B : ℕ} :
    (J : ℕ) → ((j : Fin J) → (Fin j.val → α) → AdaptiveBatchProtocol d α B) →
    AdaptiveBatchProtocol d (Fin J → α) B
  | 0, _ => .halt Fin.elim0
  | J + 1, lvl =>
      protoBind (protoIterLevels J (fun j => lvl j.castSucc))
        (fun hist => protoMapOut (Fin.snoc (α := fun _ => α) hist) (lvl (Fin.last J) hist))

lemma transcriptCopies_protoIterLevels_real_le {d α : Type} [Fintype d] [DecidableEq d] {B : ℕ} :
    ∀ (J : ℕ) (lvl : (j : Fin J) → (Fin j.val → α) → AdaptiveBatchProtocol d α B) (C : Fin J → ℝ),
      (∀ j hist (tr : AdaptiveBatchProtocol.Transcript (lvl j hist)),
        (AdaptiveBatchProtocol.transcriptCopies tr : ℝ) ≤ C j) →
      ∀ tr : AdaptiveBatchProtocol.Transcript (protoIterLevels J lvl),
        (AdaptiveBatchProtocol.transcriptCopies tr : ℝ) ≤ ∑ j : Fin J, C j
  | 0, lvl, _, _, ⟨⟩ => by
      have h0 : AdaptiveBatchProtocol.transcriptCopies (P := protoIterLevels 0 lvl) PUnit.unit = 0 := rfl
      rw [h0]; simp
  | J + 1, lvl, C, hC, tr => by
      rw [Fin.sum_univ_castSucc]
      change (AdaptiveBatchProtocol.transcriptCopies
        (P := protoBind (protoIterLevels J (fun j => lvl j.castSucc))
          (fun hist => protoMapOut (Fin.snoc (α := fun _ => α) hist) (lvl (Fin.last J) hist))) tr : ℝ) ≤ _
      exact transcriptCopies_protoBind_real_le
        (protoIterLevels J (fun j => lvl j.castSucc))
        (fun hist => protoMapOut (Fin.snoc (α := fun _ => α) hist) (lvl (Fin.last J) hist))
        (transcriptCopies_protoIterLevels_real_le J (fun j => lvl j.castSucc)
          (fun j => C j.castSucc) (fun j => hC j.castSucc))
        (fun hist => transcriptCopies_protoMapOut_real_le (Fin.snoc (α := fun _ => α) hist)
          (lvl (Fin.last J) hist) (hC (Fin.last J) hist)) tr

lemma outputLaw_protoIterLevels {d α : Type} [Fintype d] [DecidableEq d]
    [Fintype α] [DecidableEq α] {B : ℕ} :
    ∀ (J : ℕ) (lvl : (j : Fin J) → (Fin j.val → α) → AdaptiveBatchProtocol d α B)
      (s : AdaptiveBatchProtocol.BatchSupply d B),
      AdaptiveBatchProtocol.outputLaw (protoIterLevels J lvl) s =
        pathLaw J (fun j hist => AdaptiveBatchProtocol.outputLaw (lvl j hist) s)
  | 0, _, s => by
      ext x
      have hx : x = Fin.elim0 := funext fun i => i.elim0
      subst hx
      change (AdaptiveBatchProtocol.outputLaw (.halt Fin.elim0) s Fin.elim0 : ℝ) =
        (ProbDistribution.constant Fin.elim0 Fin.elim0 : ℝ)
      unfold AdaptiveBatchProtocol.outputLaw probMap
      change ∑ tr ∈ Finset.univ.filter (fun _ : PUnit => (Fin.elim0 : Fin 0 → α) = Fin.elim0),
        (ProbDistribution.constant PUnit.unit tr : ℝ) = _
      simp [ProbDistribution.constant]
  | J + 1, lvl, s => by
      change AdaptiveBatchProtocol.outputLaw
          (protoBind (protoIterLevels J (fun j => lvl j.castSucc))
            (fun hist => protoMapOut (Fin.snoc (α := fun _ => α) hist) (lvl (Fin.last J) hist))) s = _
      rw [outputLaw_protoBind, outputLaw_protoIterLevels J (fun j => lvl j.castSucc) s]
      simp_rw [outputLaw_protoMapOut]
      ext x
      have hL : (probMap Prod.snd (probBind
            (pathLaw J (fun j hist => AdaptiveBatchProtocol.outputLaw (lvl j.castSucc hist) s))
            (fun hist => probMap (Fin.snoc hist)
              (AdaptiveBatchProtocol.outputLaw (lvl (Fin.last J) hist) s))) x : ℝ) =
          probExpect (pathLaw J (fun j hist => AdaptiveBatchProtocol.outputLaw (lvl j.castSucc hist) s))
            (fun hist => probExpect (AdaptiveBatchProtocol.outputLaw (lvl (Fin.last J) hist) s)
              (fun y => if Fin.snoc hist y = x then (1 : ℝ) else 0)) := by
        have hpt : ∀ {β : Type} [Fintype β] [DecidableEq β] (μ : ProbDistribution β) (a : β),
            (μ a : ℝ) = probExpect μ (fun z => if z = a then (1 : ℝ) else 0) := by
          intro β _ _ μ a; unfold probExpect
          rw [Finset.sum_eq_single a]
          · simp
          · intro z _ hz; simp [hz]
          · simp
        rw [hpt, probExpect_map, probExpect_bind]
        refine Finset.sum_congr rfl fun hist _ => ?_
        congr 1; dsimp only; rw [probExpect_map]
      have hR : (pathLaw (J + 1) (fun j hist => AdaptiveBatchProtocol.outputLaw (lvl j hist) s) x : ℝ) =
          probExpect (pathLaw J (fun j hist => AdaptiveBatchProtocol.outputLaw (lvl j.castSucc hist) s))
            (fun hist => probExpect (AdaptiveBatchProtocol.outputLaw (lvl (Fin.last J) hist) s)
              (fun y => if Fin.snoc hist y = x then (1 : ℝ) else 0)) := by
        have hpt : (pathLaw (J + 1) (fun j hist => AdaptiveBatchProtocol.outputLaw (lvl j hist) s) x : ℝ) =
            probExpect (pathLaw (J + 1) (fun j hist => AdaptiveBatchProtocol.outputLaw (lvl j hist) s))
              (fun z => if z = x then (1 : ℝ) else 0) := by
          unfold probExpect
          rw [Finset.sum_eq_single x]
          · simp
          · intro z _ hz; simp [hz]
          · simp
        rw [hpt, probExpect_pathLaw_succ]; rfl
      rw [hL, hR]

/-- Run `b` independent sequential repetitions of `P : AdaptiveBatchProtocol d Out B`. -/
def protoRepeatIndep {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (b : ℕ) (P : AdaptiveBatchProtocol d Out B) : AdaptiveBatchProtocol d (Fin b → Out) B :=
  protoIterLevels b (fun _ _ => P)

lemma transcriptCopies_protoRepeatIndep_real_le {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (b : ℕ) (P : AdaptiveBatchProtocol d Out B) {C : ℝ}
    (hC : ∀ tr : AdaptiveBatchProtocol.Transcript P, (AdaptiveBatchProtocol.transcriptCopies tr : ℝ) ≤ C)
    (tr : AdaptiveBatchProtocol.Transcript (protoRepeatIndep b P)) :
    (AdaptiveBatchProtocol.transcriptCopies tr : ℝ) ≤ (b : ℝ) * C := by
  have h := transcriptCopies_protoIterLevels_real_le b (fun _ _ => P) (fun _ => C) (fun _ _ => hC) tr
  exact h.trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])

lemma pathLaw_const_eq_probProdPi {α : Type} [Fintype α] [DecidableEq α]
    (μ : ProbDistribution α) :
    ∀ b : ℕ, pathLaw b (fun (_ : Fin b) _ => μ) = probProdPi (fun _ : Fin b => μ)
  | 0 => by
      ext x
      have hx : x = Fin.elim0 := funext fun i => i.elim0
      subst hx
      simp [pathLaw, ProbDistribution.constant, probProdPi, ProbDistribution.mk']
  | b + 1 => by
      ext x
      have hpt : (pathLaw (b + 1) (fun _ _ => μ) x : ℝ) =
          probExpect (pathLaw b (fun _ _ => μ))
            (fun hist => probExpect μ (fun y => if Fin.snoc hist y = x then (1 : ℝ) else 0)) := by
        have h1 : (pathLaw (b + 1) (fun _ _ => μ) x : ℝ) =
            probExpect (pathLaw (b + 1) (fun _ _ => μ)) (fun z => if z = x then (1 : ℝ) else 0) := by
          unfold probExpect
          rw [Finset.sum_eq_single x]
          · simp
          · intro z _ hz; simp [hz]
          · simp
        rw [h1, probExpect_pathLaw_succ]; rfl
      rw [hpt, pathLaw_const_eq_probProdPi μ b]
      unfold probExpect
      rw [Finset.sum_eq_single (Fin.init x)]
      · dsimp only
        rw [Finset.sum_eq_single (x (Fin.last b))]
        · have hsnoc : Fin.snoc (Fin.init x) (x (Fin.last b)) = x := by
            funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [Fin.init]
          simp only [hsnoc, ↓reduceIte, mul_one]
          change (∏ i : Fin b, (μ (x i.castSucc) : ℝ)) * (μ (x (Fin.last b)) : ℝ) =
            ∏ i : Fin (b + 1), (μ (x i) : ℝ)
          rw [Fin.prod_univ_castSucc]
        · intro y _ hy
          have hne : Fin.snoc (Fin.init x) y ≠ x := fun h => by
            have := congrFun h (Fin.last b); simp at this; exact hy this
          simp [hne]
        · simp
      · intro hist _ hne
        dsimp only
        have hzero : ∑ y : α, (μ y : ℝ) * (if Fin.snoc hist y = x then (1 : ℝ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun y _ => ?_
          have hne' : Fin.snoc hist y ≠ x := fun h => by
            apply hne; funext i
            have := congrFun h i.castSucc; simpa [Fin.init] using this
          simp [hne']
        rw [hzero, mul_zero]
      · simp

lemma outputLaw_protoRepeatIndep {d Out : Type} [Fintype d] [DecidableEq d]
    [Fintype Out] [DecidableEq Out] {B : ℕ}
    (b : ℕ) (P : AdaptiveBatchProtocol d Out B) (s : AdaptiveBatchProtocol.BatchSupply d B) :
    AdaptiveBatchProtocol.outputLaw (protoRepeatIndep b P) s =
      probProdPi (fun _ : Fin b => AdaptiveBatchProtocol.outputLaw P s) := by
  unfold protoRepeatIndep
  rw [outputLaw_protoIterLevels, pathLaw_const_eq_probProdPi]

/-! ### Continuous-Seed (`avgBox`) Composition & `avgOutputLaw` for Certified `thm_keep` -/

/-- Left prefix of a combined continuous seed vector `Fin (a + b) → ℝ`. -/
def finSplitLeft (a b : ℕ) (w : Fin (a + b) → ℝ) : Fin a → ℝ :=
  fun i => w (Fin.castAdd b i)

/-- Right suffix of a combined continuous seed vector `Fin (a + b) → ℝ`. -/
def finSplitRight (a b : ℕ) (w : Fin (a + b) → ℝ) : Fin b → ℝ :=
  fun j => w (Fin.natAdd a j)

/-- Concatenation of two continuous seed vectors `(Fin a → ℝ)` and `(Fin b → ℝ)`. -/
def finAppend {a b : ℕ} (u : Fin a → ℝ) (v : Fin b → ℝ) : Fin (a + b) → ℝ :=
  fun i => if h : i.val < a then u ⟨i.val, h⟩ else v ⟨i.val - a, by omega⟩

lemma finSplitLeft_finAppend {a b : ℕ} (u : Fin a → ℝ) (v : Fin b → ℝ) :
    finSplitLeft a b (finAppend u v) = u := by
  funext i; simp [finSplitLeft, finAppend, i.isLt]

lemma finSplitRight_finAppend {a b : ℕ} (u : Fin a → ℝ) (v : Fin b → ℝ) :
    finSplitRight a b (finAppend u v) = v := by
  funext j
  have hnot : ¬ (a + j.val < a) := by omega
  simp only [finSplitRight, finAppend, Fin.val_natAdd, hnot, ↓reduceDIte]
  congr 1; ext; dsimp; omega

lemma finAppend_snoc {a b : ℕ} (u : Fin a → ℝ) (v : Fin b → ℝ) (x : ℝ) :
    finAppend u (Fin.snoc (α := fun _ => ℝ) v x) =
      Fin.snoc (α := fun _ => ℝ) (finAppend u v) x := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change (if h : (Fin.last (a + b) : Fin (a + b + 1)).val < a then _ else _) =
      Fin.snoc (α := fun _ => ℝ) (finAppend u v) x (Fin.last (a + b))
    have hv : (Fin.last (a + b) : Fin (a + b + 1)).val = a + b := Fin.val_last (a + b)
    have hnot : ¬ (Fin.last (a + b) : Fin (a + b + 1)).val < a := by rw [hv]; omega
    rw [dite_eq_right hnot, Fin.snoc_last]
    have hsub : (Fin.last (a + b) : Fin (a + b + 1)).val - a = b := by rw [hv]; omega
    have hidx : (⟨(Fin.last (a + b) : Fin (a + b + 1)).val - a, by rw [hv]; omega⟩ : Fin (b + 1)) =
        Fin.last b := Fin.ext hsub
    change Fin.snoc (α := fun _ => ℝ) v x ⟨(Fin.last (a + b) : Fin (a + b + 1)).val - a, _⟩ = x
    rw [hidx, Fin.snoc_last]
  · change (if h : (j.castSucc : Fin (a + b + 1)).val < a then _ else _) =
      Fin.snoc (α := fun _ => ℝ) (finAppend u v) x j.castSucc
    have hv : (j.castSucc : Fin (a + b + 1)).val = j.val := rfl
    have hjlt : j.val < a + b := j.isLt
    rw [Fin.snoc_castSucc]
    by_cases hj : j.val < a
    · rw [dite_eq_left (by rwa [hv])]
      change u ⟨j.val, hj⟩ = (if h : j.val < a then _ else _)
      rw [dite_eq_left hj]
    · rw [dite_eq_right (by rwa [hv])]
      change Fin.snoc (α := fun _ => ℝ) v x ⟨j.val - a, by omega⟩ = (if h : j.val < a then _ else _)
      rw [dite_eq_right hj]
      have hidx : (⟨j.val - a, by omega⟩ : Fin (b + 1)) = Fin.castSucc ⟨j.val - a, by omega⟩ := rfl
      rw [hidx, Fin.snoc_castSucc]

lemma finAppend_elim0 {a : ℕ} (u : Fin a → ℝ) :
    finAppend u Fin.elim0 = u := by
  funext i; simp [finAppend]

/-- Unconditional product splitting for iterated `avgBox`: zero Fubini or integrability hypotheses. -/
lemma avgBox_append (a : ℕ) :
    ∀ (b : ℕ) (f : (Fin (a + b) → ℝ) → ℝ),
      avgBox (a + b) f = avgBox a (fun u => avgBox b (fun v => f (finAppend u v)))
  | 0, f => by
      simp only [Nat.add_zero, avgBox]
      congr 1; funext u; rw [finAppend_elim0]
  | b + 1, f => by
      change avgBox ((a + b) + 1) f = _
      simp only [avgBox]
      rw [avgBox_append a b]
      congr 1; funext u; congr 1; funext v; congr 1; funext x
      rw [finAppend_snoc]

lemma measurable_finSplitLeft (a b : ℕ) : Measurable (finSplitLeft a b) :=
  Measurable.of_eval fun i => measurable_pi_apply (Fin.castAdd b i)

lemma measurable_finSplitRight (a b : ℕ) : Measurable (finSplitRight a b) :=
  Measurable.of_eval fun j => measurable_pi_apply (Fin.natAdd a j)

/-- Seed-averaged Born-rule output distribution of a continuous-seed family of
    `AdaptiveBatchProtocol`s over `[0, 1]^S`. -/
def avgOutputLaw {d Out : Type} [Fintype d] [DecidableEq d]
    [Fintype Out] [DecidableEq Out] {B S : ℕ}
    (P : (Fin S → ℝ) → AdaptiveBatchProtocol d Out B)
    (hmeas : ∀ (ρ : MState d) (o : Out),
      Measurable (fun u : Fin S → ℝ => (AdaptiveBatchProtocol.protocolLaw (P u) ρ o : ℝ)))
    (ρ : MState d) : ProbDistribution Out :=
  have hbox : ∀ o : Out, BoxInt S (fun u => (AdaptiveBatchProtocol.protocolLaw (P u) ρ o : ℝ)) :=
    fun o => boxInt_of_measurable_bounded (hmeas ρ o) zero_le_one fun u _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (prob_nonneg _ _)]
      exact prob_le_one _ _
  ProbDistribution.mk'
    (fun o => avgBox S (fun u => (AdaptiveBatchProtocol.protocolLaw (P u) ρ o : ℝ)))
    (fun o => by
      calc (0 : ℝ) = avgBox S (fun _ => 0) := (avgBox_const S 0).symm
        _ ≤ avgBox S (fun u => (AdaptiveBatchProtocol.protocolLaw (P u) ρ o : ℝ)) :=
          avgBox_mono_Ioc (boxInt_const S 0) (hbox o) fun u _ => prob_nonneg _ _)
    (by
      rw [← avgBox_finset_sum Finset.univ _ (fun o _ => hbox o)]
      have h1 : (fun u : Fin S → ℝ => ∑ o : Out, (AdaptiveBatchProtocol.protocolLaw (P u) ρ o : ℝ)) =
          fun _ => 1 := funext fun u => (AdaptiveBatchProtocol.protocolLaw (P u) ρ).normalized
      rw [h1, avgBox_const])

lemma avgOutputLaw_apply {d Out : Type} [Fintype d] [DecidableEq d]
    [Fintype Out] [DecidableEq Out] {B S : ℕ}
    (P : (Fin S → ℝ) → AdaptiveBatchProtocol d Out B)
    (hmeas : ∀ (ρ : MState d) (o : Out),
      Measurable (fun u : Fin S → ℝ => (AdaptiveBatchProtocol.protocolLaw (P u) ρ o : ℝ)))
    (ρ : MState d) (o : Out) :
    (avgOutputLaw P hmeas ρ o : ℝ) =
      avgBox S (fun u => (AdaptiveBatchProtocol.protocolLaw (P u) ρ o : ℝ)) := rfl

lemma probExpect_avgOutputLaw {d Out : Type} [Fintype d] [DecidableEq d]
    [Fintype Out] [DecidableEq Out] {B S : ℕ}
    (P : (Fin S → ℝ) → AdaptiveBatchProtocol d Out B)
    (hmeas : ∀ (ρ : MState d) (o : Out),
      Measurable (fun u : Fin S → ℝ => (AdaptiveBatchProtocol.protocolLaw (P u) ρ o : ℝ)))
    (ρ : MState d) (f : Out → ℝ) :
    probExpect (avgOutputLaw P hmeas ρ) f =
      avgBox S (fun u => probExpect (AdaptiveBatchProtocol.protocolLaw (P u) ρ) f) := by
  have hbox : ∀ o : Out, BoxInt S (fun u => (AdaptiveBatchProtocol.protocolLaw (P u) ρ o : ℝ) * f o) := by
    intro o
    have h := boxInt_const_mul (f o) (boxInt_of_measurable_bounded (hmeas ρ o) zero_le_one fun u _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (prob_nonneg _ _)]; exact prob_le_one _ _)
    exact boxInt_congr_Ioc h fun u _ => mul_comm _ _
  unfold probExpect
  simp_rw [avgOutputLaw_apply]
  have hterm : ∀ o : Out,
      avgBox S (fun u => (AdaptiveBatchProtocol.protocolLaw (P u) ρ o : ℝ)) * f o =
      avgBox S (fun u => (AdaptiveBatchProtocol.protocolLaw (P u) ρ o : ℝ) * f o) := fun o => by
    rw [mul_comm, ← avgBox_const_mul]
    exact avgBox_congr_Ioc fun u _ => mul_comm _ _
  simp_rw [hterm]
  exact (avgBox_finset_sum Finset.univ _ (fun o _ => hbox o)).symm

lemma probEvent_avgOutputLaw {d Out : Type} [Fintype d] [DecidableEq d]
    [Fintype Out] [DecidableEq Out] {B S : ℕ}
    (P : (Fin S → ℝ) → AdaptiveBatchProtocol d Out B)
    (hmeas : ∀ (ρ : MState d) (o : Out),
      Measurable (fun u : Fin S → ℝ => (AdaptiveBatchProtocol.protocolLaw (P u) ρ o : ℝ)))
    (ρ : MState d) (Pred : Out → Prop) [DecidablePred Pred] :
    probEvent (avgOutputLaw P hmeas ρ) Pred =
      avgBox S (fun u => probEvent (AdaptiveBatchProtocol.protocolLaw (P u) ρ) Pred) := by
  rw [probEvent_eq_expect, probExpect_avgOutputLaw]
  exact avgBox_congr_Ioc fun u _ => (probEvent_eq_expect _ _).symm

/-- Seeded output post-processing. -/
def seededMapOut {d Out₁ Out₂ : Type} [Fintype d] [DecidableEq d] {B S : ℕ}
    (g : Out₁ → Out₂) (P : (Fin S → ℝ) → AdaptiveBatchProtocol d Out₁ B) :
    (Fin S → ℝ) → AdaptiveBatchProtocol d Out₂ B :=
  fun u => protoMapOut g (P u)

lemma seededMapOut_meas {d Out₁ Out₂ : Type} [Fintype d] [DecidableEq d]
    [Fintype Out₁] [DecidableEq Out₁] [Fintype Out₂] [DecidableEq Out₂] {B S : ℕ}
    (g : Out₁ → Out₂) (P : (Fin S → ℝ) → AdaptiveBatchProtocol d Out₁ B)
    (hmeas : ∀ (ρ : MState d) (o : Out₁),
      Measurable (fun u => (AdaptiveBatchProtocol.protocolLaw (P u) ρ o : ℝ))) :
    ∀ (ρ : MState d) (o₂ : Out₂),
      Measurable (fun u => (AdaptiveBatchProtocol.protocolLaw (seededMapOut g P u) ρ o₂ : ℝ)) := by
  intro ρ o₂
  have heq : (fun u => (AdaptiveBatchProtocol.protocolLaw (seededMapOut g P u) ρ o₂ : ℝ)) =
      fun u => ∑ o₁ ∈ Finset.univ.filter (fun o₁ : Out₁ => g o₁ = o₂),
        (AdaptiveBatchProtocol.protocolLaw (P u) ρ o₁ : ℝ) := by
    funext u
    unfold seededMapOut AdaptiveBatchProtocol.protocolLaw
    rw [outputLaw_protoMapOut]; rfl
  rw [heq]
  exact Finset.measurable_sum _ fun o₁ _ => hmeas ρ o₁

lemma avgOutputLaw_seededMapOut {d Out₁ Out₂ : Type} [Fintype d] [DecidableEq d]
    [Fintype Out₁] [DecidableEq Out₁] [Fintype Out₂] [DecidableEq Out₂] {B S : ℕ}
    (g : Out₁ → Out₂) (P : (Fin S → ℝ) → AdaptiveBatchProtocol d Out₁ B)
    (hmeas : ∀ (ρ : MState d) (o : Out₁),
      Measurable (fun u => (AdaptiveBatchProtocol.protocolLaw (P u) ρ o : ℝ)))
    (ρ : MState d) :
    avgOutputLaw (seededMapOut g P) (seededMapOut_meas g P hmeas) ρ =
      probMap g (avgOutputLaw P hmeas ρ) := by
  ext o₂
  have hbox : ∀ o₁ : Out₁, BoxInt S (fun u => (AdaptiveBatchProtocol.protocolLaw (P u) ρ o₁ : ℝ)) :=
    fun o₁ => boxInt_of_measurable_bounded (hmeas ρ o₁) zero_le_one fun u _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (prob_nonneg _ _)]; exact prob_le_one _ _
  rw [avgOutputLaw_apply]
  have hfun : (fun u => (AdaptiveBatchProtocol.protocolLaw (seededMapOut g P u) ρ o₂ : ℝ)) =
      fun u => ∑ o₁ ∈ Finset.univ.filter (fun o₁ : Out₁ => g o₁ = o₂),
        (AdaptiveBatchProtocol.protocolLaw (P u) ρ o₁ : ℝ) := by
    funext u; unfold seededMapOut AdaptiveBatchProtocol.protocolLaw
    rw [outputLaw_protoMapOut]; rfl
  rw [hfun, avgBox_finset_sum _ _ (fun o₁ _ => hbox o₁)]
  rfl

/-- Seeded adaptive sequential composition (`bind`) consuming independent seed blocks `S₁` and `S₂`. -/
def seededBind {d Out₁ Out₂ : Type} [Fintype d] [DecidableEq d] {B S₁ S₂ : ℕ}
    (P₁ : (Fin S₁ → ℝ) → AdaptiveBatchProtocol d Out₁ B)
    (P₂ : Out₁ → (Fin S₂ → ℝ) → AdaptiveBatchProtocol d Out₂ B) :
    (Fin (S₁ + S₂) → ℝ) → AdaptiveBatchProtocol d Out₂ B :=
  fun w => protoBind (P₁ (finSplitLeft S₁ S₂ w)) (fun o₁ => P₂ o₁ (finSplitRight S₁ S₂ w))

lemma seededBind_meas {d Out₁ Out₂ : Type} [Fintype d] [DecidableEq d]
    [Fintype Out₁] [DecidableEq Out₁] [Fintype Out₂] [DecidableEq Out₂] {B S₁ S₂ : ℕ}
    (P₁ : (Fin S₁ → ℝ) → AdaptiveBatchProtocol d Out₁ B)
    (hmeas₁ : ∀ (ρ : MState d) (o₁ : Out₁),
      Measurable (fun u => (AdaptiveBatchProtocol.protocolLaw (P₁ u) ρ o₁ : ℝ)))
    (P₂ : Out₁ → (Fin S₂ → ℝ) → AdaptiveBatchProtocol d Out₂ B)
    (hmeas₂ : ∀ (o₁ : Out₁) (ρ : MState d) (o₂ : Out₂),
      Measurable (fun v => (AdaptiveBatchProtocol.protocolLaw (P₂ o₁ v) ρ o₂ : ℝ))) :
    ∀ (ρ : MState d) (o₂ : Out₂),
      Measurable (fun w => (AdaptiveBatchProtocol.protocolLaw (seededBind P₁ P₂ w) ρ o₂ : ℝ)) := by
  intro ρ o₂
  have hfun : (fun w => (AdaptiveBatchProtocol.protocolLaw (seededBind P₁ P₂ w) ρ o₂ : ℝ)) =
      fun w => ∑ o₁ : Out₁,
        (AdaptiveBatchProtocol.protocolLaw (P₁ (finSplitLeft S₁ S₂ w)) ρ o₁ : ℝ) *
          (AdaptiveBatchProtocol.protocolLaw (P₂ o₁ (finSplitRight S₁ S₂ w)) ρ o₂ : ℝ) := by
    funext w
    unfold seededBind AdaptiveBatchProtocol.protocolLaw
    rw [outputLaw_protoBind]
    have hpt : ∀ {β : Type} [Fintype β] [DecidableEq β] (μ : ProbDistribution β) (a : β),
        (μ a : ℝ) = probExpect μ (fun z => if z = a then (1 : ℝ) else 0) := by
      intro β _ _ μ a; unfold probExpect
      rw [Finset.sum_eq_single a]
      · simp
      · intro z _ hz; simp [hz]
      · simp
    rw [hpt, probExpect_map, probExpect_bind]
    unfold probExpect
    refine Finset.sum_congr rfl fun o₁ _ => ?_
    congr 1; exact (hpt _ o₂).symm
  rw [hfun]
  exact Finset.measurable_sum _ fun o₁ _ =>
    ((hmeas₁ ρ o₁).comp (measurable_finSplitLeft S₁ S₂)).mul
      ((hmeas₂ o₁ ρ o₂).comp (measurable_finSplitRight S₁ S₂))

lemma avgOutputLaw_seededBind {d Out₁ Out₂ : Type} [Fintype d] [DecidableEq d]
    [Fintype Out₁] [DecidableEq Out₁] [Fintype Out₂] [DecidableEq Out₂] {B S₁ S₂ : ℕ}
    (P₁ : (Fin S₁ → ℝ) → AdaptiveBatchProtocol d Out₁ B)
    (hmeas₁ : ∀ (ρ : MState d) (o₁ : Out₁),
      Measurable (fun u => (AdaptiveBatchProtocol.protocolLaw (P₁ u) ρ o₁ : ℝ)))
    (P₂ : Out₁ → (Fin S₂ → ℝ) → AdaptiveBatchProtocol d Out₂ B)
    (hmeas₂ : ∀ (o₁ : Out₁) (ρ : MState d) (o₂ : Out₂),
      Measurable (fun v => (AdaptiveBatchProtocol.protocolLaw (P₂ o₁ v) ρ o₂ : ℝ)))
    (ρ : MState d) :
    avgOutputLaw (seededBind P₁ P₂) (seededBind_meas P₁ hmeas₁ P₂ hmeas₂) ρ =
      probMap Prod.snd (probBind (avgOutputLaw P₁ hmeas₁ ρ)
        (fun o₁ => avgOutputLaw (P₂ o₁) (hmeas₂ o₁) ρ)) := by
  ext o₂
  have hbox₁ : ∀ o₁ : Out₁, BoxInt S₁ (fun u => (AdaptiveBatchProtocol.protocolLaw (P₁ u) ρ o₁ : ℝ)) :=
    fun o₁ => boxInt_of_measurable_bounded (hmeas₁ ρ o₁) zero_le_one fun u _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (prob_nonneg _ _)]; exact prob_le_one _ _
  have hbox₂ : ∀ o₁ : Out₁, BoxInt S₂ (fun v => (AdaptiveBatchProtocol.protocolLaw (P₂ o₁ v) ρ o₂ : ℝ)) :=
    fun o₁ => boxInt_of_measurable_bounded (hmeas₂ o₁ ρ o₂) zero_le_one fun v _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (prob_nonneg _ _)]; exact prob_le_one _ _
  have hpt : ∀ {β : Type} [Fintype β] [DecidableEq β] (μ : ProbDistribution β) (a : β),
      (μ a : ℝ) = probExpect μ (fun z => if z = a then (1 : ℝ) else 0) := by
    intro β _ _ μ a; unfold probExpect
    rw [Finset.sum_eq_single a]
    · simp
    · intro z _ hz; simp [hz]
    · simp
  rw [avgOutputLaw_apply, avgBox_append]
  have hinner : ∀ u : Fin S₁ → ℝ,
      avgBox S₂ (fun v => (AdaptiveBatchProtocol.protocolLaw (seededBind P₁ P₂ (finAppend u v)) ρ o₂ : ℝ)) =
      ∑ o₁ : Out₁, (AdaptiveBatchProtocol.protocolLaw (P₁ u) ρ o₁ : ℝ) *
        avgBox S₂ (fun v => (AdaptiveBatchProtocol.protocolLaw (P₂ o₁ v) ρ o₂ : ℝ)) := by
    intro u
    have hfun : (fun v => (AdaptiveBatchProtocol.protocolLaw (seededBind P₁ P₂ (finAppend u v)) ρ o₂ : ℝ)) =
        fun v => ∑ o₁ : Out₁, (AdaptiveBatchProtocol.protocolLaw (P₁ u) ρ o₁ : ℝ) *
          (AdaptiveBatchProtocol.protocolLaw (P₂ o₁ v) ρ o₂ : ℝ) := by
      funext v
      unfold seededBind AdaptiveBatchProtocol.protocolLaw
      rw [finSplitLeft_finAppend, finSplitRight_finAppend, outputLaw_protoBind,
        hpt, probExpect_map, probExpect_bind]
      unfold probExpect
      refine Finset.sum_congr rfl fun o₁ _ => ?_
      congr 1; exact (hpt _ o₂).symm
    rw [hfun, avgBox_finset_sum Finset.univ _ (fun o₁ _ => boxInt_const_mul _ (hbox₂ o₁))]
    refine Finset.sum_congr rfl fun o₁ _ => avgBox_const_mul S₂ _ _
  simp_rw [hinner]
  have hbox_prod : ∀ o₁ : Out₁,
      BoxInt S₁ (fun u => (AdaptiveBatchProtocol.protocolLaw (P₁ u) ρ o₁ : ℝ) *
        avgBox S₂ (fun v => (AdaptiveBatchProtocol.protocolLaw (P₂ o₁ v) ρ o₂ : ℝ))) := fun o₁ =>
    boxInt_congr_Ioc (boxInt_const_mul _ (hbox₁ o₁)) fun u _ => mul_comm _ _
  rw [avgBox_finset_sum Finset.univ _ (fun o₁ _ => hbox_prod o₁)]
  have hR : (probMap Prod.snd (probBind (avgOutputLaw P₁ hmeas₁ ρ)
        (fun o₁ => avgOutputLaw (P₂ o₁) (hmeas₂ o₁) ρ)) o₂ : ℝ) =
      ∑ o₁ : Out₁, avgBox S₁ (fun u => (AdaptiveBatchProtocol.protocolLaw (P₁ u) ρ o₁ : ℝ)) *
        avgBox S₂ (fun v => (AdaptiveBatchProtocol.protocolLaw (P₂ o₁ v) ρ o₂ : ℝ)) := by
    rw [hpt, probExpect_map, probExpect_bind]
    unfold probExpect
    refine Finset.sum_congr rfl fun o₁ _ => ?_
    rw [avgOutputLaw_apply]
    congr 1
    dsimp only
    change probExpect (avgOutputLaw (P₂ o₁) (hmeas₂ o₁) ρ) (fun z => if z = o₂ then (1 : ℝ) else 0) = _
    rw [← hpt, avgOutputLaw_apply]
  rw [hR]
  refine Finset.sum_congr rfl fun o₁ _ => ?_
  rw [mul_comm, ← avgBox_const_mul]
  exact avgBox_congr_Ioc fun u _ => mul_comm _ _

/-- Seeded block lifting from `Fin K → d` to `d`. -/
def seededLiftBlock {d Out : Type} [Fintype d] [DecidableEq d]
    (K : ℕ) {B_blk B_tot S : ℕ} (hB : B_blk * K ≤ B_tot)
    (P : (Fin S → ℝ) → AdaptiveBatchProtocol (Fin K → d) Out B_blk) :
    (Fin S → ℝ) → AdaptiveBatchProtocol d Out B_tot :=
  fun u => protoLiftBlock K hB (P u)

lemma seededLiftBlock_meas {d Out : Type} [Fintype d] [DecidableEq d]
    [Fintype Out] [DecidableEq Out]
    (K : ℕ) {B_blk B_tot S : ℕ} (hB : B_blk * K ≤ B_tot)
    (P : (Fin S → ℝ) → AdaptiveBatchProtocol (Fin K → d) Out B_blk)
    (hmeas : ∀ (ω : MState (Fin K → d)) (o : Out),
      Measurable (fun u => (AdaptiveBatchProtocol.protocolLaw (P u) ω o : ℝ))) :
    ∀ (ρ : MState d) (o : Out),
      Measurable (fun u => (AdaptiveBatchProtocol.protocolLaw (seededLiftBlock K hB P u) ρ o : ℝ)) := by
  intro ρ o
  have hfun : (fun u => (AdaptiveBatchProtocol.protocolLaw (seededLiftBlock K hB P u) ρ o : ℝ)) =
      fun u => (AdaptiveBatchProtocol.protocolLaw (P u) (ρ ⊗ᴹ^ K) o : ℝ) := by
    funext u; unfold seededLiftBlock; rw [protocolLaw_protoLiftBlock]
  rw [hfun]; exact hmeas (ρ ⊗ᴹ^ K) o

lemma avgOutputLaw_seededLiftBlock {d Out : Type} [Fintype d] [DecidableEq d]
    [Fintype Out] [DecidableEq Out]
    (K : ℕ) {B_blk B_tot S : ℕ} (hB : B_blk * K ≤ B_tot)
    (P : (Fin S → ℝ) → AdaptiveBatchProtocol (Fin K → d) Out B_blk)
    (hmeas : ∀ (ω : MState (Fin K → d)) (o : Out),
      Measurable (fun u => (AdaptiveBatchProtocol.protocolLaw (P u) ω o : ℝ)))
    (ρ : MState d) :
    avgOutputLaw (seededLiftBlock K hB P) (seededLiftBlock_meas K hB P hmeas) ρ =
      avgOutputLaw P hmeas (ρ ⊗ᴹ^ K) := by
  ext o
  rw [avgOutputLaw_apply, avgOutputLaw_apply]
  exact avgBox_congr_Ioc fun u _ => by unfold seededLiftBlock; rw [protocolLaw_protoLiftBlock]

/-- Total continuous seed count for `L` steps each using `T` seeds (`L * T`, defined recursively to
    match `seededBind` without `Eq.rec`). -/
def mulSeeds (T : ℕ) : ℕ → ℕ
  | 0 => 0
  | L + 1 => mulSeeds T L + T

lemma mulSeeds_eq (T L : ℕ) : mulSeeds T L = L * T := by
  induction L with
  | zero => simp [mulSeeds]
  | succ L ih => simp [mulSeeds, ih, Nat.succ_mul]

/-- Seeded stage iteration (each stage uses `T` fresh continuous seeds). -/
def seededIterStage {d α : Type} [Fintype d] [DecidableEq d] {B T : ℕ} (s₀ : α) :
    (L : ℕ) → (Fin L → α → (Fin T → ℝ) → AdaptiveBatchProtocol d α B) →
    (Fin (mulSeeds T L) → ℝ) → AdaptiveBatchProtocol d α B
  | 0, _ => fun _ => .halt s₀
  | L + 1, step =>
      seededBind (seededIterStage s₀ L (fun k => step k.castSucc)) (step (Fin.last L))

lemma seededIterStage_copies_real_le {d α : Type} [Fintype d] [DecidableEq d] {B T : ℕ} (s₀ : α) :
    ∀ (L : ℕ) (step : Fin L → α → (Fin T → ℝ) → AdaptiveBatchProtocol d α B) (C : Fin L → ℝ),
      (∀ k s u (tr : AdaptiveBatchProtocol.Transcript (step k s u)),
        (AdaptiveBatchProtocol.transcriptCopies tr : ℝ) ≤ C k) →
      ∀ u (tr : AdaptiveBatchProtocol.Transcript (seededIterStage s₀ L step u)),
        (AdaptiveBatchProtocol.transcriptCopies tr : ℝ) ≤ ∑ k : Fin L, C k
  | 0, step, _, _, u, ⟨⟩ => by
      have h0 : AdaptiveBatchProtocol.transcriptCopies (P := seededIterStage s₀ 0 step u) PUnit.unit = 0 := rfl
      rw [h0]; simp
  | L + 1, step, C, hC, w, tr => by
      rw [Fin.sum_univ_castSucc]
      change (AdaptiveBatchProtocol.transcriptCopies
        (P := protoBind (seededIterStage s₀ L (fun k => step k.castSucc) (finSplitLeft (mulSeeds T L) T w))
          (fun a => step (Fin.last L) a (finSplitRight (mulSeeds T L) T w))) tr : ℝ) ≤ _
      exact transcriptCopies_protoBind_real_le
        (seededIterStage s₀ L (fun k => step k.castSucc) (finSplitLeft (mulSeeds T L) T w))
        (fun a => step (Fin.last L) a (finSplitRight (mulSeeds T L) T w))
        (seededIterStage_copies_real_le s₀ L (fun k => step k.castSucc) (fun k => C k.castSucc)
          (fun k => hC k.castSucc) _)
        (fun a => hC (Fin.last L) a _) tr

lemma seededIterStage_meas {d α : Type} [Fintype d] [DecidableEq d]
    [Fintype α] [DecidableEq α] {B T : ℕ} (s₀ : α) :
    ∀ (L : ℕ) (step : Fin L → α → (Fin T → ℝ) → AdaptiveBatchProtocol d α B),
      (∀ k a (ρ : MState d) (o : α),
        Measurable (fun u => (AdaptiveBatchProtocol.protocolLaw (step k a u) ρ o : ℝ))) →
      ∀ (ρ : MState d) (o : α),
        Measurable (fun u => (AdaptiveBatchProtocol.protocolLaw (seededIterStage s₀ L step u) ρ o : ℝ)) := by
  intro L
  induction L with
  | zero => intro _ _ _ _; simp only [seededIterStage]; exact measurable_const
  | succ L ih =>
      intro step hmeas
      exact seededBind_meas (seededIterStage s₀ L (fun k => step k.castSucc))
        (ih (fun k => step k.castSucc) (fun k => hmeas k.castSucc))
        (step (Fin.last L)) (hmeas (Fin.last L))

lemma avgOutputLaw_seededIterStage {d α : Type} [Fintype d] [DecidableEq d]
    [Fintype α] [DecidableEq α] {B T : ℕ} (s₀ : α) :
    ∀ (L : ℕ) (step : Fin L → α → (Fin T → ℝ) → AdaptiveBatchProtocol d α B)
      (hmeas : ∀ k a (ρ : MState d) (o : α),
        Measurable (fun u => (AdaptiveBatchProtocol.protocolLaw (step k a u) ρ o : ℝ)))
      (ρ : MState d),
      avgOutputLaw (seededIterStage s₀ L step) (seededIterStage_meas s₀ L step hmeas) ρ =
        markovChainLaw s₀ L (fun k a => avgOutputLaw (step k a) (hmeas k a) ρ) := by
  intro L
  induction L with
  | zero =>
      intro step hmeas ρ
      ext a
      rw [avgOutputLaw_apply]
      change (AdaptiveBatchProtocol.protocolLaw (.halt s₀) ρ a : ℝ) = (ProbDistribution.constant s₀ a : ℝ)
      unfold AdaptiveBatchProtocol.protocolLaw AdaptiveBatchProtocol.outputLaw probMap
      change ∑ tr ∈ Finset.univ.filter (fun _ : PUnit => s₀ = a),
        (ProbDistribution.constant PUnit.unit tr : ℝ) = _
      by_cases h : s₀ = a
      · subst h; simp [ProbDistribution.constant]
      · simp [ProbDistribution.constant, h]
  | succ L ih =>
      intro step hmeas ρ
      have hbind := avgOutputLaw_seededBind (seededIterStage s₀ L (fun k => step k.castSucc))
        (seededIterStage_meas s₀ L (fun k => step k.castSucc) (fun k => hmeas k.castSucc))
        (step (Fin.last L)) (hmeas (Fin.last L)) ρ
      rw [ih (fun k => step k.castSucc) (fun k => hmeas k.castSucc) ρ] at hbind
      exact hbind

/-- Recursive total continuous seed count across `J` levels with per-level seed counts `S_of j`. -/
def sumSeeds : (J : ℕ) → (Fin J → ℕ) → ℕ
  | 0, _ => 0
  | J + 1, S_of => sumSeeds J (fun j => S_of j.castSucc) + S_of (Fin.last J)

/-- Seeded multi-level iteration where level `j` sees history `Fin j → α` and uses `S_of j` seeds. -/
def seededIterLevels {d α : Type} [Fintype d] [DecidableEq d] {B : ℕ} :
    (J : ℕ) → (S_of : Fin J → ℕ) →
    ((j : Fin J) → (Fin j.val → α) → (Fin (S_of j) → ℝ) → AdaptiveBatchProtocol d α B) →
    (Fin (sumSeeds J S_of) → ℝ) → AdaptiveBatchProtocol d (Fin J → α) B
  | 0, _, _ => fun _ => .halt Fin.elim0
  | J + 1, S_of, lvl =>
      seededBind (seededIterLevels J (fun j => S_of j.castSucc) (fun j => lvl j.castSucc))
        (fun hist => seededMapOut (Fin.snoc (α := fun _ => α) hist) (lvl (Fin.last J) hist))

lemma seededIterLevels_copies_real_le {d α : Type} [Fintype d] [DecidableEq d] {B : ℕ} :
    ∀ (J : ℕ) (S_of : Fin J → ℕ)
      (lvl : (j : Fin J) → (Fin j.val → α) → (Fin (S_of j) → ℝ) → AdaptiveBatchProtocol d α B)
      (C : Fin J → ℝ),
      (∀ j hist u (tr : AdaptiveBatchProtocol.Transcript (lvl j hist u)),
        (AdaptiveBatchProtocol.transcriptCopies tr : ℝ) ≤ C j) →
      ∀ u (tr : AdaptiveBatchProtocol.Transcript (seededIterLevels J S_of lvl u)),
        (AdaptiveBatchProtocol.transcriptCopies tr : ℝ) ≤ ∑ j : Fin J, C j
  | 0, S_of, lvl, _, _, u, ⟨⟩ => by
      have h0 : AdaptiveBatchProtocol.transcriptCopies (P := seededIterLevels 0 S_of lvl u) PUnit.unit = 0 := rfl
      rw [h0]; simp
  | J + 1, S_of, lvl, C, hC, w, tr => by
      rw [Fin.sum_univ_castSucc]
      change (AdaptiveBatchProtocol.transcriptCopies
        (P := protoBind
          (seededIterLevels J (fun j => S_of j.castSucc) (fun j => lvl j.castSucc)
            (finSplitLeft (sumSeeds J (fun j => S_of j.castSucc)) (S_of (Fin.last J)) w))
          (fun hist => protoMapOut (Fin.snoc (α := fun _ => α) hist)
            (lvl (Fin.last J) hist (finSplitRight (sumSeeds J (fun j => S_of j.castSucc)) (S_of (Fin.last J)) w))))
        tr : ℝ) ≤ _
      exact transcriptCopies_protoBind_real_le
        (seededIterLevels J (fun j => S_of j.castSucc) (fun j => lvl j.castSucc)
          (finSplitLeft (sumSeeds J (fun j => S_of j.castSucc)) (S_of (Fin.last J)) w))
        (fun hist => protoMapOut (Fin.snoc (α := fun _ => α) hist)
          (lvl (Fin.last J) hist (finSplitRight (sumSeeds J (fun j => S_of j.castSucc)) (S_of (Fin.last J)) w)))
        (seededIterLevels_copies_real_le J (fun j => S_of j.castSucc) (fun j => lvl j.castSucc)
          (fun j => C j.castSucc) (fun j => hC j.castSucc) _)
        (fun hist => transcriptCopies_protoMapOut_real_le (Fin.snoc (α := fun _ => α) hist) _ (hC (Fin.last J) hist _)) tr

lemma seededIterLevels_meas {d α : Type} [Fintype d] [DecidableEq d]
    [Fintype α] [DecidableEq α] {B : ℕ} :
    ∀ (J : ℕ) (S_of : Fin J → ℕ)
      (lvl : (j : Fin J) → (Fin j.val → α) → (Fin (S_of j) → ℝ) → AdaptiveBatchProtocol d α B),
      (∀ j hist (ρ : MState d) (o : α),
        Measurable (fun u => (AdaptiveBatchProtocol.protocolLaw (lvl j hist u) ρ o : ℝ))) →
      ∀ (ρ : MState d) (o : Fin J → α),
        Measurable (fun u => (AdaptiveBatchProtocol.protocolLaw (seededIterLevels J S_of lvl u) ρ o : ℝ)) := by
  intro J
  induction J with
  | zero => intro _ _ _ _ _; simp only [seededIterLevels]; exact measurable_const
  | succ J ih =>
      intro S_of lvl hmeas
      exact seededBind_meas (seededIterLevels J (fun j => S_of j.castSucc) (fun j => lvl j.castSucc))
        (ih (fun j => S_of j.castSucc) (fun j => lvl j.castSucc) (fun j => hmeas j.castSucc))
        (fun hist => seededMapOut (Fin.snoc (α := fun _ => α) hist) (lvl (Fin.last J) hist))
        (fun hist => seededMapOut_meas (Fin.snoc (α := fun _ => α) hist)
          (lvl (Fin.last J) hist) (hmeas (Fin.last J) hist))

lemma avgOutputLaw_seededIterLevels {d α : Type} [Fintype d] [DecidableEq d]
    [Fintype α] [DecidableEq α] {B : ℕ} :
    ∀ (J : ℕ) (S_of : Fin J → ℕ)
      (lvl : (j : Fin J) → (Fin j.val → α) → (Fin (S_of j) → ℝ) → AdaptiveBatchProtocol d α B)
      (hmeas : ∀ j hist (ρ : MState d) (o : α),
        Measurable (fun u => (AdaptiveBatchProtocol.protocolLaw (lvl j hist u) ρ o : ℝ)))
      (ρ : MState d),
      avgOutputLaw (seededIterLevels J S_of lvl) (seededIterLevels_meas J S_of lvl hmeas) ρ =
        pathLaw J (fun j hist => avgOutputLaw (lvl j hist) (hmeas j hist) ρ) := by
  intro J
  induction J with
  | zero =>
      intro S_of lvl hmeas ρ
      ext x
      have hx : x = Fin.elim0 := funext fun i => i.elim0
      subst hx
      rw [avgOutputLaw_apply]
      change (AdaptiveBatchProtocol.protocolLaw (.halt Fin.elim0) ρ Fin.elim0 : ℝ) =
        (ProbDistribution.constant Fin.elim0 Fin.elim0 : ℝ)
      unfold AdaptiveBatchProtocol.protocolLaw AdaptiveBatchProtocol.outputLaw probMap
      change ∑ tr ∈ Finset.univ.filter (fun _ : PUnit => (Fin.elim0 : Fin 0 → α) = Fin.elim0),
        (ProbDistribution.constant PUnit.unit tr : ℝ) = _
      simp [ProbDistribution.constant]
  | succ J ih =>
      intro S_of lvl hmeas ρ
      have hbind := avgOutputLaw_seededBind
        (seededIterLevels J (fun j => S_of j.castSucc) (fun j => lvl j.castSucc))
        (seededIterLevels_meas J (fun j => S_of j.castSucc) (fun j => lvl j.castSucc) (fun j => hmeas j.castSucc))
        (fun hist => seededMapOut (Fin.snoc (α := fun _ => α) hist) (lvl (Fin.last J) hist))
        (fun hist => seededMapOut_meas (Fin.snoc (α := fun _ => α) hist)
          (lvl (Fin.last J) hist) (hmeas (Fin.last J) hist)) ρ
      rw [ih (fun j => S_of j.castSucc) (fun j => lvl j.castSucc) (fun j => hmeas j.castSucc) ρ] at hbind
      have hbind' : avgOutputLaw (seededIterLevels (J + 1) S_of lvl)
            (seededIterLevels_meas (J + 1) S_of lvl hmeas) ρ =
          probMap Prod.snd (probBind
            (pathLaw J (fun j hist => avgOutputLaw (lvl j.castSucc hist) (hmeas j.castSucc hist) ρ))
            (fun hist => probMap (Fin.snoc (α := fun _ => α) hist)
              (avgOutputLaw (lvl (Fin.last J) hist) (hmeas (Fin.last J) hist) ρ))) :=
        hbind.trans (congrArg (probMap Prod.snd) (congrArg (probBind _)
          (funext fun hist => avgOutputLaw_seededMapOut _ _ _ ρ)))
      refine hbind'.trans ?_
      ext x
      have hpt : ∀ {β : Type} [Fintype β] [DecidableEq β] (μ : ProbDistribution β) (a : β),
          (μ a : ℝ) = probExpect μ (fun z => if z = a then (1 : ℝ) else 0) := by
        intro β _ _ μ a; unfold probExpect
        rw [Finset.sum_eq_single a]
        · simp
        · intro z _ hz; simp [hz]
        · simp
      have hL : (probMap Prod.snd (probBind
            (pathLaw J (fun j hist => avgOutputLaw (lvl j.castSucc hist) (hmeas j.castSucc hist) ρ))
            (fun hist => probMap (Fin.snoc hist)
              (avgOutputLaw (lvl (Fin.last J) hist) (hmeas (Fin.last J) hist) ρ))) x : ℝ) =
          probExpect (pathLaw J (fun j hist => avgOutputLaw (lvl j.castSucc hist) (hmeas j.castSucc hist) ρ))
            (fun hist => probExpect (avgOutputLaw (lvl (Fin.last J) hist) (hmeas (Fin.last J) hist) ρ)
              (fun y => if Fin.snoc hist y = x then (1 : ℝ) else 0)) := by
        rw [hpt, probExpect_map, probExpect_bind]
        refine Finset.sum_congr rfl fun hist _ => ?_
        congr 1; dsimp only; rw [probExpect_map]
      have hR : (pathLaw (J + 1) (fun j hist => avgOutputLaw (lvl j hist) (hmeas j hist) ρ) x : ℝ) =
          probExpect (pathLaw J (fun j hist => avgOutputLaw (lvl j.castSucc hist) (hmeas j.castSucc hist) ρ))
            (fun hist => probExpect (avgOutputLaw (lvl (Fin.last J) hist) (hmeas (Fin.last J) hist) ρ)
              (fun y => if Fin.snoc hist y = x then (1 : ℝ) else 0)) := by
        rw [hpt, probExpect_pathLaw_succ]; rfl
      rw [hL, hR]

/-- Run `b` independent seeded repetitions of `P` (using `sumSeeds b (fun _ => S)` fresh seeds). -/
def seededRepeatIndep {d Out : Type} [Fintype d] [DecidableEq d] {B S : ℕ}
    (b : ℕ) (P : (Fin S → ℝ) → AdaptiveBatchProtocol d Out B) :
    (Fin (sumSeeds b (fun _ => S)) → ℝ) → AdaptiveBatchProtocol d (Fin b → Out) B :=
  seededIterLevels b (fun _ => S) (fun _ _ => P)

lemma seededRepeatIndep_copies_real_le {d Out : Type} [Fintype d] [DecidableEq d] {B S : ℕ}
    (b : ℕ) (P : (Fin S → ℝ) → AdaptiveBatchProtocol d Out B) {C : ℝ}
    (hC : ∀ u (tr : AdaptiveBatchProtocol.Transcript (P u)),
      (AdaptiveBatchProtocol.transcriptCopies tr : ℝ) ≤ C)
    (u : Fin (sumSeeds b (fun _ => S)) → ℝ)
    (tr : AdaptiveBatchProtocol.Transcript (seededRepeatIndep b P u)) :
    (AdaptiveBatchProtocol.transcriptCopies tr : ℝ) ≤ (b : ℝ) * C := by
  have h := seededIterLevels_copies_real_le b (fun _ => S) (fun _ _ => P) (fun _ => C)
    (fun _ _ => hC) u tr
  exact h.trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])

lemma seededRepeatIndep_meas {d Out : Type} [Fintype d] [DecidableEq d]
    [Fintype Out] [DecidableEq Out] {B S : ℕ}
    (b : ℕ) (P : (Fin S → ℝ) → AdaptiveBatchProtocol d Out B)
    (hmeas : ∀ (ρ : MState d) (o : Out),
      Measurable (fun u => (AdaptiveBatchProtocol.protocolLaw (P u) ρ o : ℝ))) :
    ∀ (ρ : MState d) (o : Fin b → Out),
      Measurable (fun u => (AdaptiveBatchProtocol.protocolLaw (seededRepeatIndep b P u) ρ o : ℝ)) :=
  seededIterLevels_meas b (fun _ => S) (fun _ _ => P) (fun _ _ => hmeas)

lemma avgOutputLaw_seededRepeatIndep {d Out : Type} [Fintype d] [DecidableEq d]
    [Fintype Out] [DecidableEq Out] {B S : ℕ}
    (b : ℕ) (P : (Fin S → ℝ) → AdaptiveBatchProtocol d Out B)
    (hmeas : ∀ (ρ : MState d) (o : Out),
      Measurable (fun u => (AdaptiveBatchProtocol.protocolLaw (P u) ρ o : ℝ)))
    (ρ : MState d) :
    avgOutputLaw (seededRepeatIndep b P) (seededRepeatIndep_meas b P hmeas) ρ =
      probProdPi (fun _ : Fin b => avgOutputLaw P hmeas ρ) :=
  (avgOutputLaw_seededIterLevels b (fun _ => S) (fun _ _ => P) (fun _ _ => hmeas) ρ).trans
    (pathLaw_const_eq_probProdPi (avgOutputLaw P hmeas ρ) b)

/-! ### Direct Quantum `AdaptiveBatchProtocol` Wrapper for Certified `WUP.WeakMeasurement.RetainedBatch.thm_keep` -/

/-- Exact 1-step `AdaptiveBatchProtocol` executing the concrete `T`-step retained-batch unitary
    `keepPrefixUnitary` + `keepCountPOVM` of `WUP.WeakMeasurement.RetainedBatch` at continuous seed
    `u : Fin T → ℝ` on `B * h` copies of `ω` (with `shift = 0`, positive-test acceleration). -/
def keepSeedProto {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (h B T N : ℕ) (R : Fin M → HermitianMat d ℂ) (b_star : ℝ)
    (u : Fin T → ℝ) : AdaptiveBatchProtocol d (Fin M → ℝ) (B * h) :=
  let Rbar : Fin M → HermitianMat (Fin h → d) ℂ := fun i => avgRegisterOp h (R i)
  let e_dom : (Fin (B * h) → d) ≃ (Fin B → Fin h → d) :=
    { toFun := fun x a b => x (finProdFinEquiv (a, b))
      invFun := fun f idx => f (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
      left_inv := fun x => funext fun idx => congrArg x (finProdFinEquiv.apply_symm_apply idx)
      right_inv := fun f => funext fun a => funext fun b => by simp [finProdFinEquiv.symm_apply_apply] }
  let e_out : Fin (Fintype.card (Fin M → Fin (N + 1))) ≃ (Fin M → Fin (N + 1)) :=
    (Fintype.equivFin (Fin M → Fin (N + 1))).symm
  have hm_pos : 0 < Fintype.card (Fin M → Fin (N + 1)) := by
    have : Nonempty (Fin M → Fin (N + 1)) := ⟨fun _ => ⟨0, Nat.succ_pos N⟩⟩
    exact Fintype.card_pos
  match keepCrossing T b_star u with
  | some j_star =>
      let U_T := keepPrefixUnitary B Rbar (N := N) b_star u T le_rfl
      let hU_T := keepPrefixUnitary_unitary B Rbar (N := N) b_star u T le_rfl
      let Λ_cnt : POVM (Fin (Fintype.card (Fin M → Fin (N + 1)))) (Fin (B * h) → d) :=
        pullbackPOVM_equiv e_dom
          (ancillaUnitaryPullbackPOVM U_T hU_T (keepCounterKet0 T M N)
            (reindexPOVM e_out (keepCountPOVM (B := B) (d_reg := Fin h → d) j_star)))
      let β_cross : ℝ := keepBetaRaw T u j_star.succ
      protoSingleStep (B * h) le_rfl (Fintype.card (Fin M → Fin (N + 1))) hm_pos Λ_cnt
        (fun y => keepEstVal β_cross (e_out y) 0)
  | none =>
      .halt (fun _ => 0)

lemma keepSeedProto_copies_le {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (h B T N : ℕ) (R : Fin M → HermitianMat d ℂ) (b_star : ℝ)
    (u : Fin T → ℝ) (tr : AdaptiveBatchProtocol.Transcript (keepSeedProto h B T N R b_star u)) :
    AdaptiveBatchProtocol.transcriptCopies tr ≤ B * h := by
  unfold keepSeedProto at tr ⊢
  generalize keepCrossing T b_star u = opt at tr ⊢
  cases opt with
  | none =>
      rcases tr with ⟨⟩
      exact Nat.zero_le _
  | some j_star =>
      exact le_of_eq (transcriptCopies_protoSingleStep _ _ _ _ _ _ tr)

lemma keepSeedProto_copies_real_le {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (h B T N : ℕ) (R : Fin M → HermitianMat d ℂ) (b_star : ℝ)
    (u : Fin T → ℝ) (tr : AdaptiveBatchProtocol.Transcript (keepSeedProto h B T N R b_star u)) :
    (AdaptiveBatchProtocol.transcriptCopies tr : ℝ) ≤ (B : ℝ) * (h : ℝ) := by
  have h1 : (AdaptiveBatchProtocol.transcriptCopies tr : ℝ) ≤ ((B * h : ℕ) : ℝ) :=
    Nat.cast_le.mpr (keepSeedProto_copies_le h B T N R b_star u tr)
  simpa [Nat.cast_mul] using h1

lemma keepSeedProto_exp_eq {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (h B T N : ℕ) (R : Fin M → HermitianMat d ℂ) (b_star : ℝ)
    (ω : MState d) (u : Fin T → ℝ) (f : (Fin M → ℝ) → ℝ) :
    let Rbar : Fin M → HermitianMat (Fin h → d) ℂ := fun i => avgRegisterOp h (R i)
    let ρ_init : MState (KeepSpace B M T N (Fin h → d)) :=
      (productMState (productMState ω h) B) ⊗ᴹ MState.pure (keepCounterKet0 T M N)
    let ρ_final : MState (KeepSpace B M T N (Fin h → d)) :=
      mstateConj (keepPrefixUnitary B Rbar b_star u T le_rfl)
        (keepPrefixUnitary_unitary B Rbar b_star u T le_rfl) ρ_init
    probExpect (AdaptiveBatchProtocol.transcriptLaw (keepSeedProto h B T N R b_star u)
        (AdaptiveBatchProtocol.iidSupply ω))
      (fun tr => f (AdaptiveBatchProtocol.transcriptOut tr)) =
    match keepCrossing T b_star u with
    | some j_star =>
        ∑ m : Fin M → Fin (N + 1),
          ((keepCountPOVM (B := B) (d_reg := Fin h → d) j_star).measure ρ_final m : ℝ) *
            f (keepEstVal (keepBetaRaw T u j_star.succ) m 0)
    | none => f (fun _ => 0) := by
  intro Rbar ρ_init ρ_final
  unfold keepSeedProto
  dsimp only
  cases hcross : keepCrossing T b_star u with
  | none =>
      dsimp only
      change probExpect (ProbDistribution.constant PUnit.unit) (fun _ => f (fun _ => 0)) = f (fun _ => 0)
      unfold probExpect
      rw [Fintype.sum_unique]
      simp [ProbDistribution.constant]
  | some j_star =>
      rw [probExpect_transcriptLaw_protoSingleStep]
      let e_dom : (Fin (B * h) → d) ≃ (Fin B → Fin h → d) :=
        { toFun := fun x a b => x (finProdFinEquiv (a, b))
          invFun := fun f idx => f (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
          left_inv := fun x => funext fun idx => congrArg x (finProdFinEquiv.apply_symm_apply idx)
          right_inv := fun f => funext fun a => funext fun b => by simp [finProdFinEquiv.symm_apply_apply] }
      let e_out : Fin (Fintype.card (Fin M → Fin (N + 1))) ≃ (Fin M → Fin (N + 1)) :=
        (Fintype.equivFin (Fin M → Fin (N + 1))).symm
      have hstate : ∀ x y : Fin (B * h) → d,
          (ω ⊗ᴹ^ (B * h)).m x y = (productMState (productMState ω h) B).m (e_dom x) (e_dom y) :=
        fun x y => tensorPow_block_entry ω B h x y
      have hpull := pullbackPOVM_equiv_measure e_dom
        (ancillaUnitaryPullbackPOVM (keepPrefixUnitary B Rbar (N := N) b_star u T le_rfl)
          (keepPrefixUnitary_unitary B Rbar (N := N) b_star u T le_rfl) (keepCounterKet0 T M N)
          (reindexPOVM e_out (keepCountPOVM (B := B) (d_reg := Fin h → d) j_star)))
        (ω ⊗ᴹ^ (B * h)) (productMState (productMState ω h) B) hstate
      change probExpect ((pullbackPOVM_equiv e_dom _).measure (ω ⊗ᴹ^ (B * h))) _ = _
      rw [hpull]
      unfold probExpect
      have hterm : ∀ y : Fin (Fintype.card (Fin M → Fin (N + 1))),
          ((ancillaUnitaryPullbackPOVM (keepPrefixUnitary B Rbar (N := N) b_star u T le_rfl)
              (keepPrefixUnitary_unitary B Rbar (N := N) b_star u T le_rfl) (keepCounterKet0 T M N)
              (reindexPOVM e_out (keepCountPOVM (B := B) (d_reg := Fin h → d) j_star))).measure
            (productMState (productMState ω h) B) y : ℝ) =
          ((keepCountPOVM (B := B) (d_reg := Fin h → d) j_star).measure ρ_final (e_out y) : ℝ) := fun y => by
        rw [ancillaUnitaryPullbackPOVM_measure]; rfl
      simp_rw [hterm]
      exact Equiv.sum_comp e_out fun m =>
        ((keepCountPOVM (B := B) (d_reg := Fin h → d) j_star).measure ρ_final m : ℝ) *
          f (keepEstVal (keepBetaRaw T u j_star.succ) m 0)

/-- Exact identity equating the Born-rule squared error of `keepSeedProto` at seed `u` to
    `keepCondRisk` of certified `WUP.WeakMeasurement.RetainedBatch.thm_keep`! -/
lemma keepSeedProto_risk_eq {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    {h : ℕ} (hh : 1 ≤ h) (B T N : ℕ) (R : Fin M → HermitianMat d ℂ) (b_star : ℝ)
    (ω : MState d) (u : Fin T → ℝ) :
    probExpect (AdaptiveBatchProtocol.transcriptLaw (keepSeedProto h B T N R b_star u)
        (AdaptiveBatchProtocol.iidSupply ω))
      (fun tr => ∑ i : Fin M, (AdaptiveBatchProtocol.transcriptOut tr i - ω.exp_val (R i)) ^ 2) =
    keepCondRisk B (fun i => avgRegisterOp h (R i)) (N := N) (productMState ω h) b_star 0 u := by
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmean : ∀ i : Fin M, (productMState ω h).exp_val (avgRegisterOp h (R i)) - 0 = ω.exp_val (R i) := by
    intro i
    rw [sub_zero]
    unfold avgRegisterOp
    change Complex.re ((productMState ω h).m * (((h : ℝ)⁻¹) • ∑ k : Fin h, regHerm k (R i)).mat).trace = _
    rw [HermitianMat.mat_smul, HermitianMat.mat_finset_sum, Matrix.mul_smul, Matrix.trace_smul,
      Complex.real_smul, Complex.re_ofReal_mul, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    have hterm : ∀ k : Fin h, ((productMState ω h).m * (regHerm k (R i)).mat).trace.re = ω.exp_val (R i) :=
      fun k => productMState_exp_val_regHerm ω k (R i)
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hh_pos.ne']
  rw [keepSeedProto_exp_eq (f := fun v => ∑ i : Fin M, (v i - ω.exp_val (R i)) ^ 2)]
  unfold keepCondRisk
  dsimp only
  simp_rw [hmean]
  rfl

/-- Measurability of every entry of `keepPrefixUnitary`, `keepBetaRaw`, `keepCrossing` regions,
    and `keepCountPOVM` probabilities in the continuous seed `u : Fin T → ℝ`. -/
lemma measurable_keep_protocol_pieces {B M T N : ℕ} {d_reg : Type} [Fintype d_reg] [DecidableEq d_reg]
    (S : Fin M → HermitianMat d_reg ℂ) (b_star : ℝ) (τ : MState d_reg) :
    (∀ k : Fin (T + 1), Measurable (fun u : Fin T → ℝ => keepBetaRaw T u k)) ∧
    (∀ j : Fin T, MeasurableSet {u : Fin T → ℝ | keepCrossing T b_star u = some j}) ∧
    MeasurableSet {u : Fin T → ℝ | keepCrossing T b_star u = none} ∧
    (∀ (j : Fin T) (m : Fin M → Fin (N + 1)),
      Measurable (fun u : Fin T → ℝ =>
        ((keepCountPOVM (B := B) (d_reg := d_reg) j).measure
          (mstateConj (keepPrefixUnitary B S (N := N) b_star u T le_rfl)
            (keepPrefixUnitary_unitary B S (N := N) b_star u T le_rfl)
            ((productMState τ B) ⊗ᴹ MState.pure (keepCounterKet0 T M N))) m : ℝ))) := by
  classical
  have hm_beta : ∀ k : Fin (T + 1), Measurable (fun u : Fin T → ℝ => keepBetaRaw T u k) := fun k => by
    unfold keepBetaRaw
    exact measurable_const.mul (Finset.measurable_prod _ fun a _ =>
      measurable_const.mul ((measurable_pi_apply _).pow_const 2))
  have hm_act : ∀ j : Fin T, MeasurableSet {u : Fin T → ℝ | keepActive T b_star u j} := fun j => by
    have hset : {u : Fin T → ℝ | keepActive T b_star u j} =
        ⋂ k ∈ Finset.univ.filter (fun k : Fin T => k.val < j.val),
          {u : Fin T → ℝ | keepBetaRaw T u k.succ < b_star} := by
      ext u; simp [keepActive]
    rw [hset]
    exact Finset.measurableSet_biInter _ fun k _ => measurableSet_lt (hm_beta k.succ) measurable_const
  have hm_some : ∀ j : Fin T, MeasurableSet {u : Fin T → ℝ | keepCrossing T b_star u = some j} := fun j => by
    have hset : {u : Fin T → ℝ | keepCrossing T b_star u = some j} =
        {u : Fin T → ℝ | keepActive T b_star u j} ∩ {u : Fin T → ℝ | b_star ≤ keepBetaRaw T u j.succ} := by
      ext u; exact keepCrossing_eq_some_iff
    rw [hset]
    exact (hm_act j).inter (measurableSet_le measurable_const (hm_beta j.succ))
  have hm_none : MeasurableSet {u : Fin T → ℝ | keepCrossing T b_star u = none} := by
    have hset : {u : Fin T → ℝ | keepCrossing T b_star u = none} =
        ⋂ j : Fin T, {u : Fin T → ℝ | keepBetaRaw T u j.succ < b_star} := by
      ext u; simp [keepCrossing_eq_none_iff]
    rw [hset]
    exact MeasurableSet.iInter fun j => measurableSet_lt (hm_beta j.succ) measurable_const
  have hm_eff : ∀ j : Fin T, Measurable (fun u : Fin T → ℝ => keepEffTime T b_star u j) := fun j =>
    Measurable.ite (hm_act j) ((measurable_pi_apply j).pow_const 2) measurable_const
  have hm_H : ∀ j : Fin T, ∀ x y, Measurable (fun u : Fin T → ℝ =>
      (WUP.WeakMeasurement.keepPulseH B S (N := N) j (keepBetaRaw T u j.castSucc)).mat x y) := fun j x y => by
    simp_rw [keepPulseH_mat]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    exact ((Complex.continuous_ofReal.measurable.comp (hm_beta j.castSucc)).mul measurable_const).sub
      ((Complex.continuous_ofReal.measurable.comp ((hm_beta j.castSucc).pow_const 2)).mul measurable_const)
  have hm_U : ∀ (k : ℕ) (hk : k ≤ T) (x y : KeepSpace B M T N d_reg),
      Measurable (fun u : Fin T → ℝ => keepPrefixUnitary B S (N := N) b_star u k hk x y) := by
    intro k hk
    induction k with
    | zero => intro x y; exact measurable_const
    | succ n ih =>
        intro x y
        simp only [keepPrefixUnitary, Matrix.mul_apply]
        exact Finset.measurable_sum _ fun z _ =>
          (measurable_unitaryEvol (hm_H ⟨n, hk⟩) (hm_eff ⟨n, hk⟩) x z).mul
            (ih (Nat.le_of_succ_le hk) z y)
  have hm_prob : ∀ (j : Fin T) (m : Fin M → Fin (N + 1)),
      Measurable (fun u : Fin T → ℝ =>
        ((keepCountPOVM (B := B) (d_reg := d_reg) j).measure
          (mstateConj (keepPrefixUnitary B S (N := N) b_star u T le_rfl)
            (keepPrefixUnitary_unitary B S (N := N) b_star u T le_rfl)
            ((productMState τ B) ⊗ᴹ MState.pure (keepCounterKet0 T M N))) m : ℝ)) := by
    intro j m
    let ρ₀ : Matrix (KeepSpace B M T N d_reg) (KeepSpace B M T N d_reg) ℂ :=
      ((productMState τ B) ⊗ᴹ MState.pure (keepCounterKet0 T M N)).m
    let P_m : Matrix (KeepSpace B M T N d_reg) (KeepSpace B M T N d_reg) ℂ :=
      ((keepCountPOVM (B := B) (d_reg := d_reg) j).mats m).mat
    have heq : (fun u : Fin T → ℝ =>
        ((keepCountPOVM (B := B) (d_reg := d_reg) j).measure
          (mstateConj (keepPrefixUnitary B S (N := N) b_star u T le_rfl)
            (keepPrefixUnitary_unitary B S (N := N) b_star u T le_rfl)
            ((productMState τ B) ⊗ᴹ MState.pure (keepCounterKet0 T M N))) m : ℝ)) =
        fun u => Complex.re (∑ a : KeepSpace B M T N d_reg, ∑ b : KeepSpace B M T N d_reg,
          P_m a b * ∑ c : KeepSpace B M T N d_reg, ∑ e : KeepSpace B M T N d_reg,
            (keepPrefixUnitary B S (N := N) b_star u T le_rfl b c * ρ₀ c e) *
              star (keepPrefixUnitary B S (N := N) b_star u T le_rfl a e)) := by
      funext u
      change Complex.re (P_m * (keepPrefixUnitary B S (N := N) b_star u T le_rfl * ρ₀ *
        (keepPrefixUnitary B S (N := N) b_star u T le_rfl)ᴴ)).trace = _
      congr 1
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      exact congrArg (P_m a b * ·) Finset.sum_comm
    rw [heq]
    refine Complex.continuous_re.measurable.comp ?_
    refine Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ =>
      measurable_const.mul (Finset.measurable_sum _ fun c _ => Finset.measurable_sum _ fun e _ => ?_)
    exact ((hm_U T le_rfl b c).mul measurable_const).mul
      (Complex.continuous_conj.measurable.comp (hm_U T le_rfl a e))
  exact ⟨hm_beta, hm_some, hm_none, hm_prob⟩

/-- `keepCondRisk` is `BoxInt T` for every `B, M, T, N, S, τ, b_star` (measurable and bounded). -/
lemma boxInt_keepCondRisk {B M T N : ℕ} {d_reg : Type} [Fintype d_reg] [DecidableEq d_reg]
    (S : Fin M → HermitianMat d_reg ℂ) (τ : MState d_reg) (b_star : ℝ) :
    BoxInt T (keepCondRisk B S (N := N) τ b_star 0) := by
  classical
  obtain ⟨hm_beta, hm_some, hm_none, hm_prob⟩ := measurable_keep_protocol_pieces (B := B) (N := N) S b_star τ
  let b : Fin M → ℝ := fun i => τ.exp_val (S i) - 0
  have hmeas_est : ∀ (j : Fin T) (m : Fin M → Fin (N + 1)) (i : Fin M),
      Measurable (fun u : Fin T → ℝ => keepEstVal (keepBetaRaw T u j.succ) m 0 i) := fun j m i => by
    unfold keepEstVal clip01
    have hclip : Continuous (fun x : ℝ => max (0 : ℝ) (min 1 x)) :=
      continuous_const.max (continuous_const.min continuous_id)
    exact (hclip.measurable.comp (measurable_const.div (hm_beta j.succ))).sub measurable_const
  have hrew : (fun u : Fin T → ℝ => keepCondRisk B S (N := N) τ b_star 0 u) =
      fun u =>
        (∑ j : Fin T, if keepCrossing T b_star u = some j then
          ∑ m : Fin M → Fin (N + 1),
            ((keepCountPOVM (B := B) (d_reg := d_reg) j).measure
              (mstateConj (keepPrefixUnitary B S (N := N) b_star u T le_rfl)
                (keepPrefixUnitary_unitary B S (N := N) b_star u T le_rfl)
                ((productMState τ B) ⊗ᴹ MState.pure (keepCounterKet0 T M N))) m : ℝ) *
              ∑ i : Fin M, (keepEstVal (keepBetaRaw T u j.succ) m 0 i - b i) ^ 2
        else 0) +
        (if keepCrossing T b_star u = none then ∑ i : Fin M, (0 - b i) ^ 2 else 0) := by
    funext u
    unfold keepCondRisk
    dsimp only [b]
    cases h : keepCrossing T b_star u with
    | none => simp
    | some j₀ =>
        rw [ite_eq_right (by simp), add_zero, Finset.sum_eq_single j₀]
        · simp
        · intro j _ hj; exact ite_eq_right fun hEq => hj (Option.some.inj hEq).symm
        · simp
  have hmeas : Measurable (keepCondRisk (T := T) B S (N := N) τ b_star 0) := by
    change Measurable (fun u => keepCondRisk (T := T) B S (N := N) τ b_star 0 u)
    rw [hrew]
    refine (Finset.measurable_sum _ fun j _ => ?_).add (Measurable.ite hm_none measurable_const measurable_const)
    refine Measurable.ite (hm_some j) ?_ measurable_const
    refine Finset.measurable_sum _ fun m _ => (hm_prob j m).mul ?_
    exact Finset.measurable_sum _ fun i _ => ((hmeas_est j m i).sub measurable_const).pow_const 2
  let C_bd : ℝ := ∑ i : Fin M, (1 + |b i|) ^ 2
  have hC_nn : 0 ≤ C_bd := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine boxInt_of_measurable_bounded hmeas hC_nn fun u _ => ?_
  have hnn : 0 ≤ keepCondRisk B S (N := N) τ b_star 0 u := by
    unfold keepCondRisk; dsimp only
    cases keepCrossing T b_star u with
    | none => exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    | some j =>
        exact Finset.sum_nonneg fun m _ =>
          mul_nonneg (prob_nonneg _ _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hle : keepCondRisk B S (N := N) τ b_star 0 u ≤ C_bd := by
    unfold keepCondRisk; dsimp only [C_bd, b]
    cases keepCrossing T b_star u with
    | none =>
        refine Finset.sum_le_sum fun i _ => ?_
        have h1 : |0 - (τ.exp_val (S i) - 0)| ≤ 1 + |τ.exp_val (S i) - 0| := by
          rw [zero_sub, abs_neg]; linarith
        have hsq := pow_le_pow_left₀ (abs_nonneg _) h1 2
        simpa [sq_abs] using hsq
    | some j =>
        have hterm : ∀ m : Fin M → Fin (N + 1),
            ∑ i : Fin M, (keepEstVal (keepBetaRaw T u j.succ) m 0 i - (τ.exp_val (S i) - 0)) ^ 2 ≤
              ∑ i : Fin M, (1 + |τ.exp_val (S i) - 0|) ^ 2 := fun m => by
          refine Finset.sum_le_sum fun i _ => ?_
          have hclip : 0 ≤ clip01 (Real.sqrt (4096 * ((m i).val : ℝ)) / keepBetaRaw T u j.succ) ∧
              clip01 (Real.sqrt (4096 * ((m i).val : ℝ)) / keepBetaRaw T u j.succ) ≤ 1 := by
            unfold clip01
            exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
          have habs_e : |keepEstVal (keepBetaRaw T u j.succ) m 0 i| ≤ 1 := by
            unfold keepEstVal; rw [sub_zero, abs_of_nonneg hclip.1]; exact hclip.2
          have htri : |keepEstVal (keepBetaRaw T u j.succ) m 0 i - (τ.exp_val (S i) - 0)| ≤
              1 + |τ.exp_val (S i) - 0| := by
            have := abs_sub (keepEstVal (keepBetaRaw T u j.succ) m 0 i) (τ.exp_val (S i) - 0)
            linarith
          have hsq := pow_le_pow_left₀ (abs_nonneg _) htri 2
          simpa [sq_abs] using hsq
        calc ∑ m : Fin M → Fin (N + 1), _
            ≤ ∑ m : Fin M → Fin (N + 1),
                ((keepCountPOVM (B := B) (d_reg := d_reg) j).measure _ m : ℝ) *
                  ∑ i : Fin M, (1 + |τ.exp_val (S i) - 0|) ^ 2 :=
              Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (hterm m) (prob_nonneg _ _)
          _ = (∑ m : Fin M → Fin (N + 1),
                ((keepCountPOVM (B := B) (d_reg := d_reg) j).measure _ m : ℝ)) *
                ∑ i : Fin M, (1 + |τ.exp_val (S i) - 0|) ^ 2 := (Finset.sum_mul _ _ _).symm
          _ = ∑ i : Fin M, (1 + |τ.exp_val (S i) - 0|) ^ 2 := by
              rw [ProbDistribution.normalized, one_mul]
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  exact hle

end ProtocolCombinators

/-! ## Section 1: Zero-Oracle Engine Interfaces & Operator Variance Bridges -/

section EngineInterfaces

/-- Real scalar multiplication on complex matrices equals complex scalar multiplication. -/
private lemma rsmul_mat_eq {d : Type} (r : ℝ) (M : Matrix d d ℂ) :
    r • M = (r : ℂ) • M := by
  ext i j; simp [Complex.real_smul]

/-- Expectation value of a finite sum of Hermitian matrices. -/
private lemma exp_val_sum_herm {ι : Type*} {d : Type} [Fintype d] [DecidableEq d]
    (ω : MState d) (s : Finset ι) (f : ι → HermitianMat d ℂ) :
    ω.exp_val (∑ i ∈ s, f i) = ∑ i ∈ s, ω.exp_val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [MState.exp_val]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, ω.exp_val_add, ih, Finset.sum_insert ha]

/-- Nonnegativity of `ω.exp_val A` for `0 ≤ A`. -/
private lemma exp_val_nonneg_of_le {d : Type} [Fintype d] [DecidableEq d]
    (ω : MState d) {A : HermitianMat d ℂ} (hA : 0 ≤ A) :
    0 ≤ ω.exp_val A := by
  have h := ω.exp_val_le_exp_val hA
  simpa [MState.exp_val] using h

/-- For any Hermitian `A` and state `ω`, `(Tr(ω A))^2 ≤ Tr(ω A^2)`. -/
theorem exp_val_sq_ge_sq_exp_val {d : Type} [Fintype d] [DecidableEq d]
    (A : HermitianMat d ℂ) (ω : MState d) :
    (ω.exp_val A) ^ 2 ≤ ω.exp_val (A ^ 2) := by
  set μ : ℝ := ω.exp_val A
  have hpsd : (0 : HermitianMat d ℂ) ≤ (A - μ • (1 : HermitianMat d ℂ)) ^ 2 := by
    rw [HermitianMat.zero_le_iff, HermitianMat.mat_pow, sq]
    have hH : (A - μ • (1 : HermitianMat d ℂ)).matᴴ = (A - μ • (1 : HermitianMat d ℂ)).mat :=
      (A - μ • (1 : HermitianMat d ℂ)).H
    have hmul : (A - μ • (1 : HermitianMat d ℂ)).mat * (A - μ • (1 : HermitianMat d ℂ)).mat =
        (A - μ • (1 : HermitianMat d ℂ)).matᴴ * (A - μ • (1 : HermitianMat d ℂ)).mat := by
      rw [hH]
    rw [hmul]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  have hnn : 0 ≤ ω.exp_val ((A - μ • (1 : HermitianMat d ℂ)) ^ 2) :=
    exp_val_nonneg_of_le ω hpsd
  have hexp : (A - μ • (1 : HermitianMat d ℂ)) ^ 2 =
      A ^ 2 - (2 * μ) • A + (μ ^ 2) • (1 : HermitianMat d ℂ) := by
    apply HermitianMat.ext
    ext x y
    simp only [HermitianMat.mat_pow, sq, HermitianMat.mat_sub, HermitianMat.mat_add,
      HermitianMat.mat_smul, HermitianMat.mat_one, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  rw [hexp, ω.exp_val_add, ω.exp_val_sub, ω.exp_val_smul, ω.exp_val_smul, ω.exp_val_one] at hnn
  dsimp only [μ] at hnn
  nlinarith

/-- Total test variance `V_ω(R, D) = ∑_i (Tr(ω D_i) - (Tr(ω R_i))^2)` matching `app_measurement.tex:26`. -/
def testVarSum {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (R D : Fin M → HermitianMat d ℂ) (ω : MState d) : ℝ :=
  ∑ i : Fin M, (ω.exp_val (D i) - (ω.exp_val (R i)) ^ 2)

/-- Operator variance sum `V_ω(R) = ∑_i (Tr(ω R_i^2) - (Tr(ω R_i))^2)` equal to `regVarSum` of `thm_keep`. -/
def opVarSum {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (R : Fin M → HermitianMat d ℂ) (ω : MState d) : ℝ :=
  ∑ i : Fin M, (ω.exp_val (R i ^ 2) - (ω.exp_val (R i)) ^ 2)

/-- Minimum test variance `v = inf_τ V_τ(R, D)` (`app_measurement.tex:32`). -/
def minTestVar {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (R D : Fin M → HermitianMat d ℂ) : ℝ :=
  ⨅ τ : MState d, testVarSum R D τ

lemma testVarSum_nonneg {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (R D : Fin M → HermitianMat d ℂ) (hD : ∀ i, R i ^ 2 ≤ D i) (ω : MState d) :
    0 ≤ testVarSum R D ω := by
  refine Finset.sum_nonneg fun i _ => ?_
  have h1 := exp_val_sq_ge_sq_exp_val (R i) ω
  have h2 := ω.exp_val_le_exp_val (hD i)
  linarith

lemma opVarSum_nonneg {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (R : Fin M → HermitianMat d ℂ) (ω : MState d) :
    0 ≤ opVarSum R ω :=
  Finset.sum_nonneg fun i _ => sub_nonneg.mpr (exp_val_sq_ge_sq_exp_val (R i) ω)

lemma minTestVar_nonneg {M : ℕ} {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]
    (R D : Fin M → HermitianMat d ℂ) (hD : ∀ i, R i ^ 2 ≤ D i) :
    0 ≤ minTestVar R D :=
  Real.iInf_nonneg fun τ => testVarSum_nonneg R D hD τ

/-- For an effect `0 ≤ E ≤ 1`, its square satisfies `E^2 ≤ E`. -/
lemma effect_sq_le_self {d : Type} [Fintype d] [DecidableEq d]
    (E : HermitianMat d ℂ) (hE0 : 0 ≤ E) (hE1 : E ≤ 1) :
    E ^ 2 ≤ E := by
  rw [HermitianMat.le_iff]
  have hU := E.H.spectral_theorem
  let U : Matrix d d ℂ := E.H.eigenvectorUnitary
  have hUU : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp E.H.eigenvectorUnitary.2
  have hU'U : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp E.H.eigenvectorUnitary.2
  have hE_eq : E.mat = U * Matrix.diagonal (fun e => (E.H.eigenvalues e : ℂ)) * Uᴴ := by
    have h1 := hU
    simp only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at h1
    simpa [U, Function.comp_def] using h1
  have hE2_eq : (E ^ 2).mat =
      U * Matrix.diagonal (fun e => ((E.H.eigenvalues e ^ 2 : ℝ) : ℂ)) * Uᴴ := by
    rw [HermitianMat.mat_pow, sq]
    calc E.mat * E.mat
        = (U * Matrix.diagonal (fun e => (E.H.eigenvalues e : ℂ)) * Uᴴ) *
          (U * Matrix.diagonal (fun e => (E.H.eigenvalues e : ℂ)) * Uᴴ) :=
            congrArg₂ (· * ·) hE_eq hE_eq
      _ = U * Matrix.diagonal (fun e => (E.H.eigenvalues e : ℂ)) * (Uᴴ * U) *
          Matrix.diagonal (fun e => (E.H.eigenvalues e : ℂ)) * Uᴴ := by
            simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun e => (E.H.eigenvalues e : ℂ)) *
          Matrix.diagonal (fun e => (E.H.eigenvalues e : ℂ))) * Uᴴ := by
            rw [hU'U, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun e => ((E.H.eigenvalues e ^ 2 : ℝ) : ℂ)) * Uᴴ := by
            rw [Matrix.diagonal_mul_diagonal]
            exact congrArg (fun M => U * M * Uᴴ) (congrArg Matrix.diagonal (funext fun e => by push_cast; ring))
  have hdiff : (E - E ^ 2).mat =
      U * Matrix.diagonal (fun e => ((E.H.eigenvalues e - E.H.eigenvalues e ^ 2 : ℝ) : ℂ)) * Uᴴ := by
    rw [HermitianMat.mat_sub]
    calc E.mat - (E ^ 2).mat
        = U * Matrix.diagonal (fun e => (E.H.eigenvalues e : ℂ)) * Uᴴ -
          U * Matrix.diagonal (fun e => ((E.H.eigenvalues e ^ 2 : ℝ) : ℂ)) * Uᴴ :=
            congrArg₂ (· - ·) hE_eq hE2_eq
      _ = U * Matrix.diagonal (fun e => ((E.H.eigenvalues e - E.H.eigenvalues e ^ 2 : ℝ) : ℂ)) * Uᴴ := by
            rw [← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
            exact congrArg (fun M => U * M * Uᴴ) (congrArg Matrix.diagonal (funext fun e => by push_cast; ring))
  rw [hdiff]
  have hdiag : (Matrix.diagonal (fun e => ((E.H.eigenvalues e - E.H.eigenvalues e ^ 2 : ℝ) : ℂ))).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro e
    have h0 : 0 ≤ E.H.eigenvalues e := (HermitianMat.zero_le_iff.mp hE0).eigenvalues_nonneg e
    have h1 : E.H.eigenvalues e ≤ 1 := HermitianMat.le_smul_one_imp_eigenvalues_le E 1 (by simpa using hE1) e
    have hsub : 0 ≤ E.H.eigenvalues e - E.H.eigenvalues e ^ 2 := by nlinarith
    exact_mod_cast hsub
  exact hdiag.mul_mul_conjTranspose_same U

open scoped Matrix.Norms.L2Operator in
/-- Halved effects `R_i = E_i / 2`, `D_i = E_i / 4` satisfy all operator hypotheses of Theorem A.1
    (completely state-independent!). -/
theorem effect_half_op_bounds {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (E : Fin M → HermitianMat d ℂ) (hE0 : ∀ i, 0 ≤ E i) (hE1 : ∀ i, E i ≤ 1) :
    let R : Fin M → HermitianMat d ℂ := fun i => (1 / 2 : ℝ) • E i
    let D : Fin M → HermitianMat d ℂ := fun i => (1 / 4 : ℝ) • E i
    ∀ i, 0 ≤ R i ∧ R i ≤ (1 / 2 : ℝ) • (1 : HermitianMat d ℂ) ∧ ‖(R i).mat‖ ≤ 1 / 2 ∧ R i ^ 2 ≤ D i := by
  intro R D i
  have hR0 : 0 ≤ R i := by
    dsimp only [R]; rw [HermitianMat.zero_le_iff, HermitianMat.mat_smul]
    exact (HermitianMat.zero_le_iff.mp (hE0 i)).smul (by norm_num)
  have hR1 : R i ≤ (1 / 2 : ℝ) • (1 : HermitianMat d ℂ) := by
    dsimp only [R]; rw [HermitianMat.le_iff]
    have : ((1 / 2 : ℝ) • (1 : HermitianMat d ℂ) - (1 / 2 : ℝ) • E i).mat =
        (1 / 2 : ℝ) • (1 - E i).mat := by
      rw [HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.mat_smul,
        HermitianMat.mat_sub, ← smul_sub]
    rw [this]
    exact (HermitianMat.le_iff.mp (hE1 i)).smul (by norm_num)
  have hRlo : (-((1 / 2 : ℝ))) • (1 : HermitianMat d ℂ) ≤ R i := by
    have hneg : (-((1 / 2 : ℝ))) • (1 : HermitianMat d ℂ) ≤ 0 := by
      rw [HermitianMat.le_iff]
      have : ((0 : HermitianMat d ℂ) - (-((1 / 2 : ℝ))) • (1 : HermitianMat d ℂ)).mat =
          (1 / 2 : ℝ) • (1 : Matrix d d ℂ) := by
        simp [HermitianMat.mat_smul, neg_smul]
      rw [this]
      exact Matrix.PosSemidef.one.smul (by norm_num)
    exact hneg.trans hR0
  have hRnorm : ‖(R i).mat‖ ≤ 1 / 2 :=
    hermitian_l2_opNorm_le_of_bounds (R i) (by norm_num) hRlo hR1
  have hR2 : R i ^ 2 ≤ D i := by
    have hsq := effect_sq_le_self (E i) (hE0 i) (hE1 i)
    rw [HermitianMat.le_iff]
    have : (D i - R i ^ 2).mat = (1 / 4 : ℝ) • (E i - E i ^ 2).mat := by
      dsimp only [D, R]
      rw [HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.mat_pow, sq,
        HermitianMat.mat_smul, HermitianMat.mat_sub, HermitianMat.mat_pow, sq,
        rsmul_mat_eq, rsmul_mat_eq, rsmul_mat_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have hq : ((1 / 2 : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ) = ((1 / 4 : ℝ) : ℂ) := by norm_num
      rw [hq, ← smul_sub]
    rw [this]
    exact (HermitianMat.le_iff.mp hsq).smul (by norm_num)
  exact ⟨hR0, hR1, hRnorm, hR2⟩

open scoped Matrix.Norms.L2Operator in
/-- Halved effects `R_i = E_i / 2`, `D_i = E_i / 4` satisfy all operator hypotheses of Theorem A.1
    and have both variance budgets bounded by `(1 / 4) * ∑_i Tr(ω E_i)` (`sec_general_st.tex:101-106`). -/
theorem effect_half_bounds {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (E : Fin M → HermitianMat d ℂ) (hE0 : ∀ i, 0 ≤ E i) (hE1 : ∀ i, E i ≤ 1) (ω : MState d) :
    let R : Fin M → HermitianMat d ℂ := fun i => (1 / 2 : ℝ) • E i
    let D : Fin M → HermitianMat d ℂ := fun i => (1 / 4 : ℝ) • E i
    (∀ i, 0 ≤ R i ∧ R i ≤ (1 / 2 : ℝ) • (1 : HermitianMat d ℂ) ∧ ‖(R i).mat‖ ≤ 1 / 2 ∧ R i ^ 2 ≤ D i) ∧
    (opVarSum R ω ≤ (1 / 4 : ℝ) * ∑ i : Fin M, ω.exp_val (E i)) ∧
    (testVarSum R D ω ≤ (1 / 4 : ℝ) * ∑ i : Fin M, ω.exp_val (E i)) ∧
    (∑ i : Fin M, ω.exp_val (D i) = (1 / 4 : ℝ) * ∑ i : Fin M, ω.exp_val (E i)) ∧
    (∑ i : Fin M, ω.exp_val (R i) = (1 / 2 : ℝ) * ∑ i : Fin M, ω.exp_val (E i)) := by
  intro R D
  have hop := effect_half_op_bounds E hE0 hE1
  have hsumD : ∑ i : Fin M, ω.exp_val (D i) = (1 / 4 : ℝ) * ∑ i : Fin M, ω.exp_val (E i) := by
    simp only [D, ω.exp_val_smul, Finset.mul_sum]
  have hsumR : ∑ i : Fin M, ω.exp_val (R i) = (1 / 2 : ℝ) * ∑ i : Fin M, ω.exp_val (E i) := by
    simp only [R, ω.exp_val_smul, Finset.mul_sum]
  have htest_le : testVarSum R D ω ≤ (1 / 4 : ℝ) * ∑ i : Fin M, ω.exp_val (E i) := by
    rw [← hsumD]
    refine Finset.sum_le_sum fun i _ => ?_
    nlinarith [sq_nonneg (ω.exp_val (R i))]
  have hop_le : opVarSum R ω ≤ (1 / 4 : ℝ) * ∑ i : Fin M, ω.exp_val (E i) := by
    refine le_trans ?_ htest_le
    refine Finset.sum_le_sum fun i _ => ?_
    have hle := ω.exp_val_le_exp_val (hop i).2.2.2
    linarith
  exact ⟨hop, hop_le, htest_le, hsumD, hsumR⟩

/-- Step count `T = 10 + ⌈3 log_2 X⌉`, identical to `WUP.WeakMeasurement.keepSteps`. -/
abbrev keepStepsSpec (X : ℝ) : ℕ := keepSteps X

/-- Counter cutoff `⌈64 * 4096 * b_*^2⌉ + 16 T`, identical to `WUP.WeakMeasurement.keepCounterCutoff`. -/
abbrev keepCounterCutoffSpec (T : ℕ) (b_star : ℝ) : ℕ := keepCounterCutoff T b_star

lemma keepStepsSpec_bounds {X : ℝ} (hX2 : 2 ≤ X) :
    13 ≤ keepStepsSpec X ∧ (keepStepsSpec X : ℝ) ≤ 11 + 3 * Real.logb 2 X :=
  ⟨(keepSteps_bounds hX2).1, (keepSteps_bounds hX2).2.1⟩

/-- Concrete physical replay channel: finite convex mixture of single-copy weak-measurement
    replay channels (`slotReplayState` — with `slotIdx = 0` recovering `replayState`, matching
    `WUP.FeedbackInfo.freshEngineReplayState` and `WUP.WeakMeasurement.multiSlotReplay` with 0 glue). -/
structure FreshReplayChannel (d : Type) [Fintype d] [DecidableEq d] where
  m_mix : ℕ
  weights : ProbDistribution (Fin m_mix)
  m_rep : ℕ
  F_op : Fin m_mix → HermitianMat d ℂ
  R_op : Fin m_rep → HermitianMat d ℂ
  u_step : Fin m_mix → ℝ
  slotIdx : Fin m_mix → ℕ := fun _ => 0

/-- Apply a concrete `FreshReplayChannel` to any input state `ω : MState d`. -/
def FreshReplayChannel.apply {d : Type} [Fintype d] [DecidableEq d]
    (ch : FreshReplayChannel d) (ω : MState d) : MState d :=
  mixMState ch.weights fun j =>
    slotReplayState (ch.F_op j) ch.R_op (ch.u_step j) ω (ch.slotIdx j)

/-- **Zero-oracle state-independent protocol for Theorem A.1 Fresh (1-probe, `app_measurement.tex:38-56`):**
    ONE concrete single-copy `AdaptiveBatchProtocol d (Fin M → ℝ) 1` depending ONLY on `(R, D, X, η, γ)`
    (NEVER on `ω`), with actual `transcriptCopies ≤ C_fresh (γ η)⁻¹² log³ X`, estimates given by
    `transcriptOut`, and transcript-indexed physical `FreshReplayChannel` satisfying the drift and
    tail guarantees simultaneously for ALL `ω : MState d`! -/
structure FreshL2EngineProtocol {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (R D : Fin M → HermitianMat d ℂ) (X η γ C_fresh : ℝ) where
  proto : AdaptiveBatchProtocol d (Fin M → ℝ) 1
  hcopies : ∀ tr : AdaptiveBatchProtocol.Transcript proto,
    (AdaptiveBatchProtocol.transcriptCopies tr : ℝ) ≤ C_fresh * (γ * η)⁻¹ ^ 2 * (paperLog X) ^ 3
  replay : AdaptiveBatchProtocol.Transcript proto → FreshReplayChannel d
  hdrift : ∀ ω : MState d,
    probExpect (AdaptiveBatchProtocol.transcriptLaw proto (AdaptiveBatchProtocol.iidSupply ω))
      (fun tr => ∑ i : Fin M, (((replay tr).apply ω).exp_val (R i) - ω.exp_val (R i)) ^ 2) ≤
      η * (testVarSum R D ω - minTestVar R D + γ * (∑ i : Fin M, ω.exp_val (D i) + (M : ℝ) / X))
  htail : ∀ (ω : MState d) (i : Fin M),
    probEvent (AdaptiveBatchProtocol.transcriptLaw proto (AdaptiveBatchProtocol.iidSupply ω))
      (fun tr => Real.sqrt η / 32 < |AdaptiveBatchProtocol.transcriptOut tr i - ((replay tr).apply ω).exp_val (R i)|) ≤
      1 / X

/-- **Zero-oracle polymorphic interface for Theorem A.1 Fresh (`thm_l2_engine_fresh_single_probe`).**
    Notice `run` takes NO input state `ω`! -/
structure FreshL2EngineSpec where
  C_fresh : ℝ
  hC_fresh : 1 ≤ C_fresh
  run : ∀ {M : ℕ} {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]
    (_hM : 1 ≤ M) (R D : Fin M → HermitianMat d ℂ)
    (_hR_norm : ∀ i, open scoped Matrix.Norms.L2Operator in ‖(R i).mat‖ ≤ 1 / 2)
    (_hD_ge : ∀ i, R i ^ 2 ≤ D i)
    {X η γ : ℝ}
    (_hXM : (M : ℝ) ≤ X) (_hX2 : 2 ≤ X)
    (_hη0 : 0 < η) (_hη1 : η ≤ 1) (_hγ0 : 0 < γ) (_hγ1 : γ ≤ 1),
    FreshL2EngineProtocol R D X η γ C_fresh

/-- **Zero-oracle state-independent protocol for Proposition C.2 + CountSketch on filtered tests
    (`app_space.tex:52-76`):**
    ONE concrete `AdaptiveBatchProtocol (Fin K → QubitVec n) (Fin M → ℝ) 1` depending ONLY on
    `(R', D', W, q, X)` (NEVER on `ω`), with actual `transcriptCopies ≤ C_hash q² (g + 1)³` and
    transcript-indexed physical `FreshReplayChannel` satisfying the MSE and tail bounds for ALL `ω`! -/
structure HashedFeedbackRateProtocol {n K M : ℕ}
    (R' : Fin M → HermitianMat (Fin K → QubitVec n) ℂ)
    (W : ℝ) (q X : ℕ) (C_hash C_star : ℝ) where
  g_turns : ℕ := Nat.clog 2 (X ^ 2)
  hg_turns : g_turns = Nat.clog 2 (X ^ 2) := by rfl
  r_rot : ℕ
  hr_rot : (r_rot : ℝ) ≤ C_star * (q : ℝ) * ((g_turns : ℝ) + 1)
  u_star : ℝ
  hu_pos : 0 < u_star
  hu_cold : (2 ≤ M ∧ u_star ≤ 1) ∨ u_star ^ 2 ≤ (2 : ℝ) ^ (-(10 : ℤ))
  hu_inv_bound : 1 / u_star ≤ C_star * (q : ℝ) * ((g_turns : ℝ) + 1)
  k_bins : ℕ := 2 ^ Nat.clog 2 (n * K + Nat.ceil (Real.logb 2 (1 / u_star)))
  hk_bins : k_bins = 2 ^ Nat.clog 2 (n * K + Nat.ceil (Real.logb 2 (1 / u_star))) := by rfl
  proto : AdaptiveBatchProtocol (Fin K → QubitVec n) (Fin M → ℝ) 1
  hbatches : ∀ tr : AdaptiveBatchProtocol.Transcript proto,
    (AdaptiveBatchProtocol.transcriptCopies tr : ℝ) ≤ C_hash * (q : ℝ) ^ 2 * ((g_turns : ℝ) + 1) ^ 3
  replay : AdaptiveBatchProtocol.Transcript proto → FreshReplayChannel (Fin K → QubitVec n)
  hmse : ∀ ω : MState (Fin K → QubitVec n),
    probExpect (AdaptiveBatchProtocol.transcriptLaw proto (AdaptiveBatchProtocol.iidSupply ω))
      (fun tr => ∑ i : Fin M, (((replay tr).apply ω).exp_val (R' i) - ω.exp_val (R' i)) ^ 2) ≤
      (2 : ℝ) ^ (-(20 : ℤ)) * W / (q : ℝ)
  htail : ∀ (ω : MState (Fin K → QubitVec n)) (i : Fin M),
    probEvent (AdaptiveBatchProtocol.transcriptLaw proto (AdaptiveBatchProtocol.iidSupply ω))
      (fun tr => (1 / 32 : ℝ) < |AdaptiveBatchProtocol.transcriptOut tr i - ((replay tr).apply ω).exp_val (R' i)|) ≤
      1 / (X : ℝ)

/-- **Zero-oracle polymorphic interface for Proposition C.2 + CountSketch on filtered tests.**
    Notice `run` takes NO input state `ω`! -/
structure HashedFeedbackRateSpec where
  C_hash : ℝ
  C_star : ℝ
  hC_hash : 1 ≤ C_hash
  hC_star : 1 ≤ C_star
  run : ∀ {n K M q X : ℕ} {W : ℝ}
    (_hn : 1 ≤ n) (_hK : 1 ≤ K) (_hM : 1 ≤ M) (_hq : 2 ≤ q)
    (_hX : 2 ^ 12 * M ^ 3 ≤ X) (_hW0 : 0 < W) (_hWM : W ≤ (M : ℝ))
    (R' D' : Fin M → HermitianMat (Fin K → QubitVec n) ℂ)
    (_hR0 : ∀ i, 0 ≤ R' i)
    (_hR1 : ∀ i, R' i ≤ (1 / 2 : ℝ) • (1 : HermitianMat (Fin K → QubitVec n) ℂ))
    (_hD_def : ∀ i, D' i = (1 / 2 : ℝ) • R' i)
    (_hD_sum : ∑ i : Fin M, D' i ≤ (W / 4) • (1 : HermitianMat (Fin K → QubitVec n) ℂ)),
    HashedFeedbackRateProtocol R' W q X C_hash C_star

end EngineInterfaces

/-! ## Section 2: `mistake_contraction_step` (`eq:mistake-contract`, `sec_general_st.tex:100-115`) -/

section MistakeContraction

/-- Finite sign vector `s ∈ {±1}^M` encoded on `Fin M → Bool` (`true ↦ +1`, `false ↦ -1`). -/
abbrev PeelingSigns (M : ℕ) := Fin M → Bool

/-- Decode `PeelingSigns M` into real signs `±1`. -/
def signsToReal {M : ℕ} (σ : PeelingSigns M) : Fin M → ℝ :=
  fun i => if σ i then 1 else -1

lemma signsToReal_pm1 {M : ℕ} (σ : PeelingSigns M) (i : Fin M) :
    signsToReal σ i = 1 ∨ signsToReal σ i = -1 := by
  unfold signsToReal; cases σ i <;> simp

/-- Boolean sign update matching `stageNextSign`: flip bit `i` iff `h_hat i > 1/4`. -/
def nextPeelingSigns {M : ℕ} (σ : PeelingSigns M) (h_hat : Fin M → ℝ) : PeelingSigns M :=
  fun i => if (1 / 4 : ℝ) < h_hat i then !(σ i) else σ i

lemma signsToReal_nextPeelingSigns {M : ℕ} (σ : PeelingSigns M) (h_hat : Fin M → ℝ) :
    signsToReal (nextPeelingSigns σ h_hat) = stageNextSign (signsToReal σ) h_hat := by
  funext i
  unfold signsToReal nextPeelingSigns stageNextSign
  by_cases h : (1 / 4 : ℝ) < h_hat i
  · simp only [h, ↓reduceIte]; cases σ i <;> simp
  · simp only [h, ↓reduceIte]

/-- Concrete seeded retained-batch stage protocol updating peeling signs `σ ↦ nextPeelingSigns σ est`
    using certified `WUP.WeakMeasurement.RetainedBatch.thm_keep`. -/
def keepSeedStageProto {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (h B T N : ℕ) (R : Fin M → HermitianMat d ℂ) (b_star : ℝ)
    (σ : PeelingSigns M) : (Fin T → ℝ) → AdaptiveBatchProtocol d (PeelingSigns M) (B * h) :=
  fun u => protoMapOut (nextPeelingSigns σ) (keepSeedProto h B T N R b_star u)

lemma keepSeedStageProto_copies_real_le {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (h B T N : ℕ) (R : Fin M → HermitianMat d ℂ) (b_star : ℝ)
    (σ : PeelingSigns M) (u : Fin T → ℝ)
    (tr : AdaptiveBatchProtocol.Transcript (keepSeedStageProto h B T N R b_star σ u)) :
    (AdaptiveBatchProtocol.transcriptCopies tr : ℝ) ≤ (B : ℝ) * (h : ℝ) :=
  transcriptCopies_protoMapOut_real_le (nextPeelingSigns σ) (keepSeedProto h B T N R b_star u)
    (keepSeedProto_copies_real_le h B T N R b_star u) tr

lemma keepSeedStageProto_meas {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (h B T N : ℕ) (R : Fin M → HermitianMat d ℂ) (b_star : ℝ)
    (σ : PeelingSigns M) (ω : MState d) (σ' : PeelingSigns M) :
    Measurable (fun u : Fin T → ℝ =>
      (AdaptiveBatchProtocol.protocolLaw (keepSeedStageProto h B T N R b_star σ u) ω σ' : ℝ)) := by
  classical
  let Rbar : Fin M → HermitianMat (Fin h → d) ℂ := fun i => avgRegisterOp h (R i)
  obtain ⟨hm_beta, hm_some, hm_none, hm_prob⟩ :=
    measurable_keep_protocol_pieces (B := B) (N := N) Rbar b_star (productMState ω h)
  have hmeas_est : ∀ (j : Fin T) (m : Fin M → Fin (N + 1)) (i : Fin M),
      Measurable (fun u : Fin T → ℝ => keepEstVal (keepBetaRaw T u j.succ) m 0 i) := fun j m i => by
    unfold keepEstVal clip01
    have hclip : Continuous (fun x : ℝ => max (0 : ℝ) (min 1 x)) :=
      continuous_const.max (continuous_const.min continuous_id)
    exact (hclip.measurable.comp (measurable_const.div (hm_beta j.succ))).sub measurable_const
  have hm_eq_sign : ∀ (j : Fin T) (m : Fin M → Fin (N + 1)),
      MeasurableSet {u : Fin T → ℝ |
        nextPeelingSigns σ (keepEstVal (keepBetaRaw T u j.succ) m 0) = σ'} := by
    intro j m
    have hset : {u : Fin T → ℝ |
        nextPeelingSigns σ (keepEstVal (keepBetaRaw T u j.succ) m 0) = σ'} =
        ⋂ i : Fin M, {u : Fin T → ℝ |
          nextPeelingSigns σ (keepEstVal (keepBetaRaw T u j.succ) m 0) i = σ' i} := by
      ext u; simp [funext_iff]
    rw [hset]
    refine MeasurableSet.iInter fun i => ?_
    by_cases hflip : σ' i = !(σ i)
    · have hci : {u : Fin T → ℝ |
          nextPeelingSigns σ (keepEstVal (keepBetaRaw T u j.succ) m 0) i = σ' i} =
          {u : Fin T → ℝ | (1 / 4 : ℝ) < keepEstVal (keepBetaRaw T u j.succ) m 0 i} := by
        ext u
        simp only [Set.mem_ofPred_eq, nextPeelingSigns, hflip]
        by_cases hlt : (1 / 4 : ℝ) < keepEstVal (keepBetaRaw T u j.succ) m 0 i
        · simp only [hlt, ↓reduceIte]
        · simp only [hlt, ↓reduceIte, iff_false]
          cases σ i <;> decide
      rw [hci]
      exact measurableSet_lt measurable_const (hmeas_est j m i)
    · have hsame : σ' i = σ i := by cases h1 : σ i <;> cases h2 : σ' i <;> simp_all
      have hci : {u : Fin T → ℝ |
          nextPeelingSigns σ (keepEstVal (keepBetaRaw T u j.succ) m 0) i = σ' i} =
          {u : Fin T → ℝ | keepEstVal (keepBetaRaw T u j.succ) m 0 i ≤ (1 / 4 : ℝ)} := by
        ext u
        simp only [Set.mem_ofPred_eq, nextPeelingSigns, hsame]
        by_cases hlt : (1 / 4 : ℝ) < keepEstVal (keepBetaRaw T u j.succ) m 0 i
        · simp only [hlt, ↓reduceIte, not_le.mpr hlt, iff_false]
          cases σ i <;> decide
        · simp only [hlt, ↓reduceIte, true_iff]; exact le_of_not_gt hlt
      rw [hci]
      exact measurableSet_le (hmeas_est j m i) measurable_const
  have hfun : (fun u : Fin T → ℝ =>
      (AdaptiveBatchProtocol.protocolLaw (keepSeedStageProto h B T N R b_star σ u) ω σ' : ℝ)) =
      fun u =>
        (∑ j : Fin T, if keepCrossing T b_star u = some j then
          ∑ m : Fin M → Fin (N + 1),
            if nextPeelingSigns σ (keepEstVal (keepBetaRaw T u j.succ) m 0) = σ' then
              ((keepCountPOVM (B := B) (d_reg := Fin h → d) j).measure
                (mstateConj (keepPrefixUnitary B Rbar (N := N) b_star u T le_rfl)
                  (keepPrefixUnitary_unitary B Rbar (N := N) b_star u T le_rfl)
                  ((productMState (productMState ω h) B) ⊗ᴹ MState.pure (keepCounterKet0 T M N))) m : ℝ)
            else 0
        else 0) +
        (if keepCrossing T b_star u = none then
          (if nextPeelingSigns σ (fun _ => 0) = σ' then (1 : ℝ) else 0)
        else 0) := by
    funext u
    have hpt : (AdaptiveBatchProtocol.protocolLaw (keepSeedStageProto h B T N R b_star σ u) ω σ' : ℝ) =
        probExpect (AdaptiveBatchProtocol.transcriptLaw (keepSeedProto h B T N R b_star u)
            (AdaptiveBatchProtocol.iidSupply ω))
          (fun tr => if nextPeelingSigns σ (AdaptiveBatchProtocol.transcriptOut tr) = σ' then (1 : ℝ) else 0) := by
      have h1 : (AdaptiveBatchProtocol.protocolLaw (keepSeedStageProto h B T N R b_star σ u) ω σ' : ℝ) =
          probExpect (AdaptiveBatchProtocol.transcriptLaw (keepSeedStageProto h B T N R b_star σ u)
              (AdaptiveBatchProtocol.iidSupply ω))
            (fun tr => if AdaptiveBatchProtocol.transcriptOut tr = σ' then (1 : ℝ) else 0) := by
        unfold AdaptiveBatchProtocol.protocolLaw AdaptiveBatchProtocol.outputLaw probMap probExpect
        change ∑ tr ∈ Finset.univ.filter (fun tr => AdaptiveBatchProtocol.transcriptOut tr = σ'),
          (AdaptiveBatchProtocol.transcriptLaw _ _ tr : ℝ) = _
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun _ _ => by split_ifs with h <;> simp [h]
      rw [h1]
      exact probExpect_transcriptLaw_protoMapOut (nextPeelingSigns σ)
        (keepSeedProto h B T N R b_star u) (AdaptiveBatchProtocol.iidSupply ω)
        (fun s => if s = σ' then (1 : ℝ) else 0)
    rw [hpt, keepSeedProto_exp_eq (f := fun v => if nextPeelingSigns σ v = σ' then (1 : ℝ) else 0)]
    dsimp only [Rbar]
    cases hc : keepCrossing T b_star u with
    | none => simp
    | some j₀ =>
        dsimp only
        rw [show (if some j₀ = none then (if nextPeelingSigns σ (fun _ => 0) = σ' then (1 : ℝ) else 0) else 0) = 0
            from ite_eq_right (by simp), add_zero, Finset.sum_eq_single j₀]
        · simp only [↓reduceIte]
          refine Finset.sum_congr rfl fun m _ => by split_ifs <;> simp
        · intro j _ hj; exact ite_eq_right fun hEq => hj (Option.some.inj hEq).symm
        · simp
  rw [hfun]
  refine (Finset.measurable_sum _ fun j _ => ?_).add
    (Measurable.ite hm_none measurable_const measurable_const)
  refine Measurable.ite (hm_some j) ?_ measurable_const
  exact Finset.measurable_sum _ fun m _ =>
    Measurable.ite (hm_eq_sign j m) (hm_prob j m) measurable_const

/-- Exact binary acceptance indicator `1{s_i (z_y - p_i) > k Δ}` for stage `k` (`app_general_circuits.tex:116`). -/
def stageAccTable {M D : ℕ} (z : Fin D → ℝ) (p : Fin M → ℝ) (Δ : ℝ)
    (k : ℕ) (σ : PeelingSigns M) : Fin M → Fin D → ℕ :=
  fun i y => if (k : ℝ) * Δ < signsToReal σ i * (z y - p i) then 1 else 0

lemma stageAccTable_le_one {M D : ℕ} (z : Fin D → ℝ) (p : Fin M → ℝ) (Δ : ℝ)
    (k : ℕ) (σ : PeelingSigns M) (i : Fin M) (y : Fin D) :
    stageAccTable z p Δ k σ i y ≤ 2 ^ 0 := by
  unfold stageAccTable; split_ifs <;> norm_num

/-- Bridge: the expectation `Tr(ω E_i)` of `compiledEffect (b := 0)` with `stageAccTable`
    equals `stageAlarmProb` of the sampler's Born-rule readout distribution. -/
theorem compiledEffect_exp_val_eq_stageAlarmProb {M D : ℕ} {W d : Type}
    [Fintype W] [DecidableEq W] [Zero W] [NeZero D] [Fintype d] [DecidableEq d]
    (V : Fin M → Matrix ((W × Fin D) × d) ((W × Fin D) × d) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup ((W × Fin D) × d) ℂ)
    (ω : MState d) (z : Fin D → ℝ) (p : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns M)
    (i : Fin M) :
    ω.exp_val (compiledEffect (b := 0) V hV (stageAccTable z p Δ k σ) i) =
      stageAlarmProb (fun j => (samplerPOVM (V j) (hV j)).measure ω) z p Δ k (signsToReal σ) i := by
  unfold compiledEffect stageAlarmProb probEvent stageAccTable
  rw [exp_val_sum_herm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [ω.exp_val_smul]
  have hm : ((samplerPOVM (V i) (hV i)).measure ω y : ℝ) =
      ω.exp_val ((samplerPOVM (V i) (hV i)).mats y) := by
    change ⟪(samplerPOVM (V i) (hV i)).mats y, ω.M⟫ = ⟪ω.M, (samplerPOVM (V i) (hV i)).mats y⟫
    exact real_inner_comm _ _
  rw [hm]
  split_ifs <;> simp

/-- **Mistake contraction step (`eq:mistake-contract`, `sec_general_st.tex:100-115`) — Fresh 1-probe engine:**
    For a state-independent `FreshL2EngineProtocol` at `η = 1 / (64 q)`, `γ = 1` on `R_i = E_i / 2`,
    `D_i = E_i / 4`, proves `E N_err ≤ Φ_k / (2 q) + 64 M / X` and `E Φ_{k+1} ≤ Φ_k / q + 66 M / X`
    for ANY `ρ : MState d`! -/
theorem mistake_contraction_step_fresh {M L q X K : ℕ} {w C_fresh : ℝ} {d Y : Type}
    [Fintype d] [DecidableEq d] [Nonempty d] [Fintype Y] [DecidableEq Y]
    (hM : 1 ≤ M) (hw0 : 0 < w) (hw2 : w ≤ 2) (hq : 2 ≤ q)
    (hX : 256 ≤ X) (hXM : M ≤ X)
    (hK_bound : 256 * Real.logb 2 (q : ℝ) ≤ (K : ℝ) * (w / (4 * ((L : ℝ) + 1))) ^ 2)
    (ρ : MState d) (O : Fin M → HermitianMat d ℂ)
    (hO : open scoped Matrix.Norms.L2Operator in ∀ i, ‖(O i).mat‖ ≤ 1)
    (p_read : Fin M → ProbDistribution Y) (z : Y → ℝ)
    (hcouple : ∀ i : Fin M,
      ∃ π : ProbDistribution (Y × (Fin K → d)),
        probMap Prod.fst π = p_read i ∧
        probMap Prod.snd π = probProdPi (fun _ : Fin K => spectralLaw (O i) ρ) ∧
        probEvent π (fun q => 1 / (2 * Real.sqrt (K : ℝ)) <
            |z q.1 - copyAvgEig K (O i) q.2|) ≤ 1 / (X : ℝ))
    (p : Fin M → ℝ) (k : ℕ) (σ : PeelingSigns M)
    (E : Fin M → HermitianMat (Fin K → d) ℂ)
    (hE0 : ∀ i, 0 ≤ E i) (hE1 : ∀ i, E i ≤ 1)
    (hE_exp : ∀ i, (ρ ⊗ᴹ^ K).exp_val (E i) =
      stageAlarmProb p_read z p (w / (4 * ((L : ℝ) + 1))) k (signsToReal σ) i)
    (eng : FreshL2EngineProtocol (fun i => (1 / 2 : ℝ) • E i) (fun i => (1 / 4 : ℝ) • E i)
      (X : ℝ) (1 / (64 * (q : ℝ))) 1 C_fresh) :
    let Δ : ℝ := w / (4 * ((L : ℝ) + 1))
    let Φ_k : ℝ := stagePotential p_read z p Δ k (signsToReal σ)
    let α : Fin M → ℝ := stageAlarmProb p_read z p Δ k (signsToReal σ)
    let trLaw := AdaptiveBatchProtocol.transcriptLaw eng.proto (AdaptiveBatchProtocol.iidSupply (ρ ⊗ᴹ^ K))
    probExpect trLaw (fun tr =>
      ((Finset.univ.filter (fun i : Fin M =>
        (7 / 32 : ℝ) ≤ |AdaptiveBatchProtocol.transcriptOut tr i - α i / 2|)).card : ℝ)) ≤
        Φ_k / (2 * (q : ℝ)) + 64 * (M : ℝ) / (X : ℝ) ∧
    probExpect trLaw (fun tr =>
      stagePotential p_read z p Δ (k + 1)
        (signsToReal (nextPeelingSigns σ (AdaptiveBatchProtocol.transcriptOut tr)))) ≤
        Φ_k / (q : ℝ) + 66 * (M : ℝ) / (X : ℝ) := by
  intro Δ Φ_k α trLaw
  let ω := ρ ⊗ᴹ^ K
  let R : Fin M → HermitianMat (Fin K → d) ℂ := fun i => (1 / 2 : ℝ) • E i
  let D : Fin M → HermitianMat (Fin K → d) ℂ := fun i => (1 / 4 : ℝ) • E i
  let η : ℝ := 1 / (64 * (q : ℝ))
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have hη_pos : 0 < η := by positivity
  have hη_le1 : η ≤ 1 := by
    dsimp only [η]; rw [div_le_one (by positivity)]; linarith
  have hsqrt_le : Real.sqrt η / 32 ≤ 1 / 32 := by
    have h1 : Real.sqrt η ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hη_le1
    linarith
  have heff := effect_half_bounds E hE0 hE1 ω
  rcases heff with ⟨hop, _, htest_le, hsumD, _⟩
  have hmin_nn : 0 ≤ minTestVar R D := minTestVar_nonneg R D (fun i => (hop i).2.2.2)
  have hsumE_eq : ∑ i : Fin M, ω.exp_val (E i) = Φ_k := by
    unfold Φ_k stagePotential; exact Finset.sum_congr rfl fun i _ => hE_exp i
  have hb_eq : ∀ i, ω.exp_val (R i) = α i / 2 := by
    intro i; dsimp only [R]; rw [ω.exp_val_smul, hE_exp i]; ring
  have hpt : ∀ tr : AdaptiveBatchProtocol.Transcript eng.proto,
      ((Finset.univ.filter (fun i : Fin M =>
        (7 / 32 : ℝ) ≤ |AdaptiveBatchProtocol.transcriptOut tr i - α i / 2|)).card : ℝ) ≤
        (∑ i : Fin M, if (1 / 32 : ℝ) <
            |AdaptiveBatchProtocol.transcriptOut tr i - ((eng.replay tr).apply ω).exp_val (R i)|
          then (1 : ℝ) else 0) +
        64 * ∑ i : Fin M, (((eng.replay tr).apply ω).exp_val (R i) - ω.exp_val (R i)) ^ 2 := by
    intro tr
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases herr : (7 / 32 : ℝ) ≤ |AdaptiveBatchProtocol.transcriptOut tr i - α i / 2|
    · simp only [herr, ↓reduceIte, Nat.cast_one]
      by_cases hread : (1 / 32 : ℝ) <
          |AdaptiveBatchProtocol.transcriptOut tr i - ((eng.replay tr).apply ω).exp_val (R i)|
      · simp only [hread, ↓reduceIte]
        have hsq : 0 ≤ 64 * (((eng.replay tr).apply ω).exp_val (R i) - ω.exp_val (R i)) ^ 2 := by positivity
        linarith
      · simp only [hread, ↓reduceIte, zero_add]
        push Not at hread
        have htri : |AdaptiveBatchProtocol.transcriptOut tr i - α i / 2| ≤
            |AdaptiveBatchProtocol.transcriptOut tr i - ((eng.replay tr).apply ω).exp_val (R i)| +
            |((eng.replay tr).apply ω).exp_val (R i) - ω.exp_val (R i)| := by
          rw [hb_eq i]
          simpa [sub_add_sub_cancel] using abs_add_le
            (AdaptiveBatchProtocol.transcriptOut tr i - ((eng.replay tr).apply ω).exp_val (R i))
            (((eng.replay tr).apply ω).exp_val (R i) - α i / 2)
        have hdiff : (3 / 16 : ℝ) ≤ |((eng.replay tr).apply ω).exp_val (R i) - ω.exp_val (R i)| := by
          linarith
        have hsq : (9 / 256 : ℝ) ≤ (((eng.replay tr).apply ω).exp_val (R i) - ω.exp_val (R i)) ^ 2 := by
          have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3 / 16) hdiff 2
          rw [sq_abs] at this; norm_num at this; exact this
        linarith
    · simp only [herr, ↓reduceIte, Nat.cast_zero]
      have h1 : (0 : ℝ) ≤ if (1 / 32 : ℝ) <
          |AdaptiveBatchProtocol.transcriptOut tr i - ((eng.replay tr).apply ω).exp_val (R i)|
          then 1 else 0 := by split_ifs <;> norm_num
      have h2 : 0 ≤ 64 * (((eng.replay tr).apply ω).exp_val (R i) - ω.exp_val (R i)) ^ 2 := by positivity
      linarith
  have hNerr_le :
      probExpect trLaw (fun tr =>
        ((Finset.univ.filter (fun i : Fin M =>
          (7 / 32 : ℝ) ≤ |AdaptiveBatchProtocol.transcriptOut tr i - α i / 2|)).card : ℝ)) ≤
        Φ_k / (2 * (q : ℝ)) + 64 * (M : ℝ) / (X : ℝ) := by
    have h1 := probExpect_mono trLaw hpt
    rw [probExpect_add, probExpect_smul] at h1
    have hread_sum : probExpect trLaw (fun tr =>
        ∑ i : Fin M, if (1 / 32 : ℝ) <
          |AdaptiveBatchProtocol.transcriptOut tr i - ((eng.replay tr).apply ω).exp_val (R i)|
          then (1 : ℝ) else 0) ≤ (M : ℝ) / (X : ℝ) := by
      have hswap : probExpect trLaw (fun tr =>
          ∑ i : Fin M, if (1 / 32 : ℝ) <
            |AdaptiveBatchProtocol.transcriptOut tr i - ((eng.replay tr).apply ω).exp_val (R i)|
            then (1 : ℝ) else 0) =
          ∑ i : Fin M, probEvent trLaw (fun tr =>
            (1 / 32 : ℝ) < |AdaptiveBatchProtocol.transcriptOut tr i - ((eng.replay tr).apply ω).exp_val (R i)|) := by
        unfold probExpect
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [probEvent_eq_expect]; rfl
      rw [hswap]
      calc ∑ i : Fin M, probEvent trLaw (fun tr =>
              (1 / 32 : ℝ) < |AdaptiveBatchProtocol.transcriptOut tr i - ((eng.replay tr).apply ω).exp_val (R i)|)
          ≤ ∑ i : Fin M, probEvent trLaw (fun tr =>
              Real.sqrt η / 32 < |AdaptiveBatchProtocol.transcriptOut tr i - ((eng.replay tr).apply ω).exp_val (R i)|) :=
            Finset.sum_le_sum fun i _ => probEvent_mono _ fun tr htr => lt_of_le_of_lt hsqrt_le htr
        _ ≤ ∑ _i : Fin M, (1 / (X : ℝ)) := Finset.sum_le_sum fun i _ => eng.htail ω i
        _ = (M : ℝ) / (X : ℝ) := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_eq_mul_inv]
    have hdrift_bd :
        probExpect trLaw (fun tr => ∑ i : Fin M, (((eng.replay tr).apply ω).exp_val (R i) - ω.exp_val (R i)) ^ 2) ≤
        η * (Φ_k / 2 + (M : ℝ) / (X : ℝ)) := by
      refine (eng.hdrift ω).trans ?_
      rw [one_mul, hsumD, hsumE_eq]
      rw [hsumE_eq] at htest_le
      refine mul_le_mul_of_nonneg_left ?_ hη_pos.le
      linarith
    have h64_drift :
        64 * probExpect trLaw (fun tr =>
          ∑ i : Fin M, (((eng.replay tr).apply ω).exp_val (R i) - ω.exp_val (R i)) ^ 2) ≤
        Φ_k / (2 * (q : ℝ)) + (M : ℝ) / (X : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hdrift_bd (by norm_num : (0 : ℝ) ≤ 64)
      have hrhs : 64 * (η * (Φ_k / 2 + (M : ℝ) / (X : ℝ))) =
          Φ_k / (2 * (q : ℝ)) + ((M : ℝ) / (X : ℝ)) / (q : ℝ) := by
        dsimp only [η]; field_simp [hq_pos.ne', hX_pos.ne']
      have hdivq : ((M : ℝ) / (X : ℝ)) / (q : ℝ) ≤ (M : ℝ) / (X : ℝ) :=
        div_le_self (by positivity) (by linarith)
      linarith
    have hMX_nn : 0 ≤ (M : ℝ) / (X : ℝ) := by positivity
    have h64MX : (M : ℝ) / (X : ℝ) + (M : ℝ) / (X : ℝ) ≤ 64 * (M : ℝ) / (X : ℝ) := by
      have : 64 * (M : ℝ) / (X : ℝ) = 64 * ((M : ℝ) / (X : ℝ)) := by ring
      linarith
    linarith
  refine ⟨hNerr_le, ?_⟩
  have hstage := (lem_interval_stage_quantum hw0 hw2 hq hX hK_bound ρ O hO p_read z hcouple p).2
  have hpt_phi : ∀ tr : AdaptiveBatchProtocol.Transcript eng.proto,
      stagePotential p_read z p Δ (k + 1)
        (signsToReal (nextPeelingSigns σ (AdaptiveBatchProtocol.transcriptOut tr))) ≤
        Φ_k / (2 * (q : ℝ)) +
        ((Finset.univ.filter (fun i : Fin M =>
          (7 / 32 : ℝ) ≤ |AdaptiveBatchProtocol.transcriptOut tr i - α i / 2|)).card : ℝ) +
        2 * (M : ℝ) / (X : ℝ) := by
    intro tr
    rw [signsToReal_nextPeelingSigns]
    exact hstage k (signsToReal σ) (AdaptiveBatchProtocol.transcriptOut tr) (signsToReal_pm1 σ)
  have hexp_phi := probExpect_mono trLaw hpt_phi
  rw [probExpect_add, probExpect_add, probExpect_const, probExpect_const] at hexp_phi
  have hhalf : Φ_k / (2 * (q : ℝ)) + Φ_k / (2 * (q : ℝ)) = Φ_k / (q : ℝ) := by ring
  have h66 : 64 * (M : ℝ) / (X : ℝ) + 2 * (M : ℝ) / (X : ℝ) = 66 * (M : ℝ) / (X : ℝ) := by ring
  linarith

/-- **Mistake contraction step (`eq:mistake-contract`, `sec_general_st.tex:100-115`) — Retained positive-test
    engine directly from certified `WUP.WeakMeasurement.RetainedBatch.thm_keep` Part (d)!**
    ZERO external `RetainedL2EngineSpec` needed: directly runs `keepSeedStageProto` with
    `T = keepSteps X`, `h = ⌈20 T / η⌉`, `B = ⌈1 + 65536 T⌉` (`η = 1 / (64 q)`), proving
    `E Φ_{k+1} ≤ Φ_k / q + 66 M / X` under `avgOutputLaw` for ANY `ρ : MState d`! -/
theorem mistake_contraction_step_retained {M L q X K : ℕ} {w : ℝ} {d Y : Type}
    [Fintype d] [DecidableEq d] [Nonempty d] [Fintype Y] [DecidableEq Y]
    (hM : 1 ≤ M) (hw0 : 0 < w) (hw2 : w ≤ 2) (hq : 2 ≤ q)
    (hX : 256 ≤ X) (hXM : M ≤ X)
    (hK_bound : 256 * Real.logb 2 (q : ℝ) ≤ (K : ℝ) * (w / (4 * ((L : ℝ) + 1))) ^ 2)
    (ρ : MState d) (O : Fin M → HermitianMat d ℂ)
    (hO : open scoped Matrix.Norms.L2Operator in ∀ i, ‖(O i).mat‖ ≤ 1)
    (p_read : Fin M → ProbDistribution Y) (z : Y → ℝ)
    (hcouple : ∀ i : Fin M,
      ∃ π : ProbDistribution (Y × (Fin K → d)),
        probMap Prod.fst π = p_read i ∧
        probMap Prod.snd π = probProdPi (fun _ : Fin K => spectralLaw (O i) ρ) ∧
        probEvent π (fun q => 1 / (2 * Real.sqrt (K : ℝ)) <
            |z q.1 - copyAvgEig K (O i) q.2|) ≤ 1 / (X : ℝ))
    (p : Fin M → ℝ) (k : ℕ) (σ : PeelingSigns M)
    (E : Fin M → HermitianMat (Fin K → d) ℂ)
    (hE0 : ∀ i, 0 ≤ E i) (hE1 : ∀ i, E i ≤ 1)
    (hE_exp : ∀ i, (ρ ⊗ᴹ^ K).exp_val (E i) =
      stageAlarmProb p_read z p (w / (4 * ((L : ℝ) + 1))) k (signsToReal σ) i) :
    let Δ : ℝ := w / (4 * ((L : ℝ) + 1))
    let Φ_k : ℝ := stagePotential p_read z p Δ k (signsToReal σ)
    let η : ℝ := 1 / (64 * (q : ℝ))
    let T : ℕ := keepSteps (X : ℝ)
    let h_avg : ℕ := Nat.ceil (20 * (T : ℝ) / η)
    let B_blk : ℕ := Nat.ceil (1 + 65536 * (T : ℝ))
    let b_star : ℝ := min (4 * Real.sqrt 4096 / η) (2 * Real.sqrt 4096 * (M : ℝ) * (X : ℝ))
    let N_cnt : ℕ := keepCounterCutoff T b_star
    let R : Fin M → HermitianMat (Fin K → d) ℂ := fun i => (1 / 2 : ℝ) • E i
    let stageP := keepSeedStageProto h_avg B_blk T N_cnt R b_star σ
    probExpect (avgOutputLaw stageP (keepSeedStageProto_meas h_avg B_blk T N_cnt R b_star σ) (ρ ⊗ᴹ^ K))
      (fun σ' => stagePotential p_read z p Δ (k + 1) (signsToReal σ')) ≤
        Φ_k / (q : ℝ) + 66 * (M : ℝ) / (X : ℝ) := by
  intro Δ Φ_k η T h_avg B_blk b_star N_cnt R stageP
  let ω := ρ ⊗ᴹ^ K
  let D_op : Fin M → HermitianMat (Fin K → d) ℂ := fun i => (1 / 4 : ℝ) • E i
  let α : Fin M → ℝ := stageAlarmProb p_read z p Δ k (signsToReal σ)
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hX2 : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 2 ≤ X by omega)
  have hXM_R : (M : ℝ) ≤ (X : ℝ) := by exact_mod_cast hXM
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hη_pos : 0 < η := by positivity
  have hη_le1 : η ≤ 1 := by dsimp only [η]; rw [div_le_one (by positivity)]; linarith
  have hT13 : 13 ≤ T := (keepSteps_bounds hX2).1
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hh_lo : 20 * (T : ℝ) / η ≤ (h_avg : ℝ) := Nat.le_ceil _
  have hh_ge1 : 1 ≤ h_avg := by
    have h1 : (1 : ℝ) ≤ (h_avg : ℝ) := by
      have : (20 : ℝ) ≤ 20 * (T : ℝ) / η := by
        rw [le_div_iff₀ hη_pos]; nlinarith [show (13 : ℝ) ≤ (T : ℝ) by exact_mod_cast hT13]
      linarith
    exact_mod_cast h1
  have hB_lo : 1 + 16 * (4096 : ℝ) * (T : ℝ) / 1 ≤ (B_blk : ℝ) := by
    rw [div_one]; norm_num; exact Nat.le_ceil _
  have hB_hi : (B_blk : ℝ) ≤ 2 + 16 * (4096 : ℝ) * (T : ℝ) / 1 := by
    rw [div_one]
    have hlt := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 1 + 65536 * (T : ℝ))
    linarith
  have heff := effect_half_bounds E hE0 hE1 ω
  rcases heff with ⟨hop, hop_le, _, _, hsumR⟩
  have hsumE_eq : ∑ i : Fin M, ω.exp_val (E i) = Φ_k := by
    unfold Φ_k stagePotential; exact Finset.sum_congr rfl fun i _ => hE_exp i
  have hΦ_nn : 0 ≤ Φ_k := Finset.sum_nonneg fun i _ => probEvent_nonneg (p_read i) _
  have hb_eq : ∀ i, ω.exp_val (R i) = α i / 2 := by
    intro i; dsimp only [R]; rw [ω.exp_val_smul, hE_exp i]; ring
  -- Certified `thm_keep` Part (d) bound on `retainedBatchRisk`!
  have hkeep := (thm_keep hM hh_ge1 R D_op (fun i => (hop i).2.2.1) (fun i => (hop i).2.2.2) ω
    hXM_R hX2 hη_pos hη_le1 zero_lt_one le_rfl hB_lo hB_hi).2.2.2.2.2.2.2.2.2
    (fun i => (hop i).1) rfl hh_lo
  -- Pointwise contraction for every seed `u : Fin T → ℝ`
  have hstage := (lem_interval_stage_quantum hw0 hw2 hq hX hK_bound ρ O hO p_read z hcouple p).2
  have hpt_u : ∀ u : Fin T → ℝ,
      probExpect (AdaptiveBatchProtocol.protocolLaw (stageP u) ω)
        (fun σ' => stagePotential p_read z p Δ (k + 1) (signsToReal σ')) ≤
      Φ_k / (2 * (q : ℝ)) +
        64 * keepCondRisk B_blk (fun i => avgRegisterOp h_avg (R i)) (N := N_cnt) (productMState ω h_avg) b_star 0 u +
        2 * (M : ℝ) / (X : ℝ) := by
    intro u
    have hrew_law : probExpect (AdaptiveBatchProtocol.protocolLaw (stageP u) ω)
          (fun σ' => stagePotential p_read z p Δ (k + 1) (signsToReal σ')) =
        probExpect (AdaptiveBatchProtocol.transcriptLaw (keepSeedProto h_avg B_blk T N_cnt R b_star u)
            (AdaptiveBatchProtocol.iidSupply ω))
          (fun tr => stagePotential p_read z p Δ (k + 1)
            (signsToReal (nextPeelingSigns σ (AdaptiveBatchProtocol.transcriptOut tr)))) := by
      unfold AdaptiveBatchProtocol.protocolLaw AdaptiveBatchProtocol.outputLaw stageP keepSeedStageProto
      rw [probExpect_map]
      exact probExpect_transcriptLaw_protoMapOut (nextPeelingSigns σ)
        (keepSeedProto h_avg B_blk T N_cnt R b_star u) (AdaptiveBatchProtocol.iidSupply ω)
        (fun σ' => stagePotential p_read z p Δ (k + 1) (signsToReal σ'))
    rw [hrew_law]
    have hpt_tr : ∀ tr : AdaptiveBatchProtocol.Transcript (keepSeedProto h_avg B_blk T N_cnt R b_star u),
        stagePotential p_read z p Δ (k + 1)
          (signsToReal (nextPeelingSigns σ (AdaptiveBatchProtocol.transcriptOut tr))) ≤
        Φ_k / (2 * (q : ℝ)) +
          64 * (∑ i : Fin M, (AdaptiveBatchProtocol.transcriptOut tr i - ω.exp_val (R i)) ^ 2) +
          2 * (M : ℝ) / (X : ℝ) := by
      intro tr
      have h1 : stagePotential p_read z p Δ (k + 1)
          (signsToReal (nextPeelingSigns σ (AdaptiveBatchProtocol.transcriptOut tr))) ≤
          Φ_k / (2 * (q : ℝ)) +
          ((Finset.univ.filter (fun i : Fin M =>
            (7 / 32 : ℝ) ≤ |AdaptiveBatchProtocol.transcriptOut tr i - α i / 2|)).card : ℝ) +
          2 * (M : ℝ) / (X : ℝ) := by
        rw [signsToReal_nextPeelingSigns]
        exact hstage k (signsToReal σ) (AdaptiveBatchProtocol.transcriptOut tr) (signsToReal_pm1 σ)
      have h2 : ((Finset.univ.filter (fun i : Fin M =>
            (7 / 32 : ℝ) ≤ |AdaptiveBatchProtocol.transcriptOut tr i - α i / 2|)).card : ℝ) ≤
          64 * ∑ i : Fin M, (AdaptiveBatchProtocol.transcriptOut tr i - ω.exp_val (R i)) ^ 2 := by
        rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases herr : (7 / 32 : ℝ) ≤ |AdaptiveBatchProtocol.transcriptOut tr i - α i / 2|
        · simp only [herr, ↓reduceIte, Nat.cast_one]
          rw [hb_eq i]
          have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 7 / 32) herr 2
          rw [sq_abs] at hsq; norm_num at hsq; linarith
        · simp only [herr, ↓reduceIte, Nat.cast_zero]; positivity
      linarith
    have hexp := probExpect_mono
      (AdaptiveBatchProtocol.transcriptLaw (keepSeedProto h_avg B_blk T N_cnt R b_star u)
        (AdaptiveBatchProtocol.iidSupply ω)) hpt_tr
    rw [probExpect_add, probExpect_add, probExpect_smul, probExpect_const, probExpect_const,
      keepSeedProto_risk_eq hh_ge1] at hexp
    exact hexp
  -- Average over `u ∈ (0, 1]^T` via `avgBox_mono_Ioc`
  have hbox_lhs : BoxInt T (fun u =>
      probExpect (AdaptiveBatchProtocol.protocolLaw (stageP u) ω)
        (fun σ' => stagePotential p_read z p Δ (k + 1) (signsToReal σ'))) := by
    refine boxInt_finset_sum Finset.univ (fun σ' u =>
      (AdaptiveBatchProtocol.protocolLaw (stageP u) ω σ' : ℝ) *
        stagePotential p_read z p Δ (k + 1) (signsToReal σ')) fun σ' _ => ?_
    exact boxInt_congr_Ioc (boxInt_const_mul _ (boxInt_of_measurable_bounded
      (keepSeedStageProto_meas h_avg B_blk T N_cnt R b_star σ ω σ') zero_le_one fun u _ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (prob_nonneg _ _)]; exact prob_le_one _ _))
      fun u _ => mul_comm _ _
  have hbox_risk : BoxInt T (keepCondRisk B_blk (fun i => avgRegisterOp h_avg (R i)) (N := N_cnt)
      (productMState ω h_avg) b_star 0) :=
    boxInt_keepCondRisk _ _ _
  have hbox_rhs : BoxInt T (fun u =>
      Φ_k / (2 * (q : ℝ)) +
        64 * keepCondRisk B_blk (fun i => avgRegisterOp h_avg (R i)) (N := N_cnt) (productMState ω h_avg) b_star 0 u +
        2 * (M : ℝ) / (X : ℝ)) :=
    boxInt_add (boxInt_add (boxInt_const T _) (boxInt_const_mul 64 hbox_risk)) (boxInt_const T _)
  rw [probExpect_avgOutputLaw]
  have havg_le := avgBox_mono_Ioc hbox_lhs hbox_rhs (fun u _ => hpt_u u)
  rw [avgBox_add (boxInt_add (boxInt_const T _) (boxInt_const_mul 64 hbox_risk)) (boxInt_const T _),
    avgBox_add (boxInt_const T _) (boxInt_const_mul 64 hbox_risk),
    avgBox_const, avgBox_const, avgBox_const_mul] at havg_le
  -- Substitute certified `thm_keep` Part (d): `avgBox T (keepCondRisk ...) = retainedBatchRisk ...`
  have hrisk_bd : retainedBatchRisk (T := T) (N := N_cnt) B_blk (fun i => avgRegisterOp h_avg (R i))
      (productMState ω h_avg) b_star 0 ≤ η * Φ_k / 4 + 1 / (X : ℝ) := by
    refine hkeep.trans ?_
    change (η / 2) * opVarSum R ω + (η / 4) * (∑ i : Fin M, ω.exp_val (R i)) + 1 / (X : ℝ) ≤ _
    rw [hsumE_eq] at hop_le hsumR
    rw [hsumR]
    have h1 : (η / 2) * opVarSum R ω ≤ (η / 2) * ((1 / 4 : ℝ) * Φ_k) :=
      mul_le_mul_of_nonneg_left hop_le (by positivity)
    linarith
  have h64 : 64 * (η * Φ_k / 4 + 1 / (X : ℝ)) = Φ_k / (4 * (q : ℝ)) + 64 / (X : ℝ) := by
    dsimp only [η]; field_simp [hq_pos.ne', hX_pos.ne']
  have hq_cmp : Φ_k / (4 * (q : ℝ)) ≤ Φ_k / (2 * (q : ℝ)) :=
    div_le_div_of_nonneg_left hΦ_nn (by positivity) (by linarith)
  have hM_cmp : 64 / (X : ℝ) ≤ 64 * (M : ℝ) / (X : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) hX_pos.le
  have hhalf : Φ_k / (2 * (q : ℝ)) + Φ_k / (2 * (q : ℝ)) = Φ_k / (q : ℝ) := by ring
  have h66 : 64 * (M : ℝ) / (X : ℝ) + 2 * (M : ℝ) / (X : ℝ) = 66 * (M : ℝ) / (X : ℝ) := by ring
  change avgBox T (fun u => probExpect (AdaptiveBatchProtocol.protocolLaw (stageP u) ω) _) ≤ _
  unfold retainedBatchRisk at hrisk_bd
  linarith [mul_le_mul_of_nonneg_left hrisk_bd (by norm_num : (0 : ℝ) ≤ 64)]

/-- **Combined Mistake Contraction Step (`eq:mistake-contract`, `sec_general_st.tex:100-115`):**
    Establishes `E Φ_{k+1} ≤ Φ_k / q + 66 M / X` for BOTH the fresh 1-probe engine
    (`FreshL2EngineSpec`, state-independent `AdaptiveBatchProtocol`) and the retained positive-test
    engine (directly from certified `thm_keep` Part (d), ZERO `RetainedL2EngineSpec`!) on compiled
    effects `E_i = compiledEffect (b := 0) V hV (stageAccTable ...) i`. -/
theorem mistake_contraction_step {M L q X K D : ℕ} {w : ℝ} {W d : Type}
    [Fintype W] [DecidableEq W] [Zero W] [NeZero D]
    [Fintype d] [DecidableEq d] [Nonempty d]
    (hM : 1 ≤ M) (hw0 : 0 < w) (hw2 : w ≤ 2) (hq : 2 ≤ q)
    (hX : 256 ≤ X) (hXM : M ≤ X)
    (hK_bound : 256 * Real.logb 2 (q : ℝ) ≤ (K : ℝ) * (w / (4 * ((L : ℝ) + 1))) ^ 2)
    (O : Fin M → HermitianMat d ℂ)
    (hO : open scoped Matrix.Norms.L2Operator in ∀ i, ‖(O i).mat‖ ≤ 1)
    (V : Fin M → Matrix ((W × Fin D) × (Fin K → d)) ((W × Fin D) × (Fin K → d)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup ((W × Fin D) × (Fin K → d)) ℂ)
    (z : Fin D → ℝ)
    (hcouple : ∀ (ρ : MState d) (i : Fin M),
      ∃ π : ProbDistribution (Fin D × (Fin K → d)),
        probMap Prod.fst π = (samplerPOVM (V i) (hV i)).measure (ρ ⊗ᴹ^ K) ∧
        probMap Prod.snd π = probProdPi (fun _ : Fin K => spectralLaw (O i) ρ) ∧
        probEvent π (fun q => 1 / (2 * Real.sqrt (K : ℝ)) <
            |z q.1 - copyAvgEig K (O i) q.2|) ≤ 1 / (X : ℝ))
    (p : Fin M → ℝ) (k : ℕ) (σ : PeelingSigns M)
    (fresh : FreshL2EngineSpec) :
    let Δ : ℝ := w / (4 * ((L : ℝ) + 1))
    let E : Fin M → HermitianMat (Fin K → d) ℂ :=
      fun i => compiledEffect (b := 0) V hV (stageAccTable z p Δ k σ) i
    let engF := fresh.run hM (fun i => (1 / 2 : ℝ) • E i) (fun i => (1 / 4 : ℝ) • E i)
      (fun i => (effect_half_op_bounds E
        (fun j => (compiledEffect_bounds V hV _ (stageAccTable_le_one z p Δ k σ) j).1)
        (fun j => (compiledEffect_bounds V hV _ (stageAccTable_le_one z p Δ k σ) j).2) i).2.2.1)
      (fun i => (effect_half_op_bounds E
        (fun j => (compiledEffect_bounds V hV _ (stageAccTable_le_one z p Δ k σ) j).1)
        (fun j => (compiledEffect_bounds V hV _ (stageAccTable_le_one z p Δ k σ) j).2) i).2.2.2)
      (X := (X : ℝ)) (η := 1 / (64 * (q : ℝ))) (γ := 1)
      (by exact_mod_cast hXM) (by exact_mod_cast (show 2 ≤ X by omega))
      (by have : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega); positivity)
      (by have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
          rw [div_le_one (by linarith)]; linarith)
      zero_lt_one le_rfl
    let η : ℝ := 1 / (64 * (q : ℝ))
    let T : ℕ := keepSteps (X : ℝ)
    let h_avg : ℕ := Nat.ceil (20 * (T : ℝ) / η)
    let B_blk : ℕ := Nat.ceil (1 + 65536 * (T : ℝ))
    let b_star : ℝ := min (4 * Real.sqrt 4096 / η) (2 * Real.sqrt 4096 * (M : ℝ) * (X : ℝ))
    let N_cnt : ℕ := keepCounterCutoff T b_star
    let stageR := keepSeedStageProto h_avg B_blk T N_cnt (fun i => (1 / 2 : ℝ) • E i) b_star σ
    ∀ ρ : MState d,
      let p_read : Fin M → ProbDistribution (Fin D) := fun i => (samplerPOVM (V i) (hV i)).measure (ρ ⊗ᴹ^ K)
      let Φ_k : ℝ := stagePotential p_read z p Δ k (signsToReal σ)
      probExpect (AdaptiveBatchProtocol.protocolLaw (protoMapOut (nextPeelingSigns σ) engF.proto) (ρ ⊗ᴹ^ K))
        (fun σ' => stagePotential p_read z p Δ (k + 1) (signsToReal σ')) ≤
          Φ_k / (q : ℝ) + 66 * (M : ℝ) / (X : ℝ) ∧
      probExpect (avgOutputLaw stageR (keepSeedStageProto_meas h_avg B_blk T N_cnt
          (fun i => (1 / 2 : ℝ) • E i) b_star σ) (ρ ⊗ᴹ^ K))
        (fun σ' => stagePotential p_read z p Δ (k + 1) (signsToReal σ')) ≤
          Φ_k / (q : ℝ) + 66 * (M : ℝ) / (X : ℝ) := by
  intro Δ E engF η T h_avg B_blk b_star N_cnt stageR ρ p_read Φ_k
  have hE0 : ∀ i, 0 ≤ E i := fun i =>
    (compiledEffect_bounds V hV _ (stageAccTable_le_one z p Δ k σ) i).1
  have hE1 : ∀ i, E i ≤ 1 := fun i =>
    (compiledEffect_bounds V hV _ (stageAccTable_le_one z p Δ k σ) i).2
  have hE_exp : ∀ i, (ρ ⊗ᴹ^ K).exp_val (E i) = stageAlarmProb p_read z p Δ k (signsToReal σ) i :=
    fun i => compiledEffect_exp_val_eq_stageAlarmProb V hV (ρ ⊗ᴹ^ K) z p Δ k σ i
  constructor
  · unfold AdaptiveBatchProtocol.protocolLaw AdaptiveBatchProtocol.outputLaw
    rw [probExpect_map, probExpect_transcriptLaw_protoMapOut
      (h := fun s => stagePotential p_read z p Δ (k + 1) (signsToReal s))]
    exact (mistake_contraction_step_fresh hM hw0 hw2 hq hX hXM hK_bound ρ O hO p_read z
      (hcouple ρ) p k σ E hE0 hE1 hE_exp engF).2
  · exact mistake_contraction_step_retained hM hw0 hw2 hq hX hXM hK_bound ρ O hO p_read z
      (hcouple ρ) p k σ E hE0 hE1 hE_exp

end MistakeContraction

/-! ## Section 3: Proposition H.3 — Single-Pass Interval Peeling (`prop:single-pass-peeling` / `cor:keep`) -/

section SinglePassPeeling

/-- Geometric sum bound `∑_{t < L} (1 / q)^t ≤ 2` for `q ≥ 2`. -/
private lemma inv_pow_geom_sum_le_two {q : ℝ} (hq : 2 ≤ q) (L : ℕ) :
    ∑ t ∈ Finset.range L, (q⁻¹) ^ t ≤ 2 := by
  have hle : ∑ t ∈ Finset.range L, (q⁻¹) ^ t ≤ ∑ t ∈ Finset.range L, ((1 / 2 : ℝ)) ^ t := by
    refine Finset.sum_le_sum fun t _ => pow_le_pow_left₀ (by positivity) ?_ t
    rw [one_div]; exact inv_anti₀ (by norm_num) hq
  refine hle.trans ?_
  rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
  have hpow : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ L := by positivity
  have heq : ((1 / 2 : ℝ) ^ L - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ L := by ring
  linarith

/-- Telescoping potential contraction over `L` stages of a finite Markov chain:
    if `Φ 0 s₀ ≤ M` and `E[Φ_{k+1} | s] ≤ Φ_k(s) / q + c`, then `E[Φ_L] ≤ M / q^L + 2 c`. -/
theorem peeling_potential_telescope {α : Type*} [Fintype α] [DecidableEq α]
    (s₀ : α) (L : ℕ) (K : Fin L → α → ProbDistribution α)
    (Φ : ℕ → α → ℝ) {M q c : ℝ} (hq : 2 ≤ q) (hc : 0 ≤ c)
    (hinit : Φ 0 s₀ ≤ M)
    (hstep : ∀ (k : Fin L) (s : α), probExpect (K k s) (Φ (k.val + 1)) ≤ Φ k.val s / q + c) :
    probExpect (markovChainLaw s₀ L K) (Φ L) ≤ M / q ^ L + 2 * c := by
  have hsharp : ∀ (n : ℕ) (Kn : Fin n → α → ProbDistribution α),
      (∀ (k : Fin n) (s : α), probExpect (Kn k s) (Φ (k.val + 1)) ≤ Φ k.val s / q + c) →
      probExpect (markovChainLaw s₀ n Kn) (Φ n) ≤ M / q ^ n + c * ∑ t ∈ Finset.range n, (q⁻¹) ^ t := by
    intro n
    induction n with
    | zero =>
        intro _ _
        simp only [markovChainLaw, pow_zero, div_one, Finset.range_zero, Finset.sum_empty,
          mul_zero, add_zero]
        have hconst : probExpect (ProbDistribution.constant s₀) (Φ 0) = Φ 0 s₀ := by
          unfold probExpect ProbDistribution.constant
          rw [Finset.sum_eq_single s₀]
          · simp
          · intro x _ hx; simp [Ne.symm hx]
          · simp
        linarith
    | succ n ih =>
        intro Kn hKn
        rw [probExpect_markovChainLaw_succ]
        have hq_pos : 0 < q := by linarith
        have h1 : probExpect (markovChainLaw s₀ n (fun k => Kn k.castSucc))
            (fun s => probExpect (Kn (Fin.last n) s) (Φ (n + 1))) ≤
            probExpect (markovChainLaw s₀ n (fun k => Kn k.castSucc))
              (fun s => Φ n s / q + c) :=
          probExpect_mono _ fun s => hKn (Fin.last n) s
        rw [probExpect_add, probExpect_const] at h1
        have hdiv : probExpect (markovChainLaw s₀ n (fun k => Kn k.castSucc)) (fun s => Φ n s / q) =
            q⁻¹ * probExpect (markovChainLaw s₀ n (fun k => Kn k.castSucc)) (Φ n) := by
          rw [← probExpect_smul]
          congr 1; funext s; ring
        rw [hdiv] at h1
        have hih := ih (fun k => Kn k.castSucc) (fun k s => hKn k.castSucc s)
        have hmul := mul_le_mul_of_nonneg_left hih (inv_nonneg.mpr hq_pos.le)
        have hsum_step : q⁻¹ * (c * ∑ t ∈ Finset.range n, (q⁻¹) ^ t) + c =
            c * ∑ t ∈ Finset.range (n + 1), (q⁻¹) ^ t := by
          rw [Finset.sum_range_succ']
          simp only [pow_zero, pow_succ', ← Finset.mul_sum]
          ring
        have hpow_step : q⁻¹ * (M / q ^ n) = M / q ^ (n + 1) := by
          rw [pow_succ]; field_simp [hq_pos.ne']
        linarith
  have h1 := hsharp L K hstep
  have h2 := mul_le_mul_of_nonneg_left (inv_pow_geom_sum_le_two hq L) hc
  linarith

/-- First-loss inductive union bound on `pathLaw`: if `Covered 0 Fin.elim0`,
    `Covered k h ∧ GoodStep k h y → Covered (k+1) (Fin.snoc h y)`, and
    `Covered k h → Pr_{K k h}[¬ GoodStep k h y] ≤ p_fail k`, then `Pr[¬ Covered m] ≤ ∑ p_fail`. -/
theorem probEvent_pathLaw_first_bad {α : Type*} [Fintype α] :
    ∀ (m : ℕ)
      (K : (k : Fin m) → (Fin k.val → α) → ProbDistribution α)
      (Covered : (k : ℕ) → (Fin k → α) → Prop)
      [∀ k, DecidablePred (Covered k)]
      (GoodStep : (k : Fin m) → (Fin k.val → α) → α → Prop)
      [∀ k h, DecidablePred (GoodStep k h)]
      (p_fail : Fin m → ℝ)
      (_hp_nn : ∀ k, 0 ≤ p_fail k)
      (_h0 : Covered 0 Fin.elim0)
      (_hstep_cov : ∀ (k : Fin m) (h : Fin k.val → α) (y : α),
        Covered k.val h → GoodStep k h y → Covered (k.val + 1) (Fin.snoc h y))
      (_hstep_prob : ∀ (k : Fin m) (h : Fin k.val → α),
        Covered k.val h → probEvent (K k h) (fun y => ¬ GoodStep k h y) ≤ p_fail k),
      probEvent (pathLaw m K) (fun x => ¬ Covered m x) ≤ ∑ k : Fin m, p_fail k
  | 0, _, Covered, _, _, _, _, _, h0, _, _ => by
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      rw [probEvent_eq_expect]
      unfold pathLaw probExpect ProbDistribution.constant
      rw [Finset.sum_eq_single (Fin.elim0 : Fin 0 → α)]
      · simp [h0]
      · intro x _ hx; exfalso; exact hx (funext fun i => Fin.elim0 i)
      · intro h; exact absurd (Finset.mem_univ _) h
  | m + 1, K, Covered, instDec, GoodStep, instGood, p_fail, hp_nn, h0, hstep_cov, hstep_prob => by
      rw [probEvent_eq_expect, probExpect_pathLaw_succ]
      have hinner : ∀ h : Fin m → α,
          probExpect (K (Fin.last m) h) (fun y => if ¬ Covered (m + 1) (Fin.snoc h y) then (1 : ℝ) else 0) ≤
            (if ¬ Covered m h then (1 : ℝ) else 0) + p_fail (Fin.last m) := by
        intro h
        by_cases hcov : Covered m h
        · simp only [hcov, not_true_eq_false, ↓reduceIte, zero_add]
          rw [← probEvent_eq_expect]
          refine (probEvent_mono _ fun y hy => ?_).trans (hstep_prob (Fin.last m) h hcov)
          intro hgood; exact hy (hstep_cov (Fin.last m) h y hcov hgood)
        · simp only [hcov, not_false_eq_true, ↓reduceIte]
          have hle1 : probExpect (K (Fin.last m) h)
              (fun y => if ¬ Covered (m + 1) (Fin.snoc h y) then (1 : ℝ) else 0) ≤ 1 := by
            rw [← probEvent_eq_expect]; exact probEvent_le_one _ _
          linarith [hp_nn (Fin.last m)]
      have h1 := probExpect_mono (pathLaw m (fun k => K k.castSucc)) hinner
      rw [probExpect_add, probExpect_const, ← probEvent_eq_expect] at h1
      have hih := probEvent_pathLaw_first_bad m (fun k => K k.castSucc) Covered
        (fun k => GoodStep k.castSucc) (fun k => p_fail k.castSucc)
        (fun k => hp_nn k.castSucc) h0 (fun k => hstep_cov k.castSucc)
        (fun k => hstep_prob k.castSucc)
      rw [Fin.sum_univ_castSucc]
      linarith

/-- Next interval midpoint after committing signs `s` at width `w`:
    drops the far quarter on side `s_i`, shrinking width `w` to `(3/4) w`. -/
def peelingNextMid {M : ℕ} (p s : Fin M → ℝ) (w : ℝ) : Fin M → ℝ :=
  fun i => p i - s i * (w / 8)

/-- If `|μ i - p i| ≤ w / 2` and `s i * (μ i - p i) ≤ w / 4`, then `peelingNextMid` covers `μ i`
    within `(3/4 * w) / 2`. -/
lemma peelingNextMid_covers {M : ℕ} {p s μ : Fin M → ℝ} {w : ℝ} (i : Fin M)
    (hs : s i = 1 ∨ s i = -1)
    (hcov : |μ i - p i| ≤ w / 2)
    (hkeep : ¬ (w / 4 < s i * (μ i - p i))) :
    |μ i - peelingNextMid p s w i| ≤ (3 / 4 * w) / 2 := by
  push Not at hkeep
  have habs := abs_le.mp hcov
  unfold peelingNextMid
  rcases hs with h1 | h1 <;> rw [h1] at hkeep ⊢ <;> rw [abs_le] <;> constructor <;> linarith

/-- Width at refinement level `j`: `w_j = 2 * (3/4)^j` (`sec_general_st.tex:130`). -/
def peelingWidth (j : ℕ) : ℝ := 2 * (3 / 4 : ℝ) ^ j

lemma exists_three_fourth_pow_le {ε : ℝ} (hε : 0 < ε) : ∃ J : ℕ, (3 / 4 : ℝ) ^ J ≤ ε := by
  obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (3 / 4 : ℝ) < 1)
  exact ⟨J, hJ.le⟩

/-- Number of refinement levels `J_lvl` such that `2 (3/4)^j > 2 ε` for `j < J_lvl` and
    `2 (3/4)^{J_lvl} ≤ 2 ε`. -/
def peelingLevels (ε : ℝ) : ℕ :=
  if h : 0 < ε then Nat.find (exists_three_fourth_pow_le h) else 0

lemma peelingLevels_spec {ε : ℝ} (hε : 0 < ε) :
    (3 / 4 : ℝ) ^ (peelingLevels ε) ≤ ε ∧ peelingWidth (peelingLevels ε) / 2 ≤ ε := by
  have hspec : (3 / 4 : ℝ) ^ (peelingLevels ε) ≤ ε := by
    unfold peelingLevels; simp only [hε, ↓reduceDIte]
    exact Nat.find_spec (exists_three_fourth_pow_le hε)
  refine ⟨hspec, ?_⟩
  unfold peelingWidth; linarith

lemma peelingLevels_width_bounds {ε : ℝ} (hε : 0 < ε) {j : ℕ} (hj : j < peelingLevels ε) :
    2 * ε < peelingWidth j ∧ 0 < peelingWidth j ∧ peelingWidth j ≤ 2 := by
  have hgt : ε < (3 / 4 : ℝ) ^ j := by
    unfold peelingLevels at hj; simp only [hε, ↓reduceDIte] at hj
    have hnot := Nat.find_min (exists_three_fourth_pow_le hε) hj
    linarith
  have hle1 : (3 / 4 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  unfold peelingWidth
  exact ⟨by linarith, by positivity, by linarith⟩

lemma peelingWidth_tail_lower {ε : ℝ} (hε : 0 < ε) {j : ℕ} (hj : j < peelingLevels ε) :
    2 * ε * (4 / 3 : ℝ) ^ (peelingLevels ε - 1 - j) < peelingWidth j := by
  set J := peelingLevels ε
  have hlast_lt : J - 1 < J := by omega
  have hlast := (peelingLevels_width_bounds hε hlast_lt).1
  have hpow : (3 / 4 : ℝ) ^ (J - 1) * (4 / 3 : ℝ) ^ (J - 1 - j) = (3 / 4 : ℝ) ^ j := by
    have hsplit : J - 1 = j + (J - 1 - j) := by omega
    calc (3 / 4 : ℝ) ^ (J - 1) * (4 / 3 : ℝ) ^ (J - 1 - j)
        = (3 / 4 : ℝ) ^ (j + (J - 1 - j)) * (4 / 3 : ℝ) ^ (J - 1 - j) := by rw [← hsplit]
      _ = (3 / 4 : ℝ) ^ j * ((3 / 4 : ℝ) * (4 / 3 : ℝ)) ^ (J - 1 - j) := by
          rw [pow_add, mul_assoc, ← mul_pow]
      _ = (3 / 4 : ℝ) ^ j := by norm_num
  have hmul := mul_lt_mul_of_pos_right hlast (by positivity : (0 : ℝ) < (4 / 3 : ℝ) ^ (J - 1 - j))
  unfold peelingWidth at hmul ⊢
  calc 2 * ε * (4 / 3 : ℝ) ^ (J - 1 - j)
      < 2 * (3 / 4 : ℝ) ^ (J - 1) * (4 / 3 : ℝ) ^ (J - 1 - j) := hmul
    _ = 2 * ((3 / 4 : ℝ) ^ (J - 1) * (4 / 3 : ℝ) ^ (J - 1 - j)) := by ring
    _ = 2 * (3 / 4 : ℝ) ^ j := by rw [hpow]

lemma peelingLevels_le_log {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (peelingLevels ε : ℝ) ≤ 3 * Real.logb 2 (1 / ε) + 1 := by
  set J := peelingLevels ε
  by_cases hJ0 : J = 0
  · rw [hJ0, Nat.cast_zero]
    have hlog : 0 ≤ Real.logb 2 (1 / ε) :=
      Real.logb_nonneg one_lt_two ((one_le_div hε0).mpr hε1)
    linarith
  · have hlast_lt : J - 1 < J := by omega
    have hlast := (peelingLevels_width_bounds hε0 hlast_lt).1
    unfold peelingWidth at hlast
    have hgt : ε < (3 / 4 : ℝ) ^ (J - 1) := by linarith
    have hinv : (4 / 3 : ℝ) ^ (J - 1) < 1 / ε := by
      have hpos : (0 : ℝ) < (3 / 4 : ℝ) ^ (J - 1) := by positivity
      have h1 : (1 : ℝ) / ((3 / 4 : ℝ) ^ (J - 1)) < 1 / ε :=
        one_div_lt_one_div_of_lt hε0 hgt
      have h2 : (4 / 3 : ℝ) ^ (J - 1) = 1 / ((3 / 4 : ℝ) ^ (J - 1)) := by
        rw [one_div, ← inv_pow]; norm_num
      linarith
    have h2pow : (2 : ℝ) ^ (J - 1) ≤ ((4 / 3 : ℝ) ^ (J - 1)) ^ 3 := by
      rw [← pow_mul, mul_comm (J - 1) 3, pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) (J - 1)
    have hcube : ((4 / 3 : ℝ) ^ (J - 1)) ^ 3 ≤ (1 / ε) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hinv.le 3
    have hlog_le : Real.logb 2 ((2 : ℝ) ^ (J - 1)) ≤ Real.logb 2 ((1 / ε) ^ 3) :=
      Real.logb_le_logb_of_le one_lt_two (by positivity) (h2pow.trans hcube)
    rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one, Real.logb_pow] at hlog_le
    have hJcast : (J : ℝ) = ((J - 1 : ℕ) : ℝ) + 1 := by
      have hsub : J = J - 1 + 1 := by omega
      calc (J : ℝ) = ((J - 1 + 1 : ℕ) : ℝ) := by exact_mod_cast hsub
        _ = ((J - 1 : ℕ) : ℝ) + 1 := by push_cast; rfl
    linarith

/-- Deterministic midpoint vector at level `j` given previous committed sign vectors `hist`. -/
def peelingMidAt {M : ℕ} : (j : ℕ) → (Fin j → PeelingSigns M) → (Fin M → ℝ)
  | 0, _ => fun _ => 0
  | j + 1, hist =>
      peelingNextMid (peelingMidAt j (fun t => hist t.castSucc))
        (signsToReal (hist (Fin.last j))) (peelingWidth j)

lemma peelingMidAt_snoc {M : ℕ} (j : ℕ) (hist : Fin j → PeelingSigns M) (σ : PeelingSigns M) :
    peelingMidAt (j + 1) (Fin.snoc hist σ) =
      peelingNextMid (peelingMidAt j hist) (signsToReal σ) (peelingWidth j) := by
  simp only [peelingMidAt, Fin.snoc_castSucc, Fin.snoc_last]

/-- Level parameters for Proposition H.3 (`sec_general_st.tex:131-142`):
    with `l` narrower levels left, `a = 12 + 3 ⌈log_2 M⌉ + l`, `X = 2^a`, `L = ⌈a / k_q⌉`. -/
def peelingAExp (M l : ℕ) : ℕ := 12 + 3 * Nat.clog 2 M + l

def peelingX (M l : ℕ) : ℕ := 2 ^ peelingAExp M l

def peelingStages (M k_q l : ℕ) : ℕ := (peelingAExp M l + k_q - 1) / k_q

def peelingDelta (M k_q j l : ℕ) : ℝ :=
  peelingWidth j / (4 * ((peelingStages M k_q l : ℝ) + 1))

def peelingKExp (M k_q j l : ℕ) : ℕ :=
  max 1 (Nat.clog 2 (Nat.ceil (256 * (k_q : ℝ) / (peelingDelta M k_q j l) ^ 2)))

def peelingK (M k_q j l : ℕ) : ℕ := 2 ^ peelingKExp M k_q j l

lemma peelingX_ge_bounds (M l : ℕ) :
    2 ^ 12 * M ^ 3 * 2 ^ l ≤ peelingX M l ∧ 256 ≤ peelingX M l ∧ M ≤ peelingX M l := by
  have hMle : M ≤ 2 ^ Nat.clog 2 M := Nat.le_pow_clog (by norm_num) M
  have hM3 : M ^ 3 ≤ 2 ^ (3 * Nat.clog 2 M) := by
    calc M ^ 3 ≤ (2 ^ Nat.clog 2 M) ^ 3 := Nat.pow_le_pow_left hMle 3
      _ = 2 ^ (3 * Nat.clog 2 M) := by rw [← pow_mul, mul_comm]
  have hXeq : peelingX M l = 2 ^ 12 * 2 ^ (3 * Nat.clog 2 M) * 2 ^ l := by
    unfold peelingX peelingAExp; rw [pow_add, pow_add]
  have hmain : 2 ^ 12 * M ^ 3 * 2 ^ l ≤ peelingX M l := by
    rw [hXeq]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hM3)
  have h256 : 256 ≤ peelingX M l := by
    rw [hXeq]
    have h1 : 1 ≤ 2 ^ (3 * Nat.clog 2 M) := Nat.one_le_pow _ _ (by norm_num)
    have h2 : 1 ≤ 2 ^ l := Nat.one_le_pow _ _ (by norm_num)
    have h3 : 2 ^ 12 * 1 * 1 ≤ 2 ^ 12 * 2 ^ (3 * Nat.clog 2 M) * 2 ^ l :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
    omega
  have hMleX : M ≤ peelingX M l := by
    by_cases hM0 : M = 0
    · omega
    · have hM_le_M3 : M ≤ M ^ 3 := by
        have h1 : 1 ≤ M := by omega
        calc M = M * 1 * 1 := by ring
          _ ≤ M * M * M := Nat.mul_le_mul (Nat.mul_le_mul_left M h1) h1
          _ = M ^ 3 := by ring
      have h2l : 1 ≤ 2 ^ l := Nat.one_le_pow _ _ (by norm_num)
      have h1 : M ≤ 2 ^ 12 * M ^ 3 * 2 ^ l := by
        calc M ≤ M ^ 3 := hM_le_M3
          _ = 1 * M ^ 3 * 1 := by ring
          _ ≤ 2 ^ 12 * M ^ 3 * 2 ^ l :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ (by norm_num)) h2l
      exact h1.trans hmain
  exact ⟨hmain, h256, hMleX⟩

lemma peelingStages_bounds {M k_q l : ℕ} (hkq : 1 ≤ k_q) (hkq_le : k_q ≤ peelingAExp M l) :
    1 ≤ peelingStages M k_q l ∧
    peelingX M l ≤ (2 ^ k_q) ^ (peelingStages M k_q l) ∧
    (peelingStages M k_q l : ℝ) ≤ 2 * (peelingAExp M l : ℝ) / (k_q : ℝ) ∧
    (peelingStages M k_q l : ℝ) + 1 ≤ 3 * (peelingAExp M l : ℝ) / (k_q : ℝ) := by
  set a := peelingAExp M l
  have ha_ge : 12 ≤ a := by dsimp only [a, peelingAExp]; omega
  have hL_ge1 : 1 ≤ peelingStages M k_q l := by
    unfold peelingStages
    have : k_q ≤ a + k_q - 1 := by omega
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hmul_ge : a ≤ k_q * peelingStages M k_q l := by
    unfold peelingStages
    have hdiv := Nat.div_add_mod (peelingAExp M l + k_q - 1) k_q
    have hmod := Nat.mod_lt (peelingAExp M l + k_q - 1) (by omega : 0 < k_q)
    dsimp only [a] at ha_ge ⊢
    omega
  have hX_le : peelingX M l ≤ (2 ^ k_q) ^ (peelingStages M k_q l) := by
    unfold peelingX; rw [← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) hmul_ge
  have hL_le_nat : peelingStages M k_q l * k_q ≤ a + k_q := by
    unfold peelingStages
    have hdm := Nat.div_mul_le_self (peelingAExp M l + k_q - 1) k_q
    dsimp only [a] at ha_ge ⊢
    omega
  have hk_pos : (0 : ℝ) < (k_q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_le_a : (k_q : ℝ) ≤ (a : ℝ) := by exact_mod_cast hkq_le
  have hL_le_R : (peelingStages M k_q l : ℝ) ≤ 2 * (a : ℝ) / (k_q : ℝ) := by
    rw [le_div_iff₀ hk_pos]
    have h1 : ((peelingStages M k_q l * k_q : ℕ) : ℝ) ≤ ((a + k_q : ℕ) : ℝ) := by exact_mod_cast hL_le_nat
    push_cast at h1; linarith
  have hL1_le_R : (peelingStages M k_q l : ℝ) + 1 ≤ 3 * (a : ℝ) / (k_q : ℝ) := by
    rw [le_div_iff₀ hk_pos]
    have h1 : (peelingStages M k_q l : ℝ) * (k_q : ℝ) ≤ 2 * (a : ℝ) := (le_div_iff₀ hk_pos).mp hL_le_R
    linarith
  exact ⟨hL_ge1, hX_le, hL_le_R, hL1_le_R⟩

lemma peelingK_bounds {M k_q j : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hj : j < peelingLevels ε) (hkq : 1 ≤ k_q)
    (hkq_le : k_q ≤ peelingAExp M (peelingLevels ε - 1 - j)) :
    let l := peelingLevels ε - 1 - j
    let q : ℕ := 2 ^ k_q
    1 ≤ peelingKExp M k_q j l ∧
    256 * Real.logb 2 (q : ℝ) ≤ (peelingK M k_q j l : ℝ) * (peelingDelta M k_q j l) ^ 2 ∧
    (peelingK M k_q j l : ℝ) ≤
      18504 * (peelingAExp M l : ℝ) ^ 2 * (9 / 16 : ℝ) ^ l / (ε ^ 2 * (k_q : ℝ)) := by
  intro l q
  have hkExp1 : 1 ≤ peelingKExp M k_q j l := le_max_left _ _
  have hw := peelingLevels_width_bounds hε0 hj
  have hΔ_pos : 0 < peelingDelta M k_q j l :=
    div_pos hw.2.1 (by positivity)
  have hlogq : Real.logb 2 (q : ℝ) = (k_q : ℝ) := by
    dsimp only [q]; push_cast
    rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
  set N_req : ℕ := Nat.ceil (256 * (k_q : ℝ) / (peelingDelta M k_q j l) ^ 2)
  have hK_ge_N : N_req ≤ peelingK M k_q j l := by
    unfold peelingK peelingKExp
    exact (Nat.le_pow_clog (by norm_num) N_req).trans (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))
  have hK_sat : 256 * Real.logb 2 (q : ℝ) ≤ (peelingK M k_q j l : ℝ) * (peelingDelta M k_q j l) ^ 2 := by
    rw [hlogq, ← div_le_iff₀ (sq_pos_of_pos hΔ_pos)]
    have hceil : 256 * (k_q : ℝ) / (peelingDelta M k_q j l) ^ 2 ≤ (N_req : ℝ) := Nat.le_ceil _
    have hcast : (N_req : ℝ) ≤ (peelingK M k_q j l : ℝ) := by exact_mod_cast hK_ge_N
    exact hceil.trans hcast
  -- Upper bound on `peelingK`: since `Δ ≤ 2/8 = 1/4`, `256 * k_q / Δ^2 ≥ 4096 ≥ 2`, so `K ≤ 2 * N_req`
  have hΔ_le : peelingDelta M k_q j l ≤ 1 / 4 := by
    unfold peelingDelta
    have hL1 : (2 : ℝ) ≤ (peelingStages M k_q l : ℝ) + 1 := by
      have := (peelingStages_bounds hkq hkq_le).1
      have : (1 : ℝ) ≤ (peelingStages M k_q l : ℝ) := by exact_mod_cast this
      linarith
    rw [div_le_iff₀ (by positivity)]
    linarith [hw.2.2]
  have hreq_ge2 : (2 : ℝ) ≤ 256 * (k_q : ℝ) / (peelingDelta M k_q j l) ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hΔ_pos)]
    have hΔsq : (peelingDelta M k_q j l) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 :=
      pow_le_pow_left₀ hΔ_pos.le hΔ_le 2
    have hkqR : (1 : ℝ) ≤ (k_q : ℝ) := by exact_mod_cast hkq
    nlinarith
  have hN_ge2 : 2 ≤ N_req := by
    have : (2 : ℝ) ≤ (N_req : ℝ) := hreq_ge2.trans (Nat.le_ceil _)
    exact_mod_cast this
  have hclog_ge1 : 1 ≤ Nat.clog 2 N_req := by
    by_contra h0
    have hz : Nat.clog 2 N_req = 0 := by omega
    have := Nat.le_pow_clog (by norm_num : 1 < 2) N_req
    rw [hz, pow_zero] at this; omega
  have hK_le_2N : (peelingK M k_q j l : ℝ) ≤ 2 * (N_req : ℝ) := by
    unfold peelingK peelingKExp
    rw [max_eq_right hclog_ge1]
    have hlt : 2 ^ (Nat.clog 2 N_req - 1) < N_req := by
      have hne : Nat.clog 2 N_req ≠ 0 := by omega
      exact (Nat.lt_clog_iff_pow_lt (by norm_num)).mp (by omega)
    have hpow : 2 ^ Nat.clog 2 N_req = 2 * 2 ^ (Nat.clog 2 N_req - 1) := by
      have : Nat.clog 2 N_req = (Nat.clog 2 N_req - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    have hnat : 2 ^ Nat.clog 2 N_req ≤ 2 * N_req := by omega
    exact_mod_cast hnat
  have hN_lt : (N_req : ℝ) ≤ 256 * (k_q : ℝ) / (peelingDelta M k_q j l) ^ 2 + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hK_le_514 : (peelingK M k_q j l : ℝ) ≤ 514 * (k_q : ℝ) / (peelingDelta M k_q j l) ^ 2 := by
    have h1le : (1 : ℝ) ≤ (k_q : ℝ) / (peelingDelta M k_q j l) ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hΔ_pos)]
      have hΔsq : (peelingDelta M k_q j l) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 :=
        pow_le_pow_left₀ hΔ_pos.le hΔ_le 2
      have hkqR : (1 : ℝ) ≤ (k_q : ℝ) := by exact_mod_cast hkq
      nlinarith
    have hrew : 514 * (k_q : ℝ) / (peelingDelta M k_q j l) ^ 2 =
        2 * (256 * (k_q : ℝ) / (peelingDelta M k_q j l) ^ 2) + 2 * ((k_q : ℝ) / (peelingDelta M k_q j l) ^ 2) := by ring
    linarith
  have htail := peelingWidth_tail_lower hε0 hj
  have hL1 := (peelingStages_bounds hkq hkq_le).2.2.2
  have hkq_pos : (0 : ℝ) < (k_q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hinv_Δsq : 1 / (peelingDelta M k_q j l) ^ 2 ≤
      36 * (peelingAExp M l : ℝ) ^ 2 * (9 / 16 : ℝ) ^ l / (ε ^ 2 * (k_q : ℝ) ^ 2) := by
    unfold peelingDelta
    have hL1_sq : ((peelingStages M k_q l : ℝ) + 1) ^ 2 ≤
        (3 * (peelingAExp M l : ℝ) / (k_q : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hL1 2
    have hw_sq : (2 * ε * (4 / 3 : ℝ) ^ l) ^ 2 ≤ (peelingWidth j) ^ 2 :=
      pow_le_pow_left₀ (by positivity) htail.le 2
    have h916 : ((4 / 3 : ℝ) ^ l)⁻¹ ^ 2 = (9 / 16 : ℝ) ^ l := by
      rw [← inv_pow, ← pow_mul, mul_comm l 2, pow_mul]; norm_num
    have hΔ_eq : 1 / (peelingWidth j / (4 * ((peelingStages M k_q l : ℝ) + 1))) ^ 2 =
        16 * ((peelingStages M k_q l : ℝ) + 1) ^ 2 / (peelingWidth j) ^ 2 := by
      field_simp [hw.2.1.ne']; norm_num
    rw [hΔ_eq]
    calc 16 * ((peelingStages M k_q l : ℝ) + 1) ^ 2 / (peelingWidth j) ^ 2
        ≤ 16 * (3 * (peelingAExp M l : ℝ) / (k_q : ℝ)) ^ 2 / (2 * ε * (4 / 3 : ℝ) ^ l) ^ 2 := by
          apply div_le_div₀ (by positivity) (by linarith) (by positivity) hw_sq
      _ = 36 * (peelingAExp M l : ℝ) ^ 2 * (((4 / 3 : ℝ) ^ l)⁻¹ ^ 2) / (ε ^ 2 * (k_q : ℝ) ^ 2) := by
          have h43 : (0 : ℝ) < (4 / 3 : ℝ) ^ l := by positivity
          field_simp [hε0.ne', hkq_pos.ne', h43.ne']; ring
      _ = 36 * (peelingAExp M l : ℝ) ^ 2 * (9 / 16 : ℝ) ^ l / (ε ^ 2 * (k_q : ℝ) ^ 2) := by
          rw [h916]
  have hK_ub : (peelingK M k_q j l : ℝ) ≤
      18504 * (peelingAExp M l : ℝ) ^ 2 * (9 / 16 : ℝ) ^ l / (ε ^ 2 * (k_q : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hinv_Δsq (by positivity : (0 : ℝ) ≤ 514 * (k_q : ℝ))
    have hlhs : 514 * (k_q : ℝ) * (1 / (peelingDelta M k_q j l) ^ 2) =
        514 * (k_q : ℝ) / (peelingDelta M k_q j l) ^ 2 := by ring
    have hrhs : 514 * (k_q : ℝ) * (36 * (peelingAExp M l : ℝ) ^ 2 * (9 / 16 : ℝ) ^ l / (ε ^ 2 * (k_q : ℝ) ^ 2)) =
        18504 * (peelingAExp M l : ℝ) ^ 2 * (9 / 16 : ℝ) ^ l / (ε ^ 2 * (k_q : ℝ)) := by
      field_simp [hε0.ne', hkq_pos.ne']; ring
    linarith
  exact ⟨hkExp1, hK_sat, hK_ub⟩

/-- Clean helper: `Real.logb 2 y ≤ 2 * y` for all `y ≥ 1`. -/
lemma logb_two_le_two_mul {y : ℝ} (hy : 1 ≤ y) : Real.logb 2 y ≤ 2 * y := by
  have hln := Real.log_le_sub_one_of_pos (by linarith : 0 < y)
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  rw [Real.logb]
  have hdiv : Real.log y / Real.log 2 ≤ (y - 1) / (1 / 2 : ℝ) :=
    div_le_div₀ (by linarith) hln (by norm_num) hlog2
  linarith

/-- Polynomial size bounds `K_l ≤ (M / ε)^29` and `X_l ≤ (M / ε)^29` for `lem_projective_phase`
    whenever `2 ≤ M / ε`. -/
lemma peeling_polyK_bounds {M k_q j : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (hj : j < peelingLevels ε) (hkq : 1 ≤ k_q)
    (hkq_le : k_q ≤ peelingAExp M (peelingLevels ε - 1 - j)) :
    let l := peelingLevels ε - 1 - j
    (peelingK M k_q j l : ℝ) ≤ ((M : ℝ) / ε) ^ (29 : ℕ) ∧
    (peelingX M l : ℝ) ≤ ((M : ℝ) / ε) ^ (29 : ℕ) := by
  intro l
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hMeps_pos : 0 < (M : ℝ) / ε := by positivity
  have hlog_ge1 : 1 ≤ Real.logb 2 ((M : ℝ) / ε) := by
    rw [← Real.logb_self_eq_one one_lt_two]
    exact Real.logb_le_logb_of_le one_lt_two (by norm_num) hMeps2
  have hclogM : (Nat.clog 2 M : ℝ) ≤ Real.logb 2 (M : ℝ) + 1 := by
    by_cases hM1' : M ≤ 1
    · have hM_eq : M = 1 := by omega
      subst hM_eq; simp
    · have hpos_c : 1 ≤ Nat.clog 2 M := by
        by_contra h0
        have hz : Nat.clog 2 M = 0 := by omega
        have := Nat.le_pow_clog (by norm_num : 1 < 2) M
        rw [hz, pow_zero] at this; omega
      have hlt : (2 : ℝ) ^ (Nat.clog 2 M - 1) < (M : ℝ) := by
        exact_mod_cast (Nat.lt_clog_iff_pow_lt (by norm_num)).mp (by omega : Nat.clog 2 M - 1 < Nat.clog 2 M)
      have hlog := Real.logb_le_logb_of_le one_lt_two (by positivity) hlt.le
      rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at hlog
      have hcast : (Nat.clog 2 M : ℝ) = ((Nat.clog 2 M - 1 : ℕ) : ℝ) + 1 := by
        have hsub : Nat.clog 2 M = Nat.clog 2 M - 1 + 1 := by omega
        calc (Nat.clog 2 M : ℝ) = ((Nat.clog 2 M - 1 + 1 : ℕ) : ℝ) := by exact_mod_cast hsub
          _ = ((Nat.clog 2 M - 1 : ℕ) : ℝ) + 1 := by push_cast; rfl
      linarith
  have hl_le_J : (l : ℝ) ≤ (peelingLevels ε : ℝ) - 1 := by
    have : l ≤ peelingLevels ε - 1 := by omega
    have hJ1 : 1 ≤ peelingLevels ε := by omega
    have hcast : ((peelingLevels ε - 1 : ℕ) : ℝ) = (peelingLevels ε : ℝ) - 1 := by
      rw [Nat.cast_sub hJ1, Nat.cast_one]
    linarith [show (l : ℝ) ≤ ((peelingLevels ε - 1 : ℕ) : ℝ) by exact_mod_cast this]
  have hJ_le := peelingLevels_le_log hε0 hε1
  have hlog_split : Real.logb 2 ((M : ℝ) / ε) = Real.logb 2 (M : ℝ) + Real.logb 2 (1 / ε) := by
    rw [show (M : ℝ) / ε = (M : ℝ) * (1 / ε) by ring,
      Real.logb_mul hMpos.ne' (by positivity)]
  have ha_le : (peelingAExp M l : ℝ) ≤ 18 * Real.logb 2 ((M : ℝ) / ε) := by
    unfold peelingAExp; push_cast
    linarith
  have hX_le : (peelingX M l : ℝ) ≤ ((M : ℝ) / ε) ^ (18 : ℕ) := by
    unfold peelingX
    have h1 : ((2 ^ peelingAExp M l : ℕ) : ℝ) = (2 : ℝ) ^ (peelingAExp M l : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
    rw [h1]
    calc (2 : ℝ) ^ (peelingAExp M l : ℝ)
        ≤ (2 : ℝ) ^ (18 * Real.logb 2 ((M : ℝ) / ε)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) ha_le
      _ = ((2 : ℝ) ^ (Real.logb 2 ((M : ℝ) / ε))) ^ (18 : ℕ) := by
          rw [show (18 : ℝ) = ((18 : ℕ) : ℝ) by norm_num, mul_comm, Real.rpow_mul (by norm_num),
            Real.rpow_natCast]
      _ = ((M : ℝ) / ε) ^ (18 : ℕ) := by
          rw [Real.rpow_logb (by norm_num) (by norm_num) hMeps_pos]
  have hX29 : (peelingX M l : ℝ) ≤ ((M : ℝ) / ε) ^ (29 : ℕ) :=
    hX_le.trans (pow_le_pow_right₀ (by linarith) (by omega))
  -- Now bound `K_l ≤ 18504 * a_l^2 / ε^2 ≤ (M / ε)^29`
  have hK_ub := (peelingK_bounds hε0 hj hkq hkq_le).2.2
  have h916 : (9 / 16 : ℝ) ^ l ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hkq1 : (1 : ℝ) ≤ (k_q : ℝ) := by exact_mod_cast hkq
  have ha_le_lin : (peelingAExp M l : ℝ) ≤ 36 * ((M : ℝ) / ε) := by
    have := logb_two_le_two_mul (by linarith : (1 : ℝ) ≤ (M : ℝ) / ε)
    linarith
  have h1eps : 1 / ε ≤ (M : ℝ) / ε := div_le_div_of_nonneg_right hM1 hε0.le
  have hconst : (18504 * 36 ^ 2 : ℝ) ≤ ((M : ℝ) / ε) ^ (25 : ℕ) := by
    have h25 : (18504 * 36 ^ 2 : ℝ) ≤ (2 : ℝ) ^ (25 : ℕ) := by norm_num
    exact h25.trans (pow_le_pow_left₀ (by norm_num) hMeps2 25)
  have hK29 : (peelingK M k_q j l : ℝ) ≤ ((M : ℝ) / ε) ^ (29 : ℕ) := by
    calc (peelingK M k_q j l : ℝ)
        ≤ 18504 * (peelingAExp M l : ℝ) ^ 2 * (9 / 16 : ℝ) ^ l / (ε ^ 2 * (k_q : ℝ)) := hK_ub
      _ ≤ 18504 * (peelingAExp M l : ℝ) ^ 2 * 1 / (ε ^ 2 * 1) := by
          apply div_le_div₀ (by positivity)
          · exact mul_le_mul_of_nonneg_left h916 (by positivity)
          · positivity
          · exact mul_le_mul_of_nonneg_left hkq1 (by positivity)
      _ = 18504 * (peelingAExp M l : ℝ) ^ 2 * (1 / ε) ^ 2 := by ring
      _ ≤ 18504 * (36 * ((M : ℝ) / ε)) ^ 2 * ((M : ℝ) / ε) ^ 2 := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ha_le_lin 2) (by norm_num))
            (pow_le_pow_left₀ (by positivity) h1eps 2) (by positivity) (by positivity)
      _ = (18504 * 36 ^ 2 : ℝ) * ((M : ℝ) / ε) ^ 4 := by ring
      _ ≤ ((M : ℝ) / ε) ^ (25 : ℕ) * ((M : ℝ) / ε) ^ 4 :=
          mul_le_mul_of_nonneg_right hconst (by positivity)
      _ = ((M : ℝ) / ε) ^ (29 : ℕ) := by ring
  exact ⟨hK29, hX29⟩

/-- Geometric-polynomial absorption bound (`sec_general_st.tex:142-148`):
    for `d ≤ 8`, `a₀ ≥ 1`, and any `J : ℕ`:
    1. Pointwise: `(3 / 4)^l * (a₀ + l)^d ≤ 40^d * a₀^d`,
    2. Summed: `∑_{l < J} (3 / 4)^l * (a₀ + l)^d ≤ 20 * 40^d * a₀^d`,
    3. And the identical bounds hold for `(9 / 16)^l` since `9 / 16 ≤ 3 / 4`. -/
theorem geom_poly_sum_bound {d : ℕ} (hd : d ≤ 8) {a₀ : ℝ} (ha₀ : 1 ≤ a₀) (J : ℕ) :
    (∀ l : ℕ, (3 / 4 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ d ≤ (40 : ℝ) ^ d * a₀ ^ d) ∧
    (∑ l ∈ Finset.range J, (3 / 4 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ d ≤ 20 * (40 : ℝ) ^ d * a₀ ^ d) ∧
    (∀ l : ℕ, (9 / 16 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ d ≤ (40 : ℝ) ^ d * a₀ ^ d) ∧
    (∑ l ∈ Finset.range J, (9 / 16 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ d ≤ 20 * (40 : ℝ) ^ d * a₀ ^ d) := by
  have hterm : ∀ l : ℕ, (3 / 4 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ d ≤ (40 : ℝ) ^ d * a₀ ^ d * (19 / 20 : ℝ) ^ l := by
    intro l
    have hprod : a₀ + (l : ℝ) ≤ a₀ * (1 + (l : ℝ)) := by nlinarith [Nat.cast_nonneg (α := ℝ) l]
    have hbern : 1 + (l : ℝ) * (1 / 40 : ℝ) ≤ (1 + 1 / 40 : ℝ) ^ l :=
      one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 40) l
    have h1l : 1 + (l : ℝ) ≤ 40 * (41 / 40 : ℝ) ^ l := by
      have : (1 + 1 / 40 : ℝ) = 41 / 40 := by norm_num
      rw [this] at hbern; linarith
    have hbase : (3 / 4 : ℝ) * ((41 / 40 : ℝ) ^ d) ≤ 19 / 20 := by
      have h8 : (41 / 40 : ℝ) ^ d ≤ (41 / 40 : ℝ) ^ 8 :=
        pow_le_pow_right₀ (by norm_num) hd
      have hnum : (3 / 4 : ℝ) * (41 / 40 : ℝ) ^ 8 ≤ 19 / 20 := by norm_num
      linarith
    have hpow_d : (a₀ + (l : ℝ)) ^ d ≤ a₀ ^ d * (40 : ℝ) ^ d * ((41 / 40 : ℝ) ^ d) ^ l := by
      calc (a₀ + (l : ℝ)) ^ d
          ≤ (a₀ * (1 + (l : ℝ))) ^ d := pow_le_pow_left₀ (by positivity) hprod d
        _ = a₀ ^ d * (1 + (l : ℝ)) ^ d := mul_pow _ _ _
        _ ≤ a₀ ^ d * (40 * (41 / 40 : ℝ) ^ l) ^ d :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1l d) (by positivity)
        _ = a₀ ^ d * (40 : ℝ) ^ d * ((41 / 40 : ℝ) ^ d) ^ l := by
            rw [mul_pow, ← pow_mul, mul_comm l d, pow_mul, mul_assoc]
    calc (3 / 4 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ d
        ≤ (3 / 4 : ℝ) ^ l * (a₀ ^ d * (40 : ℝ) ^ d * ((41 / 40 : ℝ) ^ d) ^ l) :=
          mul_le_mul_of_nonneg_left hpow_d (by positivity)
      _ = (40 : ℝ) ^ d * a₀ ^ d * ((3 / 4 : ℝ) * (41 / 40 : ℝ) ^ d) ^ l := by
          rw [mul_pow]; ring
      _ ≤ (40 : ℝ) ^ d * a₀ ^ d * (19 / 20 : ℝ) ^ l :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase l) (by positivity)
  have hpt34 : ∀ l : ℕ, (3 / 4 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ d ≤ (40 : ℝ) ^ d * a₀ ^ d := fun l => by
    have h1 := hterm l
    have hle1 : (19 / 20 : ℝ) ^ l ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    calc (3 / 4 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ d
        ≤ (40 : ℝ) ^ d * a₀ ^ d * (19 / 20 : ℝ) ^ l := h1
      _ ≤ (40 : ℝ) ^ d * a₀ ^ d * 1 := mul_le_mul_of_nonneg_left hle1 (by positivity)
      _ = (40 : ℝ) ^ d * a₀ ^ d := mul_one _
  have hsum34 : ∑ l ∈ Finset.range J, (3 / 4 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ d ≤ 20 * (40 : ℝ) ^ d * a₀ ^ d := by
    calc ∑ l ∈ Finset.range J, (3 / 4 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ d
        ≤ ∑ l ∈ Finset.range J, ((40 : ℝ) ^ d * a₀ ^ d * (19 / 20 : ℝ) ^ l) :=
          Finset.sum_le_sum fun l _ => hterm l
      _ = (40 : ℝ) ^ d * a₀ ^ d * ∑ l ∈ Finset.range J, (19 / 20 : ℝ) ^ l := by
          rw [← Finset.mul_sum]
      _ ≤ (40 : ℝ) ^ d * a₀ ^ d * 20 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [geom_sum_eq (by norm_num : (19 / 20 : ℝ) ≠ 1)]
          have hpow : (0 : ℝ) ≤ (19 / 20 : ℝ) ^ J := by positivity
          have heq : ((19 / 20 : ℝ) ^ J - 1) / (19 / 20 - 1) = 20 - 20 * (19 / 20 : ℝ) ^ J := by ring
          linarith
      _ = 20 * (40 : ℝ) ^ d * a₀ ^ d := by ring
  have hpt916 : ∀ l : ℕ, (9 / 16 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ d ≤ (40 : ℝ) ^ d * a₀ ^ d := fun l => by
    refine le_trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num) (by norm_num : (9 / 16 : ℝ) ≤ 3 / 4) l) (by positivity)) (hpt34 l)
  have hsum916 : ∑ l ∈ Finset.range J, (9 / 16 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ d ≤ 20 * (40 : ℝ) ^ d * a₀ ^ d := by
    refine le_trans (Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num) (by norm_num : (9 / 16 : ℝ) ≤ 3 / 4) l) (by positivity)) hsum34
  exact ⟨hpt34, hsum34, hpt916, hsum916⟩

/-- **Multi-level peeling failure probability `≤ 1 / (10 M^2)` (`sec_general_st.tex:130-136`):**
    Given ANY level-stage sign-transition kernels whose conditional potential contracts by
    `E[Φ_{k+1} | σ] ≤ Φ_k(σ) / q + 66 M / X_l`, the full `J_lvl`-level `pathLaw` fails to estimate
    every `ρ.exp_val (O i)` within `ε` with probability at most `1 / (10 M^2)`. -/
theorem peeling_multi_level_fail_le {M k_q : ℕ} {ε : ℝ} {d : Type}
    [Fintype d] [DecidableEq d]
    (hM : 1 ≤ M) (hε0 : 0 < ε) (hkq : 1 ≤ k_q)
    (hkq_le : ∀ j : Fin (peelingLevels ε),
      k_q ≤ peelingAExp M (peelingLevels ε - 1 - j.val))
    (ρ : MState d) (O : Fin M → HermitianMat d ℂ)
    (hO : open scoped Matrix.Norms.L2Operator in ∀ i, ‖(O i).mat‖ ≤ 1)
    -- Per-level coupled readout `(Y_j, p_read_j, z_j)` and `L_j`-stage sign Markov kernels
    (Y : Fin (peelingLevels ε) → Type)
    [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)]
    (p_read : (j : Fin (peelingLevels ε)) → Fin M → ProbDistribution (Y j))
    (z : (j : Fin (peelingLevels ε)) → Y j → ℝ)
    (hcouple : ∀ (j : Fin (peelingLevels ε)) (i : Fin M),
      let l := peelingLevels ε - 1 - j.val
      ∃ π : ProbDistribution (Y j × (Fin (peelingK M k_q j.val l) → d)),
        probMap Prod.fst π = p_read j i ∧
        probMap Prod.snd π = probProdPi (fun _ => spectralLaw (O i) ρ) ∧
        probEvent π (fun q => 1 / (2 * Real.sqrt (peelingK M k_q j.val l : ℝ)) <
            |z j q.1 - copyAvgEig (peelingK M k_q j.val l) (O i) q.2|) ≤
          1 / (peelingX M l : ℝ))
    (stageK : (j : Fin (peelingLevels ε)) → (Fin j.val → PeelingSigns M) →
      Fin (peelingStages M k_q (peelingLevels ε - 1 - j.val)) →
      PeelingSigns M → ProbDistribution (PeelingSigns M))
    (hcontract : ∀ (j : Fin (peelingLevels ε)) (hist : Fin j.val → PeelingSigns M)
      (k : Fin (peelingStages M k_q (peelingLevels ε - 1 - j.val))) (σ : PeelingSigns M),
      let l := peelingLevels ε - 1 - j.val
      let Δ := peelingDelta M k_q j.val l
      let p_mid := peelingMidAt j.val hist
      probExpect (stageK j hist k σ)
        (fun σ' => stagePotential (p_read j) (z j) p_mid Δ (k.val + 1) (signsToReal σ')) ≤
        stagePotential (p_read j) (z j) p_mid Δ k.val (signsToReal σ) / ((2 ^ k_q : ℕ) : ℝ) +
        66 * (M : ℝ) / (peelingX M l : ℝ)) :
    let J := peelingLevels ε
    let levelK : (j : Fin J) → (Fin j.val → PeelingSigns M) → ProbDistribution (PeelingSigns M) :=
      fun j hist => markovChainLaw (fun _ => true)
        (peelingStages M k_q (J - 1 - j.val)) (stageK j hist)
    probEvent (pathLaw J levelK)
      (fun traj => ∃ i : Fin M, ε < |peelingMidAt J traj i - ρ.exp_val (O i)|) ≤
      1 / (10 * (M : ℝ) ^ 2) := by
  intro J levelK
  have hq : 2 ≤ 2 ^ k_q := by
    have : 2 ^ 1 ≤ 2 ^ k_q := Nat.pow_le_pow_right (by norm_num) hkq
    simpa using this
  have hqR : (2 : ℝ) ≤ ((2 ^ k_q : ℕ) : ℝ) := by exact_mod_cast hq
  -- Coverage invariant: `|μ_i - peelingMidAt j hist i| ≤ peelingWidth j / 2`
  let Covered : (k : ℕ) → (Fin k → PeelingSigns M) → Prop :=
    fun k hist => ∀ i : Fin M, |ρ.exp_val (O i) - peelingMidAt k hist i| ≤ peelingWidth k / 2
  let GoodStep : (j : Fin J) → (Fin j.val → PeelingSigns M) → PeelingSigns M → Prop :=
    fun j hist σ => ∀ i : Fin M,
      ¬ (peelingWidth j.val / 4 < signsToReal σ i * (ρ.exp_val (O i) - peelingMidAt j.val hist i))
  have hcov0 : Covered 0 Fin.elim0 := by
    intro i
    simp only [peelingMidAt, sub_zero, peelingWidth, pow_zero, mul_one]
    norm_num
    have hspec := spectralLaw_expect (O i) ρ
    rw [← hspec]
    have hval := eigenvalues_abs_le_one_of_opNorm_le_one (O i) (hO i)
    calc |probExpect (spectralLaw (O i) ρ) (O i).H.eigenvalues|
        ≤ ∑ e : d, |(spectralLaw (O i) ρ e : ℝ) * (O i).H.eigenvalues e| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ e : d, (spectralLaw (O i) ρ e : ℝ) * 1 := by
          refine Finset.sum_le_sum fun e _ => ?_
          rw [abs_mul, abs_of_nonneg (prob_nonneg _ _)]
          exact mul_le_mul_of_nonneg_left (abs_le.mpr (hval e)) (prob_nonneg _ _)
      _ = 1 := by simp [(spectralLaw (O i) ρ).normalized]
  have hstep_cov : ∀ (j : Fin J) (hist : Fin j.val → PeelingSigns M) (σ : PeelingSigns M),
      Covered j.val hist → GoodStep j hist σ → Covered (j.val + 1) (Fin.snoc hist σ) := by
    intro j hist σ hcov hgood i
    rw [peelingMidAt_snoc]
    have h34 : peelingWidth (j.val + 1) = 3 / 4 * peelingWidth j.val := by
      unfold peelingWidth; rw [pow_succ]; ring
    rw [h34]
    exact peelingNextMid_covers (p := peelingMidAt j.val hist) (s := signsToReal σ)
      (μ := fun r => ρ.exp_val (O r)) (w := peelingWidth j.val) i
      (signsToReal_pm1 σ i) (hcov i) (hgood i)
  -- Per-level first-loss probability `≤ (16 / 15) * 133 * M / X_l`
  let p_fail : Fin J → ℝ := fun j =>
    (16 / 15 : ℝ) * (133 * (M : ℝ) / (peelingX M (J - 1 - j.val) : ℝ))
  have hp_nn : ∀ j : Fin J, 0 ≤ p_fail j := fun j => by dsimp only [p_fail]; positivity
  have hstep_prob : ∀ (j : Fin J) (hist : Fin j.val → PeelingSigns M),
      Covered j.val hist → probEvent (levelK j hist) (fun σ => ¬ GoodStep j hist σ) ≤ p_fail j := by
    intro j hist _
    set l := J - 1 - j.val
    set L_j := peelingStages M k_q l
    set X_j := peelingX M l
    set K_j := peelingK M k_q j.val l
    set Δ_j := peelingDelta M k_q j.val l
    set p_mid := peelingMidAt j.val hist
    have hw := peelingLevels_width_bounds hε0 j.isLt
    have hX_bd := peelingX_ge_bounds M l
    have hL_bd := peelingStages_bounds hkq (hkq_le j)
    have hK_bd := peelingK_bounds hε0 j.isLt hkq (hkq_le j)
    have hX_pos : (0 : ℝ) < (X_j : ℝ) := Nat.cast_pos.mpr (by omega)
    have hqL_pos : (0 : ℝ) < ((2 ^ k_q : ℕ) : ℝ) ^ L_j := by positivity
    -- Lemma H.2 Part (1): `¬ GoodStep → 15/16 ≤ Φ_{L_j}`
    have hcommit := (lem_interval_stage_quantum hw.2.1 hw.2.2 hq hX_bd.2.1 hK_bd.2.1
      ρ O hO (p_read j) (z j) (hcouple j) p_mid).1
    -- Telescoping expectation: `E Φ_{L_j} ≤ M / q^{L_j} + 132 M / X_j ≤ 133 M / X_j`
    have hΦ0_le : stagePotential (p_read j) (z j) p_mid Δ_j 0 (signsToReal fun _ => true) ≤ (M : ℝ) := by
      unfold stagePotential
      calc ∑ i : Fin M, stageAlarmProb (p_read j) (z j) p_mid Δ_j 0 (signsToReal fun _ => true) i
          ≤ ∑ _i : Fin M, (1 : ℝ) := Finset.sum_le_sum fun i _ => probEvent_le_one _ _
        _ = (M : ℝ) := by simp
    have htele := peeling_potential_telescope (fun _ : Fin M => true) L_j (stageK j hist)
      (fun k σ => stagePotential (p_read j) (z j) p_mid Δ_j k (signsToReal σ))
      hqR (by positivity : (0 : ℝ) ≤ 66 * (M : ℝ) / (X_j : ℝ)) hΦ0_le (hcontract j hist)
    have hMqL : (M : ℝ) / ((2 ^ k_q : ℕ) : ℝ) ^ L_j ≤ (M : ℝ) / (X_j : ℝ) := by
      apply div_le_div_of_nonneg_left (Nat.cast_nonneg M) hX_pos
      have : (X_j : ℝ) ≤ (((2 ^ k_q) ^ L_j : ℕ) : ℝ) := by exact_mod_cast hL_bd.2.1
      simpa [Nat.cast_pow] using this
    have hEΦ_le : probExpect (levelK j hist)
        (fun σ => stagePotential (p_read j) (z j) p_mid Δ_j L_j (signsToReal σ)) ≤
        133 * (M : ℝ) / (X_j : ℝ) := by
      have h133 : (M : ℝ) / (X_j : ℝ) + 2 * (66 * (M : ℝ) / (X_j : ℝ)) = 133 * (M : ℝ) / (X_j : ℝ) := by ring
      change probExpect (markovChainLaw (fun _ => true) L_j (stageK j hist)) _ ≤ _
      linarith
    -- Markov inequality: `(15 / 16) * Pr[¬ GoodStep] ≤ E[Φ_{L_j}]`
    have hmarkov : (15 / 16 : ℝ) * probEvent (levelK j hist) (fun σ => ¬ GoodStep j hist σ) ≤
        probExpect (levelK j hist)
          (fun σ => stagePotential (p_read j) (z j) p_mid Δ_j L_j (signsToReal σ)) := by
      rw [probEvent_eq_expect, ← probExpect_smul]
      refine probExpect_mono _ fun σ => ?_
      by_cases hg : GoodStep j hist σ
      · simp only [hg, not_true_eq_false, ↓reduceIte, mul_zero]
        exact Finset.sum_nonneg fun i _ => probEvent_nonneg (p_read j i) _
      · simp only [hg, not_false_eq_true, ↓reduceIte, mul_one]
        dsimp only [GoodStep] at hg
        push Not at hg
        exact hcommit (signsToReal σ) (signsToReal_pm1 σ) hg
    dsimp only [p_fail]
    linarith
  -- Apply `probEvent_pathLaw_first_bad` and sum the geometric tail
  have hfail_le_notcov :
      probEvent (pathLaw J levelK)
        (fun traj => ∃ i : Fin M, ε < |peelingMidAt J traj i - ρ.exp_val (O i)|) ≤
      probEvent (pathLaw J levelK) (fun traj => ¬ Covered J traj) := by
    refine probEvent_mono _ fun traj ⟨i, hi⟩ hcov => ?_
    have hspec := (peelingLevels_spec hε0).2
    have hci := hcov i
    rw [abs_sub_comm] at hci
    linarith
  refine hfail_le_notcov.trans ((probEvent_pathLaw_first_bad J levelK Covered GoodStep
    p_fail hp_nn hcov0 hstep_cov hstep_prob).trans ?_)
  -- Reindex `∑_{j : Fin J} p_fail j` by `l = J - 1 - j.val` and bound by `1 / (10 M^2)`
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hterm_le : ∀ j : Fin J,
      p_fail j ≤ (2128 / (15 * 4096 * (M : ℝ) ^ 2)) * (1 / 2 : ℝ) ^ (J - 1 - j.val) := by
    intro j
    set l := J - 1 - j.val
    have hX_ge : (4096 : ℝ) * (M : ℝ) ^ 3 * (2 : ℝ) ^ l ≤ (peelingX M l : ℝ) := by
      have hnat := (peelingX_ge_bounds M l).1
      have hcast : ((2 ^ 12 * M ^ 3 * 2 ^ l : ℕ) : ℝ) ≤ (peelingX M l : ℝ) := by exact_mod_cast hnat
      push_cast at hcast
      have h4096 : (2 : ℝ) ^ (12 : ℕ) = 4096 := by norm_num
      linarith [show (4096 : ℝ) * (M : ℝ) ^ 3 * (2 : ℝ) ^ l = (2 : ℝ) ^ 12 * (M : ℝ) ^ 3 * (2 : ℝ) ^ l by rw [h4096]]
    have hdiv : (M : ℝ) / (peelingX M l : ℝ) ≤
        (1 / (4096 * (M : ℝ) ^ 2)) * (1 / 2 : ℝ) ^ l := by
      have hX_pos : (0 : ℝ) < (peelingX M l : ℝ) := by unfold peelingX; positivity
      rw [div_le_iff₀ hX_pos]
      have h1 : (1 / (4096 * (M : ℝ) ^ 2)) * (1 / 2 : ℝ) ^ l *
          (4096 * (M : ℝ) ^ 3 * (2 : ℝ) ^ l) = (M : ℝ) := by
        have h2l : (1 / 2 : ℝ) ^ l * (2 : ℝ) ^ l = 1 := by rw [← mul_pow]; norm_num
        calc (1 / (4096 * (M : ℝ) ^ 2)) * (1 / 2 : ℝ) ^ l * (4096 * (M : ℝ) ^ 3 * (2 : ℝ) ^ l)
            = ((1 / (4096 * (M : ℝ) ^ 2)) * (4096 * (M : ℝ) ^ 3)) * ((1 / 2 : ℝ) ^ l * (2 : ℝ) ^ l) := by ring
          _ = (M : ℝ) * 1 := by rw [h2l]; field_simp [hMpos.ne']
          _ = (M : ℝ) := mul_one _
      have h2 := mul_le_mul_of_nonneg_left hX_ge
        (by positivity : (0 : ℝ) ≤ (1 / (4096 * (M : ℝ) ^ 2)) * (1 / 2 : ℝ) ^ l)
      linarith
    dsimp only [p_fail]
    have hrew : (16 / 15 : ℝ) * (133 * (M : ℝ) / (peelingX M l : ℝ)) =
        (2128 / 15 : ℝ) * ((M : ℝ) / (peelingX M l : ℝ)) := by ring
    rw [hrew]
    have hmul := mul_le_mul_of_nonneg_left hdiv (by norm_num : (0 : ℝ) ≤ 2128 / 15)
    have hrhs : (2128 / 15 : ℝ) * ((1 / (4096 * (M : ℝ) ^ 2)) * (1 / 2 : ℝ) ^ l) =
        (2128 / (15 * 4096 * (M : ℝ) ^ 2)) * (1 / 2 : ℝ) ^ l := by ring
    linarith
  have hsum_geom : ∑ j : Fin J, (1 / 2 : ℝ) ^ (J - 1 - j.val) ≤ 2 := by
    have hrev : ∑ j : Fin J, (1 / 2 : ℝ) ^ (J - 1 - j.val) = ∑ l ∈ Finset.range J, (1 / 2 : ℝ) ^ l := by
      refine Finset.sum_bij (fun j _ => J - 1 - j.val) ?_ ?_ ?_ ?_
      · intro j _; exact Finset.mem_range.mpr (by omega)
      · intro j₁ _ j₂ _ h; ext; omega
      · intro l hl
        have hlJ : l < J := Finset.mem_range.mp hl
        refine ⟨⟨J - 1 - l, by omega⟩, Finset.mem_univ _, ?_⟩
        dsimp only; omega
      · intro _ _; rfl
    rw [hrev]
    simpa [one_div] using inv_pow_geom_sum_le_two (q := 2) le_rfl J
  calc ∑ j : Fin J, p_fail j
      ≤ ∑ j : Fin J, (2128 / (15 * 4096 * (M : ℝ) ^ 2)) * (1 / 2 : ℝ) ^ (J - 1 - j.val) :=
        Finset.sum_le_sum fun j _ => hterm_le j
    _ = (2128 / (15 * 4096 * (M : ℝ) ^ 2)) * ∑ j : Fin J, (1 / 2 : ℝ) ^ (J - 1 - j.val) := by
        rw [← Finset.mul_sum]
    _ ≤ (2128 / (15 * 4096 * (M : ℝ) ^ 2)) * 2 :=
        mul_le_mul_of_nonneg_left hsum_geom (by positivity)
    _ ≤ 1 / (10 * (M : ℝ) ^ 2) := by
        have hM2 : (0 : ℝ) < (M : ℝ) ^ 2 := by positivity
        have hrew : (2128 / (15 * 4096 * (M : ℝ) ^ 2)) * 2 = 4256 / (15 * 4096 * (M : ℝ) ^ 2) := by ring
        rw [hrew, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith

/-- Base exponent `a₀ = 12 + 3 ⌈log_2 M⌉` satisfies `1 ≤ a₀ ≤ 18 paperLog M`,
    `peelingAExp M l = a₀ + l`, and `paperLog (peelingX M l) = peelingAExp M l`. -/
lemma peelingAExp_paperLog_bounds {M : ℕ} (hM : 1 ≤ M) (l : ℕ) :
    let a₀ : ℝ := ((12 + 3 * Nat.clog 2 M : ℕ) : ℝ)
    1 ≤ a₀ ∧ a₀ ≤ 18 * paperLog (M : ℝ) ∧
    (peelingAExp M l : ℝ) = a₀ + (l : ℝ) ∧
    paperLog (peelingX M l : ℝ) = (peelingAExp M l : ℝ) := by
  intro a₀
  have ha0_ge1 : 1 ≤ a₀ := by dsimp only [a₀]; push_cast; linarith
  have hclog_le : (Nat.clog 2 M : ℝ) ≤ 2 * paperLog (M : ℝ) := by
    have hPL1 : 1 ≤ paperLog (M : ℝ) := paperLog_ge_one _
    by_cases hM1 : M ≤ 1
    · have hEq : M = 1 := by omega
      subst hEq
      have h1 : (1 : ℝ) ≤ paperLog (1 : ℝ) := paperLog_ge_one 1
      simp; linarith
    · have hpos_c : 1 ≤ Nat.clog 2 M := by
        by_contra h0
        have hz : Nat.clog 2 M = 0 := by omega
        have := Nat.le_pow_clog (by norm_num : 1 < 2) M
        rw [hz, pow_zero] at this; omega
      have hlt : (2 : ℝ) ^ (Nat.clog 2 M - 1) < (M : ℝ) := by
        exact_mod_cast (Nat.lt_clog_iff_pow_lt (by norm_num)).mp (by omega : Nat.clog 2 M - 1 < Nat.clog 2 M)
      have hlog := Real.logb_le_logb_of_le one_lt_two (by positivity) hlt.le
      rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at hlog
      have hcast : (Nat.clog 2 M : ℝ) = ((Nat.clog 2 M - 1 : ℕ) : ℝ) + 1 := by
        have hsub : Nat.clog 2 M = Nat.clog 2 M - 1 + 1 := by omega
        calc (Nat.clog 2 M : ℝ) = ((Nat.clog 2 M - 1 + 1 : ℕ) : ℝ) := by exact_mod_cast hsub
          _ = ((Nat.clog 2 M - 1 : ℕ) : ℝ) + 1 := by push_cast; rfl
      have hlePL : Real.logb 2 (M : ℝ) ≤ paperLog (M : ℝ) := logb_two_le_paperLog _
      linarith
  have ha0_ub : a₀ ≤ 18 * paperLog (M : ℝ) := by
    have hPL1 : 1 ≤ paperLog (M : ℝ) := paperLog_ge_one _
    dsimp only [a₀]; push_cast; linarith
  have ha_eq : (peelingAExp M l : ℝ) = a₀ + (l : ℝ) := by
    dsimp only [a₀, peelingAExp]; push_cast; ring
  have hPLX : paperLog (peelingX M l : ℝ) = (peelingAExp M l : ℝ) := by
    unfold paperLog peelingX
    have hlog : Real.logb 2 ((2 ^ peelingAExp M l : ℕ) : ℝ) = (peelingAExp M l : ℝ) := by
      push_cast; rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
    rw [hlog]
    have ha12 : (1 : ℝ) ≤ (peelingAExp M l : ℝ) := by
      have : 1 ≤ peelingAExp M l := by unfold peelingAExp; omega
      exact_mod_cast this
    exact max_eq_right ha12
  exact ⟨ha0_ge1, ha0_ub, ha_eq, hPLX⟩

lemma kq_le_peelingAExp {M k_q : ℕ} (hkq_le : 2 ^ k_q ≤ max 2 M) (l : ℕ) :
    k_q ≤ peelingAExp M l := by
  unfold peelingAExp
  by_cases hM : M ≤ 2
  · have h2 : 2 ^ k_q ≤ 2 := by omega
    have hk1 : k_q ≤ 1 := by
      by_contra hgt
      have : 2 ^ 2 ≤ 2 ^ k_q := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    omega
  · have h2M : 2 ^ k_q ≤ M := by omega
    have hMclog : M ≤ 2 ^ Nat.clog 2 M := Nat.le_pow_clog (by norm_num) M
    have hpow : 2 ^ k_q ≤ 2 ^ Nat.clog 2 M := h2M.trans hMclog
    have hk : k_q ≤ Nat.clog 2 M := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hpow
    omega

/-- Reindexing helper: summing `f (J - 1 - j.val)` over `j : Fin J` equals `∑ l ∈ range J, f l`. -/
private lemma sum_fin_rev_eq_range (J : ℕ) (f : ℕ → ℝ) :
    ∑ j : Fin J, f (J - 1 - j.val) = ∑ l ∈ Finset.range J, f l := by
  refine Finset.sum_bij (fun j _ => J - 1 - j.val) ?_ ?_ ?_ ?_
  · intro j _; exact Finset.mem_range.mpr (by omega)
  · intro j₁ _ j₂ _ h; ext; omega
  · intro l hl
    have hlJ : l < J := Finset.mem_range.mp hl
    refine ⟨⟨J - 1 - l, by omega⟩, Finset.mem_univ _, ?_⟩
    dsimp only; omega
  · intro _ _; rfl

/-- Fresh-input peeling batch, total copy, and total shot bounds (`sec_general_st.tex:122-123, 138-142`). -/
theorem peeling_fresh_resource_bounds {M k_q : ℕ} {ε C_fresh : ℝ}
    (hM : 1 ≤ M) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (hkq : 1 ≤ k_q) (hkq_le : 2 ^ k_q ≤ max 2 M) (hCf : 1 ≤ C_fresh) :
    let J := peelingLevels ε
    let q : ℕ := 2 ^ k_q
    let freshStageCopies : ℕ → ℝ := fun l =>
      C_fresh * ((64 * (q : ℝ)) ^ 2) * (paperLog (peelingX M l : ℝ)) ^ 3
    (∀ j : Fin J, (peelingK M k_q j.val (J - 1 - j.val) : ℝ) ≤
      (18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * Real.logb 2 (q : ℝ))) ∧
    (∑ j : Fin J, (peelingStages M k_q (J - 1 - j.val) : ℝ) *
        freshStageCopies (J - 1 - j.val) * (peelingK M k_q j.val (J - 1 - j.val) : ℝ) ≤
      (2 * 4096 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * C_fresh * (q : ℝ) ^ 2 *
        (paperLog (M : ℝ)) ^ 6 / (ε ^ 2 * (Real.logb 2 (q : ℝ)) ^ 2)) ∧
    (∑ j : Fin J, (peelingStages M k_q (J - 1 - j.val) : ℝ) * freshStageCopies (J - 1 - j.val) ≤
      (4 * 2 * 4096 * 18 ^ 4 : ℝ) * C_fresh * (q : ℝ) ^ 2 * (paperLog ((M : ℝ) / ε)) ^ 5) := by
  intro J q freshStageCopies
  have hlogq : Real.logb 2 (q : ℝ) = (k_q : ℝ) := by
    dsimp only [q]; push_cast
    rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
  have hkq_pos : (0 : ℝ) < (k_q : ℝ) := Nat.cast_pos.mpr (by omega)
  let a₀ : ℝ := ((12 + 3 * Nat.clog 2 M : ℕ) : ℝ)
  have ha0_bd := peelingAExp_paperLog_bounds hM 0
  have ha0_ge1 : 1 ≤ a₀ := ha0_bd.1
  have ha0_ub : a₀ ≤ 18 * paperLog (M : ℝ) := ha0_bd.2.1
  -- (1) Batch size
  have hbatch : ∀ j : Fin J, (peelingK M k_q j.val (J - 1 - j.val) : ℝ) ≤
      (18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * Real.logb 2 (q : ℝ)) := by
    intro j
    set l := J - 1 - j.val
    have hK := (peelingK_bounds hε0 j.isLt hkq (kq_le_peelingAExp hkq_le l)).2.2
    have ha_eq : (peelingAExp M l : ℝ) = a₀ + (l : ℝ) := (peelingAExp_paperLog_bounds hM l).2.2.1
    have hgp := (geom_poly_sum_bound (d := 2) (by omega) ha0_ge1 J).2.2.1 l
    rw [hlogq]
    calc (peelingK M k_q j.val l : ℝ)
        ≤ 18504 * (peelingAExp M l : ℝ) ^ 2 * (9 / 16 : ℝ) ^ l / (ε ^ 2 * (k_q : ℝ)) := hK
      _ = 18504 * ((9 / 16 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 2) / (ε ^ 2 * (k_q : ℝ)) := by rw [ha_eq]; ring
      _ ≤ 18504 * ((40 : ℝ) ^ 2 * a₀ ^ 2) / (ε ^ 2 * (k_q : ℝ)) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hgp (by norm_num)) (by positivity)
      _ ≤ 18504 * ((40 : ℝ) ^ 2 * (18 * paperLog (M : ℝ)) ^ 2) / (ε ^ 2 * (k_q : ℝ)) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) ha0_ub 2) (by positivity)) (by norm_num)) (by positivity)
      _ = (18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * (k_q : ℝ)) := by ring
  -- (2) Total copies
  have htot : ∑ j : Fin J, (peelingStages M k_q (J - 1 - j.val) : ℝ) *
        freshStageCopies (J - 1 - j.val) * (peelingK M k_q j.val (J - 1 - j.val) : ℝ) ≤
      (2 * 4096 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * C_fresh * (q : ℝ) ^ 2 *
        (paperLog (M : ℝ)) ^ 6 / (ε ^ 2 * (Real.logb 2 (q : ℝ)) ^ 2) := by
    have hterm : ∀ j : Fin J,
        (peelingStages M k_q (J - 1 - j.val) : ℝ) *
          freshStageCopies (J - 1 - j.val) * (peelingK M k_q j.val (J - 1 - j.val) : ℝ) ≤
        ((2 * 4096 * 18504 : ℝ) * C_fresh * (q : ℝ) ^ 2 / (ε ^ 2 * (k_q : ℝ) ^ 2)) *
          ((9 / 16 : ℝ) ^ (J - 1 - j.val) * (a₀ + ((J - 1 - j.val : ℕ) : ℝ)) ^ 6) := by
      intro j
      set l := J - 1 - j.val
      have hL := (peelingStages_bounds hkq (kq_le_peelingAExp hkq_le l)).2.2.1
      have hK := (peelingK_bounds hε0 j.isLt hkq (kq_le_peelingAExp hkq_le l)).2.2
      have hPLX := (peelingAExp_paperLog_bounds hM l).2.2.2
      have ha_eq : (peelingAExp M l : ℝ) = a₀ + (l : ℝ) := (peelingAExp_paperLog_bounds hM l).2.2.1
      dsimp only [freshStageCopies]
      rw [hPLX]
      calc (peelingStages M k_q l : ℝ) * (C_fresh * (64 * (q : ℝ)) ^ 2 * (peelingAExp M l : ℝ) ^ 3) *
            (peelingK M k_q j.val l : ℝ)
          ≤ (2 * (peelingAExp M l : ℝ) / (k_q : ℝ)) *
            (C_fresh * (64 * (q : ℝ)) ^ 2 * (peelingAExp M l : ℝ) ^ 3) *
            (18504 * (peelingAExp M l : ℝ) ^ 2 * (9 / 16 : ℝ) ^ l / (ε ^ 2 * (k_q : ℝ))) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hL (by positivity)) hK (by positivity) (by positivity)
        _ = ((2 * 4096 * 18504 : ℝ) * C_fresh * (q : ℝ) ^ 2 / (ε ^ 2 * (k_q : ℝ) ^ 2)) *
            ((9 / 16 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 6) := by
            rw [ha_eq]; field_simp [hε0.ne', hkq_pos.ne']; ring
    have hsum6 := (geom_poly_sum_bound (d := 6) (by omega) ha0_ge1 J).2.2.2
    rw [hlogq]
    calc ∑ j : Fin J, (peelingStages M k_q (J - 1 - j.val) : ℝ) *
            freshStageCopies (J - 1 - j.val) * (peelingK M k_q j.val (J - 1 - j.val) : ℝ)
        ≤ ∑ j : Fin J, (((2 * 4096 * 18504 : ℝ) * C_fresh * (q : ℝ) ^ 2 / (ε ^ 2 * (k_q : ℝ) ^ 2)) *
            ((9 / 16 : ℝ) ^ (J - 1 - j.val) * (a₀ + ((J - 1 - j.val : ℕ) : ℝ)) ^ 6)) :=
          Finset.sum_le_sum fun j _ => hterm j
      _ = ((2 * 4096 * 18504 : ℝ) * C_fresh * (q : ℝ) ^ 2 / (ε ^ 2 * (k_q : ℝ) ^ 2)) *
            ∑ j : Fin J, ((9 / 16 : ℝ) ^ (J - 1 - j.val) * (a₀ + ((J - 1 - j.val : ℕ) : ℝ)) ^ 6) := by
          rw [← Finset.mul_sum]
      _ = ((2 * 4096 * 18504 : ℝ) * C_fresh * (q : ℝ) ^ 2 / (ε ^ 2 * (k_q : ℝ) ^ 2)) *
            ∑ l ∈ Finset.range J, ((9 / 16 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 6) := by
          rw [sum_fin_rev_eq_range J (fun l => (9 / 16 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 6)]
      _ ≤ ((2 * 4096 * 18504 : ℝ) * C_fresh * (q : ℝ) ^ 2 / (ε ^ 2 * (k_q : ℝ) ^ 2)) *
            (20 * (40 : ℝ) ^ 6 * a₀ ^ 6) :=
          mul_le_mul_of_nonneg_left hsum6 (by positivity)
      _ ≤ ((2 * 4096 * 18504 : ℝ) * C_fresh * (q : ℝ) ^ 2 / (ε ^ 2 * (k_q : ℝ) ^ 2)) *
            (20 * (40 : ℝ) ^ 6 * (18 * paperLog (M : ℝ)) ^ 6) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) ha0_ub 6) (by positivity)) (by positivity)
      _ = (2 * 4096 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * C_fresh * (q : ℝ) ^ 2 *
            (paperLog (M : ℝ)) ^ 6 / (ε ^ 2 * (k_q : ℝ) ^ 2) := by ring
  -- (3) Total shots `N = O(C_fresh * q^2 * log^5(M / ε))`
  have hshots : ∑ j : Fin J, (peelingStages M k_q (J - 1 - j.val) : ℝ) *
        freshStageCopies (J - 1 - j.val) ≤
      (4 * 2 * 4096 * 18 ^ 4 : ℝ) * C_fresh * (q : ℝ) ^ 2 * (paperLog ((M : ℝ) / ε)) ^ 5 := by
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_ge1 : 1 ≤ Real.logb 2 ((M : ℝ) / ε) := by
      rw [← Real.logb_self_eq_one one_lt_two]
      exact Real.logb_le_logb_of_le one_lt_two (by norm_num) hMeps2
    have hPL_eq : paperLog ((M : ℝ) / ε) = Real.logb 2 ((M : ℝ) / ε) := max_eq_right hlog_ge1
    have hJ_le : (J : ℝ) ≤ 4 * paperLog ((M : ℝ) / ε) := by
      have h1 := peelingLevels_le_log hε0 hε1
      have hlog1 : Real.logb 2 (1 / ε) ≤ Real.logb 2 ((M : ℝ) / ε) :=
        Real.logb_le_logb_of_le one_lt_two (by positivity)
          (div_le_div_of_nonneg_right (by exact_mod_cast hM) hε0.le)
      rw [hPL_eq]; linarith
    have ha_le : ∀ j : Fin J, (peelingAExp M (J - 1 - j.val) : ℝ) ≤ 18 * paperLog ((M : ℝ) / ε) := by
      intro j
      have hlogM : Real.logb 2 (M : ℝ) ≤ Real.logb 2 ((M : ℝ) / ε) :=
        Real.logb_le_logb_of_le one_lt_two hMpos
          (le_div_iff₀ hε0 |>.mpr (by nlinarith))
      have hlog_split : Real.logb 2 ((M : ℝ) / ε) = Real.logb 2 (M : ℝ) + Real.logb 2 (1 / ε) := by
        rw [show (M : ℝ) / ε = (M : ℝ) * (1 / ε) by ring, Real.logb_mul hMpos.ne' (by positivity)]
      have hclogM : (Nat.clog 2 M : ℝ) ≤ Real.logb 2 (M : ℝ) + 1 := by
        by_cases hM1' : M ≤ 1
        · have : M = 1 := by omega
          subst this; simp
        · have hpos_c : 1 ≤ Nat.clog 2 M := by
            by_contra h0
            have hz : Nat.clog 2 M = 0 := by omega
            have := Nat.le_pow_clog (by norm_num : 1 < 2) M
            rw [hz, pow_zero] at this; omega
          have hlt : (2 : ℝ) ^ (Nat.clog 2 M - 1) < (M : ℝ) := by
            exact_mod_cast (Nat.lt_clog_iff_pow_lt (by norm_num)).mp (by omega : Nat.clog 2 M - 1 < Nat.clog 2 M)
          have hlog := Real.logb_le_logb_of_le one_lt_two (by positivity) hlt.le
          rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at hlog
          have hcast : (Nat.clog 2 M : ℝ) = ((Nat.clog 2 M - 1 : ℕ) : ℝ) + 1 := by
            have hsub : Nat.clog 2 M = Nat.clog 2 M - 1 + 1 := by omega
            calc (Nat.clog 2 M : ℝ) = ((Nat.clog 2 M - 1 + 1 : ℕ) : ℝ) := by exact_mod_cast hsub
              _ = ((Nat.clog 2 M - 1 : ℕ) : ℝ) + 1 := by push_cast; rfl
          linarith
      have hl_le : ((J - 1 - j.val : ℕ) : ℝ) ≤ (J : ℝ) - 1 := by
        have hJ1 : 1 ≤ J := by have := j.isLt; omega
        have : J - 1 - j.val ≤ J - 1 := Nat.sub_le _ _
        have h1 : ((J - 1 - j.val : ℕ) : ℝ) ≤ ((J - 1 : ℕ) : ℝ) := by exact_mod_cast this
        rw [Nat.cast_sub hJ1, Nat.cast_one] at h1; exact h1
      have hJl := peelingLevels_le_log hε0 hε1
      unfold peelingAExp; rw [hPL_eq]; push_cast; linarith
    calc ∑ j : Fin J, (peelingStages M k_q (J - 1 - j.val) : ℝ) * freshStageCopies (J - 1 - j.val)
        ≤ ∑ _j : Fin J, (2 * 4096 * 18 ^ 4 * C_fresh * (q : ℝ) ^ 2 * (paperLog ((M : ℝ) / ε)) ^ 4) := by
          refine Finset.sum_le_sum fun j _ => ?_
          set l := J - 1 - j.val
          have hL := (peelingStages_bounds hkq (kq_le_peelingAExp hkq_le l)).2.2.1
          have hL_le2a : (peelingStages M k_q l : ℝ) ≤ 2 * (peelingAExp M l : ℝ) := by
            have hk1 : (1 : ℝ) ≤ (k_q : ℝ) := by exact_mod_cast hkq
            exact hL.trans (div_le_self (by positivity) hk1)
          have hPLX := (peelingAExp_paperLog_bounds hM l).2.2.2
          have ha_ub := ha_le j
          dsimp only [freshStageCopies]; rw [hPLX]
          calc (peelingStages M k_q l : ℝ) * (C_fresh * (64 * (q : ℝ)) ^ 2 * (peelingAExp M l : ℝ) ^ 3)
              ≤ (2 * (peelingAExp M l : ℝ)) * (C_fresh * (64 * (q : ℝ)) ^ 2 * (peelingAExp M l : ℝ) ^ 3) :=
                mul_le_mul_of_nonneg_right hL_le2a (by positivity)
            _ = 2 * 4096 * C_fresh * (q : ℝ) ^ 2 * (peelingAExp M l : ℝ) ^ 4 := by ring
            _ ≤ 2 * 4096 * C_fresh * (q : ℝ) ^ 2 * (18 * paperLog ((M : ℝ) / ε)) ^ 4 :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ha_ub 4) (by positivity)
            _ = 2 * 4096 * 18 ^ 4 * C_fresh * (q : ℝ) ^ 2 * (paperLog ((M : ℝ) / ε)) ^ 4 := by ring
      _ = (J : ℝ) * (2 * 4096 * 18 ^ 4 * C_fresh * (q : ℝ) ^ 2 * (paperLog ((M : ℝ) / ε)) ^ 4) := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ (4 * paperLog ((M : ℝ) / ε)) *
            (2 * 4096 * 18 ^ 4 * C_fresh * (q : ℝ) ^ 2 * (paperLog ((M : ℝ) / ε)) ^ 4) :=
          mul_le_mul_of_nonneg_right hJ_le (by positivity)
      _ = (4 * 2 * 4096 * 18 ^ 4 : ℝ) * C_fresh * (q : ℝ) ^ 2 * (paperLog ((M : ℝ) / ε)) ^ 5 := by ring
  exact ⟨hbatch, htot, hshots⟩

/-- Retained-batch (`q = 2`, `η = 1 / 128`) batch, total copy, and extra-qubit bounds
    (`sec_general_st.tex:123-126, 143-152`). -/
theorem peeling_retained_resource_bounds {M S : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (hS : 1 ≤ S) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε) :
    let J := peelingLevels ε
    let h_ub : ℕ → ℝ := fun l => 1 + 20 * (keepStepsSpec (peelingX M l : ℝ) : ℝ) / (1 / 128 : ℝ)
    let B_ub : ℕ → ℝ := fun l => 2 + 65536 * (keepStepsSpec (peelingX M l : ℝ) : ℝ)
    (∀ j : Fin J, h_ub (J - 1 - j.val) * B_ub (J - 1 - j.val) *
        (peelingK M 1 j.val (J - 1 - j.val) : ℝ) ≤
      (10241 * 262146 * 18504 * 40 ^ 4 * 18 ^ 4 : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε ^ 2) ∧
    (∑ j : Fin J, (peelingStages M 1 (J - 1 - j.val) : ℝ) *
        h_ub (J - 1 - j.val) * B_ub (J - 1 - j.val) * (peelingK M 1 j.val (J - 1 - j.val) : ℝ) ≤
      (10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) * (paperLog (M : ℝ)) ^ 5 / ε ^ 2) ∧
    (∀ j : Fin J,
      let l := J - 1 - j.val
      let P_comp : ℕ := Nat.ceil (64 * 4096 * (32768 : ℝ) ^ 2 * (M : ℝ)) +
        16 * keepStepsSpec (peelingX M l : ℝ)
      (2 * (M + P_comp) : ℝ) + 75 * ((S : ℝ) + 450 * paperLog ((M : ℝ) / ε)) ≤
        (2 : ℝ) ^ (50 : ℕ) * ((S : ℝ) + (M : ℝ) + paperLog ((M : ℝ) / ε))) := by
  intro J h_ub B_ub
  let a₀ : ℝ := ((12 + 3 * Nat.clog 2 M : ℕ) : ℝ)
  have ha0_bd := peelingAExp_paperLog_bounds hM 0
  have ha0_ge1 : 1 ≤ a₀ := ha0_bd.1
  have ha0_ub : a₀ ≤ 18 * paperLog (M : ℝ) := ha0_bd.2.1
  have h1le : ∀ l, 1 ≤ peelingAExp M l := fun l => by unfold peelingAExp; omega
  have hstep_le : ∀ l, (keepStepsSpec (peelingX M l : ℝ) : ℝ) ≤ 4 * (peelingAExp M l : ℝ) := by
    intro l
    have hX2 : (2 : ℝ) ≤ (peelingX M l : ℝ) := by
      have := (peelingX_ge_bounds M l).2.1; exact_mod_cast (show 2 ≤ peelingX M l by omega)
    have hT := (keepStepsSpec_bounds hX2).2
    have hlogX : Real.logb 2 (peelingX M l : ℝ) = (peelingAExp M l : ℝ) := by
      unfold peelingX; push_cast
      rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
    have ha12 : (12 : ℝ) ≤ (peelingAExp M l : ℝ) := by
      have : 12 ≤ peelingAExp M l := by unfold peelingAExp; omega
      exact_mod_cast this
    linarith
  have hhB_le : ∀ l, h_ub l ≤ 10241 * (peelingAExp M l : ℝ) ∧ B_ub l ≤ 262146 * (peelingAExp M l : ℝ) := by
    intro l
    have ha1 : (1 : ℝ) ≤ (peelingAExp M l : ℝ) := by exact_mod_cast h1le l
    have hT := hstep_le l
    constructor
    · dsimp only [h_ub]; linarith
    · dsimp only [B_ub]; linarith
  have hL1_eq : ∀ l, (peelingStages M 1 l : ℝ) = (peelingAExp M l : ℝ) := by
    intro l; unfold peelingStages; simp
  -- (1) Retained batch size
  have hbatch : ∀ j : Fin J, h_ub (J - 1 - j.val) * B_ub (J - 1 - j.val) *
        (peelingK M 1 j.val (J - 1 - j.val) : ℝ) ≤
      (10241 * 262146 * 18504 * 40 ^ 4 * 18 ^ 4 : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε ^ 2 := by
    intro j
    set l := J - 1 - j.val
    have hK := (peelingK_bounds hε0 j.isLt le_rfl (h1le l)).2.2
    have ha_eq : (peelingAExp M l : ℝ) = a₀ + (l : ℝ) := (peelingAExp_paperLog_bounds hM l).2.2.1
    have hgp := (geom_poly_sum_bound (d := 4) (by omega) ha0_ge1 J).2.2.1 l
    have ⟨hh, hB⟩ := hhB_le l
    have hh_nn : 0 ≤ h_ub l := by dsimp only [h_ub]; positivity
    have hB_nn : 0 ≤ B_ub l := by dsimp only [B_ub]; positivity
    calc h_ub l * B_ub l * (peelingK M 1 j.val l : ℝ)
        ≤ (10241 * (peelingAExp M l : ℝ)) * (262146 * (peelingAExp M l : ℝ)) *
          (18504 * (peelingAExp M l : ℝ) ^ 2 * (9 / 16 : ℝ) ^ l / (ε ^ 2 * ((1 : ℕ) : ℝ))) :=
          mul_le_mul (mul_le_mul hh hB hB_nn (by positivity)) hK (by positivity) (by positivity)
      _ = (10241 * 262146 * 18504 : ℝ) * ((9 / 16 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 4) / ε ^ 2 := by
          rw [ha_eq]; push_cast; ring
      _ ≤ (10241 * 262146 * 18504 : ℝ) * ((40 : ℝ) ^ 4 * a₀ ^ 4) / ε ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hgp (by positivity)) (by positivity)
      _ ≤ (10241 * 262146 * 18504 : ℝ) * ((40 : ℝ) ^ 4 * (18 * paperLog (M : ℝ)) ^ 4) / ε ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) ha0_ub 4) (by positivity)) (by positivity)) (by positivity)
      _ = (10241 * 262146 * 18504 * 40 ^ 4 * 18 ^ 4 : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε ^ 2 := by ring
  -- (2) Retained total copies
  have htot : ∑ j : Fin J, (peelingStages M 1 (J - 1 - j.val) : ℝ) *
        h_ub (J - 1 - j.val) * B_ub (J - 1 - j.val) * (peelingK M 1 j.val (J - 1 - j.val) : ℝ) ≤
      (10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) * (paperLog (M : ℝ)) ^ 5 / ε ^ 2 := by
    have hterm : ∀ j : Fin J,
        (peelingStages M 1 (J - 1 - j.val) : ℝ) * h_ub (J - 1 - j.val) * B_ub (J - 1 - j.val) *
          (peelingK M 1 j.val (J - 1 - j.val) : ℝ) ≤
        ((10241 * 262146 * 18504 : ℝ) / ε ^ 2) *
          ((9 / 16 : ℝ) ^ (J - 1 - j.val) * (a₀ + ((J - 1 - j.val : ℕ) : ℝ)) ^ 5) := by
      intro j
      set l := J - 1 - j.val
      have hK := (peelingK_bounds hε0 j.isLt le_rfl (h1le l)).2.2
      have ha_eq : (peelingAExp M l : ℝ) = a₀ + (l : ℝ) := (peelingAExp_paperLog_bounds hM l).2.2.1
      have ⟨hh, hB⟩ := hhB_le l
      have hh_nn : 0 ≤ h_ub l := by dsimp only [h_ub]; positivity
      have hB_nn : 0 ≤ B_ub l := by dsimp only [B_ub]; positivity
      rw [hL1_eq l]
      calc (peelingAExp M l : ℝ) * h_ub l * B_ub l * (peelingK M 1 j.val l : ℝ)
          ≤ (peelingAExp M l : ℝ) * (10241 * (peelingAExp M l : ℝ)) * (262146 * (peelingAExp M l : ℝ)) *
            (18504 * (peelingAExp M l : ℝ) ^ 2 * (9 / 16 : ℝ) ^ l / (ε ^ 2 * ((1 : ℕ) : ℝ))) :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hh (by positivity)) hB hB_nn (by positivity))
              hK (by positivity) (by positivity)
        _ = ((10241 * 262146 * 18504 : ℝ) / ε ^ 2) * ((9 / 16 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 5) := by
            rw [ha_eq]; push_cast; ring
    have hsum5 := (geom_poly_sum_bound (d := 5) (by omega) ha0_ge1 J).2.2.2
    calc ∑ j : Fin J, (peelingStages M 1 (J - 1 - j.val) : ℝ) * h_ub (J - 1 - j.val) *
            B_ub (J - 1 - j.val) * (peelingK M 1 j.val (J - 1 - j.val) : ℝ)
        ≤ ∑ j : Fin J, (((10241 * 262146 * 18504 : ℝ) / ε ^ 2) *
            ((9 / 16 : ℝ) ^ (J - 1 - j.val) * (a₀ + ((J - 1 - j.val : ℕ) : ℝ)) ^ 5)) :=
          Finset.sum_le_sum fun j _ => hterm j
      _ = ((10241 * 262146 * 18504 : ℝ) / ε ^ 2) *
            ∑ l ∈ Finset.range J, ((9 / 16 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 5) := by
          rw [← Finset.mul_sum, sum_fin_rev_eq_range J (fun l => (9 / 16 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 5)]
      _ ≤ ((10241 * 262146 * 18504 : ℝ) / ε ^ 2) * (20 * (40 : ℝ) ^ 5 * a₀ ^ 5) :=
          mul_le_mul_of_nonneg_left hsum5 (by positivity)
      _ ≤ ((10241 * 262146 * 18504 : ℝ) / ε ^ 2) * (20 * (40 : ℝ) ^ 5 * (18 * paperLog (M : ℝ)) ^ 5) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) ha0_ub 5) (by positivity)) (by positivity)
      _ = (10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) * (paperLog (M : ℝ)) ^ 5 / ε ^ 2 := by ring
  -- (3) Retained extra qubits `O(S + M + log(M / ε))`
  have hqubits : ∀ j : Fin J,
      let l := J - 1 - j.val
      let P_comp : ℕ := Nat.ceil (64 * 4096 * (32768 : ℝ) ^ 2 * (M : ℝ)) +
        16 * keepStepsSpec (peelingX M l : ℝ)
      (2 * (M + P_comp) : ℝ) + 75 * ((S : ℝ) + 450 * paperLog ((M : ℝ) / ε)) ≤
        (2 : ℝ) ^ (50 : ℕ) * ((S : ℝ) + (M : ℝ) + paperLog ((M : ℝ) / ε)) := by
    intro j l P_comp
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hS0 : (0 : ℝ) ≤ (S : ℝ) := Nat.cast_nonneg S
    have hPL_ge1 : 1 ≤ paperLog ((M : ℝ) / ε) := paperLog_ge_one _
    have hT := hstep_le l
    have ha_le : (peelingAExp M l : ℝ) ≤ 29 * paperLog ((M : ℝ) / ε) := by
      have hX29 := (peeling_polyK_bounds hM hε0 hε1 hMeps2 j.isLt le_rfl (h1le l)).2
      have hlog : Real.logb 2 (peelingX M l : ℝ) ≤ 29 * Real.logb 2 ((M : ℝ) / ε) := by
        calc Real.logb 2 (peelingX M l : ℝ)
            ≤ Real.logb 2 (((M : ℝ) / ε) ^ (29 : ℕ)) :=
              Real.logb_le_logb_of_le one_lt_two (by unfold peelingX; positivity) hX29
          _ = 29 * Real.logb 2 ((M : ℝ) / ε) := by rw [Real.logb_pow]; norm_num
      have hlogX : Real.logb 2 (peelingX M l : ℝ) = (peelingAExp M l : ℝ) := by
        unfold peelingX; push_cast
        rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
      have hlePL := logb_two_le_paperLog ((M : ℝ) / ε)
      linarith
    have hP_le : (P_comp : ℝ) ≤ 64 * 4096 * (32768 : ℝ) ^ 2 * (M : ℝ) + 1 + 16 * (4 * (29 * paperLog ((M : ℝ) / ε))) := by
      have hceil : (Nat.ceil (64 * 4096 * (32768 : ℝ) ^ 2 * (M : ℝ)) : ℝ) ≤
          64 * 4096 * (32768 : ℝ) ^ 2 * (M : ℝ) + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      have hT_ub : (keepStepsSpec (peelingX M l : ℝ) : ℝ) ≤ 4 * (29 * paperLog ((M : ℝ) / ε)) := by
        linarith only [hT, ha_le]
      calc (P_comp : ℝ)
          = (Nat.ceil (64 * 4096 * (32768 : ℝ) ^ 2 * (M : ℝ)) : ℝ) +
              16 * (keepStepsSpec (peelingX M l : ℝ) : ℝ) := by dsimp only [P_comp]; push_cast; ring
        _ ≤ (64 * 4096 * (32768 : ℝ) ^ 2 * (M : ℝ) + 1) + 16 * (4 * (29 * paperLog ((M : ℝ) / ε))) :=
              add_le_add hceil (mul_le_mul_of_nonneg_left hT_ub (by norm_num))
        _ = 64 * 4096 * (32768 : ℝ) ^ 2 * (M : ℝ) + 1 + 16 * (4 * (29 * paperLog ((M : ℝ) / ε))) := by ring
    have hnum : (2 * ((M : ℝ) + (64 * 4096 * (32768 : ℝ) ^ 2 * (M : ℝ) + 1 + 16 * (4 * (29 * paperLog ((M : ℝ) / ε))))) +
        75 * ((S : ℝ) + 450 * paperLog ((M : ℝ) / ε))) ≤
        (2 : ℝ) ^ (50 : ℕ) * ((S : ℝ) + (M : ℝ) + paperLog ((M : ℝ) / ε)) := by
      have h250 : (2 : ℝ) ^ (50 : ℕ) = 1125899906842624 := by norm_num
      rw [h250]; linarith
    have hMcast : (2 * ((M + P_comp : ℕ) : ℝ)) = 2 * ((M : ℝ) + (P_comp : ℝ)) := by push_cast; ring
    linarith
  exact ⟨hbatch, htot, hqubits⟩

/-- Opaque single-stage fresh peeling protocol at fixed `(K, X, q, Δ, p_mid, k, σ)`, keeping
    `isDefEq` instant inside `peeling_fresh_protocol_of_samplers`. -/
private def freshPeelingStageProto {n M K D B_f : ℕ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (hM : 1 ≤ M) (q X : ℕ) (hq2 : 2 ≤ q) (hXM : M ≤ X) (hX2 : 2 ≤ X)
    (hB : 1 * K ≤ B_f)
    (V : Fin M → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n))
      ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup _ ℂ)
    (z : Fin D → ℝ) (p_mid : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns M)
    (fresh : FreshL2EngineSpec) :
    AdaptiveBatchProtocol (QubitVec n) (PeelingSigns M) B_f :=
  let E := fun i => compiledEffect (b := 0) V hV (stageAccTable z p_mid Δ k σ) i
  let hE_bd := fun i => compiledEffect_bounds V hV
    (stageAccTable z p_mid Δ k σ) (stageAccTable_le_one z p_mid Δ k σ) i
  let hop := effect_half_op_bounds E (fun i => (hE_bd i).1) (fun i => (hE_bd i).2)
  let eng := fresh.run hM (fun i => (1 / 2 : ℝ) • E i) (fun i => (1 / 4 : ℝ) • E i)
    (fun i => (hop i).2.2.1) (fun i => (hop i).2.2.2)
    (X := (X : ℝ)) (η := 1 / (64 * (q : ℝ))) (γ := 1)
    (by exact_mod_cast hXM) (by exact_mod_cast hX2)
    (by have : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega); positivity)
    (by have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
        rw [div_le_one (by linarith)]; linarith)
    zero_lt_one le_rfl
  protoLiftBlock K hB (protoMapOut (nextPeelingSigns σ) eng.proto)

private lemma freshPeelingStageProto_copies_le {n M K D B_f : ℕ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (hM : 1 ≤ M) (q X : ℕ) (hq2 : 2 ≤ q) (hXM : M ≤ X) (hX2 : 2 ≤ X)
    (hB : 1 * K ≤ B_f)
    (V : Fin M → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n))
      ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup _ ℂ)
    (z : Fin D → ℝ) (p_mid : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns M)
    (fresh : FreshL2EngineSpec)
    (tr : AdaptiveBatchProtocol.Transcript (freshPeelingStageProto hM q X hq2 hXM hX2 hB V hV z p_mid Δ k σ fresh)) :
    (AdaptiveBatchProtocol.transcriptCopies tr : ℝ) ≤
      (fresh.C_fresh * (64 * (q : ℝ)) ^ 2 * (paperLog (X : ℝ)) ^ 3) * (K : ℝ) := by
  unfold freshPeelingStageProto at tr ⊢
  refine transcriptCopies_protoLiftBlock_real_le K hB _ ?_ tr
  refine transcriptCopies_protoMapOut_real_le _ _ fun tr_e => ?_
  have h1 := (fresh.run hM _ _ _ _ (X := (X : ℝ)) (η := 1 / (64 * (q : ℝ))) (γ := 1) _ _ _ _ _ _).hcopies tr_e
  have hinv : (1 * (1 / (64 * (q : ℝ))))⁻¹ ^ 2 = (64 * (q : ℝ)) ^ 2 := by
    rw [one_mul, one_div, inv_inv]
  rwa [hinv] at h1

private lemma freshPeelingStageProto_contract {n M L K D B_f : ℕ} {w : ℝ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (hM : 1 ≤ M) (hw0 : 0 < w) (hw2 : w ≤ 2) (q X : ℕ) (hq2 : 2 ≤ q) (hX256 : 256 ≤ X) (hXM : M ≤ X)
    (hK_bd : 256 * Real.logb 2 (q : ℝ) ≤ (K : ℝ) * (w / (4 * ((L : ℝ) + 1))) ^ 2)
    (hB : 1 * K ≤ B_f)
    (ρ : MState (QubitVec n)) (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO : open scoped Matrix.Norms.L2Operator in ∀ i, ‖(O i).mat‖ ≤ 1)
    (V : Fin M → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n))
      ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup _ ℂ)
    (z : Fin D → ℝ)
    (hcp : ∀ i : Fin M, ∃ π : ProbDistribution (Fin D × (Fin K → QubitVec n)),
      probMap Prod.fst π = (samplerPOVM (V i) (hV i)).measure (ρ ⊗ᴹ^ K) ∧
      probMap Prod.snd π = probProdPi (fun _ => spectralLaw (O i) ρ) ∧
      probEvent π (fun p => 1 / (2 * Real.sqrt (K : ℝ)) < |z p.1 - copyAvgEig K (O i) p.2|) ≤ 1 / (X : ℝ))
    (p_mid : Fin M → ℝ) (Δ : ℝ) (hΔ : Δ = w / (4 * ((L : ℝ) + 1))) (k : ℕ) (σ : PeelingSigns M)
    (fresh : FreshL2EngineSpec) :
    let p_read : Fin M → ProbDistribution (Fin D) := fun i => (samplerPOVM (V i) (hV i)).measure (ρ ⊗ᴹ^ K)
    probExpect (AdaptiveBatchProtocol.protocolLaw
        (freshPeelingStageProto hM q X hq2 hXM (by omega) hB V hV z p_mid Δ k σ fresh) ρ)
      (fun σ' => stagePotential p_read z p_mid Δ (k + 1) (signsToReal σ')) ≤
      stagePotential p_read z p_mid Δ k (signsToReal σ) / (q : ℝ) + 66 * (M : ℝ) / (X : ℝ) := by
  subst hΔ
  intro p_read
  unfold freshPeelingStageProto
  rw [protocolLaw_protoLiftBlock]
  unfold AdaptiveBatchProtocol.protocolLaw AdaptiveBatchProtocol.outputLaw
  rw [probExpect_map, probExpect_transcriptLaw_protoMapOut
    (h := fun s => stagePotential p_read z p_mid (w / (4 * ((L : ℝ) + 1))) (k + 1) (signsToReal s))]
  exact (mistake_contraction_step_fresh hM hw0 hw2 hq2 hX256 hXM hK_bd ρ O hO p_read z hcp p_mid k σ _
    (fun i => (compiledEffect_bounds V hV _ (stageAccTable_le_one _ _ _ _ _) i).1)
    (fun i => (compiledEffect_bounds V hV _ (stageAccTable_le_one _ _ _ _ _) i).2)
    (fun i => compiledEffect_exp_val_eq_stageAlarmProb V hV _ _ _ _ _ _ i) _).2

/-- Assemble the concrete fresh single-pass peeling `AdaptiveBatchProtocol` from any
    state-independent family of level projective-phase samplers `(W_of, D_of, V_of, hV_of, z_of)`. -/
private lemma peeling_fresh_protocol_of_samplers {n M k_q : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (hkq : 1 ≤ k_q) (hkq_le : 2 ^ k_q ≤ max 2 M)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO : open scoped Matrix.Norms.L2Operator in ∀ i, ‖(O i).mat‖ ≤ 1)
    (W_of : Fin (peelingLevels ε) → Type)
    [∀ j, Fintype (W_of j)] [∀ j, DecidableEq (W_of j)] [∀ j, Zero (W_of j)]
    (D_of : Fin (peelingLevels ε) → ℕ) [∀ j, NeZero (D_of j)]
    (V_of : (j : Fin (peelingLevels ε)) → Fin M →
      Matrix ((W_of j × Fin (D_of j)) × (Fin (peelingK M k_q j.val (peelingLevels ε - 1 - j.val)) → QubitVec n))
        ((W_of j × Fin (D_of j)) × (Fin (peelingK M k_q j.val (peelingLevels ε - 1 - j.val)) → QubitVec n)) ℂ)
    (hV_of : ∀ j i, V_of j i ∈ Matrix.unitaryGroup _ ℂ)
    (z_of : (j : Fin (peelingLevels ε)) → Fin (D_of j) → ℝ)
    (hcp_of : ∀ (j : Fin (peelingLevels ε)) (ρ : MState (QubitVec n)) (i : Fin M),
      let l := peelingLevels ε - 1 - j.val
      ∃ π : ProbDistribution (Fin (D_of j) × (Fin (peelingK M k_q j.val l) → QubitVec n)),
        probMap Prod.fst π = (samplerPOVM (V_of j i) (hV_of j i)).measure (ρ ⊗ᴹ^ peelingK M k_q j.val l) ∧
        probMap Prod.snd π = probProdPi (fun _ => spectralLaw (O i) ρ) ∧
        probEvent π (fun p => 1 / (2 * Real.sqrt (peelingK M k_q j.val l : ℝ)) <
            |z_of j p.1 - copyAvgEig (peelingK M k_q j.val l) (O i) p.2|) ≤
          1 / (peelingX M l : ℝ))
    (fresh : FreshL2EngineSpec) :
    let J := peelingLevels ε
    let q : ℕ := 2 ^ k_q
    ∃ (B_f : ℕ) (P_f : AdaptiveBatchProtocol (QubitVec n) (Fin J → PeelingSigns M) B_f),
      (B_f : ℝ) ≤ (18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * Real.logb 2 (q : ℝ)) ∧
      (∀ tr : AdaptiveBatchProtocol.Transcript P_f,
        (AdaptiveBatchProtocol.transcriptCopies tr : ℝ) ≤
          (2 * 4096 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * fresh.C_fresh * (q : ℝ) ^ 2 *
            (paperLog (M : ℝ)) ^ 6 / (ε ^ 2 * (Real.logb 2 (q : ℝ)) ^ 2)) ∧
      (∀ ρ : MState (QubitVec n),
        probEvent (AdaptiveBatchProtocol.protocolLaw P_f ρ)
          (fun traj => ∃ i : Fin M, ε < |peelingMidAt J traj i - ρ.exp_val (O i)|) ≤
          1 / (10 * (M : ℝ) ^ 2)) := by
  intro J q
  have hq2 : 2 ≤ q := by
    have : 2 ^ 1 ≤ 2 ^ k_q := Nat.pow_le_pow_right (by norm_num) hkq
    simpa [q] using this
  let B_f : ℕ := Finset.univ.sup (fun j : Fin J => peelingK M k_q j.val (J - 1 - j.val))
  have hB_ge : ∀ j : Fin J, 1 * peelingK M k_q j.val (J - 1 - j.val) ≤ B_f := fun j => by
    rw [one_mul]; exact Finset.le_sup (f := fun j : Fin J => peelingK M k_q j.val (J - 1 - j.val)) (Finset.mem_univ j)
  let stageProto : (j : Fin J) → (Fin j.val → PeelingSigns M) →
      Fin (peelingStages M k_q (J - 1 - j.val)) → PeelingSigns M →
      AdaptiveBatchProtocol (QubitVec n) (PeelingSigns M) B_f := fun j hist k σ =>
    freshPeelingStageProto hM q (peelingX M (J - 1 - j.val)) hq2
      (peelingX_ge_bounds M (J - 1 - j.val)).2.2
      (by have := (peelingX_ge_bounds M (J - 1 - j.val)).2.1; omega)
      (hB_ge j) (V_of j) (hV_of j) (z_of j) (peelingMidAt j.val hist)
      (peelingDelta M k_q j.val (J - 1 - j.val)) k.val σ fresh
  let lvlProto : (j : Fin J) → (Fin j.val → PeelingSigns M) →
      AdaptiveBatchProtocol (QubitVec n) (PeelingSigns M) B_f := fun j hist =>
    protoIterStage (fun _ => true) (peelingStages M k_q (J - 1 - j.val)) (stageProto j hist)
  let P_f : AdaptiveBatchProtocol (QubitVec n) (Fin J → PeelingSigns M) B_f :=
    protoIterLevels J lvlProto
  obtain ⟨hf_b, hf_c, _⟩ := peeling_fresh_resource_bounds hM hε0 hε1 hMeps2 hkq hkq_le fresh.hC_fresh
  have hlogq_pos : 0 < Real.logb 2 (q : ℝ) := by
    dsimp only [q]; push_cast
    rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
    exact Nat.cast_pos.mpr (by omega)
  refine ⟨B_f, P_f, ?_, ?_, ?_⟩
  · refine nat_sup_cast_le (fun j : Fin J => peelingK M k_q j.val (J - 1 - j.val)) ?_ hf_b
    have : 0 ≤ paperLog (M : ℝ) := (paperLog_ge_one _).trans' zero_le_one
    positivity
  · intro tr
    have hcopies_sum : (AdaptiveBatchProtocol.transcriptCopies tr : ℝ) ≤
        ∑ j : Fin J, (peelingStages M k_q (J - 1 - j.val) : ℝ) *
          (fresh.C_fresh * (64 * (q : ℝ)) ^ 2 * (paperLog (peelingX M (J - 1 - j.val) : ℝ)) ^ 3) *
          (peelingK M k_q j.val (J - 1 - j.val) : ℝ) := by
      refine transcriptCopies_protoIterLevels_real_le J lvlProto
        (fun j => (peelingStages M k_q (J - 1 - j.val) : ℝ) *
          (fresh.C_fresh * (64 * (q : ℝ)) ^ 2 * (paperLog (peelingX M (J - 1 - j.val) : ℝ)) ^ 3) *
          (peelingK M k_q j.val (J - 1 - j.val) : ℝ))
        (fun j hist tr_lvl => ?_) tr
      have hstage_bd := transcriptCopies_protoIterStage_real_le (fun _ => true)
        (peelingStages M k_q (J - 1 - j.val)) (stageProto j hist)
        (fun _ => (fresh.C_fresh * (64 * (q : ℝ)) ^ 2 * (paperLog (peelingX M (J - 1 - j.val) : ℝ)) ^ 3) *
          (peelingK M k_q j.val (J - 1 - j.val) : ℝ))
        (fun k σ tr_st => freshPeelingStageProto_copies_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ tr_st) tr_lvl
      simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc] using hstage_bd
    exact hcopies_sum.trans hf_c
  · intro ρ
    let p_read : (j : Fin J) → Fin M → ProbDistribution (Fin (D_of j)) := fun j i =>
      (samplerPOVM (V_of j i) (hV_of j i)).measure (ρ ⊗ᴹ^ peelingK M k_q j.val (J - 1 - j.val))
    let stageK : (j : Fin J) → (Fin j.val → PeelingSigns M) →
        Fin (peelingStages M k_q (J - 1 - j.val)) →
        PeelingSigns M → ProbDistribution (PeelingSigns M) := fun j hist k σ =>
      AdaptiveBatchProtocol.protocolLaw (stageProto j hist k σ) ρ
    have hlaw_eq : AdaptiveBatchProtocol.protocolLaw P_f ρ =
        pathLaw J (fun j hist => markovChainLaw (fun _ => true)
          (peelingStages M k_q (J - 1 - j.val)) (stageK j hist)) := by
      unfold P_f lvlProto AdaptiveBatchProtocol.protocolLaw
      rw [outputLaw_protoIterLevels]
      congr 1; funext j hist
      rw [outputLaw_protoIterStage]; rfl
    rw [hlaw_eq]
    refine peeling_multi_level_fail_le hM hε0 hkq (fun j => kq_le_peelingAExp hkq_le _)
      ρ O hO (fun j => Fin (D_of j)) p_read z_of (fun j => hcp_of j ρ) stageK ?_
    intro j hist k σ
    let l := J - 1 - j.val
    have hw := peelingLevels_width_bounds hε0 j.isLt
    have hX_bd := peelingX_ge_bounds M l
    have hK_bd := peelingK_bounds hε0 j.isLt hkq (kq_le_peelingAExp hkq_le l)
    exact freshPeelingStageProto_contract hM hw.2.1 hw.2.2 q (peelingX M l) hq2 hX_bd.2.1 hX_bd.2.2
      hK_bd.2.1 (hB_ge j) ρ O hO (V_of j) (hV_of j) (z_of j) (hcp_of j ρ) (peelingMidAt j.val hist)
      (peelingDelta M k_q j.val l) rfl k.val σ fresh

/-- Opaque single-stage retained peeling seeded protocol at fixed `(K, X, Δ, p_mid, k, σ)`, keeping
    `isDefEq` instant inside `peeling_retained_protocol_of_samplers`. -/
private def retainedPeelingStageProto {n M K D B_r : ℕ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (X : ℕ)
    (hB : (Nat.ceil (1 + 65536 * (keepSteps (X : ℝ) : ℝ)) *
      Nat.ceil (20 * (keepSteps (X : ℝ) : ℝ) / (1 / (64 * ((2 : ℕ) : ℝ))))) * K ≤ B_r)
    (V : Fin M → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n))
      ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup _ ℂ)
    (z : Fin D → ℝ) (p_mid : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns M) :
    (Fin (keepSteps (X : ℝ)) → ℝ) → AdaptiveBatchProtocol (QubitVec n) (PeelingSigns M) B_r :=
  let η : ℝ := 1 / (64 * ((2 : ℕ) : ℝ))
  let T := keepSteps (X : ℝ)
  let h_avg := Nat.ceil (20 * (T : ℝ) / η)
  let B_blk := Nat.ceil (1 + 65536 * (T : ℝ))
  let b_star := min (4 * Real.sqrt 4096 / η) (2 * Real.sqrt 4096 * (M : ℝ) * (X : ℝ))
  let N_cnt := keepCounterCutoff T b_star
  let R := fun i => (1 / 2 : ℝ) • compiledEffect (b := 0) V hV (stageAccTable z p_mid Δ k σ) i
  seededLiftBlock K hB (keepSeedStageProto h_avg B_blk T N_cnt R b_star σ)

private lemma retainedPeelingStageProto_meas {n M K D B_r : ℕ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (X : ℕ)
    (hB : (Nat.ceil (1 + 65536 * (keepSteps (X : ℝ) : ℝ)) *
      Nat.ceil (20 * (keepSteps (X : ℝ) : ℝ) / (1 / (64 * ((2 : ℕ) : ℝ))))) * K ≤ B_r)
    (V : Fin M → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n))
      ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup _ ℂ)
    (z : Fin D → ℝ) (p_mid : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns M)
    (ρ : MState (QubitVec n)) (σ' : PeelingSigns M) :
    Measurable (fun u => (AdaptiveBatchProtocol.protocolLaw
      (retainedPeelingStageProto X hB V hV z p_mid Δ k σ u) ρ σ' : ℝ)) :=
  seededLiftBlock_meas K hB _ (keepSeedStageProto_meas _ _ _ _ _ _ _) ρ σ'

private lemma retainedPeelingStageProto_copies_le {n M K D B_r : ℕ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (X : ℕ)
    (hB : (Nat.ceil (1 + 65536 * (keepSteps (X : ℝ) : ℝ)) *
      Nat.ceil (20 * (keepSteps (X : ℝ) : ℝ) / (1 / (64 * ((2 : ℕ) : ℝ))))) * K ≤ B_r)
    (V : Fin M → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n))
      ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup _ ℂ)
    (z : Fin D → ℝ) (p_mid : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns M)
    (u : Fin (keepSteps (X : ℝ)) → ℝ)
    (tr : AdaptiveBatchProtocol.Transcript (retainedPeelingStageProto X hB V hV z p_mid Δ k σ u)) :
    (AdaptiveBatchProtocol.transcriptCopies tr : ℝ) ≤
      (1 + 20 * (keepStepsSpec (X : ℝ) : ℝ) / (1 / 128 : ℝ)) *
        (2 + 65536 * (keepStepsSpec (X : ℝ) : ℝ)) * (K : ℝ) := by
  unfold retainedPeelingStageProto at tr ⊢
  have h1 := transcriptCopies_protoLiftBlock_real_le K hB _
    (keepSeedStageProto_copies_real_le _ _ _ _ _ _ σ u) tr
  have h128 : (1 / (64 * ((2 : ℕ) : ℝ)) : ℝ) = (1 / 128 : ℝ) := by norm_num
  have hh : (Nat.ceil (20 * (keepSteps (X : ℝ) : ℝ) / (1 / (64 * ((2 : ℕ) : ℝ)))) : ℝ) ≤
      1 + 20 * (keepSteps (X : ℝ) : ℝ) / (1 / 128 : ℝ) := by
    rw [h128]
    linarith [Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 20 * (keepSteps (X : ℝ) : ℝ) / (1 / 128 : ℝ))]
  have hB' : (Nat.ceil (1 + 65536 * (keepSteps (X : ℝ) : ℝ)) : ℝ) ≤
      2 + 65536 * (keepSteps (X : ℝ) : ℝ) := by
    linarith [Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 1 + 65536 * (keepSteps (X : ℝ) : ℝ))]
  have hmul := mul_le_mul_of_nonneg_right (mul_le_mul hh hB' (Nat.cast_nonneg _) (by positivity))
    (Nat.cast_nonneg K)
  refine h1.trans ?_
  linarith [show (Nat.ceil (1 + 65536 * (keepSteps (X : ℝ) : ℝ)) : ℝ) *
      (Nat.ceil (20 * (keepSteps (X : ℝ) : ℝ) / (1 / (64 * ((2 : ℕ) : ℝ)))) : ℝ) * (K : ℝ) =
      (Nat.ceil (20 * (keepSteps (X : ℝ) : ℝ) / (1 / (64 * ((2 : ℕ) : ℝ)))) : ℝ) *
      (Nat.ceil (1 + 65536 * (keepSteps (X : ℝ) : ℝ)) : ℝ) * (K : ℝ) by ring]

private lemma retainedPeelingStageProto_contract {n M L K D B_r : ℕ} {w : ℝ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (hM : 1 ≤ M) (hw0 : 0 < w) (hw2 : w ≤ 2) (X : ℕ) (hX256 : 256 ≤ X) (hXM : M ≤ X)
    (hK_bd : 256 * Real.logb 2 ((2 : ℕ) : ℝ) ≤ (K : ℝ) * (w / (4 * ((L : ℝ) + 1))) ^ 2)
    (hB : (Nat.ceil (1 + 65536 * (keepSteps (X : ℝ) : ℝ)) *
      Nat.ceil (20 * (keepSteps (X : ℝ) : ℝ) / (1 / (64 * ((2 : ℕ) : ℝ))))) * K ≤ B_r)
    (ρ : MState (QubitVec n)) (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO : open scoped Matrix.Norms.L2Operator in ∀ i, ‖(O i).mat‖ ≤ 1)
    (V : Fin M → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n))
      ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup _ ℂ)
    (z : Fin D → ℝ)
    (hcp : ∀ i : Fin M, ∃ π : ProbDistribution (Fin D × (Fin K → QubitVec n)),
      probMap Prod.fst π = (samplerPOVM (V i) (hV i)).measure (ρ ⊗ᴹ^ K) ∧
      probMap Prod.snd π = probProdPi (fun _ => spectralLaw (O i) ρ) ∧
      probEvent π (fun p => 1 / (2 * Real.sqrt (K : ℝ)) < |z p.1 - copyAvgEig K (O i) p.2|) ≤ 1 / (X : ℝ))
    (p_mid : Fin M → ℝ) (Δ : ℝ) (hΔ : Δ = w / (4 * ((L : ℝ) + 1))) (k : ℕ) (σ : PeelingSigns M) :
    let p_read : Fin M → ProbDistribution (Fin D) := fun i => (samplerPOVM (V i) (hV i)).measure (ρ ⊗ᴹ^ K)
    probExpect (avgOutputLaw (retainedPeelingStageProto X hB V hV z p_mid Δ k σ)
        (retainedPeelingStageProto_meas X hB V hV z p_mid Δ k σ) ρ)
      (fun σ' => stagePotential p_read z p_mid Δ (k + 1) (signsToReal σ')) ≤
      stagePotential p_read z p_mid Δ k (signsToReal σ) / ((2 ^ 1 : ℕ) : ℝ) + 66 * (M : ℝ) / (X : ℝ) := by
  subst hΔ
  intro p_read
  have hlaw : avgOutputLaw (retainedPeelingStageProto X hB V hV z p_mid (w / (4 * ((L : ℝ) + 1))) k σ)
      (retainedPeelingStageProto_meas X hB V hV z p_mid (w / (4 * ((L : ℝ) + 1))) k σ) ρ =
      avgOutputLaw (keepSeedStageProto
        (Nat.ceil (20 * (keepSteps (X : ℝ) : ℝ) / (1 / (64 * ((2 : ℕ) : ℝ)))))
        (Nat.ceil (1 + 65536 * (keepSteps (X : ℝ) : ℝ)))
        (keepSteps (X : ℝ))
        (keepCounterCutoff (keepSteps (X : ℝ))
          (min (4 * Real.sqrt 4096 / (1 / (64 * ((2 : ℕ) : ℝ)))) (2 * Real.sqrt 4096 * (M : ℝ) * (X : ℝ))))
        (fun i => (1 / 2 : ℝ) • compiledEffect (b := 0) V hV (stageAccTable z p_mid (w / (4 * ((L : ℝ) + 1))) k σ) i)
        (min (4 * Real.sqrt 4096 / (1 / (64 * ((2 : ℕ) : ℝ)))) (2 * Real.sqrt 4096 * (M : ℝ) * (X : ℝ)))
        σ)
        (keepSeedStageProto_meas _ _ _ _ _ _ _) (ρ ⊗ᴹ^ K) :=
    avgOutputLaw_seededLiftBlock K hB _ (keepSeedStageProto_meas _ _ _ _ _ _ _) ρ
  rw [hlaw, pow_one]
  exact mistake_contraction_step_retained hM hw0 hw2 (q := 2) le_rfl hX256 hXM hK_bd
    ρ O hO p_read z hcp p_mid k σ _
    (fun i => (compiledEffect_bounds V hV _ (stageAccTable_le_one _ _ _ _ _) i).1)
    (fun i => (compiledEffect_bounds V hV _ (stageAccTable_le_one _ _ _ _ _) i).2)
    (fun i => compiledEffect_exp_val_eq_stageAlarmProb V hV _ _ _ _ _ _ i)

/-- Assemble the concrete retained (`q = 2`) single-pass peeling seeded `AdaptiveBatchProtocol`
    directly from certified `WUP.WeakMeasurement.RetainedBatch.thm_keep` Part (d) and any
    state-independent family of level projective-phase samplers. -/
private lemma peeling_retained_protocol_of_samplers {n M S : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (hS : 1 ≤ S) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO : open scoped Matrix.Norms.L2Operator in ∀ i, ‖(O i).mat‖ ≤ 1)
    (W_of : Fin (peelingLevels ε) → Type)
    [∀ j, Fintype (W_of j)] [∀ j, DecidableEq (W_of j)] [∀ j, Zero (W_of j)]
    (D_of : Fin (peelingLevels ε) → ℕ) [∀ j, NeZero (D_of j)]
    (V_of : (j : Fin (peelingLevels ε)) → Fin M →
      Matrix ((W_of j × Fin (D_of j)) × (Fin (peelingK M 1 j.val (peelingLevels ε - 1 - j.val)) → QubitVec n))
        ((W_of j × Fin (D_of j)) × (Fin (peelingK M 1 j.val (peelingLevels ε - 1 - j.val)) → QubitVec n)) ℂ)
    (hV_of : ∀ j i, V_of j i ∈ Matrix.unitaryGroup _ ℂ)
    (z_of : (j : Fin (peelingLevels ε)) → Fin (D_of j) → ℝ)
    (hcp_of : ∀ (j : Fin (peelingLevels ε)) (ρ : MState (QubitVec n)) (i : Fin M),
      let l := peelingLevels ε - 1 - j.val
      ∃ π : ProbDistribution (Fin (D_of j) × (Fin (peelingK M 1 j.val l) → QubitVec n)),
        probMap Prod.fst π = (samplerPOVM (V_of j i) (hV_of j i)).measure (ρ ⊗ᴹ^ peelingK M 1 j.val l) ∧
        probMap Prod.snd π = probProdPi (fun _ => spectralLaw (O i) ρ) ∧
        probEvent π (fun p => 1 / (2 * Real.sqrt (peelingK M 1 j.val l : ℝ)) <
            |z_of j p.1 - copyAvgEig (peelingK M 1 j.val l) (O i) p.2|) ≤
          1 / (peelingX M l : ℝ)) :
    let J := peelingLevels ε
    ∃ (B_r S_r : ℕ)
      (P_r : (Fin S_r → ℝ) → AdaptiveBatchProtocol (QubitVec n) (Fin J → PeelingSigns M) B_r)
      (hmeas : ∀ (ρ : MState (QubitVec n)) (traj : Fin J → PeelingSigns M),
        Measurable (fun u => (AdaptiveBatchProtocol.protocolLaw (P_r u) ρ traj : ℝ))),
      (B_r : ℝ) ≤ (10241 * 262146 * 18504 * 40 ^ 4 * 18 ^ 4 : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε ^ 2 ∧
      (∀ (u : Fin S_r → ℝ) (tr : AdaptiveBatchProtocol.Transcript (P_r u)),
        (AdaptiveBatchProtocol.transcriptCopies tr : ℝ) ≤
          (10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) * (paperLog (M : ℝ)) ^ 5 / ε ^ 2) ∧
      (∀ ρ : MState (QubitVec n),
        probEvent (avgOutputLaw P_r hmeas ρ)
          (fun traj => ∃ i : Fin M, ε < |peelingMidAt J traj i - ρ.exp_val (O i)|) ≤
          1 / (10 * (M : ℝ) ^ 2)) := by
  intro J
  have h1_le_max : 2 ^ 1 ≤ max 2 M := by omega
  let B_r : ℕ := Finset.univ.sup (fun j : Fin J =>
    (Nat.ceil (1 + 65536 * (keepSteps (peelingX M (J - 1 - j.val) : ℝ) : ℝ)) *
      Nat.ceil (20 * (keepSteps (peelingX M (J - 1 - j.val) : ℝ) : ℝ) / (1 / (64 * ((2 : ℕ) : ℝ))))) *
      peelingK M 1 j.val (J - 1 - j.val))
  have hB_ge : ∀ j : Fin J,
      (Nat.ceil (1 + 65536 * (keepSteps (peelingX M (J - 1 - j.val) : ℝ) : ℝ)) *
        Nat.ceil (20 * (keepSteps (peelingX M (J - 1 - j.val) : ℝ) : ℝ) / (1 / (64 * ((2 : ℕ) : ℝ))))) *
        peelingK M 1 j.val (J - 1 - j.val) ≤ B_r :=
    fun j => Finset.le_sup (f := fun j : Fin J =>
      (Nat.ceil (1 + 65536 * (keepSteps (peelingX M (J - 1 - j.val) : ℝ) : ℝ)) *
        Nat.ceil (20 * (keepSteps (peelingX M (J - 1 - j.val) : ℝ) : ℝ) / (1 / (64 * ((2 : ℕ) : ℝ))))) *
        peelingK M 1 j.val (J - 1 - j.val)) (Finset.mem_univ j)
  let S_of : Fin J → ℕ := fun j =>
    mulSeeds (keepSteps (peelingX M (J - 1 - j.val) : ℝ)) (peelingStages M 1 (J - 1 - j.val))
  let S_r : ℕ := sumSeeds J S_of
  let stageProto : (j : Fin J) → (Fin j.val → PeelingSigns M) →
      Fin (peelingStages M 1 (J - 1 - j.val)) → PeelingSigns M →
      (Fin (keepSteps (peelingX M (J - 1 - j.val) : ℝ)) → ℝ) →
      AdaptiveBatchProtocol (QubitVec n) (PeelingSigns M) B_r :=
    fun j hist k σ =>
      retainedPeelingStageProto (peelingX M (J - 1 - j.val)) (hB_ge j)
        (V_of j) (hV_of j) (z_of j) (peelingMidAt j.val hist)
        (peelingDelta M 1 j.val (J - 1 - j.val)) k.val σ
  have hstage_meas : ∀ j hist k σ (ρ : MState (QubitVec n)) (σ' : PeelingSigns M),
      Measurable (fun u => (AdaptiveBatchProtocol.protocolLaw (stageProto j hist k σ u) ρ σ' : ℝ)) :=
    fun j hist k σ => retainedPeelingStageProto_meas _ _ _ _ _ _ _ _ _
  let lvlProto : (j : Fin J) → (Fin j.val → PeelingSigns M) →
      (Fin (S_of j) → ℝ) → AdaptiveBatchProtocol (QubitVec n) (PeelingSigns M) B_r := fun j hist =>
    seededIterStage (fun _ => true) (peelingStages M 1 (J - 1 - j.val)) (stageProto j hist)
  have hlvl_meas : ∀ j hist (ρ : MState (QubitVec n)) (σ' : PeelingSigns M),
      Measurable (fun u => (AdaptiveBatchProtocol.protocolLaw (lvlProto j hist u) ρ σ' : ℝ)) :=
    fun j hist => seededIterStage_meas _ _ _ (hstage_meas j hist)
  let P_r : (Fin S_r → ℝ) → AdaptiveBatchProtocol (QubitVec n) (Fin J → PeelingSigns M) B_r :=
    seededIterLevels J S_of lvlProto
  have hmeas : ∀ (ρ : MState (QubitVec n)) (traj : Fin J → PeelingSigns M),
      Measurable (fun u => (AdaptiveBatchProtocol.protocolLaw (P_r u) ρ traj : ℝ)) :=
    seededIterLevels_meas J S_of lvlProto hlvl_meas
  obtain ⟨hr_b, hr_c, _⟩ := peeling_retained_resource_bounds hM hS hε0 hε1 hMeps2
  refine ⟨B_r, S_r, P_r, hmeas, ?_, ?_, ?_⟩
  · refine nat_sup_cast_le _ (by have := paperLog_ge_one (M : ℝ); positivity) fun j => ?_
    set l := J - 1 - j.val
    have h128 : (1 / (64 * ((2 : ℕ) : ℝ)) : ℝ) = (1 / 128 : ℝ) := by norm_num
    have hh : (Nat.ceil (20 * (keepSteps (peelingX M l : ℝ) : ℝ) / (1 / (64 * ((2 : ℕ) : ℝ)))) : ℝ) ≤
        1 + 20 * (keepStepsSpec (peelingX M l : ℝ) : ℝ) / (1 / 128 : ℝ) := by
      rw [h128]
      linarith [Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 20 * (keepSteps (peelingX M l : ℝ) : ℝ) / (1 / 128 : ℝ))]
    have hB' : (Nat.ceil (1 + 65536 * (keepSteps (peelingX M l : ℝ) : ℝ)) : ℝ) ≤
        2 + 65536 * (keepStepsSpec (peelingX M l : ℝ) : ℝ) := by
      linarith [Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 1 + 65536 * (keepSteps (peelingX M l : ℝ) : ℝ))]
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul hh hB' (Nat.cast_nonneg _) (by positivity))
      (Nat.cast_nonneg (peelingK M 1 j.val l))
    have hrew : (((Nat.ceil (1 + 65536 * (keepSteps (peelingX M l : ℝ) : ℝ)) *
        Nat.ceil (20 * (keepSteps (peelingX M l : ℝ) : ℝ) / (1 / (64 * ((2 : ℕ) : ℝ))))) *
        peelingK M 1 j.val l : ℕ) : ℝ) =
        (Nat.ceil (20 * (keepSteps (peelingX M l : ℝ) : ℝ) / (1 / (64 * ((2 : ℕ) : ℝ)))) : ℝ) *
        (Nat.ceil (1 + 65536 * (keepSteps (peelingX M l : ℝ) : ℝ)) : ℝ) *
        (peelingK M 1 j.val l : ℝ) := by push_cast; ring
    rw [hrew]
    exact hmul.trans (hr_b j)
  · intro u tr
    have hcopies_sum : (AdaptiveBatchProtocol.transcriptCopies tr : ℝ) ≤
        ∑ j : Fin J, (peelingStages M 1 (J - 1 - j.val) : ℝ) *
          (1 + 20 * (keepStepsSpec (peelingX M (J - 1 - j.val) : ℝ) : ℝ) / (1 / 128 : ℝ)) *
          (2 + 65536 * (keepStepsSpec (peelingX M (J - 1 - j.val) : ℝ) : ℝ)) *
          (peelingK M 1 j.val (J - 1 - j.val) : ℝ) := by
      refine seededIterLevels_copies_real_le J S_of lvlProto
        (fun j => (peelingStages M 1 (J - 1 - j.val) : ℝ) *
          (1 + 20 * (keepStepsSpec (peelingX M (J - 1 - j.val) : ℝ) : ℝ) / (1 / 128 : ℝ)) *
          (2 + 65536 * (keepStepsSpec (peelingX M (J - 1 - j.val) : ℝ) : ℝ)) *
          (peelingK M 1 j.val (J - 1 - j.val) : ℝ))
        (fun j hist u_lvl tr_lvl => ?_) u tr
      set l := J - 1 - j.val
      have hst := seededIterStage_copies_real_le (fun _ => true) (peelingStages M 1 l) (stageProto j hist)
        (fun _ => (1 + 20 * (keepStepsSpec (peelingX M l : ℝ) : ℝ) / (1 / 128 : ℝ)) *
          (2 + 65536 * (keepStepsSpec (peelingX M l : ℝ) : ℝ)) * (peelingK M 1 j.val l : ℝ))
        (fun k σ u_st tr_st => retainedPeelingStageProto_copies_le _ _ _ _ _ _ _ _ _ u_st tr_st) u_lvl tr_lvl
      simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc] using hst
    exact hcopies_sum.trans hr_c
  · intro ρ
    let p_read : (j : Fin J) → Fin M → ProbDistribution (Fin (D_of j)) := fun j i =>
      (samplerPOVM (V_of j i) (hV_of j i)).measure (ρ ⊗ᴹ^ peelingK M 1 j.val (J - 1 - j.val))
    let stageK : (j : Fin J) → (Fin j.val → PeelingSigns M) →
        Fin (peelingStages M 1 (J - 1 - j.val)) →
        PeelingSigns M → ProbDistribution (PeelingSigns M) := fun j hist k σ =>
      avgOutputLaw (stageProto j hist k σ) (hstage_meas j hist k σ) ρ
    have hlaw_eq : avgOutputLaw P_r hmeas ρ =
        pathLaw J (fun j hist => markovChainLaw (fun _ => true)
          (peelingStages M 1 (J - 1 - j.val)) (stageK j hist)) := by
      unfold P_r
      rw [avgOutputLaw_seededIterLevels]
      congr 1; funext j hist
      exact avgOutputLaw_seededIterStage _ _ _ (hstage_meas j hist) ρ
    rw [hlaw_eq]
    refine peeling_multi_level_fail_le hM hε0 le_rfl (fun j => kq_le_peelingAExp h1_le_max _)
      ρ O hO (fun j => Fin (D_of j)) p_read z_of (fun j => hcp_of j ρ) stageK ?_
    intro j hist k σ
    let l := J - 1 - j.val
    have hw := peelingLevels_width_bounds hε0 j.isLt
    have hX_bd := peelingX_ge_bounds M l
    have hK_bd := peelingK_bounds hε0 j.isLt le_rfl (kq_le_peelingAExp h1_le_max l)
    exact retainedPeelingStageProto_contract hM hw.2.1 hw.2.2 (peelingX M l) hX_bd.2.1 hX_bd.2.2
      (by simpa [peelingDelta] using hK_bd.2.1) (hB_ge j) ρ O hO (V_of j) (hV_of j) (z_of j) (hcp_of j ρ)
      (peelingMidAt j.val hist) (peelingDelta M 1 j.val l) rfl k.val σ

/-- **Proposition H.3 (Ideal Unconditional Single-Pass Peeling, `prop:single-pass-peeling` / `cor:keep`,
    `sec_general_st.tex:119-156`):**
    Completely unconditional (NO `SolovayKitaevSpec`, NO `RetainedL2EngineSpec` — retained branch is
    wired DIRECTLY to certified `WUP.WeakMeasurement.RetainedBatch.thm_keep` Part (d)!).
    Constructs genuine state-independent `AdaptiveBatchProtocol` objects BEFORE `∀ ρ : MState (QubitVec n)`:
    1. Fresh (`q = 2^k_q`): `∃ B_f P_f` with `B_f ≤ O(ε^{-2} log^2 M / log q)`,
       `∀ tr, transcriptCopies tr ≤ O(C_fresh * q^2 ε^{-2} log^6 M / log^2 q)`, shot bound, and
       `∀ ρ`, failure `≤ 1 / (10 M^2)` on `protocolLaw P_f ρ`.
    2. Retained (`q = 2`): `∃ B_r S_r P_r hmeas` with `B_r ≤ O(ε^{-2} log^4 M)`,
       `∀ u tr, transcriptCopies tr ≤ O(ε^{-2} log^5 M)`, extra qubits `O(S + M + log(M / ε))`, and
       `∀ ρ`, failure `≤ 1 / (10 M^2)` on `avgOutputLaw P_r hmeas ρ` (= `avgBox S_r` of `P_r u`'s failure). -/
theorem prop_single_pass_peeling_ideal_of_engine {n M S k_q : ℕ} {ε : ℝ}
    (hn : 1 ≤ n) (hM : 1 ≤ M) (hS : 1 ≤ S)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (hkq : 1 ≤ k_q) (hkq_le : 2 ^ k_q ≤ max 2 M)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO : open scoped Matrix.Norms.L2Operator in ∀ i, ‖(O i).mat‖ ≤ 1)
    (fresh : FreshL2EngineSpec) :
    let J := peelingLevels ε
    let q : ℕ := 2 ^ k_q
    -- (1) Fresh single-pass peeling (`q = 2^k_q`): genuine state-independent `AdaptiveBatchProtocol`
    (∃ (B_f : ℕ) (P_f : AdaptiveBatchProtocol (QubitVec n) (Fin J → PeelingSigns M) B_f),
      (B_f : ℝ) ≤ (18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * Real.logb 2 (q : ℝ)) ∧
      (∀ tr : AdaptiveBatchProtocol.Transcript P_f,
        (AdaptiveBatchProtocol.transcriptCopies tr : ℝ) ≤
          (2 * 4096 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * fresh.C_fresh * (q : ℝ) ^ 2 *
            (paperLog (M : ℝ)) ^ 6 / (ε ^ 2 * (Real.logb 2 (q : ℝ)) ^ 2)) ∧
      (∑ j : Fin J, (peelingStages M k_q (J - 1 - j.val) : ℝ) *
          (fresh.C_fresh * (64 * (q : ℝ)) ^ 2 * (paperLog (peelingX M (J - 1 - j.val) : ℝ)) ^ 3) ≤
        (4 * 2 * 4096 * 18 ^ 4 : ℝ) * fresh.C_fresh * (q : ℝ) ^ 2 * (paperLog ((M : ℝ) / ε)) ^ 5) ∧
      (∀ ρ : MState (QubitVec n),
        probEvent (AdaptiveBatchProtocol.protocolLaw P_f ρ)
          (fun traj => ∃ i : Fin M, ε < |peelingMidAt J traj i - ρ.exp_val (O i)|) ≤
          1 / (10 * (M : ℝ) ^ 2))) ∧
    -- (2) Retained single-pass peeling (`q = 2`): genuine state-independent seeded `AdaptiveBatchProtocol`
    --     directly from certified `WUP.WeakMeasurement.RetainedBatch.thm_keep` Part (d)!
    (∃ (B_r S_r : ℕ)
      (P_r : (Fin S_r → ℝ) → AdaptiveBatchProtocol (QubitVec n) (Fin J → PeelingSigns M) B_r)
      (hmeas : ∀ (ρ : MState (QubitVec n)) (traj : Fin J → PeelingSigns M),
        Measurable (fun u => (AdaptiveBatchProtocol.protocolLaw (P_r u) ρ traj : ℝ))),
      (B_r : ℝ) ≤ (10241 * 262146 * 18504 * 40 ^ 4 * 18 ^ 4 : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε ^ 2 ∧
      (∀ (u : Fin S_r → ℝ) (tr : AdaptiveBatchProtocol.Transcript (P_r u)),
        (AdaptiveBatchProtocol.transcriptCopies tr : ℝ) ≤
          (10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) * (paperLog (M : ℝ)) ^ 5 / ε ^ 2) ∧
      (∀ j : Fin J,
        let l := J - 1 - j.val
        let P_comp : ℕ := Nat.ceil (64 * 4096 * (32768 : ℝ) ^ 2 * (M : ℝ)) +
          16 * keepStepsSpec (peelingX M l : ℝ)
        (2 * (M + P_comp) : ℝ) + 75 * ((S : ℝ) + 450 * paperLog ((M : ℝ) / ε)) ≤
          (2 : ℝ) ^ (50 : ℕ) * ((S : ℝ) + (M : ℝ) + paperLog ((M : ℝ) / ε))) ∧
      (∀ ρ : MState (QubitVec n),
        probEvent (avgOutputLaw P_r hmeas ρ)
          (fun traj => ∃ i : Fin M, ε < |peelingMidAt J traj i - ρ.exp_val (O i)|) ≤
          1 / (10 * (M : ℝ) ^ 2))) := by
  intro J q
  have mkIdeal : ∀ (k_q' : ℕ) (j : Fin J),
      let l := J - 1 - j.val
      let K_j := peelingK M k_q' j.val l
      let m_j := 2 ^ Nat.clog 2 ⌈64 * Real.sqrt (K_j : ℝ)⌉₊
      let D_j := 2 ^ Nat.clog 2 ((1 + peelingAExp M l) * m_j)
      let s_j := Nat.clog 2 ⌈4 * Real.sqrt (K_j : ℝ)⌉₊
      have hD_pos : 0 < D_j := Nat.pow_pos Nat.zero_lt_two
      let V_id : Fin M → Matrix ((Unit × Fin D_j) × (Fin K_j → QubitVec n))
          ((Unit × Fin D_j) × (Fin K_j → QubitVec n)) ℂ :=
        fun i => idealPhaseUnitary (K := K_j) (O i) m_j (1 + peelingAExp M l) D_j hD_pos
      have hV_id : ∀ i, V_id i ∈ Matrix.unitaryGroup ((Unit × Fin D_j) × (Fin K_j → QubitVec n)) ℂ :=
        fun i => idealPhaseUnitary_unitary (O i) (Nat.pow_pos Nat.zero_lt_two) (by omega)
          (Nat.le_pow_clog (by norm_num) _)
      ∀ (ρ : MState (QubitVec n)) (i : Fin M),
        ∃ π : ProbDistribution (Fin D_j × (Fin K_j → QubitVec n)),
          probMap Prod.fst π = (samplerPOVM (V_id i) (hV_id i)).measure (ρ ⊗ᴹ^ K_j) ∧
          probMap Prod.snd π = probProdPi (fun _ => spectralLaw (O i) ρ) ∧
          probEvent π (fun p => 1 / (2 * Real.sqrt (K_j : ℝ)) <
              |dyadicPhase s_j D_j p.1 - copyAvgEig K_j (O i) p.2|) ≤
            1 / (peelingX M l : ℝ) := by
    intro k_q' j l K_j m_j D_j s_j hD_pos V_id hV_id ρ i
    have hK_ge1 : 1 ≤ K_j := Nat.one_le_pow _ _ (by norm_num)
    have ha_ge1 : 1 ≤ peelingAExp M l := by unfold peelingAExp; omega
    have hm_ge : 64 * Real.sqrt (K_j : ℝ) ≤ (m_j : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_pow_clog (by norm_num) _)
    have hD_ge : (1 + peelingAExp M l) * m_j ≤ D_j := Nat.le_pow_clog (by norm_num) _
    have hs_ge : 4 * Real.sqrt (K_j : ℝ) ≤ (2 : ℝ) ^ s_j :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_pow_clog (by norm_num) _)
    obtain ⟨⟨π, hπ1, hπ2, hπ_bad⟩, _⟩ :=
      lem_projective_phase_ideal hK_ge1 ha_ge1 hm_ge hD_ge hs_ge (O i) (hO i) ρ
    refine ⟨π, hπ1, hπ2, hπ_bad.trans ?_⟩
    have hXpos : (0 : ℝ) < (peelingX M l : ℝ) := by unfold peelingX; positivity
    exact div_le_div_of_nonneg_left zero_le_one hXpos (by unfold peelingX; linarith)
  let D_f : Fin J → ℕ := fun j =>
    2 ^ Nat.clog 2 ((1 + peelingAExp M (J - 1 - j.val)) *
      2 ^ Nat.clog 2 ⌈64 * Real.sqrt (peelingK M k_q j.val (J - 1 - j.val) : ℝ)⌉₊)
  have : ∀ j : Fin J, NeZero (D_f j) := fun _ => ⟨(Nat.pow_pos Nat.zero_lt_two).ne'⟩
  let V_f := fun j i => idealPhaseUnitary (K := peelingK M k_q j.val (J - 1 - j.val)) (O i)
    (2 ^ Nat.clog 2 ⌈64 * Real.sqrt (peelingK M k_q j.val (J - 1 - j.val) : ℝ)⌉₊)
    (1 + peelingAExp M (J - 1 - j.val)) (D_f j) (Nat.pow_pos Nat.zero_lt_two)
  have hV_f : ∀ j i, V_f j i ∈ Matrix.unitaryGroup _ ℂ := fun j i =>
    idealPhaseUnitary_unitary (O i) (Nat.pow_pos Nat.zero_lt_two) (by omega)
      (Nat.le_pow_clog (by norm_num) _)
  let z_f := fun j => dyadicPhase (Nat.clog 2 ⌈4 * Real.sqrt (peelingK M k_q j.val (J - 1 - j.val) : ℝ)⌉₊) (D_f j)
  obtain ⟨B_f, P_f, hBf_bd, hPf_copies, hPf_fail⟩ :=
    peeling_fresh_protocol_of_samplers hM hε0 hε1 hMeps2 hkq hkq_le O hO
      (fun _ => Unit) D_f V_f hV_f z_f (fun j => mkIdeal k_q j) fresh
  let D_r : Fin J → ℕ := fun j =>
    2 ^ Nat.clog 2 ((1 + peelingAExp M (J - 1 - j.val)) *
      2 ^ Nat.clog 2 ⌈64 * Real.sqrt (peelingK M 1 j.val (J - 1 - j.val) : ℝ)⌉₊)
  have : ∀ j : Fin J, NeZero (D_r j) := fun _ => ⟨(Nat.pow_pos Nat.zero_lt_two).ne'⟩
  let V_r := fun j i => idealPhaseUnitary (K := peelingK M 1 j.val (J - 1 - j.val)) (O i)
    (2 ^ Nat.clog 2 ⌈64 * Real.sqrt (peelingK M 1 j.val (J - 1 - j.val) : ℝ)⌉₊)
    (1 + peelingAExp M (J - 1 - j.val)) (D_r j) (Nat.pow_pos Nat.zero_lt_two)
  have hV_r : ∀ j i, V_r j i ∈ Matrix.unitaryGroup _ ℂ := fun j i =>
    idealPhaseUnitary_unitary (O i) (Nat.pow_pos Nat.zero_lt_two) (by omega)
      (Nat.le_pow_clog (by norm_num) _)
  let z_r := fun j => dyadicPhase (Nat.clog 2 ⌈4 * Real.sqrt (peelingK M 1 j.val (J - 1 - j.val) : ℝ)⌉₊) (D_r j)
  obtain ⟨B_r, S_r, P_r, hmeas_r, hBr_bd, hPr_copies, hPr_fail⟩ :=
    peeling_retained_protocol_of_samplers hM hS hε0 hε1 hMeps2 O hO
      (fun _ => Unit) D_r V_r hV_r z_r (fun j => mkIdeal 1 j)
  have hf_s := (peeling_fresh_resource_bounds hM hε0 hε1 hMeps2 hkq hkq_le fresh.hC_fresh).2.2
  have hr_q := (peeling_retained_resource_bounds hM hS hε0 hε1 hMeps2).2.2
  exact ⟨⟨B_f, P_f, hBf_bd, hPf_copies, hf_s, hPf_fail⟩,
         ⟨B_r, S_r, P_r, hmeas_r, hBr_bd, hPr_copies, hr_q, hPr_fail⟩⟩

/-- Bundled state-independent compiled projective-phase sampler at peeling level `(k_q, j)` built from
    `lem_projective_phase` (depends ONLY on `O, U_O, sk`, NEVER on `ρ`!). -/
structure CompiledLevelSampler {n M a S : ℕ} {ε : ℝ}
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (sk : SolovayKitaevSpec) (k_q j l : ℕ) where
  W_anc : Type
  instFintypeW : Fintype W_anc
  instDecEqW : DecidableEq W_anc
  instZeroW : Zero W_anc
  D_out : ℕ
  instNeZeroD : NeZero D_out
  V : Fin M → Matrix ((W_anc × Fin D_out) × (Fin (peelingK M k_q j l) → QubitVec n))
      ((W_anc × Fin D_out) × (Fin (peelingK M k_q j l) → QubitVec n)) ℂ
  hV : ∀ i, V i ∈ Matrix.unitaryGroup
      ((W_anc × Fin D_out) × (Fin (peelingK M k_q j l) → QubitVec n)) ℂ
  z : Fin D_out → ℝ
  hcouple : ∀ (ρ : MState (QubitVec n)) (i : Fin M),
    ∃ π : ProbDistribution (Fin D_out × (Fin (peelingK M k_q j l) → QubitVec n)),
      probMap Prod.fst π = (samplerPOVM (V i) (hV i)).measure (ρ ⊗ᴹ^ peelingK M k_q j l) ∧
      probMap Prod.snd π = probProdPi (fun _ => spectralLaw (O i) ρ) ∧
      probEvent π (fun p => 1 / (2 * Real.sqrt (peelingK M k_q j l : ℝ)) <
          |z p.1 - copyAvgEig (peelingK M k_q j l) (O i) p.2|) ≤
        1 / (peelingX M l : ℝ)
  hgate : ((projectivePhaseResources n M (peelingKExp M k_q j l) (peelingAExp M l) a S 0 sk).cliffordTGates : ℝ) ≤
    sk.constC * (4 : ℝ) ^ sk.polyDeg * 22000000 * (35 : ℝ) ^ sk.polyDeg *
      ((peelingK M k_q j l : ℝ) * (n : ℝ) + Real.sqrt (peelingK M k_q j l : ℝ) * (M : ℝ) * (S : ℝ)) *
      (paperLog (max 2 ((M : ℝ) * (peelingK M k_q j l : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) *
        (peelingX M l : ℝ) / ε))) ^ (sk.polyDeg + 3)
  haux : ((projectivePhaseResources n M (peelingKExp M k_q j l) (peelingAExp M l) a S 0 sk).auxQubits : ℝ) ≤
    75 * ((S : ℝ) + 450 * paperLog ((M : ℝ) / ε))

attribute [instance] CompiledLevelSampler.instFintypeW CompiledLevelSampler.instDecEqW
  CompiledLevelSampler.instZeroW CompiledLevelSampler.instNeZeroD

/-- Construct a state-independent `CompiledLevelSampler` at level `(k_q, j)` directly from
    `lem_projective_phase` (ZERO dependence on `ρ`!). -/
theorem compiled_peeling_level_sampler {n M a S k_q : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (haS : a ≤ S) (hS : 1 ≤ S)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (hkq : 1 ≤ k_q) (hkq_le : 2 ^ k_q ≤ max 2 M)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO : open scoped Matrix.Norms.L2Operator in ∀ i, ‖(O i).mat‖ ≤ 1)
    (U_O : Fin M → Matrix (QubitVec a × QubitVec n) (QubitVec a × QubitVec n) ℂ)
    (hU_O : ∀ i, U_O i ∈ Matrix.unitaryGroup (QubitVec a × QubitVec n) ℂ)
    (hU_zb : ∀ i, zeroBlock (U_O i) = (O i).mat)
    (sk : SolovayKitaevSpec)
    (j : Fin (peelingLevels ε)) :
    Nonempty (CompiledLevelSampler (a := a) (S := S) (ε := ε) O sk k_q j.val
      (peelingLevels ε - 1 - j.val)) := by
  classical
  set l : ℕ := peelingLevels ε - 1 - j.val
  set kExp : ℕ := peelingKExp M k_q j.val l
  set xExp : ℕ := peelingAExp M l
  have hk1 : 1 ≤ kExp := le_max_left _ _
  have hx1 : 1 ≤ xExp := by dsimp only [xExp, peelingAExp]; omega
  have hpoly := peeling_polyK_bounds hM hε0 hε1 hMeps2 j.isLt hkq (kq_le_peelingAExp hkq_le l)
  have htransport : ∀ {K₁ K₂ : ℕ} (_hEq : K₁ = K₂)
      {W_t : Type} [Fintype W_t] [DecidableEq W_t] [Zero W_t]
      {D_t : ℕ} [NeZero D_t]
      (V₁ : Fin M → Matrix ((W_t × Fin D_t) × (Fin K₁ → QubitVec n))
        ((W_t × Fin D_t) × (Fin K₁ → QubitVec n)) ℂ)
      (hV₁ : ∀ i, V₁ i ∈ Matrix.unitaryGroup ((W_t × Fin D_t) × (Fin K₁ → QubitVec n)) ℂ)
      (z_t : Fin D_t → ℝ),
      (∀ (ρ : MState (QubitVec n)) (i : Fin M),
        ∃ π : ProbDistribution (Fin D_t × (Fin K₁ → QubitVec n)),
          probMap Prod.fst π = (samplerPOVM (V₁ i) (hV₁ i)).measure (ρ ⊗ᴹ^ K₁) ∧
          probMap Prod.snd π = probProdPi (fun _ => spectralLaw (O i) ρ) ∧
          probEvent π (fun p => 1 / (2 * Real.sqrt (K₁ : ℝ)) <
              |z_t p.1 - copyAvgEig K₁ (O i) p.2|) ≤ 1 / (peelingX M l : ℝ)) →
      ∃ (V₂ : Fin M → Matrix ((W_t × Fin D_t) × (Fin K₂ → QubitVec n))
          ((W_t × Fin D_t) × (Fin K₂ → QubitVec n)) ℂ)
        (hV₂ : ∀ i, V₂ i ∈ Matrix.unitaryGroup ((W_t × Fin D_t) × (Fin K₂ → QubitVec n)) ℂ),
        ∀ (ρ : MState (QubitVec n)) (i : Fin M),
          ∃ π : ProbDistribution (Fin D_t × (Fin K₂ → QubitVec n)),
            probMap Prod.fst π = (samplerPOVM (V₂ i) (hV₂ i)).measure (ρ ⊗ᴹ^ K₂) ∧
            probMap Prod.snd π = probProdPi (fun _ => spectralLaw (O i) ρ) ∧
            probEvent π (fun p => 1 / (2 * Real.sqrt (K₂ : ℝ)) <
                |z_t p.1 - copyAvgEig K₂ (O i) p.2|) ≤ 1 / (peelingX M l : ℝ) := by
    rintro K₁ K₂ rfl _ _ _ _ _ _ V₁ hV₁ _ h; exact ⟨V₁, hV₁, h⟩
  obtain ⟨hV, hJb, hcp, _, _, _, hgate, haux⟩ :=
    lem_projective_phase (bAcc := 0) (cAcc := 0) (polyK := 29) hM hk1 hx1 haS hS hε0 hε1
      hpoly.1 hpoly.2 (by omega) O hO U_O hU_O hU_zb sk
  have hcp0 : ∀ (ρ : MState (QubitVec n)) (i : Fin M),
      ∃ π : ProbDistribution (Fin _ × (Fin _ → QubitVec n)),
        probMap Prod.fst π = (samplerPOVM _ (hV i)).measure (ρ ⊗ᴹ^ _) ∧
        probMap Prod.snd π = probProdPi (fun _ => spectralLaw (O i) ρ) ∧
        probEvent π (fun p => 1 / (2 * Real.sqrt (_ : ℝ)) <
            |dyadicPhase _ _ p.1 - copyAvgEig _ (O i) p.2|) ≤
          1 / (peelingX M l : ℝ) := fun ρ i =>
    hcp i ρ ((samplerPOVM _ (hV i)).measure (ρ ⊗ᴹ^ _))
      (by
        have h0 : tvDist ((samplerPOVM _ (hV i)).measure (ρ ⊗ᴹ^ _))
            ((samplerPOVM _ (hV i)).measure (ρ ⊗ᴹ^ _)) = 0 := by
          unfold tvDist; simp
        rw [h0]; positivity)
  have hD_ne : NeZero (2 ^ Nat.clog 2 ((1 + xExp) * 2 ^ Nat.clog 2 ⌈64 * Real.sqrt ((2 ^ kExp : ℕ) : ℝ)⌉₊)) :=
    ⟨(Nat.pow_pos Nat.zero_lt_two).ne'⟩
  obtain ⟨V_c, hV_c, hcp_c⟩ := htransport (hJb : _ = peelingK M k_q j.val l) _ hV _ hcp0
  exact ⟨{
    W_anc := _
    instFintypeW := inferInstance
    instDecEqW := inferInstance
    instZeroW := inferInstance
    D_out := _
    instNeZeroD := hD_ne
    V := V_c
    hV := hV_c
    z := dyadicPhase _ _
    hcouple := hcp_c
    hgate := by simpa [peelingK, peelingX] using hgate
    haux := by simpa using haux
  }⟩

/-- **Proposition H.3 (Full Compiled Single-Pass Peeling, `prop:single-pass-peeling` / `cor:keep`,
    `sec_general_st.tex:119-156`):**
    Uses `lem_projective_phase` on the actual `a`-ancilla (`a ≤ S`) block encodings `U_O i` of `O_i`
    under `sk : SolovayKitaevSpec` to build genuine state-independent `AdaptiveBatchProtocol` objects
    BEFORE `∀ ρ : MState (QubitVec n)` (with retained branch wired DIRECTLY to certified `thm_keep`!),
    proving all failure, batch, `transcriptCopies`, extra-qubit, and retained Clifford+T gate bounds
    `Õ(M^2 S / ε + M n / ε^2)`. -/
theorem prop_single_pass_peeling_of_engine {n M a S k_q : ℕ} {ε : ℝ}
    (hn : 1 ≤ n) (hM : 1 ≤ M) (haS : a ≤ S) (hS : 1 ≤ S)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (hkq : 1 ≤ k_q) (hkq_le : 2 ^ k_q ≤ max 2 M)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO : open scoped Matrix.Norms.L2Operator in ∀ i, ‖(O i).mat‖ ≤ 1)
    (U_O : Fin M → Matrix (QubitVec a × QubitVec n) (QubitVec a × QubitVec n) ℂ)
    (hU_O : ∀ i, U_O i ∈ Matrix.unitaryGroup (QubitVec a × QubitVec n) ℂ)
    (hU_zb : ∀ i, zeroBlock (U_O i) = (O i).mat)
    (sk : SolovayKitaevSpec)
    (fresh : FreshL2EngineSpec) :
    let J := peelingLevels ε
    let q : ℕ := 2 ^ k_q
    let L_gate : ℝ := paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε))
    -- (1) Fresh single-pass peeling on compiled `lem_projective_phase` effects
    (∃ (B_f : ℕ) (P_f : AdaptiveBatchProtocol (QubitVec n) (Fin J → PeelingSigns M) B_f),
      (B_f : ℝ) ≤ (18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * Real.logb 2 (q : ℝ)) ∧
      (∀ tr : AdaptiveBatchProtocol.Transcript P_f,
        (AdaptiveBatchProtocol.transcriptCopies tr : ℝ) ≤
          (2 * 4096 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * fresh.C_fresh * (q : ℝ) ^ 2 *
            (paperLog (M : ℝ)) ^ 6 / (ε ^ 2 * (Real.logb 2 (q : ℝ)) ^ 2)) ∧
      (∑ j : Fin J, (peelingStages M k_q (J - 1 - j.val) : ℝ) *
          (fresh.C_fresh * (64 * (q : ℝ)) ^ 2 * (paperLog (peelingX M (J - 1 - j.val) : ℝ)) ^ 3) ≤
        (4 * 2 * 4096 * 18 ^ 4 : ℝ) * fresh.C_fresh * (q : ℝ) ^ 2 * (paperLog ((M : ℝ) / ε)) ^ 5) ∧
      (∀ ρ : MState (QubitVec n),
        probEvent (AdaptiveBatchProtocol.protocolLaw P_f ρ)
          (fun traj => ∃ i : Fin M, ε < |peelingMidAt J traj i - ρ.exp_val (O i)|) ≤
          1 / (10 * (M : ℝ) ^ 2))) ∧
    -- (2) Retained (`q = 2`) single-pass peeling directly from certified `thm_keep` + Clifford+T gates
    (∃ (B_r S_r : ℕ)
      (P_r : (Fin S_r → ℝ) → AdaptiveBatchProtocol (QubitVec n) (Fin J → PeelingSigns M) B_r)
      (hmeas : ∀ (ρ : MState (QubitVec n)) (traj : Fin J → PeelingSigns M),
        Measurable (fun u => (AdaptiveBatchProtocol.protocolLaw (P_r u) ρ traj : ℝ))),
      (B_r : ℝ) ≤ (10241 * 262146 * 18504 * 40 ^ 4 * 18 ^ 4 : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε ^ 2 ∧
      (∀ (u : Fin S_r → ℝ) (tr : AdaptiveBatchProtocol.Transcript (P_r u)),
        (AdaptiveBatchProtocol.transcriptCopies tr : ℝ) ≤
          (10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) * (paperLog (M : ℝ)) ^ 5 / ε ^ 2) ∧
      (∀ j : Fin J,
        let l := J - 1 - j.val
        let res := projectivePhaseResources n M (peelingKExp M 1 j.val l) (peelingAExp M l) a S 0 sk
        let P_comp : ℕ := Nat.ceil (64 * 4096 * (32768 : ℝ) ^ 2 * (M : ℝ)) +
          16 * keepStepsSpec (peelingX M l : ℝ)
        (2 * (M + P_comp) : ℝ) + (res.auxQubits : ℝ) ≤
          (2 : ℝ) ^ (50 : ℕ) * ((S : ℝ) + (M : ℝ) + paperLog ((M : ℝ) / ε))) ∧
      ((∑ j : Fin J,
        (peelingStages M 1 (J - 1 - j.val) : ℝ) *
          ((2 : ℝ) ^ (33 : ℕ) * (M : ℝ) * (peelingAExp M (J - 1 - j.val) : ℝ) ^ 3) *
          ((projectivePhaseResources n M (peelingKExp M 1 j.val (J - 1 - j.val))
            (peelingAExp M (J - 1 - j.val)) a S 0 sk).cliffordTGates : ℝ)) ≤
        sk.constC * (8400 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (160 : ℕ) *
          ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) *
          L_gate ^ (sk.polyDeg + 9)) ∧
      (∀ ρ : MState (QubitVec n),
        probEvent (avgOutputLaw P_r hmeas ρ)
          (fun traj => ∃ i : Fin M, ε < |peelingMidAt J traj i - ρ.exp_val (O i)|) ≤
          1 / (10 * (M : ℝ) ^ 2))) := by
  intro J q L_gate
  have h1_le_max : 2 ^ 1 ≤ max 2 M := by omega
  let S_f : (j : Fin J) → CompiledLevelSampler (a := a) (S := S) (ε := ε) O sk k_q j.val (J - 1 - j.val) :=
    fun j => Classical.choice (compiled_peeling_level_sampler hM haS hS hε0 hε1 hMeps2 hkq hkq_le
      O hO U_O hU_O hU_zb sk j)
  let S_r : (j : Fin J) → CompiledLevelSampler (a := a) (S := S) (ε := ε) O sk 1 j.val (J - 1 - j.val) :=
    fun j => Classical.choice (compiled_peeling_level_sampler hM haS hS hε0 hε1 hMeps2 le_rfl h1_le_max
      O hO U_O hU_O hU_zb sk j)
  obtain ⟨B_f, P_f, hBf_bd, hPf_copies, hPf_fail⟩ :=
    peeling_fresh_protocol_of_samplers hM hε0 hε1 hMeps2 hkq hkq_le O hO
      (fun j => (S_f j).W_anc) (fun j => (S_f j).D_out) (fun j => (S_f j).V)
      (fun j => (S_f j).hV) (fun j => (S_f j).z) (fun j => (S_f j).hcouple) fresh
  obtain ⟨B_r, S_seed, P_r, hmeas_r, hBr_bd, hPr_copies, hPr_fail⟩ :=
    peeling_retained_protocol_of_samplers hM hS hε0 hε1 hMeps2 O hO
      (fun j => (S_r j).W_anc) (fun j => (S_r j).D_out) (fun j => (S_r j).V)
      (fun j => (S_r j).hV) (fun j => (S_r j).z) (fun j => (S_r j).hcouple)
  have hf_s := (peeling_fresh_resource_bounds hM hε0 hε1 hMeps2 hkq hkq_le fresh.hC_fresh).2.2
  have hr_q := (peeling_retained_resource_bounds hM hS hε0 hε1 hMeps2).2.2
  -- Extra qubits bound with actual `res.auxQubits`
  have hr_q_res : ∀ j : Fin J,
      let l := J - 1 - j.val
      let res := projectivePhaseResources n M (peelingKExp M 1 j.val l) (peelingAExp M l) a S 0 sk
      let P_comp : ℕ := Nat.ceil (64 * 4096 * (32768 : ℝ) ^ 2 * (M : ℝ)) +
        16 * keepStepsSpec (peelingX M l : ℝ)
      (2 * (M + P_comp) : ℝ) + (res.auxQubits : ℝ) ≤
        (2 : ℝ) ^ (50 : ℕ) * ((S : ℝ) + (M : ℝ) + paperLog ((M : ℝ) / ε)) := by
    intro j l res P_comp
    have haux := (S_r j).haux
    have hqj := hr_q j
    dsimp only [res, P_comp, l, J] at haux hqj ⊢
    linarith only [hqj, haux]
  -- Retained Clifford+T gate bound aggregating `lem_projective_phase` across stages & widths
  have hr_gates :
      (∑ j : Fin J,
        (peelingStages M 1 (J - 1 - j.val) : ℝ) *
          ((2 : ℝ) ^ (33 : ℕ) * (M : ℝ) * (peelingAExp M (J - 1 - j.val) : ℝ) ^ 3) *
          ((projectivePhaseResources n M (peelingKExp M 1 j.val (J - 1 - j.val))
            (peelingAExp M (J - 1 - j.val)) a S 0 sk).cliffordTGates : ℝ)) ≤
        sk.constC * (8400 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (160 : ℕ) *
          ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) *
          L_gate ^ (sk.polyDeg + 9) := by
    have hL_ge1 : 1 ≤ L_gate := paperLog_ge_one _
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
    have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n + 1 by omega)
    have hbase_ge2 : (2 : ℝ) ≤ max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε) := le_max_left _ _
    have hMeps_le_base : (M : ℝ) / ε ≤ max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε) := by
      refine le_trans ?_ (le_max_right _ _)
      have hns : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * (S : ℝ) :=
        one_le_mul_of_one_le_of_one_le hn1 hS1
      have h1 : (M : ℝ) ≤ (M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) := by
        calc (M : ℝ) = (M : ℝ) * 1 := (mul_one _).symm
          _ ≤ (M : ℝ) * (((n + 1 : ℕ) : ℝ) * (S : ℝ)) := mul_le_mul_of_nonneg_left hns (by positivity)
          _ = (M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) := by ring
      exact div_le_div_of_nonneg_right h1 hε0.le
    have hPLM_le : paperLog (M : ℝ) ≤ L_gate := by
      unfold paperLog L_gate
      refine max_le_max_left 1 ?_
      refine Real.logb_le_logb_of_le one_lt_two (by linarith) ?_
      have hMeps : (M : ℝ) ≤ (M : ℝ) / ε := (le_div_iff₀ hε0).mpr (by nlinarith)
      exact hMeps.trans hMeps_le_base
    let a₀ : ℝ := ((12 + 3 * Nat.clog 2 M : ℕ) : ℝ)
    have ha0_bd := peelingAExp_paperLog_bounds hM 0
    have ha0_ge1 : 1 ≤ a₀ := ha0_bd.1
    have ha0_ub : a₀ ≤ 18 * L_gate := ha0_bd.2.1.trans (by linarith)
    have hlog_j : ∀ j : Fin J,
        let l := J - 1 - j.val
        paperLog (max 2 ((M : ℝ) * (peelingK M 1 j.val l : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) *
          (peelingX M l : ℝ) / ε)) ≤ 60 * L_gate := by
      intro j l
      have hpoly := peeling_polyK_bounds hM hε0 hε1 hMeps2 j.isLt le_rfl (kq_le_peelingAExp h1_le_max l)
      set B := max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε)
      have hB2 : 2 ≤ B := le_max_left _ _
      have harg_le : max 2 ((M : ℝ) * (peelingK M 1 j.val l : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) *
          (peelingX M l : ℝ) / ε) ≤ B ^ (59 : ℕ) := by
        refine max_le ?_ ?_
        · exact hB2.trans (le_self_pow₀ (by linarith) (by omega))
        · have h1 : (M : ℝ) * (peelingK M 1 j.val l : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) *
              (peelingX M l : ℝ) / ε =
              ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε) * (peelingK M 1 j.val l : ℝ) *
              (peelingX M l : ℝ) := by ring
          rw [h1]
          have hmain : (M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε ≤ B := le_max_right _ _
          have hK59 : (peelingK M 1 j.val l : ℝ) ≤ B ^ (29 : ℕ) :=
            hpoly.1.trans (pow_le_pow_left₀ (by positivity) hMeps_le_base 29)
          have hX59 : (peelingX M l : ℝ) ≤ B ^ (29 : ℕ) :=
            hpoly.2.trans (pow_le_pow_left₀ (by positivity) hMeps_le_base 29)
          calc ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε) * (peelingK M 1 j.val l : ℝ) *
                (peelingX M l : ℝ)
              ≤ B * B ^ (29 : ℕ) * B ^ (29 : ℕ) :=
                mul_le_mul (mul_le_mul hmain hK59 (by positivity) (by positivity)) hX59
                  (by positivity) (by positivity)
            _ = B ^ (59 : ℕ) := by ring
      have hlogB : Real.logb 2 (max 2 ((M : ℝ) * (peelingK M 1 j.val l : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) *
          (peelingX M l : ℝ) / ε)) ≤ 59 * L_gate := by
        calc Real.logb 2 (max 2 ((M : ℝ) * (peelingK M 1 j.val l : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) *
              (peelingX M l : ℝ) / ε))
            ≤ Real.logb 2 (B ^ (59 : ℕ)) :=
              Real.logb_le_logb_of_le one_lt_two (by positivity) harg_le
          _ = 59 * Real.logb 2 B := by rw [Real.logb_pow]; norm_num
          _ ≤ 59 * L_gate := mul_le_mul_of_nonneg_left (logb_two_le_paperLog B) (by norm_num)
      unfold paperLog
      exact max_le (by linarith) (by linarith)
    set C_sk : ℝ := sk.constC * (4 : ℝ) ^ sk.polyDeg * 22000000 * (35 : ℝ) ^ sk.polyDeg *
      (60 * L_gate) ^ (sk.polyDeg + 3)
    have hCsk_nn : 0 ≤ C_sk := by
      dsimp only [C_sk]; have := sk.constC_pos; positivity
    have hterm : ∀ j : Fin J,
        let l := J - 1 - j.val
        let res := projectivePhaseResources n M (peelingKExp M 1 j.val l) (peelingAExp M l) a S 0 sk
        let callsPerStage : ℝ := (2 : ℝ) ^ (33 : ℕ) * (M : ℝ) * (peelingAExp M l : ℝ) ^ 3
        (peelingStages M 1 l : ℝ) * callsPerStage * (res.cliffordTGates : ℝ) ≤
          C_sk * (2 : ℝ) ^ (33 : ℕ) * 18504 *
            (((M : ℝ) * (n : ℝ) / ε ^ 2) * ((9 / 16 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 6) +
             ((M : ℝ) ^ 2 * (S : ℝ) / ε) * ((3 / 4 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 5)) := by
      intro j l res callsPerStage
      have hgate := (S_r j).hgate
      have hK_ub := (peelingK_bounds hε0 j.isLt le_rfl (kq_le_peelingAExp h1_le_max l)).2.2
      have hlog_ub := hlog_j j
      have ha_eq : (peelingAExp M l : ℝ) = a₀ + (l : ℝ) := (peelingAExp_paperLog_bounds hM l).2.2.1
      have hL1_eq : (peelingStages M 1 l : ℝ) = (peelingAExp M l : ℝ) := by unfold peelingStages; simp
      have hK_le : (peelingK M 1 j.val l : ℝ) ≤ 18504 * (a₀ + (l : ℝ)) ^ 2 * (9 / 16 : ℝ) ^ l / ε ^ 2 := by
        simpa [l, J, ha_eq] using hK_ub
      have hsqrtK_le : Real.sqrt (peelingK M 1 j.val l : ℝ) ≤ 18504 * (a₀ + (l : ℝ)) * (3 / 4 : ℝ) ^ l / ε := by
        have h1 : Real.sqrt (peelingK M 1 j.val l : ℝ) ≤
            Real.sqrt (18504 * (a₀ + (l : ℝ)) ^ 2 * (9 / 16 : ℝ) ^ l / ε ^ 2) :=
          Real.sqrt_le_sqrt hK_le
        have h916_sq : (9 / 16 : ℝ) ^ l = ((3 / 4 : ℝ) ^ l) ^ 2 := by
          rw [← pow_mul, mul_comm l 2, pow_mul]; norm_num
        have hsq_eq : 18504 * (a₀ + (l : ℝ)) ^ 2 * (9 / 16 : ℝ) ^ l / ε ^ 2 =
            18504 * ((a₀ + (l : ℝ)) * (3 / 4 : ℝ) ^ l / ε) ^ 2 := by
          rw [h916_sq]; ring
        rw [hsq_eq, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)] at h1
        have hrt : Real.sqrt 18504 ≤ 18504 := by
          have : (18504 : ℝ) ≤ 18504 ^ 2 := by norm_num
          calc Real.sqrt 18504 ≤ Real.sqrt (18504 ^ 2) := Real.sqrt_le_sqrt this
            _ = 18504 := Real.sqrt_sq (by norm_num)
        have hrew : (18504 : ℝ) * ((a₀ + (l : ℝ)) * (3 / 4 : ℝ) ^ l / ε) =
            18504 * (a₀ + (l : ℝ)) * (3 / 4 : ℝ) ^ l / ε := by ring
        exact h1.trans (le_of_le_of_eq (mul_le_mul_of_nonneg_right hrt (by positivity)) hrew)
      have hres_le : (res.cliffordTGates : ℝ) ≤
          C_sk * ((peelingK M 1 j.val l : ℝ) * (n : ℝ) +
            Real.sqrt (peelingK M 1 j.val l : ℝ) * (M : ℝ) * (S : ℝ)) := by
        refine hgate.trans ?_
        have hpow_le := pow_le_pow_left₀ (paperLog_ge_one _ |>.trans' zero_le_one) hlog_ub (sk.polyDeg + 3)
        have hsk_nn : 0 ≤ sk.constC * (4 : ℝ) ^ sk.polyDeg * 22000000 * (35 : ℝ) ^ sk.polyDeg := by
          have := sk.constC_pos; positivity
        have hrew : sk.constC * (4 : ℝ) ^ sk.polyDeg * 22000000 * (35 : ℝ) ^ sk.polyDeg *
            ((peelingK M 1 j.val l : ℝ) * (n : ℝ) +
              Real.sqrt (peelingK M 1 j.val l : ℝ) * (M : ℝ) * (S : ℝ)) *
            (60 * L_gate) ^ (sk.polyDeg + 3) =
            C_sk * ((peelingK M 1 j.val l : ℝ) * (n : ℝ) +
              Real.sqrt (peelingK M 1 j.val l : ℝ) * (M : ℝ) * (S : ℝ)) := by
          dsimp only [C_sk]; ring
        rw [← hrew]
        exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
      have hinner : (peelingK M 1 j.val l : ℝ) * (n : ℝ) +
            Real.sqrt (peelingK M 1 j.val l : ℝ) * (M : ℝ) * (S : ℝ) ≤
          18504 * ((n : ℝ) / ε ^ 2 * ((9 / 16 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 2) +
            (M : ℝ) * (S : ℝ) / ε * ((3 / 4 : ℝ) ^ l * (a₀ + (l : ℝ)))) := by
        have h1 : (peelingK M 1 j.val l : ℝ) * (n : ℝ) ≤
            18504 * ((n : ℝ) / ε ^ 2 * ((9 / 16 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 2)) := by
          have := mul_le_mul_of_nonneg_right hK_le (Nat.cast_nonneg n)
          linarith [show 18504 * (a₀ + (l : ℝ)) ^ 2 * (9 / 16 : ℝ) ^ l / ε ^ 2 * (n : ℝ) =
            18504 * ((n : ℝ) / ε ^ 2 * ((9 / 16 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 2)) by ring]
        have h2 : Real.sqrt (peelingK M 1 j.val l : ℝ) * (M : ℝ) * (S : ℝ) ≤
            18504 * ((M : ℝ) * (S : ℝ) / ε * ((3 / 4 : ℝ) ^ l * (a₀ + (l : ℝ)))) := by
          have := mul_le_mul_of_nonneg_right hsqrtK_le (by positivity : (0 : ℝ) ≤ (M : ℝ) * (S : ℝ))
          linarith [show 18504 * (a₀ + (l : ℝ)) * (3 / 4 : ℝ) ^ l / ε * ((M : ℝ) * (S : ℝ)) =
            18504 * ((M : ℝ) * (S : ℝ) / ε * ((3 / 4 : ℝ) ^ l * (a₀ + (l : ℝ)))) by ring,
            show Real.sqrt (peelingK M 1 j.val l : ℝ) * (M : ℝ) * (S : ℝ) =
            Real.sqrt (peelingK M 1 j.val l : ℝ) * ((M : ℝ) * (S : ℝ)) by ring]
        linarith
      rw [hL1_eq]
      dsimp only [callsPerStage]
      calc (peelingAExp M l : ℝ) * ((2 : ℝ) ^ (33 : ℕ) * (M : ℝ) * (peelingAExp M l : ℝ) ^ 3) *
            (res.cliffordTGates : ℝ)
          ≤ (peelingAExp M l : ℝ) * ((2 : ℝ) ^ (33 : ℕ) * (M : ℝ) * (peelingAExp M l : ℝ) ^ 3) *
            (C_sk * (18504 * ((n : ℝ) / ε ^ 2 * ((9 / 16 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 2) +
              (M : ℝ) * (S : ℝ) / ε * ((3 / 4 : ℝ) ^ l * (a₀ + (l : ℝ)))))) :=
            mul_le_mul_of_nonneg_left (hres_le.trans (mul_le_mul_of_nonneg_left hinner hCsk_nn))
              (by positivity)
        _ = C_sk * (2 : ℝ) ^ (33 : ℕ) * 18504 *
            (((M : ℝ) * (n : ℝ) / ε ^ 2) * ((9 / 16 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 6) +
             ((M : ℝ) ^ 2 * (S : ℝ) / ε) * ((3 / 4 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 5)) := by
            rw [ha_eq]; ring
    have hsum6 := (geom_poly_sum_bound (d := 6) (by omega) ha0_ge1 J).2.2.2
    have hsum5 := (geom_poly_sum_bound (d := 5) (by omega) ha0_ge1 J).2.1
    have hsum_le :
        ∑ j : Fin J,
          (peelingStages M 1 (J - 1 - j.val) : ℝ) *
            ((2 : ℝ) ^ (33 : ℕ) * (M : ℝ) * (peelingAExp M (J - 1 - j.val) : ℝ) ^ 3) *
            ((projectivePhaseResources n M (peelingKExp M 1 j.val (J - 1 - j.val))
              (peelingAExp M (J - 1 - j.val)) a S 0 sk).cliffordTGates : ℝ) ≤
        C_sk * (2 : ℝ) ^ (33 : ℕ) * 18504 * (20 * (40 : ℝ) ^ 6 * (18 * L_gate) ^ 6) *
          ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) := by
      have ha6 : a₀ ^ 6 ≤ (18 * L_gate) ^ 6 := pow_le_pow_left₀ (by positivity) ha0_ub 6
      have ha5 : 20 * (40 : ℝ) ^ 5 * a₀ ^ 5 ≤ 20 * (40 : ℝ) ^ 6 * (18 * L_gate) ^ 6 := by
        have h40 : (40 : ℝ) ^ 5 ≤ (40 : ℝ) ^ 6 := pow_le_pow_right₀ (by norm_num) (by omega)
        have ha56 : a₀ ^ 5 ≤ (18 * L_gate) ^ 6 :=
          (pow_le_pow_left₀ (by positivity) ha0_ub 5).trans
            (pow_le_pow_right₀ (by linarith) (by omega))
        nlinarith [show (0 : ℝ) ≤ 20 * (40 : ℝ) ^ 5 by positivity,
          show (0 : ℝ) ≤ (18 * L_gate) ^ 6 by positivity]
      calc ∑ j : Fin J, _
          ≤ ∑ j : Fin J, (C_sk * (2 : ℝ) ^ (33 : ℕ) * 18504 *
              (((M : ℝ) * (n : ℝ) / ε ^ 2) * ((9 / 16 : ℝ) ^ (J - 1 - j.val) *
                  (a₀ + ((J - 1 - j.val : ℕ) : ℝ)) ^ 6) +
               ((M : ℝ) ^ 2 * (S : ℝ) / ε) * ((3 / 4 : ℝ) ^ (J - 1 - j.val) *
                  (a₀ + ((J - 1 - j.val : ℕ) : ℝ)) ^ 5))) :=
            Finset.sum_le_sum fun j _ => hterm j
        _ = C_sk * (2 : ℝ) ^ (33 : ℕ) * 18504 *
              (((M : ℝ) * (n : ℝ) / ε ^ 2) *
                (∑ l ∈ Finset.range J, (9 / 16 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 6) +
               ((M : ℝ) ^ 2 * (S : ℝ) / ε) *
                (∑ l ∈ Finset.range J, (3 / 4 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 5)) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
              sum_fin_rev_eq_range J (fun l => (9 / 16 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 6),
              sum_fin_rev_eq_range J (fun l => (3 / 4 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 5)]
        _ ≤ C_sk * (2 : ℝ) ^ (33 : ℕ) * 18504 *
              (((M : ℝ) * (n : ℝ) / ε ^ 2) * (20 * (40 : ℝ) ^ 6 * (18 * L_gate) ^ 6) +
               ((M : ℝ) ^ 2 * (S : ℝ) / ε) * (20 * (40 : ℝ) ^ 6 * (18 * L_gate) ^ 6)) := by
            refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
            · exact mul_le_mul_of_nonneg_left (hsum6.trans (mul_le_mul_of_nonneg_left ha6 (by positivity)))
                (by positivity)
            · exact mul_le_mul_of_nonneg_left (hsum5.trans ha5) (by positivity)
        _ = C_sk * (2 : ℝ) ^ (33 : ℕ) * 18504 * (20 * (40 : ℝ) ^ 6 * (18 * L_gate) ^ 6) *
              ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) := by ring
    refine hsum_le.trans ?_
    have hcoeff :
        C_sk * (2 : ℝ) ^ (33 : ℕ) * 18504 * (20 * (40 : ℝ) ^ 6 * (18 * L_gate) ^ 6) ≤
        sk.constC * (8400 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (160 : ℕ) * L_gate ^ (sk.polyDeg + 9) := by
      dsimp only [C_sk]
      have hrew_l : sk.constC * (4 : ℝ) ^ sk.polyDeg * 22000000 * (35 : ℝ) ^ sk.polyDeg *
          (60 * L_gate) ^ (sk.polyDeg + 3) * (2 : ℝ) ^ (33 : ℕ) * 18504 *
          (20 * (40 : ℝ) ^ 6 * (18 * L_gate) ^ 6) =
          sk.constC * (8400 : ℝ) ^ sk.polyDeg *
          (22000000 * (60 : ℝ) ^ 3 * (2 : ℝ) ^ (33 : ℕ) * 18504 * 20 * (40 : ℝ) ^ 6 * (18 : ℝ) ^ 6) *
          L_gate ^ (sk.polyDeg + 9) := by
        rw [mul_pow, mul_pow, pow_add (60 : ℝ) sk.polyDeg 3]
        have h8400 : (4 : ℝ) ^ sk.polyDeg * (35 : ℝ) ^ sk.polyDeg * (60 : ℝ) ^ sk.polyDeg =
            (8400 : ℝ) ^ sk.polyDeg := by
          rw [← mul_pow, ← mul_pow]; norm_num
        have hL9 : L_gate ^ (sk.polyDeg + 3) * L_gate ^ 6 = L_gate ^ (sk.polyDeg + 9) := by
          rw [← pow_add]
        calc sk.constC * (4 : ℝ) ^ sk.polyDeg * 22000000 * (35 : ℝ) ^ sk.polyDeg *
              ((60 : ℝ) ^ sk.polyDeg * (60 : ℝ) ^ 3 * L_gate ^ (sk.polyDeg + 3)) *
              (2 : ℝ) ^ (33 : ℕ) * 18504 * (20 * (40 : ℝ) ^ 6 * ((18 : ℝ) ^ 6 * L_gate ^ 6))
            = sk.constC * ((4 : ℝ) ^ sk.polyDeg * (35 : ℝ) ^ sk.polyDeg * (60 : ℝ) ^ sk.polyDeg) *
              (22000000 * (60 : ℝ) ^ 3 * (2 : ℝ) ^ (33 : ℕ) * 18504 * 20 * (40 : ℝ) ^ 6 * (18 : ℝ) ^ 6) *
              (L_gate ^ (sk.polyDeg + 3) * L_gate ^ 6) := by ring
          _ = sk.constC * (8400 : ℝ) ^ sk.polyDeg *
              (22000000 * (60 : ℝ) ^ 3 * (2 : ℝ) ^ (33 : ℕ) * 18504 * 20 * (40 : ℝ) ^ 6 * (18 : ℝ) ^ 6) *
              L_gate ^ (sk.polyDeg + 9) := by rw [h8400, hL9]
      rw [hrew_l]
      have hnum : (22000000 * (60 : ℝ) ^ 3 * (2 : ℝ) ^ (33 : ℕ) * 18504 * 20 * (40 : ℝ) ^ 6 * (18 : ℝ) ^ 6 : ℝ) ≤
          (2 : ℝ) ^ (160 : ℕ) := by norm_num
      have hsk_pos := sk.constC_pos
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hnum (by positivity)) (by positivity)
    calc C_sk * (2 : ℝ) ^ (33 : ℕ) * 18504 * (20 * (40 : ℝ) ^ 6 * (18 * L_gate) ^ 6) *
          ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2)
        ≤ (sk.constC * (8400 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (160 : ℕ) * L_gate ^ (sk.polyDeg + 9)) *
          ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) :=
          mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ = sk.constC * (8400 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (160 : ℕ) *
          ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ (sk.polyDeg + 9) := by ring
  exact ⟨⟨B_f, P_f, hBf_bd, hPf_copies, hf_s, hPf_fail⟩,
         ⟨B_r, S_seed, P_r, hmeas_r, hBr_bd, hPr_copies, hr_q_res, hr_gates, hPr_fail⟩⟩

end SinglePassPeeling


end

end WUP.GeneralTomography
