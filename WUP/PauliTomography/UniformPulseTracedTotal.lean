import WUP.PauliTomography.UniformPulseTracedCalls
import WUP.PauliTomography.UniformMainTotal
import WUP.PauliTomography.UniformPairTotal

noncomputable section
namespace WUP.PauliTomography
open WUP.Foundations WUP.InfoGain WUP.WeakMeasurement WUP.FeedbackInfo
  WUP.GeneralTomography AdaptiveBatchProtocol
set_option maxHeartbeats 3000000

namespace PulseTrace
theorem real_le {a d : ℕ} {A S : ℝ} (ha : (a:ℝ) ≤ A*S^d) (hs : 1 ≤ S) (hA : 0 < A) :
    (charge a : ℝ) ≤ (1+(factor:ℝ))*(A+1)^(degree+1)*S^(d*(degree+1)) := by
  have hx : (a:ℝ)+1 ≤ (A+1)*S^d := by
    rw [add_mul, one_mul]
    exact add_le_add ha (one_le_pow₀ hs)
  have hw : 1 ≤ ((a:ℝ)+1)^degree := one_le_pow₀ (by simp)
  unfold charge rate
  push_cast
  calc
    _ ≤ ((a:ℝ)+1) * (((a:ℝ)+1)^degree + factor*((a:ℝ)+1)^degree) := by gcongr <;> linarith
    _ = (1+(factor:ℝ))*((a:ℝ)+1)^(degree+1) := by rw [pow_succ]; ring
    _ ≤ (1+(factor:ℝ))*((A+1)*S^d)^(degree+1) := by gcongr
    _ = _ := by rw [mul_pow, pow_mul, mul_assoc]

theorem prepend (a b : ℕ) : a + charge b ≤ charge (a+b) :=
  (Nat.add_le_add (base a) le_rfl).trans (add _ _)

theorem append (a b : ℕ) : charge a + b ≤ charge (a+b) :=
  (Nat.add_le_add le_rfl (base b)).trans (add _ _)
end PulseTrace

namespace UniformPublic
open Schedule PulseTrace
theorem main_uniform_total_traced :
    ∃ (K A : ℝ) (d : ℕ), 0 < K ∧ 0 < A ∧
    ∀ {n M : ℕ}, 2 ≤ M → ∀ (P : Fin M → PauliString n) (ε δ : ℝ),
      0 < ε → ε < 1 → 0 < δ → δ < 1/2 →
      let E := bitsFor ε
      let F := bitsFor δ
      let st := memory P E F
      let Q := algorithm P E F
      let den := wordDen n M st
      let rank := (pauliCommMatrix P).rank / 2
      ∃ C G D : ℕ,
        ResetTreeCert Q C G (2*n) D ∧
        (C : ℝ) ≤ K*ε⁻¹^4*paperLog (2+(rank:ℝ))*paperLog ((M:ℝ)/δ) ∧
        0 < den ∧
        (∃ a : ControllerPaid (envelope P E F) (ofInput P E F) M st,
          RunAudit a.limits M st (runFromMemoryWords uniformFiniteSynth1_of_finiteSK n M st)) ∧
        (∀ τ : Q.Transcript, ((G + D + den + PulseTrace.charge (transcriptCost P E F τ) : ℕ) : ℝ) ≤
          A * sizeReal n M ε δ ^ d) ∧
        (∀ τ : Q.Transcript, ∀ i, ∃ z : ℤ, z.natAbs ≤ den ∧ transcriptOut τ i = (z:ℝ)/(den:ℝ)) ∧
        ∀ ρ, 1 - δ ≤ probEvent (Q.transcriptLaw (iidSupply ρ))
          (fun τ => ∀ i, |transcriptOut τ i - ρ.exp_val (pauliHerm (P i))| ≤ ε)  := by
  obtain ⟨K,A,d,hK,hA,h⟩ := main_uniform_total
  refine ⟨K,(1+(PulseTrace.factor:ℝ))*(A+1)^(PulseTrace.degree+1),d*(PulseTrace.degree+1),hK,by positivity,?_⟩
  intro n M hM P ε δ he he' hd hd' E F st Q den rank
  obtain ⟨C,G,D,cert,hc,hden,ha,hw,grid,acc⟩ := h hM P ε δ he he' hd hd'
  refine ⟨C,G,D,cert,hc,hden,ha,?_,grid,acc⟩
  intro τ
  have hs : 1 ≤ sizeReal n M ε δ := by
    unfold sizeReal
    linarith [paperLog_ge_one (1/δ), show 0 < ε⁻¹ by positivity,
      Nat.cast_nonneg (α:=ℝ) n, Nat.cast_nonneg (α:=ℝ) M]
  exact (Nat.cast_le.mpr (PulseTrace.prepend _ _)).trans (PulseTrace.real_le (hw τ) hs hA)
end UniformPublic

namespace UniformPair
open UniformPublic
theorem prop_pair_uniform_traced :
    ∃ K A : ℝ, ∃ d : ℕ, 0 < K ∧ 0 < A ∧
    ∀ (n M : ℕ) (_ : 2 ≤ M) (P : Fin M → PauliString n) (ε δ : ℝ),
      0 < ε → ε < 1 → 0 < δ → δ < 1/2 →
      let E := bitsFor ε
      let F := bitsFor δ
      let U := publicU n M E F
      let m := publicMemory P E F
      let Q := algorithm P E F
      let rank := (pauliCommMatrix P).rank / 2
      Ready P E F (Nat.ceil pairLambda) m ∧ LoadedSafe n M U m ∧
      0 < wordDen n M m ∧
      (∀ τ : (runFromMemoryWords n M m).Transcript, ∀ i,
        transcriptOut τ i ≤ 2 * wordDen n M m) ∧
      ∃ C G D : ℕ,
        ResetTreeCert Q C G (2*n+2*M) D ∧
        (C : ℝ) ≤ K*ε⁻¹^4*paperLog (2+(rank:ℝ))*paperLog ((M:ℝ)/δ) ∧
        ((PulseTrace.charge (controllerWork n M E F U m) + G + D : ℕ) : ℝ) ≤
          A * ((n:ℝ)+M+ε⁻¹+paperLog (1/δ))^d ∧
        ∀ ρ, 1 - δ ≤ probEvent (Q.transcriptLaw (iidSupply ρ))
          (fun τ => ∀ i, |transcriptOut τ i - ρ.exp_val (pauliHerm (P i))| ≤ ε)  := by
  obtain ⟨K,A,d,hK,hA,h⟩ := prop_pair_uniform
  refine ⟨K,(1+(PulseTrace.factor:ℝ))*(A+1)^(PulseTrace.degree+1),d*(PulseTrace.degree+1),hK,by positivity,?_⟩
  intro n M hM P ε δ he he' hd hd' E F U m Q rank
  obtain ⟨hr,hs,hdn,ht,C,G,D,cert,hc,hw,acc⟩ := h n M hM P ε δ he he' hd hd'
  refine ⟨hr,hs,hdn,ht,C,G,D,cert,hc,?_,acc⟩
  have hx : 1 ≤ (n:ℝ)+M+ε⁻¹+paperLog (1/δ) := by
    linarith [paperLog_ge_one (1/δ), show 0 < ε⁻¹ by positivity,
      Nat.cast_nonneg (α:=ℝ) n, Nat.cast_nonneg (α:=ℝ) M]
  exact (Nat.cast_le.mpr ((Nat.add_le_add_right (PulseTrace.append _ _) _).trans
    (PulseTrace.append _ _))).trans (PulseTrace.real_le hw hx hA)
end UniformPair
end WUP.PauliTomography
