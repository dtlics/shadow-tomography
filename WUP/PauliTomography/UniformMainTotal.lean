import WUP.PauliTomography.UniformGlobalCost
import WUP.PauliTomography.UniformVoteAudit

/-! # Pauli tomography with a single joint work bound

The public words, including the schedule and pilot allocation, determine
the call graph. The stage reservation covers both recursive calls of every
quarter, even for branches that short-circuit. The same transcript supplies
the votes, the released estimates and the classical work charge.
-/
noncomputable section
namespace WUP.PauliTomography.UniformPublic
open WUP.Foundations WUP.InfoGain WUP.WeakMeasurement WUP.FeedbackInfo
  WUP.GeneralTomography AdaptiveBatchProtocol Schedule
set_option maxHeartbeats 2500000

private theorem total_le {n M b G D den w d e : ℕ} {A B ε δ : ℝ}
    (hε : 0 < ε) (hA : 0 < A) (hB : 0 < B)
    (hb : (b:ℝ) ≤ 12 * paperLog (1/δ))
    (hc : ((G+D+den : ℕ) : ℝ) ≤ A * ((n:ℝ) + (M:ℝ) + 2*ε⁻¹)^d)
    (hw : (w:ℝ) ≤ B * sizeReal n M ε δ ^ e) :
    ((b*G + b*D + den + w : ℕ) : ℝ) ≤
      (13*A+B) * sizeReal n M ε δ ^ (d+1+e) := by
  let S := sizeReal n M ε δ
  have hl : 0 ≤ paperLog (1/δ) := by linarith [Nat.cast_nonneg (α := ℝ) b]
  have hx : 0 ≤ (n:ℝ) + (M:ℝ) + 2*ε⁻¹ := by positivity
  have hs : 1 ≤ S := by unfold S sizeReal; linarith
  have hb' : (b:ℝ) + 1 ≤ 13*S := by unfold S sizeReal; linarith
  have hc' : ((G+D+den : ℕ):ℝ) ≤ A * S^d :=
    hc.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx
      (by unfold S sizeReal; linarith) d) hA.le)
  have hg := mul_le_mul hb' hc' (Nat.cast_nonneg _) (by linarith)
  calc
    _ ≤ ((b:ℝ) + 1) * ((G+D+den : ℕ):ℝ) + w := by
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) G, Nat.cast_nonneg (α := ℝ) D,
        mul_nonneg (Nat.cast_nonneg (α := ℝ) b) (Nat.cast_nonneg (α := ℝ) den)]
    _ ≤ 13*S * (A*S^d) + B*S^e := add_le_add hg hw
    _ = 13*A*S^(d+1) + B*S^e := by rw [pow_succ]; ring
    _ ≤ 13*A*S^(d+1+e) + B*S^(d+1+e) :=
      add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs (by omega)) (by positivity))
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs (by omega)) hB.le)
    _ = _ := (add_mul _ _ _).symm

theorem main_uniform_total :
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
        (∀ τ : Q.Transcript, ((G + D + den + transcriptCost P E F τ : ℕ) : ℝ) ≤
          A * sizeReal n M ε δ ^ d) ∧
        (∀ τ : Q.Transcript, ∀ i, ∃ z : ℤ, z.natAbs ≤ den ∧ transcriptOut τ i = (z:ℝ)/(den:ℝ)) ∧
        ∀ ρ, 1 - δ ≤ probEvent (Q.transcriptLaw (iidSupply ρ))
          (fun τ => ∀ i, |transcriptOut τ i - ρ.exp_val (pauliHerm (P i))| ≤ ε) := by
  obtain ⟨K,A,B,d,e,hK,hA,hB,h⟩ := main_uniform_accounted
  refine ⟨K,13*A+B,d+1+e,hK,by positivity,?_⟩
  intro n M hM P ε δ he he' hd hd' E F st Q den rank
  obtain ⟨C,G,D,cert,hc,hb,hden,hsize,hs,hwork,grid,ha⟩ := h hM P ε δ he he' hd hd'
  have hr := memory_ready P E F
  have hp := controller_paid hr hs
  exact ⟨C,_,_,cert,hc,hden,⟨hp,run_audit hr hp⟩,
    fun τ => total_le he hA hB hb hsize (hwork τ),grid,ha⟩

end WUP.PauliTomography.UniformPublic
