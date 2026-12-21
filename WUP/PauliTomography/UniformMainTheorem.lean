import WUP.PauliTomography.UniformMainController
import WUP.PauliTomography.UniformControllerCost
import WUP.PauliTomography.UniformControllerScale

/-! # The Pauli controller, including program footprints and the output grid. -/
noncomputable section
namespace WUP.PauliTomography.UniformPublic
open WUP.Foundations WUP.InfoGain WUP.WeakMeasurement WUP.FeedbackInfo
  WUP.GeneralTomography AdaptiveBatchProtocol Schedule
variable {n M E F : ℕ}
set_option maxHeartbeats 2000000

def controllerBudget (P : Fin M → PauliString n) (E F : ℕ) :=
  let st := memory P E F
  let z := fun i => st (schedAt n M + i)
  workBound (envelope P E F) n M E F (Nat.ceil pauliLambda) (st (M*n))
    (z 0) (z 3) (z 22) (z 14) (z 21) (repeatFromMemory n M st) (wordDen n M st)

theorem budget_poly : ∃ A d : ℕ, ∀ {n M : ℕ}, 2 ≤ M → ∀ (P : Fin M → PauliString n)
    (E F : ℕ), 1 ≤ E → controllerBudget P E F ≤ A * (measure n M E F + 1)^d := by
  obtain ⟨A,d,ho⟩ := envelope_poly
  obtain ⟨B,e,hw⟩ := workBound_poly (Nat.ceil pauliLambda)
  refine ⟨B*(A+1)^e,d*e,?_⟩
  intro n M hM P E F he
  let p := ofInput P E F
  let U := envelope P E F
  let s := memory P E F
  have hu : measure n M E F ≤ U := envelope_ge _ _ _
  unfold measure at hu
  have hr := memory_ready P E F
  have h := dispatch hM P E F he
  have hL : s (M*n) ≤ U := by
    rw [show s (M*n) = (labelSet P).card from hr.count]
    have hm : 2*max 2 (labelSet P).card ≤ U := h.hm
    omega
  have ha : 2^(s (schedAt n M + 0)) ≤ U :=
    (congrArg (fun a : ℕ => 2^a) (hr.values 0)).le.trans h.ha
  have hK : s (schedAt n M + 21) ≤ U := (hr.values 21).le.trans h.hdir
  have hV : s (schedAt n M + 22) ≤ U := (hr.values 22).le.trans (by
    have hv := h.hV
    rw [dy,shots_eq] at hv
    exact hv)
  have hb : repeatFromMemory n M s ≤ U := (hr.values 20).le.trans h.hreps
  have hd : wordDen n M s ≤ U := by dsimp only [wordDen]; split <;> assumption
  have hR : 2^(s (schedAt n M + 3)) ≤ U :=
    (congrArg (fun a : ℕ => 2^a) (hr.values 3)).le.trans h.hnu
  have hT : s (schedAt n M + 14) ≤ U := (hr.values 14).le.trans h.hT
  have hE : E ≤ U := by have : E < 2^E := Nat.lt_two_pow_self; omega
  have hmf : M ≤ U ∧ F ≤ U := by
    generalize (2:ℕ)^E = x at hu
    omega
  have hbound : controllerBudget P E F ≤ B*(U+1)^e :=
    hw U n M E F _ _ _ _ _ _ _ _ h.hn hmf.1 hE hmf.2
      hL ha hR hV hT hK hb hd
  refine hbound.trans ?_
  rw [pow_mul,mul_assoc,← mul_pow]
  refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)
  have hu' : U ≤ A*(measure n M E F+1)^d := ho hM P E F he
  rw [add_mul,one_mul]
  exact Nat.add_le_add hu' (Nat.one_le_pow _ _ (by omega))


def sizeReal (n M : ℕ) (ε δ : ℝ) := (n:ℝ) + (M:ℝ) + 2*ε⁻¹ + 2*paperLog (1/δ) + 1

theorem size_le (n M : ℕ) {ε δ : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ) (hδ1 : δ < 1/2) :
    ((measure n M (bitsFor ε) (bitsFor δ) + 1 : ℕ):ℝ) ≤ sizeReal n M ε δ := by
  have he := dy_inv_bound hε (dyadic_bounds hε hε1).2.1
  rw [dy,_root_.zpow_neg,inv_inv,zpow_natCast] at he
  have hf := (exp_le_log (bitsFor δ)).trans
    (log_dyadic_le (x := 1) hδ (dyadic_bounds hδ (by linarith)).2.1 (by linarith))
  unfold measure sizeReal
  push_cast
  linarith

theorem main_uniform :
    ∃ (K A B : ℝ) (d e : ℕ), 0 < K ∧ 0 < A ∧ 0 < B ∧
    ∀ {n M : ℕ}, 2 ≤ M → ∀ (P : Fin M → PauliString n) (ε δ : ℝ),
      0 < ε → ε < 1 → 0 < δ → δ < 1/2 →
      let st := memory P (bitsFor ε) (bitsFor δ)
      let Q := algorithm P (bitsFor ε) (bitsFor δ)
      let b := repeatFromMemory n M st
      let den := wordDen n M st
      let rank := (pauliCommMatrix P).rank / 2
      ∃ C G D : ℕ,
        ResetTreeCert Q C (b*G) (2*n) (b*D) ∧
        (C : ℝ) ≤ K*ε⁻¹^4*paperLog (2+(rank:ℝ))*paperLog ((M:ℝ)/δ) ∧
        (b : ℝ) ≤ 12 * paperLog (1/δ) ∧
        0 < den ∧
        ((G+D+den : ℕ) : ℝ) ≤ A * ((n:ℝ) + (M:ℝ) + 2*ε⁻¹)^d ∧
        Dispatch (envelope P (bitsFor ε) (bitsFor δ)) (ofInput P (bitsFor ε) (bitsFor δ)) ∧
        ((controllerBudget P (bitsFor ε) (bitsFor δ) : ℕ):ℝ) ≤ B * (sizeReal n M ε δ)^e ∧
        (∀ τ : Q.Transcript, ∀ i, ∃ z : ℤ, z.natAbs ≤ den ∧ transcriptOut τ i = (z:ℝ)/(den:ℝ)) ∧
        ∀ ρ, 1 - δ ≤ probEvent (Q.transcriptLaw (iidSupply ρ))
          (fun τ => ∀ i, |transcriptOut τ i - ρ.exp_val (pauliHerm (P i))| ≤ ε) := by
  obtain ⟨K,A,d,hK,hA,h⟩ := algorithm_spec
  obtain ⟨B,e,hbnd⟩ := budget_poly
  refine ⟨K,A,B+1,d,e,hK,hA,by positivity,?_⟩
  intro n M hM P ε δ hε hε1 hδ hδ1 st Q b den rank
  have he := (dyadic_bounds hε hε1).1
  obtain ⟨C,G,D,cert,hc,hb,hd,hw,ha⟩ := h hM P ε δ hε hε1 hδ hδ1
  refine ⟨C,G,D,cert,hc,hb,hd,hw,dispatch hM P _ _ he,?_,?_,ha⟩
  · have hnat := Nat.cast_le (α := ℝ) |>.mpr (hbnd hM P (bitsFor ε) (bitsFor δ) he)
    rw [Nat.cast_mul,Nat.cast_pow] at hnat
    have hs := size_le n M hε hε1 hδ hδ1
    refine hnat.trans ?_
    gcongr
    linarith
  · exact UniformMedian.output_grid hd (b/2) (runFromMemoryWords uniformFiniteSynth1_of_finiteSK n M st)

end WUP.PauliTomography.UniformPublic


