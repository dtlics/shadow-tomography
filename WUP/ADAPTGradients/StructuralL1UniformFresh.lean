import WUP.ADAPTGradients.StructuralL1UniformSpec
import WUP.GeneralTomography.StructuralSpaceFinite

/-! Specialization of the finite H.8 procedure at q = 2 to Pauli input lists. -/
noncomputable section
namespace WUP.ADAPTGradients.L1
open WUP.Foundations WUP.GeneralTomography WUP.BlockEncoding
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

private def workFactor (C : ℝ) :=
  11 * (C + (4 + 10*C) * (8 + (C+1))) + 8 * (8 * (3 * (6 * (2 * 8) + 8))) +
    64 * 11^2 * (8+1)^2

private lemma fresh_majorant {C L J H Y m T : ℝ} (hc : 1 ≤ C) (ht : 1 ≤ T)
    (hl : 0 ≤ L) (hj : 0 ≤ J) (hh : 0 ≤ H) (hy : 0 ≤ Y) (hm : 0 ≤ m)
    (hL : L ≤ C*T) (hJ : J ≤ 8*T) (hH : H ≤ T) (hY : Y ≤ 8*T) (hM : m ≤ T) :
    11 * H * (L + (4 + 10*L) * (J*m + (L+1))) +
      (Y * (Y * (3 * (6 * (2 * Y) + 8))) + 64 * m * (11 * H)^2 * (Y+1)^2)
      ≤ workFactor C * T^5 := by
  have ht2 : T ≤ T^2 := by nlinarith
  have ht3 : T ≤ T^3 := by simpa using pow_le_pow_right₀ ht (by decide : 1 ≤ 3)
  have hsum : L+1 ≤ (C+1)*T^2 := by
    rw [add_mul, one_mul]
    exact add_le_add (hL.trans (by gcongr)) (ht.trans ht2)
  have hdisp : L + (4 + 10*L) * (J*m + (L+1)) ≤
      (C + (4+10*C)*(8+(C+1))) * T^3 := by
    calc
      _ ≤ C*T^3 + (4*T + 10*(C*T))*((8*T)*T + (C+1)*T^2) := by
        have h4 : 4 ≤ 4*T := by linarith
        have hlu := hL.trans (mul_le_mul_of_nonneg_left ht3 (by linarith : 0 ≤ C))
        gcongr
      _ = _ := by ring
  have h8 : 8 ≤ 8*T := by linarith
  calc
    _ ≤ 11 * T * ((C + (4+10*C)*(8+(C+1))) * T^3) +
        ((8*T) * ((8*T) * (3 * (6 * (2 * (8*T)) + 8*T))) +
        64 * T * (11*T)^2 * (8*T+T)^2) := by
          have hy1 : Y+1 ≤ 8*T+T := add_le_add hY ht
          gcongr
    _ = 11 * (C + (4+10*C)*(8+(C+1))) * T^4 +
        8 * (8 * (3 * (6 * (2 * 8) + 8))) * T^3 + 64 * 11^2 * (8+1)^2 * T^5 := by ring
    _ ≤ _ := by
      unfold workFactor
      rw [add_mul _ _ (T^5), add_mul _ _ (T^5)]
      gcongr <;> norm_num


private lemma fresh_work {n M d : ℕ} {ε δ C : ℝ} (hM : 2 ≤ M) (hε : 0 < ε)
    (he : ε ≤ 1/2) (hδ : 0 < δ) (hd : δ < 1/2) (hc : 1 ≤ C) :
    let η := min ε (1/2)
    let J := peelingLevels η
    let L := C * (((n:ℝ)+1)*M*n/η)^d
    11 * paperLog ((M:ℝ)/δ) * (L + peelingDispatchCost M J L) +
      structuralAmpPost M (8 * paperLog ((M:ℝ)/ε)) δ ≤
      workFactor C * ((n:ℝ) + (M:ℝ) + ε⁻¹ + paperLog (1/δ)) ^ ((4*d+2)*5) := by
  simp only [min_eq_left he]
  let Z := (n:ℝ) + (M:ℝ) + ε⁻¹ + paperLog (1/δ)
  let T := Z^(4*d+2)
  have hm : (2:ℝ) ≤ M := by exact_mod_cast hM
  have hm1 : (1:ℝ) ≤ M := by linarith
  have hnn : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have hi : 0 < ε⁻¹ := by positivity
  have hp := paperLog_ge_one (1/δ)
  have hz : 1 ≤ Z := by unfold Z; linarith
  have hmz : (M:ℝ) ≤ Z := by unfold Z; linarith
  have hnz : (n:ℝ) + 1 ≤ Z := by unfold Z; linarith
  have hiz : ε⁻¹ ≤ Z := by unfold Z; linarith
  have hzt : Z ≤ T := by
    have h1 : 1 ≤ 4*d+2 := by omega
    simpa [T] using pow_le_pow_right₀ hz h1
  have hL : C * (((n:ℝ)+1)*M*n/ε)^d ≤ C*T := by
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    refine le_trans (b := (Z^4)^d) ?_ ?_
    · have hnz' : (n:ℝ) ≤ Z := by linarith
      rw [div_eq_mul_inv, show Z^4 = Z*Z*Z*Z by ring]
      gcongr
    · rw [← pow_mul]
      exact pow_le_pow_right₀ hz (by omega)
  have hH : paperLog ((M:ℝ)/δ) ≤ T := by
    rw [div_eq_mul_one_div]
    refine (paperLog_mul_le_add hm1 ((one_le_div hδ).mpr (by linarith))).trans (le_trans ?_ hzt)
    have hm' := paperLog_le_self_of_ge_one hm1
    unfold Z; linarith
  have h2 : 2 ≤ (M:ℝ)/ε := (le_div_iff₀ hε).mpr (by linarith)
  have hy : paperLog ((M:ℝ)/ε) ≤ T := by
    refine (paperLog_le_self_of_ge_one (one_le_two.trans h2)).trans ?_
    rw [div_eq_mul_inv]
    exact (mul_le_mul hmz hiz hi.le (by linarith)).trans
      ((sq Z).ge.trans (pow_le_pow_right₀ hz (by omega)))
  have hj := peelingLevels_le_four_paperLog (show 1 ≤ M by omega) hε (by linarith) h2
  have ht := hz.trans hzt
  have hlog := paperLog_pos ((M:ℝ)/ε)
  rw [pow_mul _ (4*d+2) 5]
  exact fresh_majorant hc ht (by positivity) (Nat.cast_nonneg _)
    (paperLog_pos _).le (by positivity) (Nat.cast_nonneg _) hL (by linarith)
    hH (by linarith) (hmz.trans hzt)


open WUP.GeneralTomography.FeedbackWords

/-- The raw protocol is the actual lowered run from the finite space theorem.
The tree records the physical Pauli circuits and all adaptive stages. -/
def UniformFreshSource {n M : ℕ} (L : Fin M → PauliString n) (ε δ : ℝ) (B : ℕ)
    (p : CostedBatchProtocol (QubitVec n) (Fin (peelingLevels (min ε (1/2))) → PeelingSigns M) B) : Prop :=
  let C := thm_probe_space_finite.choose
  let d := thm_probe_space_finite.choose_spec.choose
  let η := min ε (1/2)
  let J := peelingLevels η
  let bound := C * (((n:ℝ)+1)*M*n/η)^d
  let D := ⌊bound⌋₊
  let obs := fun i => pauliHerm (L i)
  ∃ (hn : 1 ≤ n) (hm : 1 ≤ M)
      (P : RealizedResetProtocol n B 1 D (peelingRegWidth M J D))
      (T : ResetFreshTree n B (Fin J → PeelingSigns M)),
    p = peelingRun M J D P ∧
    (∃ G, G ≤ bound ∧ SpaceFiniteTrace
      (spaceController finiteCompiledSlotCleanSimWord dynamicPrec) (ε:=η)
      hn hm (le_refl 1) (fun i => pauliToLocalGateCircuit (L i)) obs T G) ∧
    T.BoundsR (spaceCopyRate M 2 η) bound (C * spaceWidthRate n M n 2 η) bound ∧
    (∀ ρ, ∀ E : (Fin J → PeelingSigns M) → Prop, ∀ [DecidablePred E],
      probEvent (p.protocolLaw ρ) E = probEvent (T.law ρ) E) ∧
    StructuralAmpResult p obs ε δ (spaceAmplifiedCopies M 2 ε δ)
      (11 * paperLog ((M:ℝ)/δ) * bound)
      (11 * paperLog ((M:ℝ)/δ) * (bound + peelingDispatchCost M J bound) +
        structuralAmpPost M (8 * paperLog ((M:ℝ)/ε)) δ) (C * (4 * spaceWidthRate n M n 2 ε))

theorem uniformFresh : ∃ (C A : ℝ) (d : ℕ), 0 < C ∧ 0 < A ∧
    UniformFreshBounds (@UniformFreshSource) C A d := by
  let C := thm_probe_space_finite.choose
  let d := thm_probe_space_finite.choose_spec.choose
  have hc : 1 ≤ C := thm_probe_space_finite.choose_spec.choose_spec.1
  have hspace : FiniteSpaceBounds (spaceController finiteCompiledSlotCleanSimWord dynamicPrec) C d := thm_probe_space_finite.choose_spec.choose_spec.2
  let c := max (4 * spaceBatchCoeff) (176 * spaceCopyCoeff)
  have hc' : 0 < c := lt_of_lt_of_le (by unfold spaceBatchCoeff; positivity) (le_max_left _ _)
  refine ⟨c, workFactor C, (4*d+2)*5, hc', by unfold workFactor; positivity, ?_⟩
  intro n M ε δ hn hM L hε he hδ hd J k
  obtain ⟨B,P,hb,⟨T,htrace,ht,hlaw⟩,ha⟩ := hspace hn (by omega : 1 ≤ M) (Nat.zero_le n) hn hε (by linarith)
    hδ (by linarith) (le_refl 1) (show 2^1 ≤ max 2 M from le_max_left _ _)
    (fun j => pauliHerm (L j))
    (fun j => by rw [pauliHerm_mat]; exact unitary_l2_opNorm_le_one (pauliMat_unitary (L j)))
    (fun j => pauliToLocalGateCircuit (L j)) (fun j => pauliToLocalGateCircuit_zeroBlock (L j))
  have source : UniformFreshSource L ε δ B (peelingRun M J _ P) :=
    ⟨hn,by omega,P,T,rfl,htrace,ht,hlaw,ha⟩
  obtain ⟨_,_,hcopies,_,hwork,_,horacle,hacc⟩ := ha
  let D := ⌊C * (((n:ℝ)+1)*M*n/min ε (1/2))^d⌋₊
  refine ⟨B, peelingRun M J D P, source, horacle, ?_, ?_, ?_, hacc⟩
  · refine hb.trans ?_
    simp only [spaceBatchRate, pow_one, Nat.cast_ofNat, Real.logb_self_eq_one one_lt_two, mul_one]
    rw [← mul_div_assoc, ← mul_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)) (sq_nonneg _)
  · intro τ
    refine (hcopies τ).trans ?_
    simp only [spaceAmplifiedCopies, pow_one, Nat.cast_ofNat, Real.logb_self_eq_one one_lt_two,
      one_pow, mul_one]
    rw [show 44 * spaceCopyCoeff * (2:ℝ)^2 = 176 * spaceCopyCoeff by ring]
    have h1 := paperLog_pos (M:ℝ)
    have h2 := paperLog_pos ((M:ℝ)/δ)
    gcongr
    exact le_max_right _ _
  · intro τ
    exact (hwork τ).trans (fresh_work hM hε he hδ hd hc)

end WUP.ADAPTGradients.L1



