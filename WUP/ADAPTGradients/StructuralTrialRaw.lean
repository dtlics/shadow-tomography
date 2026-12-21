import WUP.ADAPTGradients.StructuralTrialMedian
import WUP.FermionicPool.Table3Compiled
import WUP.Foundations.VerifiedClassicalControllers

/-! Both unflagged programs use dyadic Hamiltonian draws. Bounding the change
    of the measured means avoids a transcript-length union bound. -/
namespace WUP.ADAPTGradients.Trial
noncomputable section
open BigOperators Matrix WUP.Foundations WUP.PauliTomography
open AdaptiveBatchProtocol
open scoped ComplexOrder Kronecker RealInnerProductSpace Matrix.Norms.L2Operator

set_option maxHeartbeats 2000000

variable {n M T : ℕ}

def termPrecision (T : ℕ) (α : ℝ) := Nat.ceil (Real.logb 2 (4 * T / α))

lemma termPrecision_spec (hT : 0 < T) {α : ℝ} (ha : 0 < α) (p : ProbDistribution (Fin T)) :
    2 * tvDist (WUP.GeneralTomography.roundCumProbDist p (termPrecision T α)) p ≤ α / 2 := by
  have h := (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2)
    (show 0 < 4 * (T:ℝ) / α by positivity)).mp (Nat.le_ceil _)
  rw [Real.rpow_natCast] at h
  have htv := WUP.GeneralTomography.roundCumProbDist_tvDist_le p (termPrecision T α)
  rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, ← div_eq_mul_inv] at htv
  have h1 : (T : ℝ) / 2 ^ termPrecision T α ≤ α / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    unfold termPrecision
    linarith [(div_le_iff₀ ha).mp h]
  linarith

lemma shifted_exp_change (words : Fin T → List (CliffordTGate n))
    (p q : ProbDistribution (Fin T)) (ρ : MState (QubitVec n)) (A : PauliString n) :
    |(shifted words p ρ).exp_val (pauliHerm A) - (shifted words q ρ).exp_val (pauliHerm A)| ≤
      2 * tvDist p q := by
  unfold shifted
  rw [WUP.FermionicPool.isoMixtureState_eq_mixMState p,
    WUP.FermionicPool.isoMixtureState_eq_mixMState q,
    mixMState_exp_val, mixMState_exp_val, ← Finset.sum_sub_distrib]
  unfold tvDist
  rw [← mul_assoc, show (2 : ℝ) * (1/2) = 1 by norm_num, one_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← sub_mul, abs_mul]
  apply mul_le_of_le_one_right (abs_nonneg _)
  exact (exp_val_abs_le_opNorm _ (pauliHerm A)).trans
    (l2_opNorm_unitary_le_one_core (pauliMat_unitary A))

def trialWork (n M C G D den b bits : ℕ) :=
  let depth := C*bits + 2*D
  let N := depth + b*M
  let W := N + 2*den + b + 1
  b*(C*(8*n+2)+G) + (b*detRowBits M depth N W + M*b^2*(64*sramMemOpCost N W)) + W

/-- Uniform constants, actual bit programs, and a common precision and output
    format for the two signs. The input state is quantified after the programs. -/
theorem structuralTrialRaw :
    ∃ (K A : ℝ) (d : ℕ), 0 < K ∧ 0 < A ∧
    ∀ {n M T : ℕ} (_ : 2 ≤ M) (P : Fin M → PauliString n)
      (c : Fin T → ℝ) (H : Fin T → PauliString n) (hlam : 0 < ∑ i, |c i|)
      {α δ : ℝ} (_ : 0 < α) (_ : α < 1) (_ : 0 < δ) (_ : δ < 1 / 2),
    let bits := termPrecision T α
    let d₀ := (pauliCommMatrix P).rank / 2
    ∃ (C G D den b : ℕ), 0 < den ∧ 1 ≤ b ∧
      (b:ℝ) ≤ 6 * paperLog (1/δ) ∧
      ((G+D+den:ℕ):ℝ) ≤ A * ((n:ℝ)+(M:ℝ)+(α/2)⁻¹)^d ∧
      ((b*C:ℕ):ℝ) ≤ 52 * K * (α/2)⁻¹ ^ 4 * paperLog (2 + (d₀:ℝ)) * paperLog ((M:ℝ)/δ) ∧
      let depth := C*bits + 2*D
      let N := depth + b*M
      let W := N + 2*den + b + 1
      ∃ q : Bool → RealizedResetProtocol n 2 8 N W,
        ∀ s, (q s).worstCopies ≤ b*C ∧ (q s).worstPeakQubits ≤ 2*n ∧
          (q s).worstGates + (q s).worstBitOps + W ≤ trialWork n M C G D den b bits ∧
          ∀ ρ : MState (QubitVec n), 1 - δ ≤ probEvent
            (((q s).toAdaptive (sramInitState 8 N W (fun _ => sramZero W))).transcriptLaw
              (iidSupply ρ)) (fun τ =>
            ∀ i : Fin M, |readPauliEstimate M depth den (transcriptOut τ) i -
              (revShiftRho c H hlam ρ s).exp_val (pauliHerm (P i))| ≤ α) := by
  obtain ⟨K,A,d,hK,hA,hrun⟩ := thm_main_pauli_tree
  refine ⟨K,A,d,hK,hA,?_⟩
  intro n M T hM P c H hlam α δ ha ha1 hd0 hd1 bits d₀
  have hT : 0 < T := by
    by_contra! hz
    have : T = 0 := by omega
    subst T
    simp at hlam
  have h0 : 0 < α/2 := by positivity
  have h1 : α/2 < 1 := by linarith
  obtain ⟨Q,ideal,C,G,D,den,cert,hd,hrat,hwork,hcop,htv,hfail⟩ := hrun n M hM P (α/2) h0 h1
  obtain ⟨hb,hcopy,hacc⟩ := detPauliAmplify hM P h0 hd0 hd1 hK C Q ideal hcop htv hfail
  let M₀ := max 2 ((Finset.univ.image P).erase (pauliId n)).card
  let prm := Classical.choice (exists_pairNoCapParams (show 2 ≤ M₀ by omega) d₀
    (lt_min h0 (by norm_num : (0 : ℝ) < 1 / 2)) (lt_of_le_of_lt (min_le_right _ _) (by norm_num)))
  let k := ((1 + Nat.ceil (Real.logb 2 (1 / δ))) / prm.J) / 2 + 1
  let b := 2*k+1
  refine ⟨C,G,D,den,b,hd,by omega,hb,hwork,hcopy,?_⟩
  intro depth N W
  have hpow : W < 2^W := Nat.lt_two_pow_self
  have hdw : 2*den < 2^W := by omega
  have hN : N ≤ 2^W := by omega
  have hbw : b < 2^W := by omega
  let p := revShiftDist c hlam
  let p' := WUP.GeneralTomography.roundCumProbDist p bits
  have hf : ∃ f : BitWord bits → Fin T, probMap f (ramUnifBitWordDist bits) = p' :=
    ⟨_,ctrlCumSample_probMap_eq_roundCumProbDist hT p bits⟩
  have aux := fun s => shiftedMedian (fun i => unflaggedShiftWord c H s i)
    (unflaggedShiftWord_length_le c H s) p' hf P Q cert hd hdw hrat
    (k := k) (N := N) le_rfl hN hbw hacc
  choose q hq using aux
  refine ⟨q, fun s => ⟨(hq s).1,(hq s).2.1,(hq s).2.2.1,fun ρ => ?_⟩⟩
  refine ((hq s).2.2.2 ρ).trans (probEvent_mono _ fun τ ht i => ?_)
  have he := (shifted_exp_change (fun i => unflaggedShiftWord c H s i) p' p ρ (P i)).trans
    (termPrecision_spec hT ha p)
  have heq : shifted (fun i => unflaggedShiftWord c H s i) p ρ = revShiftRho c H hlam ρ s :=
    unflaggedShift_isoMixture_eq_revShiftRho c H hlam s ρ
  rw [heq] at he
  exact (abs_sub_le _ _ _).trans ((add_le_add (ht i) he).trans (by linarith))

end
end WUP.ADAPTGradients.Trial
