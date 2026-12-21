import WUP.ADAPTGradients.StructuralPathInputs
import WUP.ADAPTGradients.StructuralPathTransfer
import WUP.ADAPTGradients.StructuralL1Bound

/-! The sampled list, calibrated branch and charged two-stage execution have a
    joint law. The path table construction is separate from the two-stage work.
    Pre-sampling uses the supplied scale Y and gives logarithms in M times K. -/
open BigOperators Complex Matrix WUP.Foundations WUP.PauliTomography
open scoped ComplexOrder Kronecker HermitianMat RealInnerProductSpace Matrix.Norms.L2Operator
namespace WUP.ADAPTGradients
noncomputable section
open L1

set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

def pathStepWidth (R b : ℕ) := max b (Nat.clog 2 (R+1))

def pathStepCode (R b : ℕ) : SRamProg 5 0 (pathStepWidth R b) :=
  sramUnifStepDrawProg R b 0 1 2 3 4

def pathStepLaw (R : ℕ) (hR : 0 < R) (b : ℕ) : ProbDistribution (Fin R) :=
  sramOutDistWith b (pathStepCode R b)
    ⟨fun _ => ⟨0, Nat.two_pow_pos _⟩, Fin.elim0, 0⟩
    (fun st => ⟨(st.regs 4).val % R, Nat.mod_lt _ hR⟩)

lemma pathStepLaw_eq (R : ℕ) (hR : 0 < R) (b : ℕ) :
    pathStepLaw R hR b = dyadicUnifStepDist R hR b := by
  have h : R + 1 ≤ 2 ^ pathStepWidth R b :=
    (Nat.le_pow_clog (by norm_num) (R+1)).trans
      (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))
  unfold pathStepLaw pathStepCode
  exact sramUnifStepDrawProg_dist hR h (le_max_left _ _) (by decide) (by decide) _

lemma pathStepCode_cost (R b : ℕ) :
    sramMaxCoins (pathStepCode R b) = b ∧
    sramWorstBitOps (pathStepCode R b) ≤
      (8 * b + 8) * sramWordWidth (pathStepWidth R b) +
        16 * sramWordWidth (pathStepWidth R b) ^ 2 + b :=
  ⟨sramUnifStepDrawProg_maxCoins R b _ _ _ _ _,
    sramUnifStepDrawProg_worstBitOps_le R b _ _ _ _ _⟩

open scoped Classical in
theorem structuralPathProcedure
    {n M R a_H w : ℕ} (hM : 2 ≤ M) (hR : 0 < R)
    (base : GradApproxOracleInput 0 0 w) (hv : base.Valid)
    (hb : 6 ≤ base.beta)
    (H H₀ : HermitianMat (QubitVec n) ℂ)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hBE_H : IsBlockEncoding U_H (((base.lam⁻¹ : ℝ) : ℂ) • H.mat) 1 0)
    (Q : Fin M → PauliString n) (θ : Fin M → ℝ) (r : Fin M → ℝ)
    (hr_lo : ∀ i : Fin M, 1 ≤ r i) (hr_hi : ∀ i : Fin M, r i ≤ Real.exp 1)
    (hr_prod : ∀ i : Fin M, ∏ ℓ ∈ pauliPathSucc Q i, pauliPathP θ (base.T / (R : ℝ)) r ℓ ≤ r i)
    (U_ref : Matrix (QubitVec n) (QubitVec n) ℂ) (hU_ref : U_ref ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    {δ δ_a : ℝ} (hδ : base.delta = δ / 2) (hδ1 : δ < 1 / 2)
    (ap : FinitePathApprox Q θ (base.T / (R : ℝ)) r δ_a) (b_coin b_step : ℕ)
    (fresh : Bool) (hprec_path : (M : ℝ) * (6 * δ_a + 120 / ((2 ^ b_coin : ℕ) : ℝ)) + 6 / ((2 ^ b_coin : ℕ) : ℝ) ≤
      base.eps / (8 * (base.lam * base.T)))
    (Y : ℝ) (hY : 0 < Y)
    (hprec_step : ((R : ℝ) / ((2 ^ b_step : ℕ) : ℝ)) * (base.lam * base.T) ≤ base.eps / 4) :
    let h := base.T / (R : ℝ)
    let S₀ := unitaryEvol H₀ h * pauliRotProd Q θ h 0 M
    let hU₀ : S₀ ^ R * U_ref ∈ Matrix.unitaryGroup (QubitVec n) ℂ :=
      Submonoid.mul_mem _ (Submonoid.pow_mem _ (Submonoid.mul_mem _
        (unitaryEvol_unitary H₀ h) (pauliRotProd_unitary Q θ h 0 M)) R) hU_ref
    let V_s : Fin R → Matrix (QubitVec n) (QubitVec n) ℂ := fun s =>
      S₀ ^ (R - 1 - s.val) * unitaryEvol H₀ h
    let hV_s : ∀ s : Fin R, V_s s ∈ Matrix.unitaryGroup (QubitVec n) ℂ := fun _s =>
      Submonoid.mul_mem _ (Submonoid.pow_mem _ (Submonoid.mul_mem _
        (unitaryEvol_unitary H₀ h) (pauliRotProd_unitary Q θ h 0 M)) _) (unitaryEvol_unitary H₀ h)
    let W_of : Fin M → Matrix (QubitVec n) (QubitVec n) ℂ := fun j =>
      pauliRotProd Q θ h (j.val + 1) (M - 1 - j.val)
    let deriv : Ket (QubitVec n) → Fin M → ℝ := fun ψ_ref j =>
      let ψ := unitaryMulKet (S₀ ^ R * U_ref) hU₀ ψ_ref
      base.T * probExpect (finUniformDist R hR) (fun s =>
        gradDir H (MState.pure ψ) (unitaryConjHerm (V_s s) (unitaryConjHerm (W_of j) (pauliHerm (Q j)))))
    let L := Y
    let d₀ : ℕ := (pauliCommMatrix Q).rank / 2
    let K_p : ℕ := max 1 (Nat.ceil (2304 * L ^ 2 * (Nat.clog 2 (Nat.ceil (4 * (M : ℝ) / δ)) : ℝ)))
    let PathDraw : Fin M → Type := fun j => Fin K_p → ((Fin (M - 1 - j.val) → Fin 4) × Bool)
    let multiDist : ProbDistribution (∀ j : Fin M, PathDraw j) :=
      probProdPi fun j => probProdPi fun _ : Fin K_p =>
        finitePathJointDist ap hr_lo hr_hi hr_prod b_coin j
    -- (1) Exact `HasDerivAt` for every reference state `ψ_ref` and `j : Fin M`
    (∀ (ψ_ref : Ket (QubitVec n)) (j : Fin M),
      let S : ℝ → Matrix (QubitVec n) (QubitVec n) ℂ := fun t =>
        unitaryEvol H₀ h * pauliRotProd Q (Function.update θ j t) h 0 M
      let U : ℝ → Matrix (QubitVec n) (QubitVec n) ℂ := fun t => S t ^ R * U_ref
      let hU : ∀ t, U t ∈ Matrix.unitaryGroup (QubitVec n) ℂ := fun t =>
        Submonoid.mul_mem _ (Submonoid.pow_mem _ (Submonoid.mul_mem _
          (unitaryEvol_unitary H₀ h) (pauliRotProd_unitary Q (Function.update θ j t) h 0 M)) R) hU_ref
      HasDerivAt (fun t : ℝ => (unitaryConjState (U t) (hU t) (MState.pure ψ_ref)).exp_val H)
        (deriv ψ_ref j) (θ j)) ∧
    let inp := fun draws : PathSamples M K_p => pathInput ap hr_lo hr_hi b_coin draws base
    let P := fun draws : PathSamples M K_p => pathSamplePaulis ap hr_lo hr_hi b_coin draws
    let stepCost := sramWorstBitOps (pathStepCode R b_step)
    let p := pathStepLaw R hR b_step
    let ψ := unitaryMulKet (S₀ ^ R * U_ref) hU₀ (zeroQubitKet n)
    let x := max 1 (residual H ψ * base.T / base.eps)
    ∃ (hMK : 2 ≤ M * K_p) (hi : ∀ draws, (inp draws).Valid),
      let q := fun draws => procedure a_H (inp draws) (hi draws) hMK fresh false (P draws) stepCost
      (∀ draws, (pauliCommMatrix (P draws)).rank / 2 ≤ d₀ ∧
        Worst (q draws) (inp draws) fresh stepCost) ∧
      (residual H ψ * base.T / base.eps ≤ Y → 1 - δ ≤ probEvent (probBindSigma multiDist (fun draws =>
        (q draws).runLaw (S₀ ^ R * U_ref) hU₀ U_H hBE_H.1 p V_s hV_s))
        (fun z => RankJoint (q z.1) (inp z.1) fresh (P z.1) x (deriv (zeroQubitKet n)) z.2)) := by
  intro h S₀ hU₀ V_s hV_s W_of deriv L d₀ K_p PathDraw multiDist
  have hδ0 : 0 < δ := by linarith [hv.delta_pos]
  obtain ⟨hder,hlist,hgood⟩ := structuralPathSamples hM hR H H₀ hv.lam_pos hv.T_pos
    U_H hBE_H Q θ r hr_lo hr_hi hr_prod U_ref hU_ref hv.eps_pos hδ0 hδ1 ap b_coin b_step
    hprec_path L hY hprec_step
  refine ⟨hder, ?_⟩
  intro inp P stepCost p ψ x
  have hK : 1 ≤ K_p := le_max_left _ _
  have hMK : 2 ≤ M * K_p := by nlinarith
  have hi : ∀ draws, (inp draws).Valid := fun draws =>
    pathInput_valid ap hr_lo hr_hi b_coin draws base hv hb hK (hlist draws).1
  refine ⟨hMK,hi,?_⟩
  intro q
  refine ⟨fun draws => ⟨(hlist draws).2,
    procedure_worst a_H (hi draws) hMK fresh false (P draws) stepCost⟩, ?_⟩
  intro hd
  let good := fun draws : PathSamples M K_p =>
    ∀ j, |pathTiedTarget H (fun i => pauliHerm (P draws i)) (inp draws).betaMat
      base.T p V_s (MState.pure ψ) j - deriv (zeroQubitKet n) j| ≤ base.eps / 2
  have hg : 1 - base.delta ≤ probEvent multiDist good := by
    rw [hδ]
    refine (hgood (zeroQubitKet n) hd).trans (probEvent_mono _ fun draws hd => ?_)
    dsimp only [good, p]
    rw [pathStepLaw_eq]
    exact hd
  refine (show 1 - δ ≤ 1 - 2 * base.delta by linarith).trans
    (pathSigmaSuccess multiDist _ good _ hv.delta_lt_half hg ?_)
  intro draws hdraws
  exact procedure_rankJoint a_H (hi draws) hMK fresh false (P draws) stepCost H
    (S₀ ^ R * U_ref) hU₀ U_H hBE_H p V_s hV_s (deriv (zeroQubitKet n)) (by simp)
    (pathTransfer (by omega) (inp draws) (hi draws) H ψ U_H hBE_H (P draws)
      p V_s hV_s (deriv (zeroQubitKet n)) hdraws)

end
end WUP.ADAPTGradients
