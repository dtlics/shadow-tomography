import WUP.ADAPTGradients.StructuralDynamicPath
import WUP.ADAPTGradients.StructuralPathFront

/-! Product derivatives with a uniform path controller. The source programs
are fixed before calibration. All cost statements use the selector, table,
draw law, cache and quantum protocol appearing in the same experiment. -/
open BigOperators Complex Matrix WUP.Foundations WUP.PauliTomography
open scoped ComplexOrder Kronecker HermitianMat RealInnerProductSpace Matrix.Norms.L2Operator
namespace WUP.ADAPTGradients
noncomputable section
open L1 PathSource

set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

open scoped Classical in
theorem structuralUniformPathCore
    {n M R a_H w : ℕ} (hM : 2 ≤ M) (hR : 0 < R)
    (base : GradApproxOracleInput 0 0 w) (src : L1Oracle.Sources 0 0 w)
    (hs : src.Represents base.lam base.betaMat)
    (he : src.input base.lam base.betaMat = base)
    (hb : 6 ≤ base.beta)
    (H H₀ : HermitianMat (QubitVec n) ℂ)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hBE_H : IsBlockEncoding U_H (((base.lam⁻¹ : ℝ) : ℂ) • H.mat) 1 0)
    (Q : Fin M → PauliString n) (θ : Fin M → ℝ) (r : Fin M → ℝ)
    (hr_lo : ∀ i : Fin M, 1 ≤ r i) (hr_hi : ∀ i : Fin M, r i ≤ Real.exp 1)
    (hr_prod : ∀ i : Fin M, ∏ ℓ ∈ pauliPathSucc Q i, pauliPathP θ (base.T / (R : ℝ)) r ℓ ≤ r i)
    (U_ref : Matrix (QubitVec n) (QubitVec n) ℂ) (hU_ref : U_ref ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    {δ : ℝ} (hδ : base.delta = δ / 4) (hδ1 : δ < 1 / 2)
    (t : TermsCore M) (ht : Represents t θ r (base.T / (R:ℝ))) (fresh : Bool) :
    let hv : base.Valid := by rw [← he]; exact src.valid hs
    let b_coin := precision w M R
    let b_step := b_coin
    let ap := tables t Q hv ht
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
    let stepCost := sramWorstBitOps (pathStepCode R b_step)
    let p := pathStepLaw R hR b_step
    let ψ := unitaryMulKet (S₀ ^ R * U_ref) hU₀ (zeroQubitKet n)
    let x := max 1 (residual H ψ * base.T / base.eps)
    let pilotQ := pilot n a_H base
    let Y := fun τ => max 1 (pilotQ.output τ)
    let cnt := fun y : ℝ => max 1 (Nat.ceil (2304*y^2 * (Nat.clog 2 (Nat.ceil (4*(M:ℝ)/(δ/2))) : ℝ)))
    let K := fun τ => cnt (Y τ)
    let multiDist : ∀ τ, ProbDistribution (PathSamples M (K τ)) :=
      fun τ => probProdPi fun j => probProdPi fun _ : Fin (K τ) =>
        finitePathJointDist ap hr_lo hr_hi hr_prod b_coin j
    let inp := fun τ (draws : PathSamples M (K τ)) => pathInput ap hr_lo hr_hi b_coin draws base
    let P := fun τ (draws : PathSamples M (K τ)) => pathSamplePaulis ap hr_lo hr_hi b_coin draws
    let select := fun τ => PathCount.select base M (PathCount.decode base pilotQ τ)
    (∀ τ, (select τ).val = K τ ∧
      (K τ : ℝ) ≤ PathCount.budget M δ (1+16*base.L) ∧
      (pilotQ.actualOracleCalls τ : ℝ) ≤ pilotRate base ∧
      pilotQ.peakLiveQubits τ ≤ 2*(n+1)+a_H ∧
      (pilotQ.actualWork τ : ℝ) ≤ sL1Stage1Const * (64 * sL1Base n a_H base)^sL1Stage1Deg +
        (sL1OracleBits base : ℝ)) ∧
    ∃ (hMK : ∀ τ, 2 ≤ M * K τ) (hi : ∀ τ draws, (inp τ draws).Valid),
      let q := fun τ draws => procedure a_H (inp τ draws) (hi τ draws) (hMK τ) fresh false (P τ draws) stepCost
      (∀ τ draws, (multiDist τ draws : ℝ) =
          ∏ j : Fin M, ∏ i : Fin (K τ), kernel t Q b_coin j (draws j i) ∧
        (fun i => (PathReadout.outputs Q draws i).val.1) = P τ draws ∧
        PathReadout.coeff (fun i => (PathReadout.outputs Q draws i).val.2) = (inp τ draws).betaApprox ∧
        (∀ u : (q τ draws).Transcript,
          ((pilotQ.actualWork τ + charge t Q b_coin (select τ) draws +
            (q τ draws).actualWork u : ℕ) : ℝ) ≤
            sL1Stage1Const * (64 * sL1Base n a_H base)^sL1Stage1Deg + (sL1OracleBits base : ℝ) +
            (ceiling t n w (K τ) b_coin (sL1CalibBits (l1Finite base)) : ℝ) +
            workRate n a_H (inp τ draws) stepCost) ∧
        (pauliCommMatrix (P τ draws)).rank / 2 ≤ (pauliCommMatrix Q).rank / 2 ∧
        Worst (q τ draws) (inp τ draws) fresh stepCost) ∧
      1 - δ ≤ probEvent (probBindSigma (pilotQ.runLaw (S₀ ^ R * U_ref) hU₀ U_H hBE_H.1 p V_s hV_s)
        (fun τ => probBindSigma (multiDist τ) (fun draws =>
          (q τ draws).runLaw (S₀ ^ R * U_ref) hU₀ U_H hBE_H.1 p V_s hV_s)))
        (fun z => K z.1 ≤ cnt (6*x) ∧
          paperLog (((M*K z.1:ℕ):ℝ)/base.delta) ≤ 26 * paperLog ((M:ℝ)*x/δ) ∧
          (fresh = false → (((pilotQ.actualOracleCalls z.1 +
            (q z.1 z.2.1).actualOracleCalls z.2.2 : ℕ)) : ℝ) ≤
              pathPairRate M ((pauliCommMatrix Q).rank/2) base.beta base.L x δ) ∧
          RankJoint (q z.1 z.2.1) (inp z.1 z.2.1) fresh (P z.1 z.2.1) x (deriv (zeroQubitKet n)) z.2.2) := by
  intro hv b_coin b_step ap h S₀ hU₀ V_s hV_s W_of deriv
  have hbnd := precision_spec hv M R
  have aux := structuralDynamicPathGiven hM hR base hv hb H H₀ U_H hBE_H Q θ r hr_lo hr_hi
    hr_prod U_ref hU_ref hδ hδ1 ap b_coin b_step fresh hbnd.2.1 hbnd.2.2
  refine ⟨aux.1,?_⟩
  intro stepCost p ψ x pilotQ Y cnt K multiDist inp P select
  obtain ⟨hw,hMK,hi,hq,hprob⟩ := aux.2
  refine ⟨fun τ => ⟨PathCount.decode_eq hv hδ M τ, PathCount.pilot_budget hv hM hδ hδ1 τ,
    hw τ⟩,hMK,hi,?_⟩
  intro q
  refine ⟨?_,hprob⟩
  intro τ draws
  have cache := PathReadout.correct draws ap hr_lo hr_hi b_coin
  refine ⟨?_,cache.1,cache.2.1,?_,hq τ draws⟩
  · change (∏ j : Fin M, ∏ i : Fin (K τ),
      (finitePathJointDist ap hr_lo hr_hi hr_prod b_coin j (draws j i) : ℝ)) = _
    exact Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun i _ =>
      (kernel_eq t Q hv ht hr_lo hr_hi hr_prod j (draws j i)).symm
  · intro u
    rw [Nat.cast_add,Nat.cast_add]
    exact add_le_add (add_le_add (hw τ).2.2
      (Nat.cast_le.mpr (charge_le t Q hv ht hr_lo hr_hi (PathCount.decode base pilotQ τ) draws)))
      ((hq τ draws).2 u).2.2

open scoped Classical in
theorem structuralUniformPath
    {n M R a_H w : ℕ} (hM : 2 ≤ M) (hR : 0 < R)
    (base : GradApproxOracleInput 0 0 w) (src : L1Oracle.Sources 0 0 w)
    (hs : src.Represents base.lam base.betaMat)
    (he : src.input base.lam base.betaMat = base)
    (hb : 6 ≤ base.beta)
    (H H₀ : HermitianMat (QubitVec n) ℂ)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hBE_H : IsBlockEncoding U_H (((base.lam⁻¹ : ℝ) : ℂ) • H.mat) 1 0)
    (Q : Fin M → PauliString n) (θ : Fin M → ℝ) (r : Fin M → ℝ)
    (hr_lo : ∀ i : Fin M, 1 ≤ r i) (hr_hi : ∀ i : Fin M, r i ≤ Real.exp 1)
    (hr_prod : ∀ i : Fin M, ∏ ℓ ∈ pauliPathSucc Q i, pauliPathP θ (base.T / (R : ℝ)) r ℓ ≤ r i)
    (U_ref : Matrix (QubitVec n) (QubitVec n) ℂ) (hU_ref : U_ref ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    {δ : ℝ} (hδ : base.delta = δ / 4) (hδ1 : δ < 1 / 2)
    (codes : Terms M) (hc : Represents codes.core θ r (base.T / (R:ℝ))) (fresh : Bool) :
    let hv : base.Valid := by rw [← he]; exact src.valid hs
    let t := codes.core
    let ht := hc
    let b_coin := precision w M R
    let b_step := b_coin
    let ap := tables t Q hv ht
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
    let stepCost := sramWorstBitOps (pathStepCode R b_step)
    let p := pathStepLaw R hR b_step
    let ψ := unitaryMulKet (S₀ ^ R * U_ref) hU₀ (zeroQubitKet n)
    let x := max 1 (residual H ψ * base.T / base.eps)
    let pilotQ := pilot n a_H base
    let Y := fun τ => max 1 (pilotQ.output τ)
    let cnt := fun y : ℝ => max 1 (Nat.ceil (2304*y^2 * (Nat.clog 2 (Nat.ceil (4*(M:ℝ)/(δ/2))) : ℝ)))
    let K := fun τ => cnt (Y τ)
    let multiDist : ∀ τ, ProbDistribution (PathSamples M (K τ)) :=
      fun τ => probProdPi fun j => probProdPi fun _ : Fin (K τ) =>
        finitePathJointDist ap hr_lo hr_hi hr_prod b_coin j
    let inp := fun τ (draws : PathSamples M (K τ)) => pathInput ap hr_lo hr_hi b_coin draws base
    let P := fun τ (draws : PathSamples M (K τ)) => pathSamplePaulis ap hr_lo hr_hi b_coin draws
    let select := fun τ => PathCount.select base M (PathCount.decode base pilotQ τ)
    (∀ τ, (select τ).val = K τ ∧
      (K τ : ℝ) ≤ PathCount.budget M δ (1+16*base.L) ∧
      (pilotQ.actualOracleCalls τ : ℝ) ≤ pilotRate base ∧
      pilotQ.peakLiveQubits τ ≤ 2*(n+1)+a_H ∧
      (pilotQ.actualWork τ : ℝ) ≤ sL1Stage1Const * (64 * sL1Base n a_H base)^sL1Stage1Deg +
        (sL1OracleBits base : ℝ)) ∧
    ∃ (hMK : ∀ τ, 2 ≤ M * K τ) (hi : ∀ τ draws, (inp τ draws).Valid),
      let q := fun τ draws => procedure a_H (inp τ draws) (hi τ draws) (hMK τ) fresh false (P τ draws) stepCost
      (∀ τ draws, (multiDist τ draws : ℝ) =
          ∏ j : Fin M, ∏ i : Fin (K τ), kernel t Q b_coin j (draws j i) ∧
        (fun i => (PathReadout.outputs Q draws i).val.1) = P τ draws ∧
        PathReadout.coeff (fun i => (PathReadout.outputs Q draws i).val.2) = (inp τ draws).betaApprox ∧
        (∀ u : (q τ draws).Transcript,
          ((pilotQ.actualWork τ + charge t Q b_coin (select τ) draws +
            (q τ draws).actualWork u : ℕ) : ℝ) ≤
            sL1Stage1Const * (64 * sL1Base n a_H base)^sL1Stage1Deg + (sL1OracleBits base : ℝ) +
            (ceiling t n w (K τ) b_coin (sL1CalibBits (l1Finite base)) : ℝ) +
            workRate n a_H (inp τ draws) stepCost) ∧
        (pauliCommMatrix (P τ draws)).rank / 2 ≤ (pauliCommMatrix Q).rank / 2 ∧
        Worst (q τ draws) (inp τ draws) fresh stepCost) ∧
      1 - δ ≤ probEvent (probBindSigma (pilotQ.runLaw (S₀ ^ R * U_ref) hU₀ U_H hBE_H.1 p V_s hV_s)
        (fun τ => probBindSigma (multiDist τ) (fun draws =>
          (q τ draws).runLaw (S₀ ^ R * U_ref) hU₀ U_H hBE_H.1 p V_s hV_s)))
        (fun z => K z.1 ≤ cnt (6*x) ∧
          paperLog (((M*K z.1:ℕ):ℝ)/base.delta) ≤ 26 * paperLog ((M:ℝ)*x/δ) ∧
          (fresh = false → (((pilotQ.actualOracleCalls z.1 +
            (q z.1 z.2.1).actualOracleCalls z.2.2 : ℕ)) : ℝ) ≤
              pathPairRate M ((pauliCommMatrix Q).rank/2) base.beta base.L x δ) ∧
          RankJoint (q z.1 z.2.1) (inp z.1 z.2.1) fresh (P z.1 z.2.1) x (deriv (zeroQubitKet n)) z.2.2) := by
  exact structuralUniformPathCore hM hR base src hs he hb H H₀ U_H hBE_H Q θ r
    hr_lo hr_hi hr_prod U_ref hU_ref hδ hδ1 codes.core hc fresh

end
end WUP.ADAPTGradients
