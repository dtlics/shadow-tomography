import WUP.ADAPTGradients.StructuralPathProcedure
import WUP.ADAPTGradients.StructuralPathPilot
import WUP.ADAPTGradients.StructuralPathRate
import WUP.ADAPTGradients.StructuralPathArithmetic

/-! Dynamic signed-path list. A charged independent calibration precedes path selection.
The path transition tables and sample-count selector are nonuniform classical data.
The success event controls both calibration costs, the generated list size, accuracy
and the tomography batch bound on the same run. -/
open BigOperators Complex Matrix WUP.Foundations WUP.PauliTomography
open scoped ComplexOrder Kronecker HermitianMat RealInnerProductSpace Matrix.Norms.L2Operator
namespace WUP.ADAPTGradients
noncomputable section
open L1

set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

open scoped Classical in
theorem structuralDynamicPathGiven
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
    {δ δ_a : ℝ} (hδ : base.delta = δ / 4) (hδ1 : δ < 1 / 2)
    (ap : FinitePathApprox Q θ (base.T / (R : ℝ)) r δ_a) (b_coin b_step : ℕ)
    (fresh : Bool) (hprec_path : (M : ℝ) * (6 * δ_a + 120 / ((2 ^ b_coin : ℕ) : ℝ)) + 6 / ((2 ^ b_coin : ℕ) : ℝ) ≤
      base.eps / (8 * (base.lam * base.T)))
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
    (∀ τ, (pilotQ.actualOracleCalls τ : ℝ) ≤ pilotRate base ∧
      pilotQ.peakLiveQubits τ ≤ 2*(n+1)+a_H ∧
      (pilotQ.actualWork τ : ℝ) ≤ sL1Stage1Const * (64 * sL1Base n a_H base)^sL1Stage1Deg +
        (sL1OracleBits base : ℝ)) ∧
    ∃ (hMK : ∀ τ, 2 ≤ M * K τ) (hi : ∀ τ draws, (inp τ draws).Valid),
      let q := fun τ draws => procedure a_H (inp τ draws) (hi τ draws) (hMK τ) fresh false (P τ draws) stepCost
      (∀ τ draws, (pauliCommMatrix (P τ draws)).rank / 2 ≤ (pauliCommMatrix Q).rank / 2 ∧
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
  intro h S₀ hU₀ V_s hV_s W_of deriv
  have hδ0 : 0 < δ := by linarith [hv.delta_pos]
  have hδ' : base.delta = δ / 2 / 2 := by linarith
  have hδ1' : δ / 2 < 1 / 2 := by linarith
  have haux := fun Y (hY : 0 < Y) => structuralPathProcedure hM hR base hv hb H H₀ U_H hBE_H
    Q θ r hr_lo hr_hi hr_prod U_ref hU_ref hδ' hδ1' ap b_coin b_step fresh hprec_path Y hY hprec_step
  refine ⟨(haux 1 zero_lt_one).1,?_⟩
  intro stepCost p ψ x pilotQ Y cnt K multiDist inp P
  refine ⟨pilot_worst n a_H hv,?_⟩
  have hY : ∀ τ, 0 < Y τ := fun _ => zero_lt_one.trans_le (le_max_left _ _)
  have hMK : ∀ τ, 2 ≤ M * K τ := fun τ => ((haux _ (hY τ)).2).choose
  have hi : ∀ τ draws, (inp τ draws).Valid :=
    fun τ => ((haux _ (hY τ)).2).choose_spec.choose
  refine ⟨hMK,hi,?_⟩
  intro q
  refine ⟨fun τ => ((haux _ (hY τ)).2).choose_spec.choose_spec.1,?_⟩
  let good := fun τ => x ≤ Y τ ∧ Y τ ≤ 6*x
  have hg : 1 - δ / 2 ≤ probEvent (pilotQ.runLaw (S₀ ^ R * U_ref) hU₀ U_H hBE_H.1 p V_s hV_s) good :=
    (show 1 - δ/2 ≤ 1 - base.delta by linarith).trans
      (pilot_joint a_H hv hb H (S₀ ^ R * U_ref) hU₀ U_H hBE_H p V_s hV_s)
  refine (show 1 - δ ≤ 1 - 2*(δ/2) by linarith).trans (pathSigmaSuccess
    (pilotQ.runLaw (S₀ ^ R * U_ref) hU₀ U_H hBE_H.1 p V_s hV_s)
    (fun τ => probBindSigma (multiDist τ) (fun draws =>
      (q τ draws).runLaw (S₀ ^ R * U_ref) hU₀ U_H hBE_H.1 p V_s hV_s))
    good _ hδ1' hg ?_)
  intro τ ht
  have hs := ((haux _ (hY τ)).2).choose_spec.choose_spec.2 ((le_max_right _ _).trans ht.1)
  have hk : K τ ≤ cnt (6*x) := by
    unfold K cnt
    have hy := hY τ
    have hh := ht.2
    gcongr
  have hlog : paperLog (((M*K τ:ℕ):ℝ)/base.delta) ≤ 26 * paperLog ((M:ℝ)*x/δ) := by
    rw [hδ]
    exact pathConfidence hM (show 1 ≤ x from le_max_left _ _) hδ0 hδ1 (le_max_left _ _) hk
  refine hs.trans (probEvent_mono _ fun z hz => ⟨hk,hlog,?_,hz⟩)
  intro hfalse
  subst fresh
  exact pathPairCalls (hMK τ) base hv (show 1 ≤ x from le_max_left _ _) (inp τ z.1)
    rfl rfl rfl Q (P τ z.1) (((haux _ (hY τ)).2).choose_spec.choose_spec.1 z.1).1
    hlog τ (q τ z.1) z.2 (deriv (zeroQubitKet n)) hz

open scoped Classical in
theorem structuralDynamicPath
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
    {δ : ℝ} (hδ : base.delta = δ / 4) (hδ1 : δ < 1 / 2) (fresh : Bool) :
    let b_coin := pathTablePrecision M R base.L
    let b_step := b_coin
    let δ_a := 1 / (2:ℝ)^b_coin
    let finite := fun x : ℝ => ∃ z : ℤ, |z| ≤ 2^(b_coin+2) ∧ x = (z:ℝ)/(2:ℝ)^b_coin
    ∃ ap : FinitePathApprox Q θ (base.T / (R : ℝ)) r δ_a,
    (∀ i, finite (ap.c_hat i) ∧ finite (ap.s_hat i) ∧ finite (ap.r_hat i)) ∧
    PathArithmetic ap hr_lo hr_hi b_coin b_coin ∧
    (∀ K : ℕ, pathDrawCost M K b_coin ≤ M*K*M *
      ((8*b_coin+178) * sramWordWidth (b_coin+5) + 11*sramMemOpCost 16 (b_coin+5) + b_coin)) ∧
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
    (∀ τ, (pilotQ.actualOracleCalls τ : ℝ) ≤ pilotRate base ∧
      pilotQ.peakLiveQubits τ ≤ 2*(n+1)+a_H ∧
      (pilotQ.actualWork τ : ℝ) ≤ sL1Stage1Const * (64 * sL1Base n a_H base)^sL1Stage1Deg +
        (sL1OracleBits base : ℝ)) ∧
    ∃ (hMK : ∀ τ, 2 ≤ M * K τ) (hi : ∀ τ draws, (inp τ draws).Valid),
      let q := fun τ draws => procedure a_H (inp τ draws) (hi τ draws) (hMK τ) fresh false (P τ draws) stepCost
      (∀ τ draws, (pauliCommMatrix (P τ draws)).rank / 2 ≤ (pauliCommMatrix Q).rank / 2 ∧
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
  intro b_coin b_step δ_a finite
  obtain ⟨ap,hf,hp,hs⟩ := pathDyadicTables (R := R) Q θ r hr_lo hr_hi hv.T_pos hv.lam_pos hv.eps_pos
  exact ⟨ap,hf,pathArithmetic ap hr_lo hr_hi (p := b_coin) hf b_coin,fun K => pathDrawCost_bound M K b_coin,
    structuralDynamicPathGiven hM hR base hv hb H H₀ U_H hBE_H Q θ r hr_lo hr_hi hr_prod U_ref
      hU_ref hδ hδ1 ap b_coin b_step fresh hp hs⟩

end
end WUP.ADAPTGradients
