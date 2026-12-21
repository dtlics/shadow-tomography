import WUP.ADAPTGradients.StructuralL1TracedRun
import WUP.GeneralTomography.StructuralSynthesisTracedCache

/-! L.1 and signed product paths with the explicit gate synthesis bit trace. -/
namespace WUP.ADAPTGradients.L1
open WUP.GeneralTomography.SynthesisWork
noncomputable def compilerCache : CacheTrace where
  extra C j := levelExtra C 1 j
  A := levelExtra_le.choose
  d := levelExtra_le.choose_spec.choose
  bound C j := levelExtra_le.choose_spec.choose_spec C 1 j
end WUP.ADAPTGradients.L1

noncomputable section
namespace WUP.ADAPTGradients.L1Oracle
open BigOperators Matrix WUP.Foundations WUP.ADAPTGradients.L1
open scoped Classical ComplexOrder Kronecker RealInnerProductSpace Matrix.Norms.L2Operator
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

namespace Sources
variable {n M B w a : ℕ} (s : Sources M B w)
  {lam : ℝ} {rows : Fin B → Fin M → ℝ}

def TracedGenerated (g : GenerationPlan) (lam : ℝ) (rows : Fin B → Fin M → ℝ)
    (fresh : Bool) (P : Fin M → PauliString n) (q : Proc n a B) (bits : ℕ) : Prop :=
  let i := s.input lam rows
  let S := 64 * sL1Base n a i
  s.Generated g lam rows fresh P q bits ∧
    FeedbackPaid q (l1AllConst * (257 * S^2) ^ l1AllDeg +
        2 * (((s.maxSize + 3) * 64 : ℕ) : ℝ) * S^(s.degree+2)) ∧
    ∀ (τ : q.Transcript) (h : Histories q.m_bits q.k_med), TracedRun compilerCache i fresh P q τ h
      ((1 + (skSramOverhead : ℝ)) * (l1AllConst * (257 * S^2) ^ l1AllDeg +
        2 * (((s.maxSize + 3) * 64 : ℕ) : ℝ) * S^(s.degree+2)) +
        generationRate g.A g.K g.b g.e (512 * S))

theorem tracedGenerated {g : GenerationPlan} {fresh : Bool} {P : Fin M → PauliString n}
    {q : Proc n a B} {bits : ℕ} (h : s.Generated g lam rows fresh P q bits) :
    s.TracedGenerated g lam rows fresh P q bits :=
  ⟨h,h.1.feedback (fun τ => (h.2.1 τ).2),
    fun τ hist => (h.2.2 τ hist).trace compilerCache⟩

theorem cor_adapt_uccsd_traced_continuous
    (h : s.Represents lam rows) (hM : 2 ≤ M) (P : Fin M → PauliString n)
    (H : HermitianMat (QubitVec n) ℂ)
    (U_H : Matrix (QubitVec a × QubitVec n) (QubitVec a × QubitVec n) ℂ)
    (hBE : IsBlockEncoding U_H (((lam⁻¹ : ℝ) : ℂ) • H.mat) 1 0)
    (H₀ : HermitianMat (QubitVec n) ℂ) (hH₀ : ‖H₀.mat‖ ≤ (s.input lam rows).kappa)
    (U : Matrix (QubitVec n) (QubitVec n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (QubitVec n) ℂ) :
    let inp := s.input lam rows
    let Q := fun j => pauliHerm (P j)
    let V := unitaryEvol H₀ inp.T * U
    let hV : V ∈ Matrix.unitaryGroup (QubitVec n) ℂ :=
      Submonoid.mul_mem _ (unitaryEvol_unitary H₀ inp.T) hU
    let ψ := unitaryMulKet V hV (zeroQubitKet n)
    let x := max 1 (residual H ψ * inp.T / inp.eps)
    let target := contTiedTarget H H₀ Q inp.betaMat inp.T (MState.pure ψ)
    let m := contGridBits (l1Finite inp)
    let bits := sramDyadicTimeGridBitOps m
    (∀ b : Fin B,
      let K : ℝ → HermitianMat (QubitVec n) ℂ := fun θ => H₀ + (θ / 2 : ℝ) •
        (∑ j : Fin M, inp.betaMat b j • Q j)
      let Vθ := fun θ => unitaryEvol (K θ) inp.T * U
      let hVθ : ∀ θ, Vθ θ ∈ Matrix.unitaryGroup (QubitVec n) ℂ :=
        fun _ => Submonoid.mul_mem _ (unitaryEvol_unitary _ _) hU
      HasDerivAt (fun θ => (unitaryConjState (Vθ θ) (hVθ θ) (MState.pure (zeroQubitKet n))).exp_val H)
        (target b) 0) ∧
    (bits : ℝ) ≤ 256 * (64 * sL1Base n a inp)^2 ∧
    ∀ fresh : Bool,
      let q := procedure a inp (s.valid h) hM fresh false P bits
      s.TracedGenerated pauliPlan lam rows fresh P q bits ∧
      1 - inp.delta ≤ probEvent (q.runLaw V hV U_H hBE.1
        (finUniformDist (2^m) (Nat.two_pow_pos m)) (contGridSuffix H₀ inp.T m)
        (contGridSuffix_unitary H₀ inp.T m)) (RankJoint q inp fresh P x target) := by
  have hc := cor_adapt_uccsd_uniform_continuous (s.input lam rows) (s.valid h)
    hM P H U_H hBE H₀ hH₀ U hU
  intro i Q V hV ψ x target m bits
  refine ⟨hc.1, hc.2.1, ?_⟩
  intro fresh q
  exact ⟨s.tracedGenerated (s.generated pauliPlan a h hM fresh false P bits hc.2.1), (hc.2.2 fresh).2⟩

theorem cor_adapt_uccsd_traced_append (h : s.Represents lam rows) (hM : 2 ≤ M) (P : Fin M → PauliString n)
    (H : HermitianMat (QubitVec n) ℂ)
    (U_H : Matrix (QubitVec a × QubitVec n) (QubitVec a × QubitVec n) ℂ)
    (hBE : IsBlockEncoding U_H (((lam⁻¹ : ℝ) : ℂ) • H.mat) 1 0)
    (U : Matrix (QubitVec n) (QubitVec n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (hT : (s.input lam rows).T = 1) :
    let i := s.input lam rows
    UniformAppendGuarantee a i (s.valid h) hM P H U_H hBE U hU ∧
      ∀ fresh : Bool, s.TracedGenerated pauliPlan lam rows fresh P (procedure a i (s.valid h) hM fresh true P 0) 0 :=
  ⟨cor_adapt_uccsd_uniform_append _ (s.valid h) hM P H U_H hBE U hU hT,
    fun fresh => s.tracedGenerated (s.generated pauliPlan a h hM fresh true P 0 (by simp; positivity))⟩

end Sources
end WUP.ADAPTGradients.L1Oracle
end
open BigOperators Complex Matrix WUP.Foundations WUP.PauliTomography
open scoped ComplexOrder Kronecker HermitianMat RealInnerProductSpace Matrix.Norms.L2Operator
namespace WUP.ADAPTGradients
noncomputable section
open L1 PathSource

set_option maxHeartbeats 2000000
set_option maxRecDepth 6000


def PathPilotTraced {n a w : ℕ} (base : GradApproxOracleInput 0 0 w) (q : Pilot n a) :=
  PathPilotGenerated base q ∧ FeedbackCertified q.p_qft ∧
  ∀ (τ : q.Transcript) (h : Histories q.m_bits q.k_med),
    ((q.actualWork τ + pilotSynthesis q h + feedbackBits q.runStage1 q.p_qft h : ℕ) : ℝ) ≤
      feedbackRate ((1+(skSramOverhead:ℝ)) * (sL1Stage1Const * (64 * sL1Base n a base)^sL1Stage1Deg +
        (sL1OracleBits base : ℝ)))

theorem PathPilotGenerated.traced {n a w : ℕ} {base : GradApproxOracleInput 0 0 w} {q : Pilot n a}
    (hg : PathPilotGenerated base q) : PathPilotTraced base q :=
  ⟨hg, feedbackCertified q.hp_qft, fun τ h =>
    feedback_upgrade q.runStage1 q.hp_qft h (work := q.actualWork τ) (hg τ h).2⟩

def PathTraced {n a m b w : ℕ} (q : Proc n a b) (inp : GradApproxOracleInput m b w)
    (fresh : Bool) (P : Fin m → PauliString n) (bits : ℕ) :=
  PathGenerated q inp fresh P bits ∧ FeedbackPaid q (workRate n a inp bits) ∧
  ∀ u : q.Transcript, ∀ hist : Histories q.m_bits q.k_med,
    let g := L1Oracle.pauliPlan
    TracedRun compilerCache inp fresh P q u hist
      ((1 + (skSramOverhead:ℝ)) * workRate n a inp bits +
        generationRate g.A g.K g.b g.e (512 * (64 * sL1Base n a inp)))


theorem PathGenerated.traced {n a m b w bits : ℕ} {q : Proc n a b} {inp : GradApproxOracleInput m b w}
    {fresh : Bool} {P : Fin m → PauliString n} (hg : PathGenerated q inp fresh P bits) :
    PathTraced q inp fresh P bits :=
  ⟨hg,hg.1.feedback (fun τ => (hg.1.2.1 τ).2.2),fun τ h => (hg.2 τ h).trace compilerCache⟩

open scoped Classical in
theorem structuralAnglePathTraced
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
    (codes : Terms M) (hc : PathAngle.Represents codes θ r) (fresh : Bool) :
    let hv : base.Valid := by rw [← he]; exact src.valid hs
    let t := PathAngle.terms codes base R
    let ht := PathAngle.represents codes hv hR hc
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
    PathPilotTraced base pilotQ ∧
    (∀ τ, (select τ).val = K τ ∧
      (K τ : ℝ) ≤ PathCount.budget M δ (1+16*base.L) ∧
      (pilotQ.actualOracleCalls τ : ℝ) ≤ pilotRate base ∧
      pilotQ.peakLiveQubits τ ≤ 2*(n+1)+a_H ∧
      (pilotQ.actualWork τ : ℝ) ≤ sL1Stage1Const * (64 * sL1Base n a_H base)^sL1Stage1Deg +
        (sL1OracleBits base : ℝ)) ∧
    ∃ (hMK : ∀ τ, 2 ≤ M * K τ) (hi : ∀ τ draws, (inp τ draws).Valid),
      let q := fun τ draws => procedure a_H (inp τ draws) (hi τ draws) (hMK τ) fresh false (P τ draws) stepCost
      (∀ τ draws, PathTraced (q τ draws) (inp τ draws) fresh (P τ draws) stepCost) ∧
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
  intro hv t ht b_coin b_step ap h S₀ hU₀ V_s hV_s W_of deriv
  have aux := structuralUniformPathCore hM hR base src hs he hb H H₀ U_H hBE_H Q θ r
    hr_lo hr_hi hr_prod U_ref hU_ref hδ hδ1 t ht fresh
  refine ⟨aux.1,?_⟩
  intro stepCost p ψ x pilotQ Y cnt K multiDist inp P select
  obtain ⟨hp,hMK,hi,hq,hprob⟩ := aux.2
  refine ⟨PathPilotGenerated.traced (pilot_generated n a_H hv),hp,hMK,hi,?_⟩
  intro q
  refine ⟨?_,hq,hprob⟩
  exact fun τ draws => (pathGenerated a_H (hi τ draws) (hMK τ) fresh (P τ draws) stepCost).traced

end
end WUP.ADAPTGradients

