import WUP.ADAPTGradients.StructuralTrialDifference

/-! Trial-copy gradients from two unflagged measured mixtures.

The two independent reset programs are chosen before the state. The final
composition uses the signed integer difference of the two clipped median
tables and the finite L1 postprocessor. Work bounds measure execution paths,
as in the Pauli compiler. Generation of the nonuniform reset tree, including
the rounded term table, is outside those bounds. -/
namespace WUP.ADAPTGradients
noncomputable section
open BigOperators Matrix WUP.Foundations WUP.PauliTomography Trial

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

lemma trialPrecision_bound {M B w : ℕ} (u : GradApproxOracleInput M B w)
    (hv : u.Valid) (ht : u.T = 1) :
    (precision u / 2)⁻¹ ≤ 8 * max 1 (u.beta * (u.lam / u.eps)) := by
  have hu := (approx_upperLam_bounds u hv).2.1
  have htau : u.beta * u.tau = u.eps / 2 := by
    unfold GradApproxOracleInput.tau
    rw [ht]
    have := hv.beta_pos
    field_simp
  have h : u.beta * u.upperLam / u.eps ≤ u.beta * (u.lam / u.eps) + 1 := by
    rw [← mul_div_assoc, div_le_iff₀ hv.eps_pos, add_mul, div_mul_cancel₀ _ hv.eps_pos.ne']
    linarith [mul_le_mul_of_nonneg_left hu hv.beta_pos.le, hv.eps_pos]
  unfold precision
  rw [inv_div, one_div, div_inv_eq_mul]
  have hmax := le_max_right (1 : ℝ) (u.beta * (u.lam / u.eps))
  have hmax' := le_max_left (1 : ℝ) (u.beta * (u.lam / u.eps))
  rcases le_total (u.beta * u.upperLam / u.eps) 1 with hl | hr
  · rw [max_eq_left hl]; linarith
  · rw [max_eq_right hr]; linarith

def trialRamCombine {M B w N W : ℕ} (u : GradApproxOracleInput M B w)
    (depth den : ℕ) (s t : SRamState 8 N W) :=
  l1Post u (l1Finite u).lam_w (2*den) fun i =>
    let x := s.readMemNat (depth+i.val)
    let y := t.readMemNat (depth+i.val)
    let v := sramFinalState (diffProg W den) (fun _ => false) (diffStart x y)
    sramSignedVal (v.regs 4) (v.regs 5)

lemma trialRamCombine_eq {M B w N W : ℕ} (u : GradApproxOracleInput M B w)
    (depth den : ℕ) (s t : SRamState 8 N W) (hd : 2*den < 2^W) :
    trialRamCombine u depth den s t = combine u depth den s t :=
  congrArg (l1Post u (l1Finite u).lam_w (2*den)) (funext fun i =>
    diffProg_exact M depth den s t i hd)

theorem structuralTrial :
    ∃ (K A : ℝ) (d : ℕ), 0 < K ∧ 0 < A ∧
    ∀ {n M T B w : ℕ} (_ : 2 ≤ M) (u : GradApproxOracleInput M B w)
      (_ : u.Valid) (_ : u.T = 1)
      (h0 : ℝ) (c : Fin T → ℝ) (P : Fin T → PauliString n)
      (_ : u.lam = ∑ i, |c i|) (Q : Fin M → PauliString n),
    let H : HermitianMat (QubitVec n) ℂ := h0 • 1 + ∑ i, c i • pauliHerm (P i)
    let bits := termPrecision T (precision u)
    let d₀ := (pauliCommMatrix Q).rank / 2
    let L := max 1 (u.beta * (u.lam / u.eps))
    ∃ (C G D den b : ℕ), 0 < den ∧ 1 ≤ b ∧
      (b:ℝ) ≤ 6 * paperLog (2/u.delta) ∧
      ((G+D+den:ℕ):ℝ) ≤ A * ((n:ℝ)+(M:ℝ)+8*L)^d ∧
      ((b*C:ℕ):ℝ) ≤ K * L ^ 4 * paperLog (2 + (d₀:ℝ)) * paperLog (2*(M:ℝ)/u.delta) ∧
      let depth := C*bits + 2*D
      let N := depth + b*M
      let W := N + 2*den + b + 1
      ∃ q : Bool → RealizedResetProtocol n 2 8 N W,
        let init := sramInitState 8 N W (fun _ => sramZero W)
        let run := costedSeqTwoRun ((q true).toCosted init) ((q false).toCosted init)
          (trialRamCombine u depth den) (postCost u N W den)
        (∀ τ : run.Transcript,
          (CostedBatchProtocol.transcriptCopies τ : ℝ) ≤
            2*K*L^4 * paperLog (2 + (d₀:ℝ)) * paperLog (2*(M:ℝ)/u.delta) ∧
          CostedBatchProtocol.transcriptPeakQubits τ ≤ 2*n ∧
          CostedBatchProtocol.transcriptOracleCalls τ = 0 ∧
          CostedBatchProtocol.transcriptWork τ ≤
            2*trialWork n M C G D den b bits + postCost u N W den) ∧
        ∀ ρ : MState (QubitVec n),
          1 - u.delta ≤ probEvent (run.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
            (fun τ => ∀ j, |CostedBatchProtocol.transcriptOut τ j -
              ∑ i, u.betaMat j i * gradDir H ρ (pauliHerm (Q i))| ≤ u.eps) := by
  obtain ⟨K,A,d,hK,hA,hrun⟩ := structuralTrialRaw
  refine ⟨52*K*8^4,A,d,by positivity,hA,?_⟩
  intro n M T B w hM u hv ht h0 c P hl Q H bits d₀ L
  have hlam : 0 < ∑ i, |c i| := hl ▸ hv.lam_pos
  obtain ⟨ha,ha1,_⟩ := precision_spec u hv
  have hd := hv.delta_pos
  have hδ : u.delta / 2 < 1 / 2 := by linarith [hv.delta_lt_half]
  obtain ⟨C,G,D,den,b,hden,hb,hbr,hg,hc,q,hq⟩ :=
    hrun hM Q c P hlam ha ha1 (half_pos hd) hδ
  have hm : (precision u/2)⁻¹ ≤ 8*L := trialPrecision_bound u hv ht
  rw [show 1 / (u.delta / 2) = 2 / u.delta by field_simp] at hbr
  rw [show (M:ℝ)/(u.delta/2) = 2*(M:ℝ)/u.delta by field_simp] at hc
  have hcopy : ((b*C:ℕ):ℝ) ≤
      52*K*8^4 * L^4 * paperLog (2+(d₀:ℝ)) * paperLog (2*(M:ℝ)/u.delta) := by
    have hlog := paperLog_pos (2+(d₀:ℝ))
    have hlog' := paperLog_pos (2*(M:ℝ)/u.delta)
    refine hc.trans ?_
    rw [mul_assoc (52*K) ((8:ℝ)^4), ← mul_pow]
    gcongr
  refine ⟨C,G,D,den,b,hden,hb,hbr,hg.trans ?_,hcopy,?_⟩
  · gcongr
  intro depth N W
  refine ⟨q,?_⟩
  intro init run
  constructor
  · intro τ
    obtain ⟨t,v,_,hcopies,hgates,hor,hbits,hpeak⟩ :=
      costedSeqTwoRun_resources ((q false).toCosted init) (trialRamCombine u depth den)
        (postCost u N W den) ((q true).toCosted init) τ
    obtain ⟨cp,pp,wp,_⟩ := hq true
    obtain ⟨cm,pm,wm,_⟩ := hq false
    have hcp := ((q true).toCosted_transcriptCopies_le init t).trans cp
    have hcm := ((q false).toCosted_transcriptCopies_le init v).trans cm
    have hop := (q true).toCosted_transcriptOracleCalls_eq_zero init t
    have hom := (q false).toCosted_transcriptOracleCalls_eq_zero init v
    refine ⟨?_,?_,by rw [hor,hop,hom],?_⟩
    · rw [hcopies, Nat.cast_add]
      have hp := (Nat.cast_le.mpr hcp).trans hcopy
      have hm' := (Nat.cast_le.mpr hcm).trans hcopy
      linarith only [hp,hm']
    · rw [hpeak]
      exact max_le (((q true).toCosted_transcriptPeakQubits_le init t).trans pp)
        (((q false).toCosted_transcriptPeakQubits_le init v).trans pm)
    · unfold CostedBatchProtocol.transcriptWork
      rw [hgates,hor,hop,hom,hbits]
      have hgp := (q true).toCosted_transcriptGates_le init t
      have hgm := (q false).toCosted_transcriptGates_le init v
      have hbp := (q true).toCosted_transcriptBitOps_le init t
      have hbm := (q false).toCosted_transcriptBitOps_le init v
      unfold bits
      omega
  · intro ρ
    let ok := fun s (x : SRamState 8 N W) => ∀ i,
      |readPauliEstimate M depth den x i - (revShiftRho c P hlam ρ s).exp_val (pauliHerm (Q i))| ≤ precision u
    let out := fun x : Fin B → ℝ => ∀ j, |x j -
      ∑ i, u.betaMat j i * gradDir H ρ (pauliHerm (Q i))| ≤ u.eps
    have hdw : 2*den < 2^W := by
      have hlt : W < 2^W := Nat.lt_two_pow_self
      omega
    have hpair := costedSeqTwoRun_event_prob_ge_mul ((q true).toCosted init)
      ((q false).toCosted init) (trialRamCombine u depth den) (postCost u N W den)
      (AdaptiveBatchProtocol.iidSupply ρ) (ok true) (ok false) out
      (fun s t hs hm => by
        rw [trialRamCombine_eq _ _ _ _ _ hdw]
        exact combine_spec (by omega) u hv ht h0 c P hl hlam Q ρ depth den hden s t hs hm)
    exact (show 1 - u.delta ≤ (1-u.delta/2)*(1-u.delta/2) by nlinarith [sq_nonneg u.delta]).trans
      ((mul_le_mul ((hq true).2.2.2 ρ) ((hq false).2.2.2 ρ) (by linarith)
        (probEvent_nonneg _ _)).trans hpair)

end
end WUP.ADAPTGradients
