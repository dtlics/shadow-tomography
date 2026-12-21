import WUP.PauliTomography.UniformPairController
import WUP.PauliTomography.UniformPairRunExact
import WUP.PauliTomography.UniformMainAccuracy

/-! The public list controller realizes the very same empirical-square
tree used by the reset, accuracy and copy estimates. -/
noncomputable section
namespace WUP.PauliTomography.UniformPair
open WUP.Foundations WUP.InfoGain WUP.WeakMeasurement WUP.FeedbackInfo
  WUP.GeneralTomography AdaptiveBatchProtocol UniformPublic
variable {n M E F : ℕ} {P : Fin M → PauliString n} {m : ℕ → ℕ}
set_option maxHeartbeats 4000000

def SelectedPairRun (C₀ A : ℝ) (d : ℕ) : Prop :=
  ∀ (n M : ℕ) (hM : 2 ≤ M) (P : Fin M → PauliString n) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1),
    let d₀ := (pauliCommMatrix P).rank / 2
    let M₀ := max 2 ((Finset.univ.image P).erase (pauliId n)).card
    let prm := Classical.choice (exists_pairNoCapParams (show 2 ≤ M₀ by omega) d₀
      (lt_min hε0 (by norm_num : (0 : ℝ) < 1 / 2)) (lt_of_le_of_lt (min_le_right _ _) (by norm_num)))
    ∃ (Q ideal : AdaptiveBatchProtocol (QubitVec n) (Fin M → ℝ) 2) (C G D den : ℕ),
      Q = detPairRunProto pulseSK hM P ε hε0 hε1 ∧
      den = detPairOutDen hM P ε hε0 hε1 ∧
      ResetTreeCert Q C G (2*n+2*M) D ∧
      0 < den ∧
      (∀ τ : Q.Transcript, ∀ i, ∃ z : ℤ, z.natAbs ≤ den ∧
        transcriptOut τ i = (z:ℝ) / (den:ℝ)) ∧
      ((G+D+den : ℕ) : ℝ) ≤ A * ((n:ℝ) + (M:ℝ) + ε⁻¹)^d ∧
      (C : ℝ) ≤ C₀ * ε⁻¹ ^ 4 * (prm.J : ℝ) * paperLog (2 + (d₀ : ℝ)) ∧
      (∀ ρ, ProtoOutTVLe id Q ideal (iidSupply ρ) ((2 : ℝ) ^ (-(8 * (prm.J : ℤ))))) ∧
      (∀ ρ, probEvent (ideal.transcriptLaw (iidSupply ρ))
        (fun τ => ∃ i : Fin M, ε < |transcriptOut τ i - ρ.exp_val (pauliHerm (P i))|) ≤
          4 * (2 : ℝ) ^ (-(8 * (prm.J : ℤ))))
theorem pairSelected :
    ∃ (K A : ℝ) (d : ℕ), 0 < K ∧ 0 < A ∧ SelectedPairRun K A d := by
  let synth := pulseSK
  obtain ⟨A,d,hA,hpoly⟩ := detPairRun_poly synth
  obtain ⟨C,hC,hcopies⟩ := detPairRunCopies_le
  obtain ⟨_,_,hsingle⟩ := detPairRunProto_spec synth
  obtain ⟨_,_,hideal⟩ := prop_pair_run
  refine ⟨C,A,d,hC,hA,?_⟩
  intro n M hM P ε hε0 hε1 d₀ M₀ prm
  exact ⟨detPairRunProto synth hM P ε hε0 hε1, pairRunProto hM P ε hε0 hε1,
    detPairRunCopies hM P ε hε0 hε1, detPairRunGates synth hM P ε hε0 hε1,
    detPairRunDraws hM P ε hε0 hε1, detPairOutDen hM P ε hε0 hε1,
    rfl, rfl, detPairRunProto_reset synth hM P ε hε0 hε1, detPairOutDen_pos hM P ε hε0 hε1,
    detPairRunProto_out_exact_rat synth hM P ε hε0 hε1,
    hpoly n M hM P ε hε0 hε1, hcopies hM P hε0 hε1, (hsingle hM P hε0 hε1).2,
    fun ρ => ((hideal hM P hε0 hε1).2 ρ).le⟩

theorem wordDen_eq (hM : 2 ≤ M) (he : 1 ≤ E) (h0 : 0 < dy E) (h1 : dy E < 1)
    (hr : Ready P E F (Nat.ceil pairLambda) m) :
    wordDen n M m = detPairOutDen hM P (dy E) h0 h1 := by
  let p := UniformPair.ofInput P E F
  have hM' : 2 ≤ p.M := le_max_left 2 _
  let prm := Classical.choice (exists_pairNoCapParams hM' p.d
    (lt_min h0 (by norm_num : (0 : ℝ) < 1 / 2)) (lt_of_le_of_lt (min_le_right _ _) (by norm_num)))
  obtain ⟨ha,_,_,_,hsmall⟩ := Schedule.canonical p he prm
  have hs := schedule_exact p hM' rfl he prm
  simp only [Prod.mk.injEq] at hs
  obtain ⟨_,_,_,hK,_,_⟩ := hs
  dsimp only [wordDen]
  simp only [show m (schedAt n M + 0) = UniformPair.output p 0 from hr.values 0,
    show m (schedAt n M + 21) = UniformPair.output p 21 from hr.values 21,
    show m (schedAt n M + 19) = UniformPair.output p 19 from hr.values 19]
  change (if (if p.M ≤ (2^p.a)^2 then 1 else 0 : ℕ) = 1 then
    Schedule.direct p.a p.J else 2 ^ p.a) = _
  simp only [← hsmall]
  rw [← hK,ha]
  dsimp only [detPairOutDen]
  by_cases h : (p.M : ℝ) ≤ prm.a⁻¹^2
  · erw [ite_eq_left h,ite_eq_left rfl,ite_eq_left h]; rfl
  · erw [ite_eq_right h, ite_eq_right (by decide : (0:ℕ) ≠ 1), ite_eq_right h]; rfl

/-- All estimates, including the copy budget, are for the same protocol
computed from the packed list and the requested dyadic precisions. -/
theorem fromPublic_spec {K A : ℝ} {d : ℕ} (hs : SelectedPairRun K A d) (hK : 0 < K)
    (hM : 2 ≤ M) (he : 1 ≤ E) (h0 : 0 < dy E) (h1 : dy E < 1)
    (hf : 0 < dy F) (hf1 : dy F < 1 / 2)
    (hr : Ready P E F (Nat.ceil pairLambda) m) :
    let Q := fromPublic n M m
    let b := repeatFromMemory n M m
    let den := wordDen n M m
    let rank := (pauliCommMatrix P).rank / 2
    ∃ C G D : ℕ,
      ResetTreeCert Q C (b*G) (2*n+2*M) (b*D) ∧
      (C : ℝ) ≤ 52*K*(dy E)⁻¹^4*paperLog (2+(rank:ℝ))*paperLog ((M:ℝ)/dy F) ∧
      (b : ℝ) ≤ 6 * paperLog (1/dy F) ∧
      0 < den ∧
      ((G+D+den : ℕ) : ℝ) ≤ A * ((n:ℝ) + (M:ℝ) + (dy E)⁻¹)^d ∧
      ∀ ρ, 1 - dy F ≤ probEvent (Q.transcriptLaw (iidSupply ρ))
        (fun τ => ∀ i, |transcriptOut τ i - ρ.exp_val (pauliHerm (P i))| ≤ dy E) := by
  intro Q b den rank
  obtain ⟨q,ideal,C,G,D,u,hq,hu,hcert,hd,_,hw,hc,htv,ha⟩ := hs n M hM P (dy E) h0 h1
  obtain ⟨hb,hc',hacc⟩ := detPauliAmplify hM P h0 hf hf1 hK C q ideal hc htv ha
  let prm := Classical.choice (exists_pairNoCapParams
    (show 2 ≤ max 2 (labelSet P).card from le_max_left _ _) rank
    (lt_min h0 (by norm_num : (0 : ℝ) < 1 / 2)) (lt_of_le_of_lt (min_le_right _ _) (by norm_num)))
  let k := ((1 + Nat.ceil (Real.logb 2 (1 / dy F))) / prm.J) / 2 + 1
  have hrep : b = 2*k+1 := repeatFromMemory_eq hr prm
  have hden : den = u := (wordDen_eq hM he h0 h1 hr).trans hu.symm
  have hqu : runFromMemory pulseSK n M m = q :=
    (runFromMemory_eq _ hM he h0 h1 hr).trans hq.symm
  have hhalf : repeatFromMemory n M m / 2 = k := by change b/2 = k; omega
  have hfull : Q = protoMap (fun (rows : Fin (2*k+1) → Fin M → ℝ) i =>
      realMedian (fun r => rows r i)) (protoRepeat (2*k+1) q) := by
    dsimp only [Q,fromPublic]
    rw [hhalf,hqu]
  rw [hfull,hrep,hden]
  exact ⟨(2*k+1)*C,G,D,(hcert.repeat _).map _,hc',hb,hd,hw,hacc⟩


theorem fromPublic_real {K A : ℝ} {d : ℕ} (hs : SelectedPairRun K A d)
    (hK : 0 < K) (hA : 0 < A) (hM : 2 ≤ M)
    {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ) (hδ1 : δ < 1/2)
    (hr : Ready P (bitsFor ε) (bitsFor δ) (Nat.ceil pairLambda) m) :
    let Q := fromPublic n M m
    let b := repeatFromMemory n M m
    let den := wordDen n M m
    let rank := (pauliCommMatrix P).rank / 2
    ∃ C G D : ℕ,
      ResetTreeCert Q C (b*G) (2*n+2*M) (b*D) ∧
      (C : ℝ) ≤ 1664*K*ε⁻¹^4*paperLog (2+(rank:ℝ))*paperLog ((M:ℝ)/δ) ∧
      (b : ℝ) ≤ 12 * paperLog (1/δ) ∧
      0 < den ∧
      ((G+D+den : ℕ) : ℝ) ≤ A * ((n:ℝ) + (M:ℝ) + 2*ε⁻¹)^d ∧
      ∀ ρ, 1 - δ ≤ probEvent (Q.transcriptLaw (iidSupply ρ))
        (fun τ => ∀ i, |transcriptOut τ i - ρ.exp_val (pauliHerm (P i))| ≤ ε) := by
  intro Q b den rank
  obtain ⟨he,he0,he1⟩ := dyadic_bounds hε hε1
  obtain ⟨_,hf0,hf1⟩ := dyadic_bounds hδ (by linarith)
  obtain ⟨C,G,D,hcert,hc,hb,hd,hw,ha⟩ := fromPublic_spec hs hK hM he
    (by linarith) (he1.trans_lt hε1) (by linarith) (hf1.trans_lt hδ1) hr
  have hε' := dy_inv_bound hε he0
  have hM' : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hδ' := log_dyadic_le (x := (M:ℝ)) hδ hf0 (by linarith)
  refine ⟨C,G,D,hcert,hc.trans ?_,hb.trans ?_,hd,hw.trans ?_,?_⟩
  · have hp := paperLog_pos (2+(rank:ℝ))
    have hq := paperLog_pos ((M:ℝ)/dy (bitsFor δ))
    have hp' := paperLog_pos ((M:ℝ)/δ)
    have : 0 < dy (bitsFor ε) := by linarith
    calc
      _ ≤ 52*K*(2*ε⁻¹)^4*paperLog (2+(rank:ℝ))*(2*paperLog ((M:ℝ)/δ)) := by gcongr
      _ = _ := by ring
  · linarith [log_dyadic_le (x := 1) hδ hf0 (by linarith)]
  · have : 0 < dy (bitsFor ε) := by linarith
    gcongr
  · intro ρ
    refine (sub_le_sub_left hf1 1).trans ((ha ρ).trans (probEvent_mono _ ?_))
    exact fun τ h i => (h i).trans he1

end WUP.PauliTomography.UniformPair


