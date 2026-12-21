import WUP.PauliTomography.UniformPairInvariantCore

namespace WUP.PauliTomography.UniformPair

open WUP.Foundations WUP.GeneralTomography WUP.InfoGain WUP.WeakMeasurement
open WUP.FeedbackInfo AdaptiveBatchProtocol
noncomputable section
set_option maxHeartbeats 2000000

variable {U n m G : ℕ}

lemma transition_of_built (hBuilt : Built U) (synth : UniformFiniteSynth1)
    (hm : 1 ≤ m) (aExp uExp E : ℕ) (isFinal : Bool)
    (ha : (2 : ℝ) ^ (-(aExp : ℤ)) ≤ 1 / 8)
    (db : DetPairSavedBundle n m G) (p z : Fin m → RatPair)
    (R_trot p_sk p_bits : ℕ)
    (hM : m ≤ U) (ht : db.tExp ≤ U) (hu : uExp ≤ U)
    (hR : pauliR ((2 : ℝ) ^ (-(aExp : ℤ))) ≤ U)
    (hB : pairB ((2 : ℝ) ^ (-(aExp : ℤ))) ≤ U)
    (hV : pauliV ((2 : ℝ) ^ (-(aExp : ℤ))) E ≤ U)
    (hp : ∀ i, Small U (p i)) (hz : ∀ i, Small U (z i)) :
    ∀ τ : (detPairTransitionProto synth hm aExp uExp E isFinal ha db p z R_trot p_sk p_bits).Transcript,
      OutputFits U (transcriptOut τ) := by
  unfold detPairTransitionProto
  intro τ
  obtain ⟨τ₁, τ₂, h₁⟩ := protoBind_transcriptOut_exists _ _ τ
  obtain ⟨τ₃, τ₄, h₂⟩ := protoBind_transcriptOut_exists _ _ τ₂
  rw [h₁,h₂]
  have hr : 2 ≤ pauliR ((2 : ℝ) ^ (-(aExp : ℤ))) := by
    have he := (pairParams_bounds (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-(aExp : ℤ))) ha ⟨aExp,rfl⟩).2.1
    have hg : (2 : ℝ) ≤ pauliR ((2 : ℝ) ^ (-(aExp : ℤ))) := by
      rw [he, le_div_iff₀ (by positivity)]
      nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (-(aExp : ℤ)) by positivity]
    exact_mod_cast hg
  have hc := hBuilt _ uExp hr db p z (transcriptOut τ₁) hM ht hu hR hB hp hz
  have hz' := fun i => bell_small (le_max_left 1 _ : 0 < pauliV ((2 : ℝ) ^ (-(aExp : ℤ))) E)
    (db.P_pos i) (transcriptOut τ₃) hV
  cases isFinal
  · cases τ₄
    exact ⟨hc.1,hc.2,hz'⟩
  · obtain ⟨_, τ₅, h₃⟩ := protoBind_transcriptOut_exists _ _ τ₄
    obtain ⟨_, h₄⟩ := protoMap_transcriptOut_exists _ _ τ₅
    rw [h₃,h₄]
    exact ⟨hc.1,hc.2,hz'⟩


variable {synth : UniformFiniteSynth1} {rt sk bits : ℕ}
namespace Certified
variable {P : AdaptiveBatchProtocol (QubitVec n) (DetPairRetryOut n m) 2} {C D L K : ℕ}

lemma halt (o : DetPairRetryOut n m) (h : Sized U L o.passedState) :
    Certified synth rt sk bits U (.halt o) C L := ⟨(Audit.halt _).mono (Nat.zero_le _), fun ⟨⟩ => h⟩

lemma bind (h : Certified synth rt sk bits U P C L)
    {f : DetPairRetryOut n m → AdaptiveBatchProtocol (QubitVec n) (DetPairRetryOut n m) 2}
    (hf : ∀ o : DetPairRetryOut n m, Sized U L o.passedState → Certified synth rt sk bits U (f o) D K) :
    Certified synth rt sk bits U (protoBind P f) (C+D) K := by
  refine ⟨.bind h.1 (fun τ => (hf _ (h.2 τ)).1), fun τ => ?_⟩
  obtain ⟨τ₁,τ₂,he⟩ := protoBind_transcriptOut_exists _ _ τ
  rw [he]
  exact (hf _ (h.2 τ₁)).2 τ₂

lemma map (h : Certified synth rt sk bits U P C L) (f : DetPairRetryOut n m → DetPairRetryOut n m)
    (hf : ∀ o : DetPairRetryOut n m, Sized U L o.passedState → Sized U K (f o).passedState) :
    Certified synth rt sk bits U (protoMap f P) C K := by
  refine ⟨.map f h.1, fun τ => ?_⟩
  obtain ⟨τ₁,he⟩ := protoMap_transcriptOut_exists _ _ τ
  rw [he]
  exact hf _ (h.2 τ₁)
end Certified


lemma quarter_cert
    (sub : ℕ → Bool → ℕ → DetPairRetryState n m →
        AdaptiveBatchProtocol (QubitVec n) (DetPairRetryOut n m) 2)
    (idx : ℕ) (fin : Bool) (E C L : ℕ)
    (h : ∀ st, Sized U U st → Certified synth rt sk bits U (sub idx fin E st) C L)
    (st : DetPairRetryState n m) (hs : Sized U U st) :
    Certified synth rt sk bits U (detPairRetryQuarter sub idx fin E st) (C+C) (2*L) := by
  by_cases hne : st.active.Nonempty
  · rw [detPairRetryQuarter_pos _ _ _ _ _ hne]
    refine Certified.bind (h _ hs) (fun o₁ ho₁ => ?_)
    refine Certified.map (h _ ?_) _ (fun _ ho₂ => ho₁.merge ho₂)
    split
    · exact ⟨⟨hs.1.1, hs.1.2⟩, hs.2⟩
    · exact ⟨⟨hs.1.1, fun g => Fin.elim0 g⟩, Nat.zero_le _⟩
  · rw [detPairRetryQuarter_neg _ _ _ _ _ hne]
    exact Certified.halt _ ⟨⟨hs.1.1, fun g => Fin.elim0 g⟩, Nat.zero_le _⟩

theorem retry_of_built (hBuilt : Built U) (synth : UniformFiniteSynth1)
    {m₀ : ℕ} (P : Fin m₀ → PauliString n)
    (R aExp : ℕ) (ha : (2 : ℝ) ^ (-(aExp : ℤ)) ≤ 1 / 8)
    (hm : 1 ≤ m₀) (p : Fin m₀ → RatPair) (rt sk bits : ℕ)
    (hM : m₀ ≤ U) (hν : 2^R ≤ U)
    (hr : pauliR ((2 : ℝ) ^ (-(aExp : ℤ))) ≤ U)
    (hb : pairB ((2 : ℝ) ^ (-(aExp : ℤ))) ≤ U)
    (ht : ∀ j, pauliScheduleStrengthExp ((2^R)^2) m₀ aExp j ≤ U)
    (hv : pauliV ((2 : ℝ) ^ (-(aExp : ℤ))) (2^R) ≤ U)
    (hp : ∀ i, Small U (p i)) :
    ∀ r idx fin E st, r ≤ R → E ≤ 2^R → Sized U U st →
      Certified synth rt sk bits U (detPairRetrySubProto synth P R aExp ha hm p rt sk bits r idx fin E st) (8^r) (2^r) := by
  intro r
  induction r with
  | zero =>
    intro idx fin E st _ hE hs
    have hV : pauliV ((2 : ℝ) ^ (-(aExp : ℤ))) E ≤ U := by
      apply le_trans _ hv
      unfold pauliV
      apply max_le_max_left
      apply Nat.ceil_mono
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr hE) (by norm_num)) (sq_nonneg _)
    dsimp only [detPairRetrySubProto]
    split
    · rename_i hne
      split
      · rename_i hwf
        let db := st.toBundle P (pauliScheduleStrengthExp ((2^R)^2) m₀ aExp idx) hne hwf.1 hwf.2.1 hwf.2.2
        let e := st.active.pauliActiveOrder
        have hcard : st.active.card ≤ U := (st.active.card_le_univ.trans_eq (Fintype.card_fin _)).trans hM
        have hout := transition_of_built hBuilt synth (Finset.card_pos.mpr hne) aExp
          (pauliScheduleStrengthExp ((2^R)^2) m₀ aExp (idx+1)) E fin ha db
          (fun i => p (e.symm i).1) (fun i => st.zPrev (e.symm i).1) rt sk bits
          hcard (ht idx) (ht (idx+1)) hr hb hV (fun _ => hp _) (fun _ => hs.1.1 _)
        refine ⟨.step (Finset.card_pos.mpr hne) aExp
          (pauliScheduleStrengthExp ((2^R)^2) m₀ aExp (idx+1)) E fin ha db
          (fun i => p (e.symm i).1) (fun i => st.zPrev (e.symm i).1) _
          hcard (ht idx) (ht (idx+1)) hs.2 hr hb hV
          (fun _ => hp _) (fun _ => hs.1.1 _) hs.1.2 hout, fun τ => ?_⟩
        obtain ⟨τ', he⟩ := protoMap_transcriptOut_exists _ _ τ
        rw [he]
        refine ⟨?_,le_rfl⟩
        constructor
        · intro i
          dsimp only
          split
          · exact (hout τ').2.2 _
          · exact hs.1.1 i
        · intro g
          fin_cases g
          exact ⟨hcard,(hout τ').2.1⟩
      · exact Certified.halt _ ⟨⟨hs.1.1, fun g => Fin.elim0 g⟩, Nat.zero_le _⟩
    · exact Certified.halt _ ⟨⟨hs.1.1, fun g => Fin.elim0 g⟩, Nat.zero_le _⟩
  | succ r ih =>
    intro idx fin E st hr' hE hs
    let sub := detPairRetrySubProto synth P R aExp ha hm p rt sk bits r
    have hq := fun i f j (hj : j ≤ 2^R) => quarter_cert (U := U) sub i f j (8^r) (2^r)
      (fun t ht' => ih i f j t (by omega) hj ht')
    have hk : 2^(r+1) ≤ 2^R := Nat.pow_le_pow_right (by decide) hr'
    have hlim : 2*2^r ≤ U := by rw [← pow_succ']; exact hk.trans hν
    let C := 8^r + 8^r
    rw [show 2^(r+1) = 2*2^r from pow_succ' 2 r, detPairRetrySubProto, show 8^(r+1) = C+(C+(C+C)) by unfold C; rw [pow_succ]; omega]
    refine Certified.bind (hq _ _ _ hk _ hs) (fun _ h₀ => ?_)
    refine Certified.bind (hq _ _ _ hk _ ⟨h₀.1,h₀.2.trans hlim⟩) (fun _ h₁ => ?_)
    refine Certified.bind (hq _ _ _ hk _ ⟨h₁.1,h₁.2.trans hlim⟩) (fun _ h₂ => ?_)
    exact Certified.map (hq _ _ _ hE _ ⟨h₂.1,h₂.2.trans hlim⟩) _ (fun _ h₃ => h₃)

end
end WUP.PauliTomography.UniformPair
