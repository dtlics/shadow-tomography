import WUP.FermionicPool.Table3TournamentRates

/-! # Executed median-elimination stages

The continuation for a surviving set contains the actual measurement
acquisition followed by its fixed signed-record program. The fallback makes
the continuation total even on inputs outside the preceding round's range.
-/
namespace WUP.FermionicPool
open WUP.Foundations CostedBatchProtocol
open scoped Classical
noncomputable section

variable {n B : ℕ} {A X : Type}

lemma tournamentTransfer {α : Type} [Fintype α] {p : ProbDistribution α}
    {E F : α → Prop} {dE : DecidablePred E} {dF : DecidablePred F}
    {r : ℝ} (h : r ≤ @probEvent α _ p E dE) (hEF : ∀ x, E x → F x) :
    r ≤ @probEvent α _ p F dF :=
  h.trans (@probEvent_mono α _ p E F dE dF hEF)

lemma tournamentSure {α : Type} [Fintype α] {p : ProbDistribution α}
    {E : α → Prop} {d : DecidablePred E} {δ : ℝ} (hd : 0 ≤ δ)
    (h : ∀ x, E x) : 1 - δ ≤ @probEvent α _ p E d := by
  let _ := d
  rw [probEvent_eq_expect]
  simp only [ite_eq_left (h _), probExpect_const]
  linarith

theorem Rows12Spec.weaken {P : CostedBatchProtocol (QubitVec n) A B}
    {c w δ c' w' δ' : ℝ} {E F : MState (QubitVec n) → A → Prop}
    (h : Rows12Spec P c w δ E) (hc : c ≤ c') (hw : w ≤ w') (hd : δ ≤ δ')
    (hf : ∀ ρ a, E ρ a → F ρ a) : Rows12Spec P c' w' δ' F := by
  obtain ⟨ht, hn, hq, ho, hb, hp⟩ := h
  exact ⟨ht, fun t => (hn t).trans hc, hq, ho, fun t => (hb t).trans hw,
    fun ρ => (sub_le_sub_left hd _).trans ((hp ρ).trans
      (probEvent_mono _ (fun t => hf ρ (transcriptOut t))))⟩

theorem Rows12Spec.bindStep {P : CostedBatchProtocol (QubitVec n) A B}
    {K : A → CostedBatchProtocol (QubitVec n) X B}
    {c w δ c' w' δ' : ℝ} {E : MState (QubitVec n) → A → Prop}
    {F : MState (QubitVec n) → X → Prop}
    (h : Rows12Spec P c w δ E)
    (hk : ∀ a, Rows12Spec (K a) c' w' δ' (fun ρ x => E ρ a → F ρ x))
    (hd : 0 ≤ δ') (ht : IsPureCliffordRealizedTree (costedBind P K)) :
    Rows12Spec (costedBind P K) (c+c') (w+w') (δ+δ') F := by
  refine ⟨ht, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    rw [costedBind_transcriptCopies, Nat.cast_add]
    exact add_le_add (h.2.1 _) ((hk _).2.1 _)
  · intro t
    rw [costedBind_transcriptPeakQubits]
    exact max_le (h.2.2.1 _) ((hk _).2.2.1 _)
  · intro t
    rw [costedBind_transcriptOracleCalls, h.2.2.2.1, (hk _).2.2.2.1, Nat.add_zero]
  · intro t
    rw [costedBind_transcriptWork, Nat.cast_add]
    exact add_le_add (h.2.2.2.2.1 _) ((hk _).2.2.2.2.1 _)
  · intro ρ
    rw [costedBind_probEvent_out P K _ (F ρ)]
    let μ := P.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ)
    let good := fun t : P.Transcript => E ρ (transcriptOut t)
    have he : 1 - δ ≤ probExpect μ (fun t => if good t then (1 : ℝ) else 0) := by
      rw [← probEvent_eq_expect]
      exact h.2.2.2.2.2 ρ
    refine le_trans (show 1-(δ+δ') ≤
      probExpect μ (fun t => (if good t then (1 : ℝ) else 0) - δ') by
        rw [probExpect_sub, probExpect_const]; linarith) ?_
    apply probExpect_mono
    intro t
    by_cases hg : good t
    · rw [ite_eq_left hg]
      exact tournamentTransfer ((hk (transcriptOut t)).2.2.2.2.2 ρ) (fun _ himp => himp hg)
    · rw [ite_eq_right hg]
      exact le_trans (by linarith : 0 - δ' ≤ 0) (probEvent_nonneg _ _)

namespace Tournament
variable {isOcc : Fin n → Bool}

abbrev Pool {n : ℕ} (isOcc : Fin n → Bool) := Finset (ExcitationCandidate n isOcc)

def Valid (C₀ C : Pool isOcc) (r : ℕ) :=
  C ⊆ C₀ ∧ C.card ≤ sizeCap C₀.card r

def Good (H : FermionicObjective n) (C₀ : Pool isOcc) (ε : ℝ)
    (r : ℕ) (star : ExcitationCandidate n isOcc) (ρ : MState (QubitVec n)) (C : Pool isOcc) :=
  Valid C₀ C r ∧ ∃ c ∈ C,
    |star.grad H ρ| ≤ |c.grad H ρ| + ∑ b ∈ Finset.range r, tolerance ε b


def Stage (hn : 1 ≤ n) (H : FermionicObjective n) (I : Finset (Fin (2*n)))
    (C₀ C : Pool isOcc) (ε δ : ℝ) (r : ℕ)
    (P : CostedBatchProtocol (QubitVec n) (Pool isOcc) 1) : Prop :=
  if Valid C₀ C r ∧ 1 < C.card then
    paidRound hn H I C ε (factor r) (risk δ r) P
  else P = .halt C 0 0

theorem stage_exists (hn : 1 ≤ n) (H : FermionicObjective n) (hl : 0 < H.lambdaH)
    (I : Finset (Fin (2*n))) (C₀ : Pool isOcc)
    (hi : ∀ c ∈ C₀, c.majoranaIndices ⊆ I) {ε δ : ℝ}
    (hε : 0 < ε) (hd : 0 < δ) (hd' : δ < 1) (r : ℕ) (C : Pool isOcc) :
    ∃ P, Stage hn H I C₀ C ε δ r P ∧
      ∀ star : ExcitationCandidate n isOcc,
        Rows12Spec P (copyCap H I C₀.card ε δ r) (workCap H I C₀.card ε δ r)
          (97 * risk δ r) (fun ρ D => Good H C₀ ε r star ρ C → Good H C₀ ε (r+1) star ρ D) := by
  obtain ⟨hp, hp'⟩ := risk_bounds hd hd' r
  have ha := factor_pos r
  by_cases hc : Valid C₀ C r ∧ 1 < C.card
  · obtain ⟨P,hP,hround⟩ := paidRound_exists hn H hl I C hc.2
      (fun c h => hi c (hc.1.1 h)) hε ha hp hp'
    refine ⟨P, by rw [Stage, ite_eq_left hc]; exact hP, ?_⟩
    intro star
    obtain ⟨c₀, h₀⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
    have hres := hround c₀ h₀
    have hw := step_work hn H I C (Finset.card_le_card hc.1.1) hc.1.2 hε hd hd'
    have hn' := step_copies hn H I C hc.1.2 hε hd hd'
    refine ⟨hres.1, fun t => (hres.2.1 t).trans (Nat.cast_le.mpr hn'),
      hres.2.2.1, hres.2.2.2.1, fun t => (hres.2.2.2.2.1 t).trans ?_, ?_⟩
    · exact Nat.cast_le.mpr hw
    · intro ρ
      by_cases hg : Good H C₀ ε r star ρ C
      · obtain ⟨c,hcC,hcval⟩ := hg.2
        refine tournamentTransfer ((hround c hcC).2.2.2.2.2 ρ) ?_
        rintro t ⟨hsub,hcard,d,hdD,hval⟩ _
        refine ⟨⟨hsub.trans hc.1.1, ?_⟩,d,hdD,?_⟩
        · rw [hcard, sizeCap_succ]
          exact Nat.div_le_div_right (Nat.add_le_add_right hc.1.2 _)
        · rw [Finset.sum_range_succ, tolerance]
          linarith only [hcval,hval]
      · exact tournamentTransfer (hres.2.2.2.2.2 ρ) (fun _ _ h => (hg h).elim)
  · refine ⟨.halt C 0 0, by rw [Stage, ite_eq_right hc], fun star => ?_⟩
    refine ⟨.haltLeaf C 0, fun _ => Nat.cast_le.mpr (Nat.zero_le _), fun _ => Nat.zero_le _,
      fun _ => rfl, ?_, ?_⟩
    · intro t
      simp [transcriptWork, transcriptGates, transcriptBitOps, transcriptOracleCalls]
    · intro ρ
      have himp : Good H C₀ ε r star ρ C → Good H C₀ ε (r+1) star ρ C := by
        rintro ⟨hv, c, hmem, hval⟩
        have hsmall : C.card ≤ 1 := le_of_not_gt (fun h => hc ⟨hv,h⟩)
        refine ⟨⟨hv.1,?_⟩, c,hmem,?_⟩
        · rw [sizeCap_succ]; have := hv.2; omega
        · rw [Finset.sum_range_succ, tolerance]
          exact hval.trans (by linarith [mul_pos ha hε])
      exact tournamentSure (by positivity) (fun _ => himp)

end Tournament
end
end WUP.FermionicPool
