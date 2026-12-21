import WUP.FermionicPool.Table3TournamentStage
import WUP.FermionicPool.Table3AdaptivePure

/-! # Complete multi-round Table 3 median elimination

Each nontrivial round binds the real measurement acquisition to its paid
coin-free shortlist controller, then continues on the returned candidates.
-/
namespace WUP.FermionicPool
open WUP.Foundations CostedBatchProtocol
open scoped Classical
noncomputable section

variable {n : ℕ} {isOcc : Fin n → Bool}

namespace Tournament

/-- Structural history, including the actual next-set protocol for each round. -/
inductive History (hn : 1 ≤ n) (H : FermionicObjective n) (I : Finset (Fin (2*n)))
    (C₀ : Pool isOcc) (ε δ : ℝ) :
    ℕ → CostedBatchProtocol (QubitVec n) (Pool isOcc) 1 → Prop where
  | start : History hn H I C₀ ε δ 0 (.halt C₀ 0 0)
  | next {r : ℕ} {P : CostedBatchProtocol (QubitVec n) (Pool isOcc) 1}
      (h : History hn H I C₀ ε δ r P)
      (K : Pool isOcc → CostedBatchProtocol (QubitVec n) (Pool isOcc) 1)
      (hk : ∀ C, Stage hn H I C₀ C ε δ r (K C)) :
      History hn H I C₀ ε δ (r+1) (costedBind P K)

/-- The guard for unreachable inputs never fails on a protocol transcript. -/
theorem Stage.shape {hn : 1 ≤ n} {H : FermionicObjective n} {I : Finset (Fin (2*n))}
    {C₀ C : Pool isOcc} {ε δ : ℝ} {r : ℕ}
    {P : CostedBatchProtocol (QubitVec n) (Pool isOcc) 1}
    (h : Stage hn H I C₀ C ε δ r P) (hv : Valid C₀ C r) (hne : C.Nonempty)
    (t : P.Transcript) :
    (transcriptOut t) ⊆ C ∧ (transcriptOut t).card = (C.card+1)/2 := by
  unfold Stage at h
  split_ifs at h with hc
  · obtain ⟨Q,q,_,hq,_,hexact,rfl⟩ := h
    obtain ⟨u,he,_⟩ := finishDecision_resources _ q hq _ _ t
    obtain ⟨v,hev,_⟩ := appendBitComputation_resources _ _ u
    rw [he, id_eq, hev, hexact]
    exact ⟨keepTopK_subset _ _ _, keepTopK_card _ _ (by omega)⟩
  · subst P
    have hsmall : C.card ≤ 1 := le_of_not_gt (fun h => hc ⟨hv,h⟩)
    have hpos : 0 < C.card := Finset.card_pos.mpr hne
    exact ⟨Finset.Subset.refl C, show C.card = (C.card+1)/2 by omega⟩

theorem History.shape {hn : 1 ≤ n} {H : FermionicObjective n} {I : Finset (Fin (2*n))}
    {C₀ : Pool isOcc} {ε δ : ℝ} {r : ℕ}
    {P : CostedBatchProtocol (QubitVec n) (Pool isOcc) 1}
    (h : History hn H I C₀ ε δ r P) (hne : C₀.Nonempty) (t : P.Transcript) :
    (transcriptOut t) ⊆ C₀ ∧ (transcriptOut t).Nonempty ∧
      (transcriptOut t).card = sizeCap C₀.card r := by
  induction h with
  | start => exact ⟨Finset.Subset.refl C₀, hne, show C₀.card = sizeCap C₀.card 0 by simp [sizeCap]⟩
  | @next r Q _ K hk ih =>
    let u := costedBindTranscriptEquiv Q K t
    obtain ⟨hsub,hne',hcard⟩ := ih u.1
    obtain ⟨hsub',hcard'⟩ := (hk _).shape ⟨hsub,hcard.le⟩ hne' u.2
    rw [costedBind_transcriptOut]
    refine ⟨hsub'.trans hsub, Finset.card_pos.mp ?_, ?_⟩
    · have := Finset.card_pos.mpr hne'
      exact lt_of_lt_of_eq (show 0 < ((transcriptOut u.1).card+1)/2 by omega) hcard'.symm
    · exact hcard'.trans (by rw [hcard, sizeCap_succ])

theorem history_exists (hn : 1 ≤ n) (H : FermionicObjective n) (hl : 0 < H.lambdaH)
    (I : Finset (Fin (2*n))) (C₀ : Pool isOcc)
    (hi : ∀ c ∈ C₀, c.majoranaIndices ⊆ I) {ε δ : ℝ}
    (hε : 0 < ε) (hd : 0 < δ) (hd' : δ < 1) (r : ℕ) :
    ∃ P, History hn H I C₀ ε δ r P ∧
      ∀ star ∈ C₀, Rows12Spec P
        (∑ b ∈ Finset.range r, (copyCap H I C₀.card ε δ b : ℝ))
        (∑ b ∈ Finset.range r, (workCap H I C₀.card ε δ b : ℝ))
        (∑ b ∈ Finset.range r, 97 * risk δ b)
        (Good H C₀ ε r star) := by
  induction r with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    refine ⟨.halt C₀ 0 0, .start, fun star hs =>
      ⟨.haltLeaf C₀ 0, ?_, fun _ => Nat.zero_le _, fun _ => rfl, ?_, ?_⟩⟩
    · intro t; exact (Nat.cast_zero (R := ℝ)).le
    · intro t; simp [transcriptWork, transcriptGates, transcriptBitOps, transcriptOracleCalls]
    · intro ρ
      have he : Good H C₀ ε 0 star ρ C₀ := by
        refine ⟨⟨Finset.Subset.refl _, by simp [sizeCap]⟩, star, hs, by simp⟩
      exact tournamentSure le_rfl (fun _ => he)
  | succ r ih =>
    obtain ⟨P, hP, hspec⟩ := ih
    choose K hk hks using stage_exists hn H hl I C₀ hi hε hd hd' r
    refine ⟨_, .next hP K hk, fun star hs => ?_⟩
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    exact (hspec star hs).bindStep (fun C => hks C star)
      (mul_nonneg (by norm_num) (risk_bounds hd hd' r).1.le)
      ((hspec star hs).1.bindCosted K (fun C => (hks C star).1))


/-- A singleton decoder. The default only totalizes the output interpretation. -/
def winner (fallback : ExcitationCandidate n isOcc) (C : Pool isOcc) :=
  C.toList.headD fallback

lemma winner_good {H : FermionicObjective n} {C₀ C : Pool isOcc} {ε : ℝ}
    (hε : 0 < ε) (fallback star : ExcitationCandidate n isOcc)
    (ρ : MState (QubitVec n)) (hmax : ∀ c ∈ C₀, |c.grad H ρ| ≤ |star.grad H ρ|)
    (hg : Good H C₀ ε (Nat.clog 2 C₀.card) star ρ C) :
    winner fallback C ∈ C₀ ∧
      ∀ c ∈ C₀, |c.grad H ρ| ≤ |(winner fallback C).grad H ρ| + ε/2 := by
  obtain ⟨⟨hsub,hcard⟩, c, hc, he⟩ := hg
  let r := Nat.clog 2 C₀.card
  have hpow : C₀.card ≤ 2^r := Nat.le_pow_clog (by decide : 1 < 2) _
  have hle : sizeCap C₀.card r ≤ 1 := by
    unfold sizeCap
    rw [Nat.div_le_iff_le_mul_add_pred (Nat.pow_pos (by norm_num))]
    omega
  have huniq : C = {c} := by
    have hpos : 0 < C.card := Finset.card_pos.mpr ⟨c,hc⟩
    have h₁ := hcard.trans hle
    obtain ⟨y,hy⟩ := Finset.card_eq_one.mp (show C.card = 1 by omega)
    have hcy := Finset.mem_singleton.mp (hy.subset hc)
    rwa [hcy]
  have hw : winner fallback C = c := by simp [winner,huniq]
  rw [hw]
  exact ⟨hsub hc, fun d hd => (hmax d hd).trans
    (he.trans (add_le_add le_rfl (total_loss hε _)))⟩

end Tournament

open Tournament

/-- The complete adaptive tournament, including every shortlist controller
and each acquisition. The failure allowance is shared across all rounds. -/
theorem realizedTournament_exists (hn : 1 ≤ n) (H : FermionicObjective n)
    (hl : 0 < H.lambdaH) (I : Finset (Fin (2*n))) (C₀ : Pool isOcc)
    (hne : C₀.Nonempty) (hi : ∀ c ∈ C₀, c.majoranaIndices ⊆ I)
    {ε δ : ℝ} (hε : 0 < ε) (hd : 0 < δ) (hd' : δ < 1) :
    let r := Nat.clog 2 C₀.card
    ∃ P, History hn H I C₀ ε δ r P ∧
      Rows12Spec (costedMap (winner hne.choose) 0 0 P)
        (8 * 10 ^ 11 * Real.sqrt ((n : ℝ) * C₀.card) * paperLog (1/δ) *
          ∑ i ∈ I, (H.commonWeight i / ε)^2)
        (∑ b ∈ Finset.range r, (workCap H I C₀.card ε δ b : ℝ)) δ
        (fun ρ out => out ∈ C₀ ∧ ∀ c ∈ C₀, |c.grad H ρ| ≤ |out.grad H ρ| + ε/2) := by
  intro r
  obtain ⟨P,hP,h⟩ := history_exists hn H hl I C₀ hi hε hd hd' r
  have hres := h hne.choose hne.choose_spec
  have hcop := total_copies hn H I (ε := ε) (Finset.card_pos.mpr hne) hd hd'
  rw [Nat.cast_sum] at hcop
  let g := winner hne.choose
  refine ⟨P, hP, terminal_pure hres.1 g (fun _ => 0), ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    unfold costedMap at t ⊢
    rw [costedBind_transcriptCopies]
    exact (hres.2.1 _).trans hcop
  · intro t
    simpa only [max_eq_left (Nat.zero_le _)] using costedMap_transcriptPeakQubits_le g 0 0 P hres.2.2.1 t
  · exact fun t => Nat.eq_zero_of_le_zero (costedMap_transcriptOracleCalls_le g 0 0 P
      (fun s => (hres.2.2.2.1 s).le) t)
  · intro t
    unfold costedMap at t ⊢
    rw [costedBind_transcriptWork]
    exact hres.2.2.2.2.1 _
  · intro ρ
    obtain ⟨star,hs,hmax⟩ := Finset.exists_max_image C₀ (fun c => |c.grad H ρ|) hne
    let E := fun out : ExcitationCandidate n isOcc =>
      out ∈ C₀ ∧ ∀ c ∈ C₀, |c.grad H ρ| ≤ |out.grad H ρ| + ε/2
    have hmap := costedMap_probEvent_out g 0 0 P (AdaptiveBatchProtocol.iidSupply ρ) E
    refine tournamentTransfer (le_trans ?_ hmap.ge) (fun _ h => h)
    exact tournamentTransfer ((sub_le_sub_left (total_risk hd r) 1).trans ((h star hs).2.2.2.2.2 ρ))
      (fun _ hg => winner_good hε hne.choose star ρ hmax hg)

end
end WUP.FermionicPool
