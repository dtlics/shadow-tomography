import WUP.FermionicPool.Table3TournamentClass
import WUP.FermionicPool.Table3TournamentController
import WUP.FermionicPool.Table3TournamentSeq

/-! # Executed two-level selection for Table 3, row 1

Group candidates by a heaviest incident Majorana index. Run the tournaments
for all classes and feed their winning candidates into the final tournament.
The first success bound uses only the class of a global maximizer.
-/

namespace WUP.FermionicPool
open WUP.Foundations CostedBatchProtocol
open scoped Classical
noncomputable section

namespace Tournament

variable {n : ℕ} {isOcc : Fin n → Bool}

abbrev WinnerTree {n : ℕ} (isOcc : Fin n → Bool) :=
  CostedBatchProtocol (QubitVec n) (ExcitationCandidate n isOcc) 1

def WinnerHistory (hn : 1 ≤ n) (H : FermionicObjective n) (I : Finset (Fin (2*n)))
    (C : Pool isOcc) (ε δ : ℝ) (P : WinnerTree isOcc) : Prop :=
  if h : C.Nonempty then
    ∃ Q, History hn H I C ε δ (Nat.clog 2 C.card) Q ∧ P = costedMap (winner h.choose) 0 0 Q
  else ∃ c, P = .halt c 0 0

def Victorious (H : FermionicObjective n) (C : Pool isOcc) (ε : ℝ)
    (ρ : MState (QubitVec n)) (y : ExcitationCandidate n isOcc) : Prop :=
  C.Nonempty → y ∈ C ∧ ∀ x ∈ C, |x.grad H ρ| ≤ |y.grad H ρ| + ε/2

theorem classTournament_exists (hn : 1 ≤ n) (H : FermionicObjective n)
    (hl : 0 < H.lambdaH) (I : Finset (Fin (2*n))) (C : Pool isOcc)
    (fallback : ExcitationCandidate n isOcc) (hi : ∀ c ∈ C, c.majoranaIndices ⊆ I)
    (hm : C.card ≤ 2*n^3) {ε δ : ℝ} (hε : 0 < ε) (hd : 0 < δ) (hd' : δ < 1) :
    ∃ P, WinnerHistory hn H I C ε (δ/2) P ∧
      Rows12Spec P (classCopies H I ε δ) (classWork H ε δ) (δ/2) (Victorious H C ε) := by
  by_cases hc : C.Nonempty
  · obtain ⟨Q,hQ,h⟩ := realizedTournament_exists hn H hl I C hc hi hε (half_pos hd) (by linarith)
    refine ⟨_, ?_, h.weaken (classCopies_le H I hm ε hd)
      (classWork_le H I hm ε hd hd') le_rfl (fun _ _ h _ => h)⟩
    rw [WinnerHistory, dite_eq_left hc]
    exact ⟨Q,hQ,rfl⟩
  · have h : Rows12Spec (.halt fallback 0 0 : WinnerTree isOcc) 0 0 0 (Victorious H C ε) :=
      .halt _ (fun _ h => (hc h).elim)
    refine ⟨_, ?_, h.weaken ?_ ?_ (half_pos hd).le (fun _ _ h => h)⟩
    · rw [WinnerHistory, dite_eq_right hc]
      exact ⟨_,rfl⟩
    · unfold classCopies
      exact mul_nonneg (mul_nonneg (by positivity) (paperLog_pos _).le)
        (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    · exact Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)

/-- Structural decomposition into class tournaments and one adaptive final tournament. -/
def Row1History (hn : 1 ≤ n) (H : FermionicObjective n) (ε δ : ℝ)
    (P : WinnerTree isOcc) : Prop :=
  ∃ (index : ExcitationCandidate n isOcc → Fin (2*n))
    (Ps : Fin (2*n) → WinnerTree isOcc)
    (K : (Fin (2*n) → ExcitationCandidate n isOcc) → WinnerTree isOcc),
    let cls := fun j => Finset.univ.filter (fun c => index c = j)
    let active := Finset.univ.filter (fun j => (cls j).Nonempty)
    (∀ c, index c ∈ c.majoranaIndices ∧
      ∀ i ∈ c.majoranaIndices, H.commonWeight i ≤ H.commonWeight (index c)) ∧
    (∀ j, WinnerHistory hn H (lowIndices H j) (cls j) ε (δ/2) (Ps j)) ∧
    (∀ w, WinnerHistory hn H Finset.univ (active.image w) ε (δ/2) (K w)) ∧
    P = costedBind (costedSeq (2*n) Ps) K

end Tournament
open Tournament

theorem realizedRow1Selection_history {n : ℕ} (hn : 2 ≤ n) {isOcc : Fin n → Bool}
    (hne : (Finset.univ : Finset (ExcitationCandidate n isOcc)).Nonempty)
    (H : FermionicObjective n) (hlam : 0 < H.lambdaH)
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ P : WinnerTree isOcc, Row1History (by omega) H ε δ P ∧
      Rows12Spec P (2 * 10 ^ 14 * (n : ℝ) ^ 2 * (H.lambdaH / ε) ^ 2 * paperLog (1 / δ))
        (row1Work H ε δ) δ (fun ρ out => ∀ c : ExcitationCandidate n isOcc,
          |c.grad H ρ| ≤ |out.grad H ρ| + ε) := by
  have hn1 : 1 ≤ n := by omega
  let cDefault : ExcitationCandidate n isOcc := Classical.choose hne
  let maxIdx : ExcitationCandidate n isOcc → Fin (2 * n) := fun c =>
    Classical.choose (Finset.exists_max_image c.majoranaIndices H.commonWeight c.majoranaIndices_nonempty)
  have hmaxIdx_mem : ∀ c : ExcitationCandidate n isOcc, maxIdx c ∈ c.majoranaIndices := fun c =>
    (Classical.choose_spec (Finset.exists_max_image c.majoranaIndices H.commonWeight c.majoranaIndices_nonempty)).1
  have hmaxIdx_ge : ∀ c : ExcitationCandidate n isOcc, ∀ i ∈ c.majoranaIndices,
      H.commonWeight i ≤ H.commonWeight (maxIdx c) := fun c =>
    (Classical.choose_spec (Finset.exists_max_image c.majoranaIndices H.commonWeight c.majoranaIndices_nonempty)).2
  let Class : Fin (2 * n) → Finset (ExcitationCandidate n isOcc) := fun j =>
    Finset.univ.filter (fun c => maxIdx c = j)
  let Ij : Fin (2 * n) → Finset (Fin (2 * n)) := fun j =>
    Finset.univ.filter (fun i => H.commonWeight i ≤ H.commonWeight j)
  have hClass_card : ∀ j : Fin (2 * n), (Class j).card ≤ 2 * n ^ 3 := by
    intro j
    have hsub : Class j ⊆ Finset.univ.filter (fun c : ExcitationCandidate n isOcc => j ∈ c.majoranaIndices) := by
      intro c hc
      have heq : maxIdx c = j := (Finset.mem_filter.mp hc).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ c, heq ▸ hmaxIdx_mem c⟩
    exact (Finset.card_le_card hsub).trans (ExcitationCandidate.card_candidates_touching_le hn1 isOcc j)
  have hClass_I : ∀ j : Fin (2 * n), ∀ c ∈ Class j, c.majoranaIndices ⊆ Ij j := by
    intro j c hc i hi
    have heq : maxIdx c = j := (Finset.mem_filter.mp hc).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq ▸ hmaxIdx_ge c i hi⟩
  choose Ps hPs hclasses using fun j => classTournament_exists hn1 H hlam (Ij j) (Class j)
    cDefault (hClass_I j) (hClass_card j) hε hδ0 hδ1
  let activeJ : Finset (Fin (2 * n)) := Finset.univ.filter (fun j => (Class j).Nonempty)
  have hactive_ne : activeJ.Nonempty := by
    refine ⟨maxIdx cDefault, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨cDefault, ?_⟩⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  let winSet (w : Fin (2 * n) → ExcitationCandidate n isOcc) : Finset (ExcitationCandidate n isOcc) :=
    activeJ.image w
  have hwin_ne : ∀ w, (winSet w).Nonempty := fun w => hactive_ne.image w
  have hwin_card : ∀ w, (winSet w).card ≤ 2 * n := fun w =>
    (Finset.card_image_le).trans ((Finset.card_le_univ activeJ).trans (by simp))
  have hw (w) : (winSet w).card ≤ 2*n^3 :=
    (hwin_card w).trans (Nat.mul_le_mul_left 2 (Nat.le_self_pow (by decide) n))
  choose K hK hfinal using fun w => classTournament_exists hn1 H hlam Finset.univ (winSet w)
    cDefault (fun _ _ => Finset.subset_univ _) (hw w) hε hδ0 hδ1
  let Ready := fun (ρ : MState (QubitVec n)) w => ∃ y ∈ winSet w,
    ∀ x : ExcitationCandidate n isOcc, |x.grad H ρ| ≤ |y.grad H ρ| + ε/2
  let seqP := costedSeq (2*n) Ps
  have hmarg := Rows12Spec.seqMarginal hclasses (half_pos hδ0).le
  have hfirst : Rows12Spec seqP (∑ j, classCopies H (Ij j) ε δ)
      (∑ _j : Fin (2*n), classWork H ε δ) (δ/2) Ready := by
    obtain ⟨ht,hc,hq,ho,hw',_⟩ := hmarg (maxIdx cDefault)
    refine ⟨ht,hc,hq,ho,hw',?_⟩
    intro ρ
    obtain ⟨star,_,hmax⟩ := Finset.exists_max_image _ (fun c => |c.grad H ρ|) hne
    let j := maxIdx star
    have hs : star ∈ Class j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have hj : (Class j).Nonempty := ⟨star,hs⟩
    refine tournamentTransfer ((hmarg j).2.2.2.2.2 ρ) ?_
    intro t hg
    exact ⟨transcriptOut t j, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hj⟩), fun x => (hmax x (Finset.mem_univ _)).trans ((hg hj).2 star hs)⟩
  let F := fun ρ (out : ExcitationCandidate n isOcc) =>
    ∀ c : ExcitationCandidate n isOcc, |c.grad H ρ| ≤ |out.grad H ρ| + ε
  have hnext : ∀ w, Rows12Spec (K w) (classCopies H Finset.univ ε δ)
      (classWork H ε δ) (δ/2) (fun ρ out => Ready ρ w → F ρ out) := by
    intro w
    refine (hfinal w).weaken le_rfl le_rfl le_rfl ?_
    rintro ρ out hg ⟨y,hy,hbest⟩ x
    linarith only [hbest x, (hg (hwin_ne w)).2 y hy]
  have h := hfirst.bindStep (F := F) hnext (half_pos hδ0).le
    (hfirst.1.bindCosted K (fun w => (hfinal w).1))
  exact ⟨_, ⟨maxIdx, Ps, K, fun c => ⟨hmaxIdx_mem c, hmaxIdx_ge c⟩, hPs, hK, rfl⟩,
    h.weaken (classCopies_total H hε hlam δ)
      (by simp [row1Work, add_mul]) (by linarith) (fun _ _ hg => hg)⟩

theorem realizedRow1Selection_exists {n : ℕ} (hn : 2 ≤ n) {isOcc : Fin n → Bool}
    (hne : (Finset.univ : Finset (ExcitationCandidate n isOcc)).Nonempty)
    (H : FermionicObjective n) (hlam : 0 < H.lambdaH)
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ P : WinnerTree isOcc, 
      Rows12Spec P (2 * 10 ^ 14 * (n : ℝ) ^ 2 * (H.lambdaH / ε) ^ 2 * paperLog (1 / δ))
        (row1Work H ε δ) δ (fun ρ out => ∀ c : ExcitationCandidate n isOcc,
          |c.grad H ρ| ≤ |out.grad H ρ| + ε) := by
  obtain ⟨P,_,h⟩ := realizedRow1Selection_history hn hne H hlam hε hδ0 hδ1
  exact ⟨P,h⟩

end
end WUP.FermionicPool

