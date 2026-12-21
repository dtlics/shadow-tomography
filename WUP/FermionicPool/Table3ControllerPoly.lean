import WUP.FermionicPool.Table3PackedList
import WUP.FermionicPool.Table3Controllers
import WUP.FermionicPool.Table3TournamentPoly
import WUP.FermionicPool.Table3ShortlistPoly
import WUP.FermionicPool.Table3ListPoly

noncomputable section
namespace WUP.FermionicPool
open WUP.Foundations Dedicated Tournament
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

/-- Both selection regimes share this polynomial bound. -/
def selectionPoly (n D R L : ℕ) : ℝ :=
  (rowPoly n D R L : ℝ) + (shortPoly n D R (L+1) +
    (roundsPoly n D (n*n + (n*n)*(n*n)) (2*R) (L+1) : ℝ))

theorem selection_work_poly {n : ℕ} (hn : 2 ≤ n) (isOcc : Fin n → Bool)
    (H : FermionicObjective n) (hlam : 0 < H.lambdaH)
    {ε δ : ℝ} (hε : 0 < ε) (hL : 1 ≤ H.lambdaH/ε) (hd : 0 < δ) (hd' : δ < 1) :
    let D := Fintype.card H.ι
    let R := ⌈H.lambdaH/ε⌉₊
    let L := ⌈paperLog (1/δ)⌉₊
    row1Work H ε δ ≤ selectionPoly n D R L ∧
      row2Work isOcc H ε δ ≤ selectionPoly n D R L := by
  intro D R L
  have hr : H.lambdaH/ε ≤ R := Nat.le_ceil _
  have hl : paperLog (1/δ) ≤ L := Nat.le_ceil _
  have ha : 0 ≤ shortPoly n D R (L+1) := by
    unfold shortPoly dedicatedRecordWork
    dsimp only
    positivity
  have h1 : row1Work H ε δ ≤ selectionPoly n D R L :=
    (row1Work_poly H (by omega) hlam hε hd hd' hr hl).trans
      (le_add_of_nonneg_right (add_nonneg ha (Nat.cast_nonneg _)))
  refine ⟨h1,?_⟩
  unfold row2Work
  split
  · exact h1
  next hnL =>
    have hl' : paperLog (1/(δ/2)) ≤ ((L+1:ℕ):ℝ) := by
      rw [show 1/(δ/2) = 1/δ*2 by ring, Nat.cast_add, Nat.cast_one]
      refine (paperLog_mul_le ((one_le_div hd).mpr hd'.le) (by norm_num)).trans
        (add_le_add hl ?_)
      rw [paperLog_eq_logb le_rfl, Real.logb_self_eq_one (by norm_num)]
    have hr' : H.lambdaH/(ε/2) ≤ ((2*R:ℕ):ℝ) := by
      rw [show H.lambdaH/(ε/2) = 2*(H.lambdaH/ε) by ring]
      push_cast
      gcongr
    let k := shortlistSize isOcc H ε
    have hk : k ≤ n*n+(n*n)*(n*n) := by
      have h := candidateCount n isOcc
      rw [Finset.length_toList, Finset.card_univ] at h
      exact (min_le_right _ _).trans h
    refine le_trans (add_le_add (shortlistWork_poly hn isOcc H hε hL
      (lt_of_not_ge hnL) (div_pos hd zero_lt_two) (by linarith) hl')
        ((rounds_poly H Finset.univ k (by omega) hlam
          (div_pos hε zero_lt_two) (div_pos hd zero_lt_two) (by linarith) hr' hl').trans
          (Nat.cast_le.mpr (roundsPoly_mono hk)))) ?_
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)

theorem ControllerGuarantee.relax {n B : ℕ} {A : Type}
    {P : Table3Controller n B A} {copies work work' δ : ℝ}
    {E : MState (QubitVec n) → A → Prop} (h : ControllerGuarantee P copies work δ E)
    (hw : work ≤ work') :
    ControllerGuarantee P copies work' δ E := by
  have hs := h.1.weaken (F := E) le_rfl hw le_rfl (fun _ _ t => t)
  exact ⟨hs, h.2.1, fun _ _ _ _ _ _ t => t.resources hs⟩

def ControllerBounds {n : ℕ} (B : ℕ) (isOcc : Fin n → Bool) (H : FermionicObjective n)
    (ε δ listCopies selectionCopies : ℝ) : Prop :=
  let D := Fintype.card H.ι
  let R := ⌈H.lambdaH/ε⌉₊
  let L := ⌈paperLog (1/δ)⌉₊
  ∃ (P : Table3Controller n B (Rows12Answer isOcc))
    (Q : Table3Controller n B (ExcitationCandidate n isOcc)),
    PackedListController H ε listCopies P ∧
    ControllerGuarantee P listCopies (listPoly n D R L) δ (Rows12Good H ε) ∧
    ControllerGuarantee Q selectionCopies (selectionPoly n D R L) δ (winnerGood H ε)

theorem table3_controllers_poly {n : ℕ} (hn : 2 ≤ n) {isOcc : Fin n → Bool}
    (hne : (Finset.univ : Finset (ExcitationCandidate n isOcc)).Nonempty)
    (H : FermionicObjective n) (hlam : 0 < H.lambdaH)
    {ε δ : ℝ} (hε : 0 < ε) (hL : 1 ≤ H.lambdaH / ε) (hd : 0 < δ) (hd' : δ < 1) :
    let L := H.lambdaH / ε
    let s := min (n : ℝ) L
    ControllerBounds 1 isOcc H ε δ
      ((32768 * 10 ^ 9) * (n : ℝ)^2 * L^2 * paperLog ((2 + s)/δ))
      (2 * 10 ^ 14 * (n : ℝ)^2 * L^2 * paperLog (1/δ)) ∧
    ControllerBounds 2 isOcc H ε δ
      ((32768 * (3 * 10 ^ 8)) * s^2 * L^2 * paperLog ((n:ℝ)/δ))
      (10^15 * s^2 * L^2 * paperLog ((n:ℝ)/(s*δ))) := by
  intro L s
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hs : 1 ≤ s := le_min (by linarith) hL
  have hsn : s ≤ n := min_le_left _ _
  obtain ⟨h1,h2⟩ := selection_work_poly hn isOcc H hlam hε hL hd hd'
  constructor
  · obtain ⟨P,hpack,hP⟩ := (table3_row1_adaptive hn hne H hlam hε hL hd hd').packed
    obtain ⟨Q,hQ⟩ := realizedRow1Selection_controller hn hne H hlam hε hd hd'
    refine ⟨P,Q,hpack,ControllerGuarantee.relax
      ⟨hP,P.run_exact,fun _ _ _ _ _ _ h => h.resources hP⟩ ?_,
      ControllerGuarantee.relax ⟨hQ,Q.run_exact,fun _ _ _ _ _ _ h => h.resources hQ⟩ h1⟩
    exact adaptiveListWork_poly hn (Fintype.card H.ι) (a := (n : ℝ)) (y := 2+s)
      (C := 32768 * 10^9) hL hd hd' (by positivity) le_rfl
      (by linarith) (by linarith) (by norm_num) (by norm_num)
      (row1FixedPost n (Fintype.card H.ι)) (fun _ => Nat.le_add_right _ _)
  · obtain ⟨P,hpack,hP⟩ := (table3_row2_adaptive hn hne H hlam hε hL hd hd').packed
    obtain ⟨Q,hQ⟩ := realizedRow2Selection_controller hn hne H hlam hε hL hd hd'
    refine ⟨P,Q,hpack,ControllerGuarantee.relax
      ⟨hP,P.run_exact,fun _ _ _ _ _ _ h => h.resources hP⟩ ?_,
      ControllerGuarantee.relax ⟨hQ,Q.run_exact,fun _ _ _ _ _ _ h => h.resources hQ⟩ h2⟩
    exact adaptiveListWork_poly hn (Fintype.card H.ι) (a := s) (y := (n : ℝ))
      (C := 32768 * (3 * 10^8)) hL hd hd' (by linarith) hsn
      (by linarith) (by linarith) (by norm_num) (by norm_num)
      (row2FixedPost n (Fintype.card H.ι)) (fun _ => Nat.le_add_left _ _)

end WUP.FermionicPool
