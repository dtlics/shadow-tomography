import WUP.FermionicPool.Table3DedicatedShortlist
import WUP.FermionicPool.Table3TournamentExecuted
import WUP.FermionicPool.Table3ControllerLift

noncomputable section
namespace WUP.FermionicPool
open WUP.Foundations CostedBatchProtocol
open scoped Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

namespace Dedicated

variable {n : ℕ} {isOcc : Fin n → Bool}

def finalWork (isOcc : Fin n → Bool) (H : FermionicObjective n) (ε δ : ℝ) : ℝ :=
  let k := shortlistSize isOcc H ε
  ∑ b ∈ Finset.range (Nat.clog 2 k), (Tournament.workCap H Finset.univ k (ε/2) (δ/2) b : ℝ)

def winnerGood (H : FermionicObjective n) (ε : ℝ)
    (ρ : MState (QubitVec n)) (out : ExcitationCandidate n isOcc) : Prop :=
  ∀ c : ExcitationCandidate n isOcc, |c.grad H ρ| ≤ |out.grad H ρ| + ε

theorem finalSpec (hn : 2 ≤ n)
    (hne : (Finset.univ : Finset (ExcitationCandidate n isOcc)).Nonempty)
    (H : FermionicObjective n) (hlam : 0 < H.lambdaH)
    {ε δ : ℝ} (hε : 0 < ε) (hd : 0 < δ) (hd' : δ < 1)
    (C : Finset (ExcitationCandidate n isOcc)) :
    ∃ P : Table3Controller n 2 (ExcitationCandidate n isOcc),
      Rows12Spec P.erase (4 * secondN H ε δ) (finalWork isOcc H ε δ) (δ/2)
        (fun ρ out => shortlistGood H ε ρ C → winnerGood H ε ρ out) := by
  let h := (H.lambdaH/ε)^4 / (n:ℝ)
  let k := shortlistSize isOcc H ε
  have hh : 0 ≤ h := by unfold h; positivity
  have hl := paperLog_pos (1 / (δ/2))
  have hs : 0 ≤ 4 * secondN H ε δ := by
    unfold secondN
    dsimp only
    positivity
  have hw : 0 ≤ finalWork isOcc H ε δ := by
    unfold finalWork
    dsimp only
    positivity
  have single : ∀ d : ExcitationCandidate n isOcc,
      (∀ ρ, shortlistGood H ε ρ C → winnerGood H ε ρ d) →
      Rows12Spec ((Table3Controller.bits (.pure d) : Table3Controller n 2 _).erase)
        (4 * secondN H ε δ) (finalWork isOcc H ε δ) (δ/2)
        (fun ρ out => shortlistGood H ε ρ C → winnerGood H ε ρ out) := by
    intro d hdg
    refine ⟨.haltLeaf d 0,fun _ => ?_,fun _ => Nat.zero_le _,fun _ => rfl,
      fun _ => ?_, fun ρ => tournamentSure (by positivity) (fun _ => hdg ρ)⟩
    · exact (Nat.cast_zero (R := ℝ)).le.trans hs
    · exact (Nat.cast_zero (R := ℝ)).le.trans hw
  by_cases hc : C.card = k
  · by_cases hsml : h < 1
    · have he : C.card = 1 := by
        rw [hc]
        change min (⌊h⌋₊ + 1) _ = _
        rw [Nat.floor_eq_zero.mpr hsml, zero_add]
        exact min_eq_left (Fintype.card_pos_iff.mpr ⟨hne.choose⟩)
      obtain ⟨d,rfl⟩ := Finset.card_eq_one.mp he
      refine ⟨.bits (.pure d), single d ?_⟩
      rintro ρ ⟨_, c, hmem, hg⟩ x
      rw [Finset.mem_singleton.mp hmem] at hg
      linarith [hg x]
    · have hneC : C.Nonempty := by
        apply Finset.card_pos.mp
        rw [hc]
        exact lt_min (Nat.succ_pos _) (Fintype.card_pos_iff.mpr ⟨hne.choose⟩)
      obtain ⟨P,hP⟩ := realizedTournament_controller (by omega) H hlam Finset.univ C hneC
        (fun _ _ => Finset.subset_univ _) (div_pos hε zero_lt_two)
        (div_pos hd zero_lt_two) (by linarith)
      have hcard : (C.card : ℝ) ≤ 2*h := by
        have hu : (C.card : ℝ) ≤ (⌊h⌋₊ : ℝ)+1 := by
          exact_mod_cast hc.le.trans (show k ≤ ⌊h⌋₊ + 1 from min_le_left _ _)
        linarith [Nat.floor_le hh]
      refine ⟨P.lift (by decide : 1 ≤ 2), (Table3Controller.lift_spec (by decide : 1 ≤ 2) hP).weaken
        ?_ ?_ le_rfl ?_⟩
      · have he : ∑ i : Fin (2*n), (H.commonWeight i / (ε/2))^2 =
            4 * ∑ i : Fin (2*n), (H.commonWeight i / ε)^2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
        rw [he]
        unfold secondN
        dsimp only
        rw [← mul_left_comm (4 : ℝ)]
        have hcard' : (C.card : ℝ) ≤ 2 * ((H.lambdaH/ε)^4 / (n:ℝ)) := hcard
        gcongr
      · rw [hc]; exact le_rfl
      · rintro ρ d ⟨_,hg⟩ ⟨_,c,hm,hg'⟩ x
        linarith [hg c hm, hg' x]
  · exact ⟨.bits (.pure hne.choose),single hne.choose (fun _ h => False.elim (hc h.1))⟩

def row2Work (isOcc : Fin n → Bool) (H : FermionicObjective n) (ε δ : ℝ) :=
  if (n : ℝ) ≤ H.lambdaH / ε then Tournament.row1Work H ε δ
  else shortlistWork isOcc H ε (δ/2) + finalWork isOcc H ε δ

theorem rate (hn : 2 ≤ n) (H : FermionicObjective n)
    {ε δ : ℝ} (hε : 0 < ε) (hL : 1 ≤ H.lambdaH / ε)
    (hLn : H.lambdaH / ε < (n : ℝ)) (hd : 0 < δ) (hd' : δ < 1) :
    let L := H.lambdaH / ε
    (firstN H ε (δ/2) : ℝ) + 4*secondN H ε δ ≤
      10^15 * L^2 * L^2 * paperLog ((n : ℝ) / (L * δ)) := by
  intro L
  have hL' : 0 < L := by linarith
  have hδ : 0 < δ/2 := by positivity
  have hc := stageRates hn H hε hL hLn hδ (by linarith)
  have hs : secondN H ε δ ≤ secondN H ε (δ/2) := by
    unfold secondN
    dsimp only
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (paperLog_mono (by positivity) (div_le_div_of_nonneg_left (by norm_num)
        (by positivity) (by linarith))) (by positivity)) (by positivity)
  have hlog : paperLog ((n:ℝ) / (L*(δ/2))) ≤ 2*paperLog ((n:ℝ) / (L*δ)) := by
    have hh : 1 ≤ (n:ℝ)/(L*δ) := by
      rw [one_le_div (by positivity)]
      nlinarith
    have hp := paperLog_mul_le (by norm_num : (1:ℝ) ≤ 2) hh
    rw [show (n:ℝ)/(L*(δ/2)) = 2*((n:ℝ)/(L*δ)) by ring]
    have he : paperLog 2 = 1 := by rw [paperLog_eq_logb (by norm_num),Real.logb_self_eq_one (by norm_num)]
    linarith [paperLog_ge_one ((n:ℝ)/(L*δ))]
  have hp := mul_le_mul_of_nonneg_left hlog (show 0 ≤ L^4 by positivity)
  have hnn := mul_nonneg (show 0 ≤ L^4 by positivity)
    (paperLog_pos ((n:ℝ)/(L*δ))).le
  dsimp only [L] at *
  linarith only [hc, hs, hp, hnn, Nat.cast_nonneg (α := ℝ) (firstN H ε (δ/2))]

end Dedicated
open Dedicated

theorem realizedRow2Selection_controller {n : ℕ} (hn : 2 ≤ n) {isOcc : Fin n → Bool}
    (hne : (Finset.univ : Finset (ExcitationCandidate n isOcc)).Nonempty)
    (H : FermionicObjective n) (hlam : 0 < H.lambdaH)
    {ε δ : ℝ} (hε : 0 < ε) (hL : 1 ≤ H.lambdaH / ε)
    (hd : 0 < δ) (hd' : δ < 1) :
    let L := H.lambdaH / ε
    let s := min (n:ℝ) L
    ∃ P : Table3Controller n 2 (ExcitationCandidate n isOcc),
      Rows12Spec P.erase (10^15 * s^2 * L^2 * paperLog ((n:ℝ)/(s*δ)))
        (row2Work isOcc H ε δ) δ (winnerGood H ε) := by
  intro L s
  by_cases h : (n : ℝ) ≤ L
  · obtain ⟨P,hP⟩ := realizedRow1Selection_controller hn hne H hlam hε hd hd'
    refine ⟨P.lift (by decide : 1 ≤ 2),
      (Table3Controller.lift_spec (by decide : 1 ≤ 2) hP).weaken ?_ ?_ le_rfl (fun _ _ ht => ht)⟩
    · have hn' : (0:ℝ) < n := by positivity
      rw [show s = n from min_eq_left h, show (n:ℝ)/((n:ℝ)*δ) = 1/δ by field_simp]
      have hlog := paperLog_pos (1/δ)
      gcongr; norm_num
    · rw [row2Work, ite_eq_left h]
  · obtain ⟨P,hP⟩ := shortlistSpec hn hne H hlam hε hL (lt_of_not_ge h)
      (div_pos hd zero_lt_two) (by linarith)
    choose K hK using finalSpec hn hne H hlam hε hd hd'
    refine ⟨.bind P K, ?_⟩
    have ht := hP.bindStep (K := fun a => (K a).erase) (F := winnerGood H ε) hK
      (by positivity) (hP.1.bindCosted _ (fun a => (hK a).1))
    refine ht.weaken ?_ ?_ (by linarith) (fun _ _ hx => hx)
    · rw [show s = L from min_eq_right (le_of_not_ge h)]
      exact rate hn H hε hL (lt_of_not_ge h) hd hd'
    · rw [row2Work, ite_eq_right h]

end WUP.FermionicPool
