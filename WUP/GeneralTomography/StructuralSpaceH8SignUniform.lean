import WUP.GeneralTomography.StructuralSpaceH8SignCost

/-! One first-order program for all incoming signs and all histories of
the CountSketch stage, with the record supplied in classical memory. -/
noncomputable section
namespace WUP.GeneralTomography.SpaceSign
open WUP.Foundations WUP.InfoGain WUP.FeedbackInfo
open FreshExpr (FullHistory batch extract bitPoly unitCost expense expense_le
  batch_code codeSize last)

theorem hashed_uniform {n K M q X : ℕ} {W R : ℝ}
    (hM : 1 ≤ M) (hq : 2 ≤ q) (hX : 2 ^ 12 * M ^ 3 ≤ X)
    (hW0 : 0 ≤ W) (hWM : W ≤ M)
    (R' D' : Fin M → HermitianMat (Fin K → QubitVec n) ℂ)
    (hD : ∀ i, R' i ^ 2 ≤ D' i)
    (hR : (2:ℝ)^200 ≤ R) (hM' : (M:ℝ) ≤ R) (hq' : (q:ℝ) ≤ R) (hX' : (X:ℝ) ≤ R) :
    let p := mkHashedParams n K M q X W
    let S := hashedFeedbackSpec (W:=W) hM hq hX R' D' hD
    let a := slots n K M q X W
    let L := reportCost p.r p.g p.s p.B M a
    let m := frame p.g p.s p.B M
    let prog := batch (M+L) m L (fun i => report S i a) M
    sramMaxCoins prog = 0 ∧ (sramWorstBitOps prog : ℝ) ≤ R^2048 ∧
    codeSize prog ≤ M * (7*L+1) + 1 ∧
    ∀ (h : FullHistory S) (σ : PeelingSigns M),
      (∃ st : SRamState (M+L+1) m L, ReportsInput S h σ st) ∧
      ∀ (st : SRamState (M+L+1) m L), ReportsInput S h σ st → ∀ cs,
        extract (M:=M) (L:=L) (execSRam prog cs st).1 =
          nextPeelingSigns σ (S.hHat (hashedUStar n K M q X W) h) := by
  intro p S a L m prog
  have hX2 : 2 ≤ X := by have : 1 ≤ M ^ 3 := Nat.one_le_pow 3 M (by omega); omega
  have hg : 1 ≤ p.g := Nat.clog_pos one_lt_two (by nlinarith)
  have hgr : p.g ≤ p.r := by
    change p.g ≤ 18 * 2^20 * q * p.g
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have hs : 0 < p.s := (rotStep_bounds (hg.trans hgr) (by norm_num : (0:ℝ) < 1/2) (by norm_num)).1
  have hb : 1 ≤ p.B := Nat.ceil_pos.mpr
    (mul_pos (lt_of_lt_of_le zero_lt_one hashedLambda_ge1) (Nat.cast_pos.mpr hs))
  have hS : ∀ j, S.S_shot j ≤ stride M := by
    intro j
    have hu : hashedStepSlots n K M q X W j ≤ 2^56*M := by
      exact_mod_cast hashedStepSlots_le (n:=n) (K:=K) hM hq hX hW0 hWM j
    change (∑ _ : Fin M, hashedStepSlots n K M q X W j) ≤ _
    simpa [stride] using Nat.mul_le_mul_left M hu
  have hN : ∀ j ∈ last p.g p.s, ∀ i, S.N_cnt j.val i = a :=
    fun j hj _ => last_slots p rfl hs j hj
  have hL : 1 ≤ L := by unfold L reportCost; omega

  have ht := execute_signs hg hgr (by norm_num : (0:ℝ) < 1/2) (by norm_num)
    hb S hS a (hashedStepSlots_pos _ _ _ _ _ _ _) hN
  have he := envelope (n:=n) (K:=K) hM hq hX hW0 hWM hR hM' hq' hX'
  have hb' : sramWorstBitOps prog ≤ expense m L M :=
    ht.2.1.trans (Nat.le_add_left _ _)
  refine ⟨ht.1, (Nat.cast_le.mpr (hb'.trans (expense_le m L M hL))).trans he, ?_, ?_⟩
  · exact batch_code (M+L) m L (fun i => report S i a)
      (fun i => report_size S hs hS i a) M le_rfl
  intro h σ
  refine ⟨(ht.2.2 h σ).1, ?_⟩
  intro st hin cs
  funext i
  have hz := (ht.2.2 h σ).2 st hin cs i
  apply Bool.eq_iff_iff.mpr
  rw [extract, decide_eq_true_eq]
  exact (eq_iff_eq_cancel_right.mpr hz).trans (by simp [hashedUStar, p])

end WUP.GeneralTomography.SpaceSign



