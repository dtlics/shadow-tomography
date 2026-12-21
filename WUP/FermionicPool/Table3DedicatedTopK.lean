import WUP.FermionicPool.Table3DecisionController

/-! Row 2 dedicated selection on signed integer records with a common scale.
The same RAM program sorts all records. Its index payload preserves the order
of equal magnitudes in the original candidate list. -/
namespace WUP.FermionicPool
open WUP.Foundations

theorem dedicatedTopK_cost (K P : ℕ) :
    let W := decisionWidth K P
    decisionWork K W ≤ 256*(K+1)^2*W^2 := by
  intro W
  have hW : 1 ≤ W := by unfold W decisionWidth; omega
  have haddr : sramAddrWidth (3*K) ≤ W := by
    refine max_le hW ?_
    exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
      (decisionWidth_spec K P).1.le
  unfold decisionWork preloadCellCost sramAluCost sramMulCost table3ThresholdSortCost
    sramMemOpCost sramWordWidth
  rw [max_eq_right hW]
  refine le_trans (b := K*(5*(4*W) + 2*(W+W) + 16*W^2) +
      ((32*K*W^2 + (32*K+24)*W + 2*K*(W+W)) +
      ((33*K*K+4*K+4)*W + 8*K*K*(W+W)))) ?_ ?_
  · gcongr
  rw [← Nat.sub_add_cancel hW]
  ring_nf
  omega

theorem dedicatedTopK {α : Type} [Fintype α] [DecidableEq α] (P k : ℕ)
    (hk : k ≤ Fintype.card α) :
    let S := (Finset.univ : Finset α)
    let K := S.toList.length
    let W := decisionWidth K P
    ∃ p : SRamProg 11 (3*K) W,
      sramMaxCoins p = 0 ∧ sramWorstBitOps p ≤ decisionWork K W ∧
      ∀ x : α → ℤ, (∀ c, 32*(x c).natAbs < 2^W) →
        let out := decisionTop S k (sramFinalState p (fun _ => false) (decisionState W S x))
        out.card = k ∧
        (∀ c ∈ out, ∀ d ∉ out, (x d).natAbs ≤ (x c).natAbs) ∧
        ∀ scale : ℝ, 0 < scale → out = keepTopK S (fun c => |scale * (x c : ℝ)|) k := by
  intro S K W
  obtain ⟨hm,hw,_⟩ := decisionWidth_spec K P
  obtain ⟨p,hp,hcost,hout⟩ := decisionController S hm hw (lt_trans (by decide : 1 < 2) hw)
  refine ⟨p,hp,hcost,?_⟩
  intro x hx out
  have h := hout x (fun c _ => hx c) (fun _ => false) _ (decisionState_spec W S x)
  have he (scale : ℝ) (hs : 0 < scale) :
      out = keepTopK S (fun c => |scale * (x c : ℝ)|) k := by
    have hcut : decisionCut 0 scale = 1 := by simp [decisionCut]
    have hh : DecisionOutputs S x (decisionCut 0 scale)
        (sramFinalState p (fun _ => false) (decisionState W S x)) := hcut.symm ▸ h
    refine (hh.exact le_rfl hs (fun c => scale * (x c : ℝ)) ?_).2 k
    intro c _
    rw [abs_mul, abs_of_pos hs, ← Int.cast_abs, Int.abs_eq_natAbs]
    simp
  refine ⟨?_,?_,he⟩
  · rw [he 1 one_pos]
    exact keepTopK_card S _ (by simpa [S] using hk)
  · rw [he 1 one_pos]
    intro c hc d hd
    have hr := keepTopK_ge S (fun c => |1 * (x c : ℝ)|) k hc (Finset.mem_univ d) hd
    simp only [one_mul, ← Int.cast_abs, Int.abs_eq_natAbs] at hr
    exact_mod_cast hr


/-- The selected set retains a nearly optimal entry even if some component
estimates fail. Two rounding errors and two estimation errors cost 5ε/8. -/
theorem dedicatedTopK_retains {α : Type} [Fintype α] [DecidableEq α]
    {out : Finset α} {x : α → ℤ} {scale ε : ℝ} (hs : 0 < scale) (hε : 0 ≤ ε)
    (hdom : ∀ c ∈ out, ∀ d ∉ out, (x d).natAbs ≤ (x c).natAbs)
    (est val : α → ℝ) (star : α)
    (hr : ∀ c, |scale * (x c : ℝ) - est c| ≤ ε/16)
    (hok : |est star - val star| ≤ ε/4)
    (hbad : (Finset.univ.filter (fun c => ε/4 < |est c - val c|)).card < out.card) :
    ∃ c ∈ out, |val star| ≤ |val c| + 5*ε/8 := by
  by_cases hstar : star ∈ out
  · exact ⟨star, hstar, by linarith⟩
  have hsub : ¬ out ⊆ Finset.univ.filter (fun c => ε/4 < |est c - val c|) :=
    fun h => (not_le.mpr hbad) (Finset.card_le_card h)
  obtain ⟨c,hc,hgood⟩ := Finset.not_subset.mp hsub
  have hest : |est c - val c| ≤ ε/4 := by simpa using hgood
  have hcmp : |scale * (x star : ℝ)| ≤ |scale * (x c : ℝ)| := by
    rw [abs_mul, abs_mul, abs_of_pos hs]
    apply mul_le_mul_of_nonneg_left _ hs.le
    rw [← Int.cast_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.abs_eq_natAbs]
    exact_mod_cast hdom c hc star hstar
  have hdiff (i : α) (hi : |est i - val i| ≤ ε/4) :
      |scale * (x i : ℝ) - val i| ≤ ε/16 + ε/4 :=
    (abs_sub_le _ (est i) _).trans (add_le_add (hr i) hi)
  refine ⟨c,hc,?_⟩
  have ha := abs_le.mp ((abs_abs_sub_abs_le_abs_sub _ _).trans (hdiff star hok))
  have hb := abs_le.mp ((abs_abs_sub_abs_le_abs_sub _ _).trans (hdiff c hest))
  linarith

end WUP.FermionicPool
