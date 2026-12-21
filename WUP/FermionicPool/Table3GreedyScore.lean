import WUP.FermionicPool.Table3GreedyDyadic

/-! A fixed scan over the full edge set computes a masked matching score. -/
noncomputable section
namespace WUP.FermionicPool
open WUP.Foundations

variable {α : Type} {W : ℕ}

private def scoreScan (m : α → BitWord W) (G : α → Bool) : List α → BitComp (BitWord W)
  | [] => BitComp.pure (zeroWord W)
  | e :: l =>
    (scoreScan m G l).bind fun tail =>
      (wordMux W (G e) (m e) (zeroWord W)).bind fun u =>
        (rippleAdd W u tail false).map Prod.fst

private lemma scoreScan_steps (m : α → BitWord W) (G : α → Bool) (l : List α) :
    (scoreScan m G l).steps = l.length * (6*W) := by
  induction l with
  | nil => simp [scoreScan]
  | cons e l ih =>
    rw [scoreScan, BitComp.bind_steps, BitComp.bind_steps, BitComp.map_steps,
      wordMux_steps, rippleAdd_steps, ih, List.length_cons]
    ring

variable [DecidableEq α]

private lemma scoreScan_val (m : α → BitWord W) (G : α → Bool) (l : List α)
    (hn : l.Nodup)
    (hs : (∑ e ∈ l.toFinset, if G e then wordToNat (m e) else 0) < 2^W) :
    wordToNat (scoreScan m G l).val =
      ∑ e ∈ l.toFinset, if G e then wordToNat (m e) else 0 := by
  induction l with
  | nil => simp [scoreScan, wordToNat_zeroWord]
  | cons e l ih =>
    obtain ⟨he, hl⟩ := List.nodup_cons.mp hn
    have hn' : e ∉ l.toFinset := by simpa using he
    rw [List.toFinset_cons, Finset.sum_insert hn'] at hs ⊢
    let u := (wordMux W (G e) (m e) (zeroWord W)).val
    let v := (scoreScan m G l).val
    have hu : wordToNat u = if G e then wordToNat (m e) else 0 := by
      unfold u; rw [wordMux_val]; split <;> simp [wordToNat_zeroWord]
    have hv : wordToNat v = ∑ x ∈ l.toFinset, if G x then wordToNat (m x) else 0 :=
      ih hl (by omega)
    have hd := rippleAdd_spec W u v false
    rw [hu, hv] at hd
    change wordToNat (rippleAdd W u v false).val.1 = _
    cases hc : (rippleAdd W u v false).val.2 <;> simp only [hc, Bool.toNat_false, Bool.toNat_true,
      mul_zero, mul_one, add_zero] at hd <;> omega

def greedyScoreBits (F : Finset α) (m : α → BitWord W) (G : α → Bool) :
    BitComp (BitWord W) := scoreScan m G F.toList

omit [DecidableEq α] in
lemma greedyScoreBits_steps (F : Finset α) (m : α → BitWord W) (G : α → Bool) :
    (greedyScoreBits F m G).steps ≤ F.card * (9 * W) := by
  rw [greedyScoreBits, scoreScan_steps, Finset.length_toList]
  exact Nat.mul_le_mul_left _ (by omega)

lemma greedyScoreBits_val (F : Finset α) (m : α → BitWord W) (G : α → Bool)
    (hs : ∑ e ∈ F, wordToNat (m e) < 2^W) :
    wordToNat (greedyScoreBits F m G).val = ∑ e ∈ F, if G e then wordToNat (m e) else 0 := by
  have hu : (∑ e ∈ F, if G e then wordToNat (m e) else 0) < 2^W :=
    lt_of_le_of_lt (Finset.sum_le_sum (fun e _ => by split <;> simp)) hs
  simpa only [Finset.toList_toFinset, greedyScoreBits] using
    scoreScan_val m G F.toList F.nodup_toList (by simpa only [Finset.toList_toFinset] using hu)

end WUP.FermionicPool
