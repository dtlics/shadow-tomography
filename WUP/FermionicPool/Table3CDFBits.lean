import WUP.Foundations.BitCost

/-! A Boolean circuit for rounding cumulative sums of unsigned integer weights.
The widths allow every carry and the terminal endpoint 2^p. The prefix masks,
zero padding and shifts depend only on the indices and circuit parameters. -/
namespace WUP.FermionicPool.CDFBits

open WUP.Foundations

variable {D w : ℕ}

/-- Retain every carry as a new high bit. -/
private def total (w : ℕ) : (d : ℕ) → (Fin d → BitWord w) → BitComp (BitWord (w+d))
  | 0, _ => BitComp.pure (zeroWord w)
  | d+1, v =>
    (total w d (fun i => v i.castSucc)).bind fun x =>
    (rippleAdd (w+d) x (wordConcat w d (v (Fin.last d)) (zeroWord d)) false).map
      fun a => snocBit a.1 a.2

private lemma total_val (w : ℕ) : ∀ (d : ℕ) (v : Fin d → BitWord w),
    wordToNat (total w d v).val = ∑ i, wordToNat (v i)
  | 0, _ => by simp [total, wordToNat_zeroWord]
  | d+1, v => by
    rw [total, BitComp.bind_val, BitComp.map_val, wordToNat_snocBit (w := w+d), rippleAdd_spec (w+d),
      total_val w d, wordToNat_concat, wordToNat_zeroWord, Fin.sum_univ_castSucc]
    simp

private lemma total_steps (w : ℕ) : ∀ (d : ℕ) (v : Fin d → BitWord w),
    (total w d v).steps ≤ d * (5*(w+d))
  | 0, _ => by simp [total]
  | d+1, v => by
    rw [total, BitComp.bind_steps, BitComp.map_steps, rippleAdd_steps, Nat.succ_mul d]
    exact Nat.add_le_add
      ((total_steps w d (fun i => v i.castSucc)).trans (Nat.mul_le_mul_left d (show 5 * (w+d) ≤ 5 * (w+(d+1)) by omega)))
      (by omega)

private def trim (p w : ℕ) (x : BitWord (p+w)) : BitWord (p+1) :=
  wordLow (p+1) w (fun i => snocBit x false ⟨i.val, by omega⟩)

private lemma trim_val (p w : ℕ) (x : BitWord (p+w)) (hx : wordToNat x ≤ 2^p) :
    wordToNat (trim p w x) = wordToNat x := by
  let y : BitWord (p+1+w) := fun i => snocBit x false ⟨i.val, by omega⟩
  have hy : wordToNat y = wordToNat x := by
    unfold y
    rw [wordToNat_cast (show p+w+1 = p+1+w by omega), wordToNat_snocBit]
    simp
  have hlt : wordToNat x < 2^(p+1) :=
    hx.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self p))
  have he := congrArg (fun a : ℕ => a % 2^(p+1)) (wordToNat_split (p+1) w y)
  rw [hy, Nat.mod_eq_of_lt hlt, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (wordToNat_lt _)] at he
  exact he.symm

private def scaled (p : ℕ) (x y : BitWord w) : BitComp (BitWord (p+1)) :=
  (binDivMod (p+w) (wordConcat p w (zeroWord p) x)
    (fun i => wordConcat w p y (zeroWord p) ⟨i.val, by omega⟩)).map
    fun z => trim p w z.1

private lemma scaled_val (p : ℕ) (x y : BitWord w) (hy : 0 < wordToNat y)
    (hx : wordToNat x ≤ wordToNat y) :
    wordToNat (scaled p x y).val = wordToNat x * 2^p / wordToNat y := by
  let b : BitWord (p+w) := fun i => wordConcat w p y (zeroWord p) ⟨i.val, by omega⟩
  have hb : wordToNat b = wordToNat y := by
    unfold b
    rw [wordToNat_cast (Nat.add_comm w p), wordToNat_concat, wordToNat_zeroWord]
    simp
  have hd := (binDivMod_spec (p+w) (wordConcat p w (zeroWord p) x) b
    (by rw [hb]; exact hy)).1
  rw [hb, wordToNat_concat, wordToNat_zeroWord, zero_add, Nat.mul_comm] at hd
  rw [scaled, BitComp.map_val, trim_val]
  · exact hd
  · rw [hd]
    exact (Nat.div_le_div_right (Nat.mul_le_mul_right (2^p) hx)).trans_eq
      (Nat.mul_div_cancel_left _ hy)

private def endpoint (v : Fin D → BitWord w) (p : ℕ) (y : BitWord (w+D)) (k : ℕ) :
    BitComp (BitWord (p+1)) :=
  (total w D (fun i => if i.val < k then v i else zeroWord w)).bind fun x => scaled p x y

private lemma endpoint_val (v : Fin D → BitWord w) (p : ℕ)
    (h : 0 < ∑ i, wordToNat (v i)) (k : ℕ) :
    wordToNat (endpoint v p (total w D v).val k).val =
      (∑ i : Fin D, if i.val < k then wordToNat (v i) else 0) * 2^p / (∑ i, wordToNat (v i)) := by
  have e : wordToNat (total w D (fun i => if i.val < k then v i else zeroWord w)).val =
      ∑ i : Fin D, if i.val < k then wordToNat (v i) else 0 := by
    rw [total_val]
    refine Finset.sum_congr rfl fun i _ => ?_
    split <;> simp [wordToNat_zeroWord]
  rw [endpoint, BitComp.bind_val, scaled_val, e, total_val]
  · rwa [total_val]
  · rw [e, total_val]
    exact Finset.sum_le_sum fun i _ => by split <;> simp

private lemma endpoint_steps (v : Fin D → BitWord w) (p : ℕ) (y : BitWord (w+D)) (k : ℕ) :
    (endpoint v p y k).steps ≤ D * (5*(w+D)) + 32*(p+(w+D))^2 := by
  rw [endpoint, BitComp.bind_steps, scaled, BitComp.map_steps]
  exact Nat.add_le_add (total_steps _ _ _) (binDivMod_steps_le _ _ _)

private def binSub (x y : BitWord w) : BitComp (BitWord w) :=
  (rippleSub w x y false).map Prod.fst

private lemma binSub_val (x y : BitWord w) (h : wordToNat y ≤ wordToNat x) :
    wordToNat (binSub x y).val = wordToNat x - wordToNat y := by
  have hs := rippleSub_spec w x y false
  have ht := wordToNat_lt (rippleSub w x y false).val.1
  rw [binSub, BitComp.map_val]
  cases hb : (rippleSub w x y false).val.2 <;> simp [hb] at hs <;> omega

/-- Adjacent differences of the rounded CDF. The total is shared by all divisions. -/
def weights (v : Fin D → BitWord w) (p : ℕ) : BitComp (Fin D → BitWord (p+1)) :=
  (total w D v).bind fun y =>
  BitComp.mapFin D fun j =>
    (endpoint v p y (j.val+1)).bind fun a =>
    (endpoint v p y j.val).bind fun b =>
    binSub a b

theorem weights_val (v : Fin D → BitWord w) (p : ℕ)
    (h : 0 < ∑ l, wordToNat (v l)) (j : Fin D) :
    wordToNat ((weights v p).val j) =
      ((∑ l : Fin D, if l.val < j.val+1 then wordToNat (v l) else 0) * 2^p /
        (∑ l, wordToNat (v l))) -
      ((∑ l : Fin D, if l.val < j.val then wordToNat (v l) else 0) * 2^p /
        (∑ l, wordToNat (v l))) := by
  rw [weights, BitComp.bind_val, BitComp.mapFin_val, BitComp.bind_val, BitComp.bind_val,
    binSub_val, endpoint_val v p h, endpoint_val v p h]
  rw [endpoint_val v p h, endpoint_val v p h]
  refine Nat.div_le_div_right (Nat.mul_le_mul_right _ (Finset.sum_le_sum fun i _ => ?_))
  split <;> split <;> omega

/-- Polynomial bit-operation bound including summation, division and subtraction. -/
def cost (D w p : ℕ) : ℕ :=
  D * (5*(w+D)) + D * (D*(5*(w+D)) + 32*(p+(w+D))^2 +
    (D*(5*(w+D)) + 32*(p+(w+D))^2 + 7*(p+1)))

theorem weights_steps (v : Fin D → BitWord w) (p : ℕ) :
    (weights v p).steps ≤ cost D w p := by
  rw [weights, BitComp.bind_steps, cost]
  refine Nat.add_le_add (total_steps _ _ _) (BitComp.mapFin_steps_le _ _ _ fun j => ?_)
  rw [BitComp.bind_steps, BitComp.bind_steps, binSub, BitComp.map_steps, rippleSub_steps]
  exact Nat.add_le_add (endpoint_steps _ _ _ _)
    (Nat.add_le_add (endpoint_steps _ _ _ _) le_rfl)

end WUP.FermionicPool.CDFBits
