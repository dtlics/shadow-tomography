import WUP.PauliTomography.UniformPairTape

/-! Each position stores two signed fractions, followed by a rectangular
array of sign and offset words. Addresses are independent of observations. -/

namespace WUP.PauliTomography.UniformPair
open WUP.Foundations WUP.InfoGain WUP.FeedbackInfo FeedbackRecord UniformPath

variable {n m G U : ℕ} {a : ℝ} {u : ℕ} {db : DetPairSavedBundle n m G}
    {p z : Fin m → RatPair} {d : ℕ}

def frac (j : ℕ) : RatExpr := ⟨⟨.load j, .load (j+1)⟩, .load (j+2)⟩

def injectFraction (p : RatPair) (rest : ℕ → ℕ) : ℕ → ℕ
  | 0 => p.num.toNat
  | 1 => (-p.num).toNat
  | 2 => p.den
  | j+3 => rest j

abbrev Steps (a : ℝ) (u : ℕ) (db : DetPairSavedBundle n m G) :=
  pairTransitionStepV a ((2:ℝ)^(-(u:ℤ))) db.toIdeal

abbrev Prefix (a : ℝ) (u : ℕ) (db : DetPairSavedBundle n m G) (d : ℕ) :=
  DepPrefix (Steps a u db) d

noncomputable abbrev count (a : ℝ) (k : ℕ) :=
  if k = 0 then rotStep (pauliR a) 1 * pairB a else pairB a

noncomputable def shot (a : ℝ) (u : ℕ) (db : DetPairSavedBundle n m G)
    (k : ℕ) (y : Steps a u db k) (i : Fin m) (l : Fin (count a k)) :=
  let e : (Σ _ : Fin m, Fin 1) ≃ Fin (∑ _ : Fin m, (1 : ℕ)) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma])
  let v := y l (e ⟨i,0⟩)
  (v.1, v.2.val)

def twoWords {B : ℕ} (f : Fin B → Bool × ℕ) (j : ℕ) :=
  if h : j/2 < B then
    if j%2 = 0 then (f ⟨_,h⟩).1.toNat else (f ⟨_,h⟩).2
  else 0

noncomputable def line (a : ℝ) (u : ℕ) (db : DetPairSavedBundle n m G) (p z : Fin m → RatPair)
    (h : Prefix a u db d) (i : Fin m) :=
  injectFraction (p i) (injectFraction (z i)
    (rectangle fun (k : Fin d) (j : Fin (stride (pauliR a) (pairB a))) =>
      twoWords (shot a u db k.val (depGet k.val k.isLt h) i) j.val))

noncomputable def tape (a : ℝ) (u : ℕ) (db : DetPairSavedBundle n m G) (p z : Fin m → RatPair)
    (h : Prefix a u db d) :=
  rectangle fun i (j : Fin (block (pauliR a) (pairB a))) => line a u db p z h i j.val

lemma tape_get (p z : Fin m → RatPair) (h : Prefix a u db d) (i : Fin m)
    (j : ℕ) (hj : j < block (pauliR a) (pairB a)) :
    tape a u db p z h (position (pauliR a) (pairB a) i.val + j) = line a u db p z h i j :=
  rectangle_get _ i ⟨j,hj⟩

lemma frac_get (p z : Fin m → RatPair) (h : Prefix a u db d) (i : Fin m) :
    let t := tape a u db p z h
    let j := position (pauliR a) (pairB a) i.val
    (frac j).Rep t (p i) ∧ (frac (j+3)).Rep t (z i) := by
  intro t j
  have he (k : ℕ) (hk : k < 6) : t (j+k) = line a u db p z h i k :=
    tape_get p z h i k (by unfold block; omega)
  have hz : t j = line a u db p z h i 0 := he 0 (by decide)
  unfold RatExpr.Rep frac IntExpr.eval
  simp only [NatExpr.eval, Nat.add_assoc, hz, he 1 (by decide), he 2 (by decide),
    he 3 (by decide), he 4 (by decide), he 5 (by decide)]
  simp [line, injectFraction]

lemma count_le (a : ℝ) (k : ℕ) : count a k ≤ capacity (pauliR a) (pairB a) := by
  unfold count capacity
  rw [rotStep_one_eq]
  split <;> omega

lemma room (r B k : ℕ) (hk : k < 2*(256*r)+1) :
    6 + k*stride r B + stride r B ≤ block r B := by
  unfold block
  rw [Nat.add_assoc, ← Nat.succ_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) _

lemma tape_shots (p z : Fin m → RatPair) (h : Prefix a u db d)
    (hd : d ≤ 2*(256*pauliR a)+1) (k : Fin d) (i : Fin m) :
    pairedRows (tape a u db p z h) (addr (pauliR a) (pairB a) i.val k.val)
      a u db k.val (depGet k.val k.isLt h) i := by
  let r := pauliR a
  let B := pairB a
  let f := fun (l : Fin d) (j : Fin (stride r B)) =>
    twoWords (shot a u db l.val (depGet l.val l.isLt h) i) j.val
  have get (j : ℕ) (hj : j < stride r B) :
      tape a u db p z h (addr r B i.val k.val + j) = f k ⟨j,hj⟩ := by
    unfold addr
    rw [Nat.add_assoc, tape_get _ _ _ _ _ (by
      change 6 + k.val*stride r B + j < block r B
      have := room r B _ (k.isLt.trans_le hd)
      omega), Nat.add_assoc, Nat.add_comm 6]
    exact rectangle_get f k ⟨j,hj⟩
  intro l
  have hl : l.val < capacity r B := l.isLt.trans_le (count_le a k.val)
  have hw : 2*l.val+1 < stride r B := by unfold stride; omega
  rw [Nat.add_assoc _ (2*l.val) 1, get _ (by omega), get _ hw]
  have h0 : 2*l.val/2 = l.val := by omega
  have h1 : (2*l.val+1)/2 = l.val := by omega
  have h2 : (2*l.val+1)%2 ≠ 0 := by omega
  simp only [f, twoWords, h0, h1, h2, Nat.mul_mod_right, l.isLt, dite_true,
    ite_true, ite_false, Fin.eta]
  exact ⟨rfl,rfl⟩

lemma inputBits_lb (U : ℕ) : 4*U + 8 ≤ inputBits U := by
  unfold inputBits bits
  omega

lemma injectFraction_lt {p : RatPair} {f : ℕ → ℕ} (hp : Small U p)
    (hf : ∀ j, f j < 2^inputBits U) : ∀ j, injectFraction p f j < 2^inputBits U := by
  have h := (inputBits_lb U).trans_lt Nat.lt_two_pow_self
  obtain ⟨h1,h2⟩ := hp
  rintro (_|_|_|j)
  · rw [injectFraction]; omega
  · rw [injectFraction]; omega
  · rw [injectFraction]; omega
  · exact hf j

lemma rectangle_lt {r w : ℕ} {f : Fin r → Fin w → ℕ} (hf : ∀ i j, f i j < 2^inputBits U) :
    ∀ j, rectangle f j < 2^inputBits U := by
  intro j
  unfold rectangle
  split
  · apply hf
  · positivity

lemma tape_lt (h : Prefix a u db d) (ht : db.tExp ≤ U) (hu : u ≤ U)
    (hp : ∀ i, Small U (p i)) (hz : ∀ i, Small U (z i)) :
    ∀ j, tape a u db p z h j < 2^inputBits U := by
  apply rectangle_lt
  intro i j
  apply injectFraction_lt (hp i)
  apply injectFraction_lt (hz i)
  apply rectangle_lt
  intro k l
  unfold twoWords
  have hb := inputBits_lb U
  split
  · rename_i hl
    split
    · have : 1 < 2^inputBits U := Nat.one_lt_pow (by omega) (by decide)
      exact lt_of_le_of_lt (Bool.toNat_le _) this
    · let e : (Σ _ : Fin m, Fin 1) ≃ Fin (∑ _ : Fin m, (1 : ℕ)) :=
        Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma])
      refine (depGet k.val k.isLt h ⟨_,hl⟩ (e ⟨i,0⟩)).2.isLt.trans_le ?_
      change (if k.val = 0 then max 1 (Nat.ceil (1/db.toIdeal.t))
        else max 1 (Nat.ceil (1/((2:ℝ)^(-(u:ℤ)))))) ≤ _
      split
      · rw [show max 1 (Nat.ceil (1/db.toIdeal.t)) = 2^db.tExp from pairOffsetCellCount_eq_pow2 _]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      · rw [pairOffsetCellCount_eq_pow2]
        exact Nat.pow_le_pow_right (by decide) (by omega)
  · positivity

end WUP.PauliTomography.UniformPair
