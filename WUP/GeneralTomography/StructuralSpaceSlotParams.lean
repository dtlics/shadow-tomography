import WUP.GeneralTomography.StructuralSpaceSchedule

namespace WUP.GeneralTomography.PublicSchedule

/-- Natural counts for clean simulation and extra draws at error budget 1/den. -/
def total (q X : ℕ) := (g X + 1) * s q X * batch q X
def rSlot (M q X : ℕ) := max 1 (2 * (2^87 * M^2 * q^2 * X^4))
def mSlot (M q X den : ℕ) :=
  Nat.clog 2 ((4 * rSlot M q X * (den * (3 * total q X * (2^56 * M))))^2)
def pCoin (M q X den : ℕ) :=
  Nat.clog 2 (6 * total q X * M * (2^56 * M) * den)
def pCell (M q X den : ℕ) :=
  Nat.clog 2 (3 * total q X * M * (2^56 * M) * (2^51*M*q*X^4) * den)

lemma total_eq (n K M q X : ℕ) (W : ℝ) :
    hashedBTotal n K M q X W = total q X := by
  obtain ⟨hg,_,hs,hb⟩ := params n K M q X W
  unfold hashedBTotal total
  dsimp only
  rw [hg,hs,hb]

lemma rSlot_eq (M q X : ℕ) : hashedRSlot M q X = rSlot M q X := by
  have he : 2 * ((2 : ℝ)^87 * M^2 * q^2 * X^4) = ((2 * (2^87 * M^2 * q^2 * X^4) : ℕ) : ℝ) := by
    norm_num
  rw [hashedRSlot,he,Nat.ceil_natCast]
  rfl

lemma logb_clog (u : ℕ) : ⌈Real.logb 2 (u:ℝ)⌉₊ = Nat.clog 2 u := by
  by_cases h : u = 0
  · rw [h, show Nat.clog 2 0 = 0 by decide]
    norm_num [Real.logb]
  have hu : 0 < (u:ℝ) := by positivity
  have hh (z : ℕ) : ⌈Real.logb 2 (u:ℝ)⌉₊ ≤ z ↔ Nat.clog 2 u ≤ z := by
    rw [Nat.ceil_le, Real.logb_le_iff_le_rpow one_lt_two hu, Real.rpow_natCast,
      Nat.clog_le_iff_le_pow one_lt_two]
    norm_cast
  exact le_antisymm ((hh _).mpr le_rfl) ((hh _).mp le_rfl)

lemma mSlot_eq (n K M q X : ℕ) (W : ℝ) (den : ℕ) :
    hashedMSlot n K M q X W (1/(den:ℝ)) = mSlot M q X den := by
  rw [hashedMSlot, hashedXiSlot, total_eq, rSlot_eq, mSlot, ← logb_clog, Nat.cast_pow, Real.logb_pow]
  norm_num [div_eq_mul_inv]
  ring_nf

lemma pCoin_eq (n K M q X : ℕ) (W : ℝ) (den : ℕ) :
    hashedPCoin n K M q X W (1/(den:ℝ)) = pCoin M q X den := by
  rw [hashedPCoin, total_eq, pCoin, ← logb_clog]
  norm_num [div_eq_mul_inv]

lemma pCell_eq (n K M q X : ℕ) (W : ℝ) (den : ℕ) :
    hashedPCell n K M q X W (1/(den:ℝ)) = pCell M q X den := by
  rw [hashedPCell, total_eq, pCell, ← logb_clog]
  norm_num [div_eq_mul_inv]

end WUP.GeneralTomography.PublicSchedule

