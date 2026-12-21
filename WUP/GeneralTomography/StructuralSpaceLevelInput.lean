import WUP.GeneralTomography.StructuralSpaceSchedule

namespace WUP.GeneralTomography.PublicSchedule

/-!
The integer level count can be supplied directly, with a real accuracy used only
in the proof, or computed from a positive rational accuracy p/d. All tests below
are comparisons of natural numbers.
-/

def levelScan (p d : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => if 3^j*d ≤ p*4^j then levelScan p d j else j+1

def levels (p d : ℕ) : ℕ := levelScan p d (4 * Nat.clog 2 d)

private lemma levelTest {p d : ℕ} (hp : 0 < p) (hd : 0 < d) (j : ℕ) :
    3^j*d ≤ p*4^j ↔ peelingLevels ((p:ℝ)/d) ≤ j := by
  have hε : 0 < (p:ℝ)/d := by positivity
  have he : 3^j*d ≤ p*4^j ↔ (3/4:ℝ)^j ≤ (p:ℝ)/d := by
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    norm_cast
  rw [he]
  constructor
  · intro h
    by_contra! hlt
    have hx := (peelingLevels_width_bounds hε hlt).1
    unfold peelingWidth at hx
    linarith
  · intro h
    exact (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num) h).trans
      (peelingLevels_spec hε).1

theorem levels_spec {p d : ℕ} (hp : 0 < p) (hd : 0 < d) :
    levels p d = peelingLevels ((p:ℝ)/d) := by
  have hs (t : ℕ) : levelScan p d t = min t (peelingLevels ((p:ℝ)/d)) := by
    induction t with
    | zero => simp [levelScan]
    | succ j ih =>
      simp only [levelScan, levelTest hp hd j]
      split <;> omega
  rw [levels,hs,min_eq_right]
  apply (levelTest hp hd _).mp
  let z := Nat.clog 2 d
  have hl : d ≤ 2^z := Nat.le_pow_clog one_lt_two _
  calc
    3 ^ (4*z) * d ≤ 3 ^ (4*z) * 2^z := Nat.mul_le_mul_left _ hl
    _ = (3^4 * 2)^z := by rw [mul_pow, pow_mul]
    _ ≤ (4^4)^z := Nat.pow_le_pow_left (by decide) _
    _ ≤ p * 4^(4*z) := by
      rw [pow_mul]
      exact Nat.le_mul_of_pos_left _ hp

theorem levelIntermediateBound {d : ℕ} (hd : 0 < d) {j : ℕ} (hj : j ≤ 4 * Nat.clog 2 d) :
    3^j ≤ 4^j ∧ 4^j ≤ (2*d)^8 := by
  refine ⟨Nat.pow_le_pow_left (by decide) _, ?_⟩
  calc
    4^j ≤ 4^(4 * Nat.clog 2 d) := Nat.pow_le_pow_right (by decide) hj
    _ = (2^Nat.clog 2 d)^8 := by
      rw [pow_mul, ← pow_mul 2, mul_comm (Nat.clog 2 d), pow_mul 2]
      norm_num
    _ ≤ _ := Nat.pow_le_pow_left (pow_clog_two_le_two_mul hd) _

def batchSize (M kq j l : ℕ) : ℕ :=
  let d := 4^j * (4 * (peelingStages M kq l + 1))
  2 ^ max 1 (Nat.clog 2 (ceilRatio (256*kq*d^2) ((2*3^j)^2)))

theorem batchSize_spec (M kq j l : ℕ) :
    batchSize M kq j l = peelingK M kq j l := by
  unfold batchSize peelingK peelingKExp
  dsimp only
  rw [← ceilRatio_spec _ _ (by positivity)]
  congr 4
  unfold peelingDelta peelingWidth
  push_cast
  simp only [div_pow]
  field_simp

end WUP.GeneralTomography.PublicSchedule

