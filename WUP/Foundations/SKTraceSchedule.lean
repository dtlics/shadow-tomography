import WUP.Foundations.SKTraceBase

namespace WUP.Foundations.SKTrace

/-! Setup arithmetic for the Dawson–Nielsen recursion. The charges are bundled
into ticks at the points of use. They include every iteration, even if the
depth search recomputes the exponential schedule from scratch each time. -/

lemma skExpBound_le_two_pow (k : ℕ) : skExpBound k ≤ 2 ^ k := by
  induction k with
  | zero => simp [skExpBound]
  | succ k ih =>
    rw [skExpBound, pow_succ]
    omega

lemma scheduleNumerator_fit (k : ℕ) : 3 * skExpBound k + 1 < 2 ^ (k + 3) := by
  rw [pow_add]
  have hu := skExpBound_le_two_pow k
  have := skExpBound_pos k
  omega

/-- Each successor pays for multiplication by three, addition, halving and
the counter, all at width k+4. -/
def expCharge : ℕ → ℕ
  | 0 => 1
  | k+1 => expCharge k + 4 * (k + 4)

lemma expCharge_bound (k : ℕ) : expCharge k ≤ 4 * (k + 1) * (k + 4) := by
  induction k with
  | zero => simp [expCharge]
  | succ k ih => rw [expCharge]; nlinarith

private lemma linear_le_three_pow (k : ℕ) : k + 1 ≤ 3 ^ k :=
  (Nat.lt_two_pow_self (n := k)).trans_le (Nat.pow_le_pow_left (by decide) k)

lemma expCharge_geometric (k : ℕ) : expCharge k ≤ 16 * 3 ^ k := by
  induction k with
  | zero => simp [expCharge]
  | succ k ih =>
    rw [expCharge, pow_succ]
    have := linear_le_three_pow k
    omega

/-- The depth search follows the very same stopping test as fpSkDepthAux.
One iteration pays for testing fuel, comparison, updating the counters and
control in addition to evaluating skExpBound. -/
def depthAuxCharge (target : ℕ) : ℕ → ℕ → ℕ
  | 0, k => k + 1
  | fuel + 1, k =>
    expCharge k + 6 * (target + fuel + k + 4) +
      if target ≤ skExpBound k then 0 else depthAuxCharge target fuel (k + 1)

lemma depthAuxCharge_bound (target fuel k : ℕ) :
    depthAuxCharge target fuel k ≤
      (fuel + 1) * (4 * (k + fuel + 1) * (k + fuel + 4) +
        6 * (target + fuel + k + 4)) := by
  induction fuel generalizing k with
  | zero => simp only [depthAuxCharge, add_zero, zero_add, one_mul]; nlinarith
  | succ fuel ih =>
    rw [depthAuxCharge]
    have h := ih (k+1)
    have he := expCharge_bound k
    split <;> nlinarith

/-- Includes initialization of target 2p, fuel 2p+2 and counter zero. -/
def depthCharge (p : ℕ) : ℕ :=
  4 * (2*p + 4) + depthAuxCharge (2*p) (2*p+2) 0

lemma depthCharge_bound (p : ℕ) : depthCharge p ≤ 1024 * (p+1)^3 := by
  unfold depthCharge
  have h := depthAuxCharge_bound (2*p) (2*p+2) 0
  nlinarith [Nat.zero_le (p^3)]

lemma thresholdShift_fit (k : ℕ) :
    4 * skExpBound (k + 1) + 16 < 2 ^ (k + 6) := by
  have h := skExpBound_le_two_pow (k+1)
  rw [pow_succ] at h
  rw [pow_add]
  have hp : 0 < 2 ^ k := by positivity
  omega

/-- Includes shift formation, comparison, subtraction and writing a
single set bit in a field of length B+1 (or writing zero). -/
def earlyCharge (k B : ℕ) : ℕ :=
  expCharge (k+1) + 8 * (k + 7 + B)

lemma earlyCharge_bound {k B w : ℕ} (hw : B < w) :
    earlyCharge k B ≤ 128 * 3 ^ k * w ∧ ZFit w (fpEarlyExitThr k B) := by
  constructor
  · unfold earlyCharge
    have he := expCharge_geometric (k+1)
    rw [pow_succ] at he
    have h := linear_le_three_pow k
    have hl : 3 ^ k ≤ 3 ^ k * w := Nat.le_mul_of_pos_right _ (by omega)
    have hr : w ≤ 3 ^ k * w := Nat.le_mul_of_pos_left _ (by omega)
    rw [mul_assoc]
    omega
  · unfold fpEarlyExitThr
    dsimp only
    split
    · unfold ZFit
      rw [Int.natAbs_pow]
      change (2 : ℕ) ^ _ < 2 ^ w
      exact Nat.pow_lt_pow_right (by decide) (by omega)
    · exact ZFit.zero _

lemma earlyCharge_le_pow {k B w : ℕ} (hw : B < w) :
    earlyCharge k B ≤ 128 ^ (k+1) * w := by
  refine (earlyCharge_bound (k := k) hw).1.trans ?_
  rw [pow_succ' 128]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _))

/-- Absorb an arbitrary fixed per-level expansion, including the base case.
The exponent witnessing polynomial growth need not be small. -/
lemma pow_fpSkDepth_poly (c : ℕ) :
    ∃ A d : ℕ, ∀ p : ℕ, 1 ≤ p → c ^ (fpSkDepth p + 1) ≤ A * (p+1)^d := by
  refine ⟨81^c * c, 4*c, ?_⟩
  intro p hp
  have hc : c ≤ 5^c :=
    (Nat.lt_two_pow_self (n := c)).le.trans (Nat.pow_le_pow_left (by decide) c)
  calc
    c ^ (fpSkDepth p + 1) = c ^ fpSkDepth p * c := pow_succ _ _
    _ ≤ (5 ^ c) ^ fpSkDepth p * c :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hc _)
    _ = (5 ^ fpSkDepth p) ^ c * c := by rw [← pow_mul, mul_comm c, pow_mul]
    _ ≤ (81 * (p+1)^4) ^ c * c := by
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
        ((five_pow_fpSkDepth_le hp).trans
          (Nat.mul_le_mul_left 81 (Nat.pow_le_pow_left (Nat.le_succ p) 4))) c)
    _ = 81^c * c * (p+1)^(4*c) := by rw [mul_pow, pow_mul]; ring

end WUP.Foundations.SKTrace
