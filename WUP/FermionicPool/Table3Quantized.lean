import WUP.FermionicPool.Table3Empirical

/-! Precision budget for finite sign samples. The input coefficients are dyadic
lower approximations to the normalized common weights. Integer division by the
sample count and a signed dot product evaluate all four contributions. -/
namespace WUP.FermionicPool
open WUP.Foundations
noncomputable section
set_option maxHeartbeats 1600000

variable {N n : ℕ}

def scoreBits (N : ℕ) (L : ℝ) : ℕ := N + 4 + normBits L

def scoreNumerator (Q : ℕ) (a u : ℝ) : ℕ := ⌊(a / u) * 2^Q⌋₊

def empiricalInt (A : ℕ) (s : EmpiricalScore N) : ℤ :=
  ∑ i : Fin s.count, ((A / s.count : ℕ) : ℤ) * (if s.pos i then 1 else -1)

def quantizedSum (H : FermionicObjective n) (ε : ℝ) (b : Bool)
    (s : Rows12Scores N n) (T : PreloadWord n) : ℤ :=
  ∑ j, empiricalInt (scoreNumerator (scoreBits N (H.lambdaH/ε))
    (scoreWeight H b T j) H.lambdaH) (s T j)

def quantizedEstimate (H : FermionicObjective n) (ε : ℝ) (b : Bool)
    (s : Rows12Scores N n) (T : Finset (Fin (2*n))) : ℝ :=
  if h : T.card = 2 ∨ T.card = 4 then
    H.lambdaH * ((quantizedSum H ε b s ⟨T,h⟩ : ℝ) / 2 ^ scoreBits N (H.lambdaH/ε))
  else 0

lemma scoreNumerator_le (Q : ℕ) {a u : ℝ} (ha : 0 ≤ a) (hu : 0 < u) (hau : a ≤ u) :
    scoreNumerator Q a u ≤ 2^Q := by
  have h := (Nat.floor_le (by positivity : 0 ≤ (a/u)*2^Q)).trans
    (mul_le_of_le_one_left (by positivity) ((div_le_one hu).mpr hau))
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_pow,Nat.cast_ofNat]
  exact h

private lemma unit_err (Q : ℕ) {a u : ℝ} (ha : 0 ≤ a) (hu : 0 < u)
    {m : ℕ} (hm : 0 < m) :
    |u * (((scoreNumerator Q a u / m : ℕ) : ℝ) / 2^Q) - a * (m : ℝ)⁻¹| ≤ u / 2^Q := by
  let A := scoreNumerator Q a u
  let B := A/m
  have h1 : (B : ℝ) * m ≤ (A : ℝ) := by exact_mod_cast Nat.div_mul_le_self A m
  have h2 : (A : ℝ) + 1 ≤ ((B : ℝ)+1) * m := by
    have : A + 1 ≤ (B+1)*m := Nat.succ_le_of_lt (by
      rw [← Nat.div_lt_iff_lt_mul hm]; exact Nat.lt_succ_self _)
    exact_mod_cast this
  have h3 : (A : ℝ) ≤ a/u*2^Q := Nat.floor_le (by positivity)
  have h4 : a/u*2^Q < (A : ℝ)+1 := Nat.lt_floor_add_one _
  have h5 := h1.trans h3
  have h6 := h4.trans_le h2
  rw [div_mul_eq_mul_div, le_div_iff₀ hu] at h5
  rw [div_mul_eq_mul_div, div_lt_iff₀ hu] at h6
  change |u * ((B : ℝ) / 2^Q) - a * (m : ℝ)⁻¹| ≤ _
  rw [abs_le]
  have hm' : (0:ℝ) < m := by positivity
  constructor <;> field_simp <;> nlinarith [show 0 ≤ u * (m : ℝ) by positivity]


private lemma empirical_err (Q : ℕ) {a u : ℝ} (ha : 0 ≤ a) (hu : 0 < u)
    (s : EmpiricalScore N) :
    |u * ((empiricalInt (scoreNumerator Q a u) s : ℝ) / 2^Q) - a * s.mean| ≤
      N * (u / 2^Q) := by
  unfold empiricalInt EmpiricalScore.mean
  push_cast
  rw [Finset.sum_div, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (g := fun _ => u / 2^Q) ?_).trans ?_)
  · intro i _
    have he := unit_err Q ha hu (Nat.zero_lt_of_lt i.isLt)
    split <;> simp only [mul_one, mul_neg, neg_div] <;> first
      | exact he
      | rw [neg_sub_neg,abs_sub_comm]; exact he

  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast s.le) (by positivity)

lemma quantizedEstimate_err (H : FermionicObjective n) (hlam : 0 < H.lambdaH)
    {ε : ℝ} (hε : 0 < ε) (_hL : 1 ≤ H.lambdaH / ε) (b : Bool)
    (s : Rows12Scores N n) (T : PreloadWord n) :
    |quantizedEstimate H ε b s T.val - scoreEstimate H b s T| ≤ ε/16 := by
  let Q := scoreBits N (H.lambdaH/ε)
  let P := normBits (H.lambdaH/ε)
  unfold quantizedEstimate
  rw [dite_eq_left T.property]
  unfold quantizedSum scoreEstimate
  push_cast
  rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (g := fun _ => N * (H.lambdaH / 2^Q)) (fun j _ =>
      empirical_err Q (scoreWeight_nonneg H b T j) hlam (s T j))).trans ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  have hpow : 8 * (H.lambdaH/ε) ≤ (2 : ℝ) ^ P := by
    refine (Nat.le_ceil _).trans ?_
    have h : ⌈8*(H.lambdaH/ε)⌉₊ ≤ 2 ^ P :=
      (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp le_rfl
    exact_mod_cast h
  rw [← mul_div_assoc, div_le_iff₀ hε] at hpow
  have hn : (N : ℝ) ≤ 2^N := by exact_mod_cast (Nat.lt_two_pow_self (n := N)).le
  change 4 * ((N : ℝ) * (H.lambdaH / 2^(N+4+P))) ≤ ε/16
  rw [pow_add, pow_add]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hpow (by positivity : (0:ℝ) ≤ 2^N),
    mul_le_mul_of_nonneg_right hn hlam.le]


private lemma empiricalMean_le (s : EmpiricalScore N) : |s.mean| ≤ 1 := by
  by_cases h : s.count = 0
  · simp [EmpiricalScore.mean,h]
  have hp : 0 < (s.count : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
  unfold EmpiricalScore.mean
  rw [abs_mul, abs_of_pos (inv_pos.mpr hp)]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_pos.mpr hp).le).trans ?_
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (g := fun _ => (1 : ℝ))
    (by intro i _; split <;> norm_num)) (inv_pos.mpr hp).le).trans ?_
  simp [inv_mul_cancel₀ hp.ne']

lemma normInput_quantizedEstimate (H : FermionicObjective n) (hlam : 0 < H.lambdaH)
    {ε : ℝ} (hε : 0 < ε) (hL : 1 ≤ H.lambdaH / ε) (b : Bool)
    (s : Rows12Scores N n) (T : PreloadWord n) :
    normInput H ε (quantizedEstimate H ε b s) T.val =
      ⌊(quantizedSum H ε b s T : ℝ) / 2^(N+4)⌋ := by
  have ha : |scoreEstimate H b s T| ≤ 4*H.lambdaH := by
    unfold scoreEstimate
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
      (g := fun _ => H.lambdaH) ?_).trans ?_)
    · intro j _
      rw [abs_mul, abs_of_nonneg (scoreWeight_nonneg H b T j)]
      exact (mul_le_of_le_one_right (scoreWeight_nonneg H b T j) (empiricalMean_le _)).trans
        (scoreWeight_le_lambdaH H b T j)
    · simp
  have hclip : |quantizedEstimate H ε b s T.val / H.lambdaH| ≤ 5 := by
    rw [abs_div,abs_of_pos hlam,div_le_iff₀ hlam]
    linarith [(le_div_iff₀ hε).mp hL, quantizedEstimate_err H hlam hε hL b s T,
      abs_sub_abs_le_abs_sub (quantizedEstimate H ε b s T.val) (scoreEstimate H b s T)]
  unfold normInput
  rw [ite_eq_left hclip, quantizedEstimate, dite_eq_left T.property,
    mul_div_cancel_left₀ _ hlam.ne', fpQuantInt, scoreBits, pow_add]
  congr 1
  field_simp

end
end WUP.FermionicPool
