import WUP.GeneralTomography.Peeling

/-! Common public size bound for the finite retained sampler at every peeling level. -/
noncomputable section
namespace WUP.GeneralTomography

def finiteAccR (M n S : ℕ) (ε : ℝ) : ℕ :=
  1000 * ⌈max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * S / ε)⌉₊ ^ 45

def finiteAccQD (M k_q j l : ℕ) : ℕ :=
  let K := peelingK M k_q j l
  Nat.clog 2 ((1 + peelingAExp M l) * 2 ^ Nat.clog 2 ⌈64 * Real.sqrt (K : ℝ)⌉₊)

private lemma roundPow2_le {m : ℕ} (hm : 1 ≤ m) : 2 ^ Nat.clog 2 m ≤ 2 * m := by
  by_cases h1 : m = 1
  · subst m; simp
  have hpos : 1 ≤ Nat.clog 2 m := Nat.clog_pos one_lt_two (by omega)
  have hlt : 2 ^ (Nat.clog 2 m - 1) < m :=
    (Nat.lt_clog_iff_pow_lt one_lt_two).mp (by omega)
  have hmul : 2 ^ Nat.clog 2 m = 2 * 2 ^ (Nat.clog 2 m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ, mul_comm]
  omega

/-- The first rounding is on the scale of the square root of K. Its exponent
cost is therefore 15. The two roundings together cost at most a factor four. -/
private lemma finiteAcc_window {b K a : ℕ} (hb : 1 ≤ b) (hK : 1 ≤ K)
    (hKb : K ≤ b ^ 29) (ha : 1 + a ≤ b ^ 29) :
    2 ^ Nat.clog 2 ((1 + a) * 2 ^ Nat.clog 2 ⌈64 * Real.sqrt (K : ℝ)⌉₊) ≤ 256 * b ^ 45 := by
  have hsq : K ≤ (b ^ 15) ^ 2 := by
    rw [← pow_mul]
    exact hKb.trans (Nat.pow_le_pow_right hb (by decide))
  have hroot : Real.sqrt (K : ℝ) ≤ (b : ℝ) ^ 15 :=
    (Real.sqrt_le_iff.mpr ⟨by positivity, by exact_mod_cast hsq⟩)
  let u := ⌈64 * Real.sqrt (K : ℝ)⌉₊
  have hu : 1 ≤ u := Nat.ceil_pos.mpr (by positivity)
  have hub : u ≤ 64 * b ^ 15 := by
    apply Nat.ceil_le.mpr
    push_cast
    exact mul_le_mul_of_nonneg_left hroot (by norm_num)
  have hround := (roundPow2_le hu).trans (Nat.mul_le_mul_left 2 hub)
  have hp : 1 ≤ (1 + a) * 2 ^ Nat.clog 2 u := by rw [Nat.succ_le_iff]; positivity
  calc
    _ ≤ 2 * ((1 + a) * 2 ^ Nat.clog 2 u) := roundPow2_le hp
    _ ≤ 2 * (b ^ 29 * (2 * (64 * b ^ 15))) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul ha hround)
    _ = 256 * b ^ 44 := by ring
    _ ≤ _ := Nat.mul_le_mul_left 256 (Nat.pow_le_pow_right hb (by decide))

/-- A single scale bounds the register dimension, stage and level indices, and
the level's polynomial K without dependence on the measurement transcript. -/
theorem finiteAccScales {M n S k_q : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (hS : 1 ≤ S) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hMeps2 : 2 ≤ (M : ℝ) / ε) (hkq : 1 ≤ k_q) (hkq_le : 2 ^ k_q ≤ max 2 M)
    (j : Fin (peelingLevels ε)) :
    let R := finiteAccR M n S ε
    let l := peelingLevels ε - 1 - j.val
    1000 ≤ R ∧ M ≤ R ∧ 2 ^ finiteAccQD M k_q j.val l ≤ R ∧ j.val + 1 ≤ R ∧
      peelingStages M k_q l + 1 ≤ R ∧ 2 * j.val + 4 ≤ R ∧ peelingK M k_q j.val l ≤ R := by
  intro R l
  let b := ⌈max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * S / ε)⌉₊
  have hb : 1 ≤ b := Nat.ceil_pos.mpr (lt_of_lt_of_le zero_lt_two (le_max_left _ _))
  have hbase : (M : ℝ) / ε ≤ (b : ℝ) := by
    have hnum : M ≤ M * (n + 1) * S :=
      (Nat.le_mul_of_pos_right M (Nat.succ_pos n)).trans (Nat.le_mul_of_pos_right _ hS)
    refine le_trans ?_ ((le_max_right _ _).trans (Nat.le_ceil _))
    exact div_le_div_of_nonneg_right (by exact_mod_cast hnum) hε0.le
  have hpoly := peeling_polyK_bounds hM hε0 hε1 hMeps2 j.isLt hkq (kq_le_peelingAExp hkq_le l)
  have hpow := pow_le_pow_left₀ (by positivity) hbase 29
  have hK : peelingK M k_q j.val l ≤ b ^ 29 := by exact_mod_cast hpoly.1.trans hpow
  have hX : peelingX M l ≤ b ^ 29 := by exact_mod_cast hpoly.2.trans hpow
  have hA : 1 + peelingAExp M l ≤ b ^ 29 := by
    rw [add_comm]
    exact Nat.le_trans (Nat.lt_two_pow_self (n := peelingAExp M l)) hX
  have hD := finiteAcc_window hb (show 1 ≤ peelingK M k_q j.val l by unfold peelingK; exact Nat.one_le_pow _ _ (by decide)) hK hA
  have hlevels : peelingLevels ε ≤ b ^ 29 := by
    have h0 : 0 < peelingLevels ε := lt_of_le_of_lt (Nat.zero_le _) j.isLt
    have hp := peeling_polyK_bounds hM hε0 hε1 hMeps2 h0 hkq
      (kq_le_peelingAExp hkq_le (peelingLevels ε - 1 - 0))
    have hx : peelingX M (peelingLevels ε - 1 - 0) ≤ b ^ 29 := by exact_mod_cast hp.2.trans hpow
    have ha := Nat.lt_two_pow_self (n := peelingAExp M (peelingLevels ε - 1 - 0))
    unfold peelingX at hx
    unfold peelingAExp at hx ha
    omega
  have hst : peelingStages M k_q l ≤ peelingAExp M l + k_q - 1 := Nat.div_le_self _ _
  have hk := kq_le_peelingAExp hkq_le l
  have hm := (peelingX_ge_bounds M l).2.2
  have hb45 : 1 ≤ b ^ 45 := Nat.one_le_pow _ _ hb
  have hb29 : b ^ 29 ≤ b ^ 45 := Nat.pow_le_pow_right hb (by decide)
  have hR : R = 1000 * b ^ 45 := rfl
  have hdim : 2 ^ finiteAccQD M k_q j.val l ≤ 256 * b ^ 45 := hD
  omega

end WUP.GeneralTomography
end

