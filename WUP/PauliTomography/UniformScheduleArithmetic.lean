import WUP.PauliTomography.StructuralMain1AndE4Core
import WUP.PauliTomography.UniformSchedulePublic

/-! Integer reconstruction of the public dyadic parameters. The bounds defining
PairNoCapParams determine the exponents uniquely, independently of the chosen witness. -/
namespace WUP.PauliTomography.Schedule
open WUP.InfoGain WUP.Foundations WUP.FeedbackInfo WUP.WeakMeasurement
set_option maxHeartbeats 1200000

lemma logb_le_iff {m k : ℕ} (hm : 0 < m) :
    Real.logb 2 (m : ℝ) ≤ (k : ℝ) ↔ Nat.clog 2 m ≤ k := by
  rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
  have hlog : Real.logb 2 ((2 : ℝ) ^ k) = (k : ℝ) := by
    rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  constructor
  · intro h
    by_contra! hlt
    have hlt' : (2 : ℝ) ^ k < (m : ℝ) := by exact_mod_cast hlt
    exact (not_lt_of_ge h) (hlog ▸ Real.logb_lt_logb one_lt_two (by positivity) hlt')
  · intro h
    rw [← hlog]
    exact Real.logb_le_logb_of_le one_lt_two hm' (by exact_mod_cast h)

lemma ceil_logb (m : ℕ) :
    Nat.ceil (Real.logb 2 (m : ℝ)) = Nat.clog 2 m := by
  by_cases h : 0 < m
  · exact le_antisymm (Nat.ceil_le.mpr ((logb_le_iff h).mpr le_rfl))
      ((logb_le_iff h).mp (Nat.le_ceil _))
  · simp [Nat.eq_zero_of_not_pos h, Real.logb]

lemma jExp_eq {M d : ℕ} {ε : ℝ} (p : PairNoCapParams M d ε) : jExp M = p.jExp := by
  have hh : ∀ k : ℕ, jExp M ≤ k ↔
      Real.logb 2 (2 * (p.M₀ : ℝ) + 2) ≤ ((4 ^ k : ℕ) : ℝ) := by
    intro k
    unfold jExp
    rw [Nat.clog_le_iff_le_pow (by decide : 1 < 4), ← logb_le_iff (by omega), p.hM₀_eq]
    push_cast
    rfl
  refine le_antisymm ((hh _).mpr (p.hJ_eq ▸ p.hJ_ge)) ?_
  by_contra! h
  have hlt : 4 * (4 ^ jExp M) ≤ p.J := by
    rw [p.hJ_eq, ← pow_succ']
    exact Nat.pow_le_pow_right (by decide) h
  have hr : 4 * ((4 ^ jExp M : ℕ) : ℝ) ≤ p.J := by exact_mod_cast hlt
  linarith only [hr, p.hJ_lt, (hh _).mp le_rfl]

lemma hExp_eq {M d : ℕ} {ε : ℝ} (p : PairNoCapParams M d ε) : hExp d = p.hExp := by
  have hh : ∀ k : ℕ, hExp d ≤ k ↔
      max (16 : ℝ) (Real.logb 2 (1 + (d:ℝ))) ≤ ((4 ^ k : ℕ) : ℝ) := by
    intro k
    unfold hExp
    rw [Nat.clog_le_iff_le_pow (by decide : 1 < 4), max_le_iff, max_le_iff,
      ← logb_le_iff (by omega)]
    push_cast
    exact and_congr (by exact_mod_cast Iff.rfl) Iff.rfl
  exact le_antisymm ((hh _).mpr (p.hH_eq ▸ p.hH_ge))
    (le_of_not_gt fun h => (not_lt_of_ge ((hh _).mp le_rfl)) (p.hH_min _ h))

lemma bins_eq (n : ℕ) :
    bins n = if hn4 : 4 ≤ n then (pauli_countsketch_width_le_two_n hn4).choose_spec.choose else 1 := by
  unfold bins
  split
  · rename_i hn
    let e := (pauli_countsketch_width_le_two_n hn).choose
    obtain ⟨hpow, _, hlo, hhi, _⟩ := (pauli_countsketch_width_le_two_n hn).choose_spec.choose_spec
    rw [hpow] at hlo hhi ⊢
    have hl : n < 8 * 2 ^ e := by
      have hl' : (n : ℝ) < 8 * ((2 ^ e : ℕ) : ℝ) := by linarith only [hlo]
      exact_mod_cast hl'
    have h1 : Nat.clog 2 (n+1) ≤ e+3 := by
      rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2), pow_add]
      change n+1 ≤ 2^e * 8
      omega
    have h2 : ¬ Nat.clog 2 (n+1) ≤ e+2 := by
      rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2), pow_add]
      change ¬ n+1 ≤ 2^e * 4
      change 4 * 2^e ≤ n at hhi
      omega
    rw [show Nat.clog 2 (n+1) - 3 = e by omega]
  · have h : Nat.clog 2 (n+1) ≤ 3 := by
      apply Nat.clog_le_of_le_pow
      norm_num
      omega
    rw [Nat.sub_eq_zero_of_le h, pow_zero]


lemma aExp_eq {M d e : ℕ} (p : PairNoCapParams M d ((2:ℝ) ^ (-(e:ℤ)))) :
    e+2 = p.aExp := by
  have hp : ∀ k : ℕ, (2:ℝ) ^ (-((e+k:ℕ):ℤ)) = (2:ℝ) ^ (-(e:ℤ)) / (2:ℝ) ^ k := by
    intro k
    rw [Nat.cast_add, neg_add, zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),
      _root_.zpow_neg (2:ℝ) (k:ℤ), zpow_natCast, div_eq_mul_inv]
  have hle : p.a ≤ (2:ℝ) ^ (-((e+2:ℕ):ℤ)) := by rw [hp, show (2:ℝ)^2 = 4 by norm_num]; exact p.ha_le
  have hlt : (2:ℝ) ^ (-((e+3:ℕ):ℤ)) < p.a := by rw [hp, show (2:ℝ)^3 = 8 by norm_num]; exact p.ha_ge
  rw [p.ha_eq] at hle hlt
  by_cases h : e + 2 = p.aExp
  · exact h
  rcases lt_or_gt_of_ne h with h | h
  · exact False.elim (hlt.not_ge (zpow_le_zpow_right₀ (by norm_num) (by omega)))
  · exact False.elim (hle.not_gt (zpow_lt_zpow_right₀ (by norm_num) (by omega)))

lemma radius_eq (a : ℕ) : pauliR ((2:ℝ) ^ (-(a:ℤ))) = radius a := by
  unfold pauliR radius
  rw [_root_.zpow_neg, one_div, inv_inv, zpow_natCast]
  have h : Nat.ceil ((2:ℝ)^a) = 2^a := by exact_mod_cast Nat.ceil_natCast (2^a)
  rw [h]

lemma steps_eq (a : ℕ) : pauliS ((2:ℝ) ^ (-(a:ℤ))) = steps a := by
  unfold pauliS steps rotStep
  rw [radius_eq, div_one, Nat.ceil_natCast]

lemma direct_eq (a J : ℕ) :
    max 1 (Nat.ceil (40 * (J : ℝ) / ((2:ℝ)^(-(a:ℤ)))^2)) = direct a J := by
  unfold direct
  rw [_root_.zpow_neg, zpow_natCast, div_eq_mul_inv, inv_pow, inv_inv]
  congr 1
  exact_mod_cast Nat.ceil_natCast (40 * J * (2^a)^2)

lemma shots_eq (a E : ℕ) : pauliV ((2:ℝ) ^ (-(a:ℤ))) E = shots a E := by
  unfold pauliV shots pauliC1
  rw [_root_.zpow_neg, zpow_natCast, div_eq_mul_inv, ← inv_pow, mul_inv, mul_inv, one_div, inv_inv, inv_inv]
  rw [mul_assoc (65536:ℝ), ← sq]
  congr 1
  exact_mod_cast Nat.ceil_natCast (4096 * E * (65536 * (2^a)^2)^2)

end WUP.PauliTomography.Schedule


