import WUP.GeneralTomography.StructuralFreshH5Core

noncomputable section
namespace WUP.GeneralTomography
open WUP.Foundations WUP.BlockEncoding
set_option maxHeartbeats 2000000

private lemma fresh_round {M b B : ℕ} (v : Fin M → ℝ)
    (hv : ∀ i, |v i| * 2 ^ b < (2:ℝ)^B) :
    ∃ s : Fin M → Bool, ∃ d : Fin M → ℕ, (∀ i, d i < 2 ^ B) ∧
      ∀ i, |bitPlaneReal b s d i - v i| ≤ 1 / 2 ^ b := by
  let d := fun i => ⌊|v i| * 2 ^ b⌋₊
  have ha (i) : (d i : ℝ) ≤ |v i| * 2 ^ b := Nat.floor_le (by positivity)
  refine ⟨fun i => decide (v i < 0), d, fun i => ?_, fun i => ?_⟩
  · exact_mod_cast (ha i).trans_lt (hv i)
  have hb : |v i| * 2 ^ b < (d i : ℝ) + 1 := Nat.lt_floor_add_one _
  have hc := ha i
  unfold bitPlaneReal
  rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), Real.rpow_natCast, abs_le]
  simp only [decide_eq_true_eq]
  split_ifs with h
  · rw [abs_of_neg h] at hb hc
    constructor <;> field_simp <;> linarith
  · rw [abs_of_nonneg (not_lt.mp h)] at hb hc
    constructor <;> field_simp <;> linarith

private lemma fresh_bits {P : ℕ} {V : ℝ} (hV : 1 ≤ V) (h : V ≤ 2 ^ P) :
    ∃ j : ℕ, j ≤ P + 1 ∧ V < 2 ^ j ∧ (2:ℝ) ^ j ≤ 2 * V := by
  have hex : ∃ j : ℕ, V < 2 ^ j := ⟨P+1, by rw [pow_succ]; linarith⟩
  let j := Nat.find hex
  have hj : V < 2 ^ j := Nat.find_spec hex
  refine ⟨j, Nat.find_min' hex (show V < 2 ^ (P+1) by rw [pow_succ]; linarith), hj, ?_⟩
  have hj0 : j ≠ 0 := by intro h0; rw [h0, pow_zero] at hj; linarith
  have hh : (2:ℝ)^(j-1) ≤ V := not_lt.mp (Nat.find_min hex (show j-1 < j by omega))
  calc
    _ = 2 ^ (j-1) * (2:ℝ) := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ j)]
    _ ≤ _ := by linarith

private lemma fresh_taylor {P r : ℕ} {ξ : ℝ} (_hξ : 0 < ξ)
    (hr : (r:ℝ) ≤ 9 * 2 ^ P * ξ) :
    (r:ℝ) * Real.sqrt (16 * (2:ℝ)^(-((2*(P+8) : ℕ):ℤ))) ≤ ξ / 4 := by
  have he : Real.sqrt (16 * (2:ℝ)^(-((2*(P+8) : ℕ):ℤ))) =
      4 / (2 ^ P * 256) := by
    rw [zpow_neg, zpow_natCast, Nat.mul_comm 2, pow_mul, pow_add]
    refine (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr ?_
    norm_num
    field_simp
    ring
  rw [he]
  field_simp
  linarith

private lemma fresh_synth {P q r m : ℕ} {ξ : ℝ} (hξ : 0 < ξ)
    (hr : (r:ℝ) ≤ 9 * 2 ^ P * ξ) (hq : 2 ^ q ≤ 12 * P) (hm : m ≤ 18 * P) :
    3 * (r : ℝ) * ((m : ℝ) * (2 * (2 : ℝ) ^ q * (2 : ℝ) ^ (-((3*P+18 : ℕ) : ℝ))) +
        2 * ((2 : ℝ) ^ h7QLen m * (2 : ℝ) ^ (-((3*P+18 : ℕ) : ℝ)))) ≤ ξ / 4 := by
  have hP : P < 2 ^ P := Nat.lt_two_pow_self
  have hm' : (m:ℝ) ≤ 18 * 2 ^ P := by exact_mod_cast (show m ≤ 18 * 2 ^ P by omega)
  have hq' : (2:ℝ)^q ≤ 12 * 2 ^ P := by exact_mod_cast (show 2 ^ q ≤ 12 * 2 ^ P by omega)
  have ht : (2:ℝ)^h7QLen m ≤ 40 * 2 ^ P := by
    have := h7QLen_pow_le m
    exact_mod_cast (show 2 ^ h7QLen m ≤ 40 * 2 ^ P by omega)
  rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), Real.rpow_natCast, pow_add,
    Nat.mul_comm 3, pow_mul]
  have hone : (1:ℝ) ≤ 2 ^ P := one_le_pow₀ (by norm_num)
  have ht' := ht.trans (show 40 * 2 ^ P ≤ 40 * (2:ℝ) ^ P * 2 ^ P from
    le_mul_of_one_le_right (by positivity) hone)
  calc
    _ ≤ 3 * (9 * (2:ℝ)^P * ξ) *
        (18 * 2 ^ P * (2 * (12 * 2 ^ P) * ((2 ^ P)^3 * 2 ^ 18)⁻¹) +
          2 * (40 * 2 ^ P * 2 ^ P * ((2 ^ P)^3 * 2 ^ 18)⁻¹)) := by gcongr
    _ ≤ _ := by field_simp; linarith

private lemma fresh_scale {q_M M b j r : ℕ} {u V L : ℝ}
    (hq : 2 ^ q_M ≤ 2 * M) (hu : 0 < u) (hV : 1 ≤ V) (huV : u * (1 + V) ≤ L)
    (hj : (2:ℝ)^j ≤ 2 * V) (hr : 1 ≤ r) (hr' : 8 * (M:ℝ) * L ≤ r) :
    |sharedStaticScale q_M b (b+j) u / (r:ℝ)| ≤ 1 / 2 := by
  have hw : (bitWeightTotal b (b+j):ℝ) / 2 ^ b ≤ 1 + 2 * V := by
    rw [div_le_iff₀ (by positivity)]
    calc
      _ ≤ (2:ℝ)^b + 2 ^ (b+j) := by
        exact_mod_cast (show bitWeightTotal b (b+j) ≤ 2^b + 2^(b+j) from Nat.add_le_add_left (Nat.sub_le _ _) _)
      _ ≤ _ := by rw [pow_add]; nlinarith [mul_le_mul_of_nonneg_left hj (show (0:ℝ) ≤ 2 ^ b by positivity)]
  have hq' : ((2 ^ q_M:ℕ):ℝ) ≤ 2 * M := by exact_mod_cast hq
  rw [abs_of_pos (div_pos (sharedStaticScale_pos _ _ _ hu) (by positivity)),
    div_le_iff₀ (by positivity)]
  unfold sharedStaticScale
  calc
    _ ≤ u / 2 * (2 * (M:ℝ)) * (1 + 2 * V) := by gcongr
    _ = M * (u * (1 + 2 * V)) := by ring
    _ ≤ M * (4 * L) := by apply mul_le_mul_of_nonneg_left _ (by positivity); nlinarith
    _ ≤ _ := by linarith

/-- Finite precision choices for one fresh shot. The signed feedback approximation,
Taylor truncation and gate synthesis share a single variation budget. -/
theorem exists_fresh_precision {M q_M P : ℕ} {u V L ξ : ℝ}
    (hM : 1 ≤ M) (hq : 2 ^ q_M ≤ 2 * M) (hP : 1 ≤ P)
    (hu : 0 < u) (hu1 : u ≤ 1) (hV : 1 ≤ V) (hL : 1 ≤ L)
    (huV : u * (1 + V) ≤ L) (hξ : 0 < ξ) (hξ1 : ξ ≤ 1)
    (hPow : (M:ℝ)*V*L/ξ ≤ (2:ℝ)^P) (v : Fin M → ℝ) (hv : ∀ i, |v i| ≤ V) :
    ∃ p b B q r m : ℕ, ∃ s : Fin M → Bool, ∃ d : Fin M → ℕ,
      1 ≤ p ∧ B + 1 ≤ 2 ^ q ∧ 1 ≤ r ∧ (∀ i, d i < 2 ^ B) ∧
      |sharedStaticScale q_M b B u / (r:ℝ)| ≤ 1 / 2 ∧
      p ≤ 32 * P ∧ B ≤ 4 * P ∧ 2 ^ q ≤ 12 * P ∧ (r:ℝ) ≤ 9*M*L ∧ m ≤ 18 * P ∧
      3 * (r : ℝ) * ((m : ℝ) * (2 * (2 : ℝ) ^ q * (2 : ℝ) ^ (-(p : ℝ))) +
        2 * ((2 : ℝ) ^ h7QLen m * (2 : ℝ) ^ (-(p : ℝ)))) +
      (r : ℝ) * Real.sqrt (16 * (2 : ℝ) ^ (-(m : ℤ))) +
      (u / 2) * ∑ i : Fin M, |bitPlaneReal b s d i - v i| ≤ ξ := by
  have hM' : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hprod := (div_le_iff₀ hξ).mp hPow
  have hML : M * L ≤ (2:ℝ)^P * ξ := by
    refine le_trans ?_ hprod
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hV) (by positivity)
  have hV' : V ≤ (2:ℝ)^P := by
    calc
      _ ≤ (M:ℝ) * V := le_mul_of_one_le_left (by positivity) hM'
      _ ≤ (M:ℝ) * V * L := le_mul_of_one_le_right (by positivity) hL
      _ ≤ _ := hprod.trans (mul_le_of_le_one_right (by positivity) hξ1)
  obtain ⟨j,hj,hj1,hj2⟩ := fresh_bits hV hV'
  let b := P+1
  let B := b+j
  let q := h7QLen B
  let r := ⌈8 * (M:ℝ) * L⌉₊
  have hr0 : 8 * (M:ℝ) * L ≤ r := Nat.le_ceil _
  have hML1 := one_le_mul_of_one_le_of_one_le hM' hL
  have hr : 1 ≤ r := by exact_mod_cast (show (1:ℝ) ≤ r by linarith)
  have hr1 : (r:ℝ) ≤ 9 * M * L := by
    have h : (r:ℝ) < 8 * M * L + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hr2 : (r:ℝ) ≤ 9 * 2 ^ P * ξ := by linarith
  have hB : B ≤ 4 * P := by unfold B b; omega
  have hq' : 2 ^ q ≤ 12 * P := by unfold q; have := h7QLen_pow_le B; omega
  have hm : 2 * (P+8) ≤ 18 * P := by omega
  obtain ⟨s,d,hd,herr⟩ := fresh_round (b:=b) (B:=B) v (fun i => by
    unfold B
    rw [pow_add (2:ℝ) b j, mul_comm (|v i|)]
    exact mul_lt_mul_of_pos_left ((hv i).trans_lt hj1) (by positivity))
  refine ⟨3*P+18,b,B,q,r,2*(P+8),s,d,by omega,(h7QLen_gt B).le,hr,hd,
    fresh_scale hq hu hV huV hj2 hr hr0,by omega,hB,hq',hr1,hm,?_⟩
  have he : (u / 2) * ∑ i : Fin M, |bitPlaneReal b s d i - v i| ≤ ξ / 2 := by
    calc
      _ ≤ (1 / 2:ℝ) * ∑ _ : Fin M, (1 / 2 ^ b:ℝ) :=
        mul_le_mul (by linarith) (Finset.sum_le_sum fun i _ => herr i) (by positivity) (by positivity)
      _ = (1 / 2:ℝ) * (M * (1 / 2 ^ (P+1):ℝ)) := by simp [b]
      _ ≤ _ := by
        have hM2 : (M:ℝ) ≤ M * L := le_mul_of_one_le_right (by positivity) hL
        rw [pow_succ]
        field_simp
        linarith
  exact (add_le_add (add_le_add (fresh_synth hξ hr2 hq' hm) (fresh_taylor hξ hr2)) he).trans
    (by linarith)

end WUP.GeneralTomography


