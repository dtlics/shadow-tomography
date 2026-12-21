import WUP.FermionicPool.Table3TournamentRecords

/-! # Summing the resource bounds for the executed tournament

The geometric-series estimates follow the private lemmas of Table3Row12Selection.
The new controller leaves room for rounding by multiplying the sampling cap by four.
-/
noncomputable section
namespace WUP.FermionicPool.Tournament
open WUP.Foundations BigOperators

private lemma geom_sum_le_inv_sub' {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ b ∈ Finset.range N, r ^ b ≤ 1 / (1 - r) := by
  have h1r : 0 < 1 - r := by linarith
  have hsum : (1 - r) * ∑ b ∈ Finset.range N, r ^ b = 1 - r ^ N := by
    induction N with
    | zero => simp
    | succ k ih =>
        rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
        ring
  have hrN : 0 ≤ r ^ N := pow_nonneg hr0 N
  rw [le_div_iff₀' h1r]
  linarith

/-- Exact algebraic bound `∑_{b < N} b r^b ≤ 1 / (1 - r)^2` for `0 ≤ r < 1`. -/
private lemma weighted_geom_sum_le' {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ b ∈ Finset.range N, (b : ℝ) * r ^ b ≤ 1 / (1 - r) ^ 2 := by
  have h1r : 0 < 1 - r := by linarith
  have hsum : (1 - r) * ∑ b ∈ Finset.range N, (b : ℝ) * r ^ b =
      (∑ b ∈ Finset.range N, r ^ (b + 1)) - (N : ℝ) * r ^ N := by
    induction N with
    | zero => simp
    | succ k ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, ih]
        push_cast
        rw [pow_succ r k]
        ring
  have hle_geom : (1 - r) * ∑ b ∈ Finset.range N, (b : ℝ) * r ^ b ≤ ∑ b ∈ Finset.range N, r ^ b := by
    rw [hsum]
    have h1 : ∑ b ∈ Finset.range N, r ^ (b + 1) ≤ ∑ b ∈ Finset.range N, r ^ b :=
      Finset.sum_le_sum fun b _ => by
        rw [pow_succ]; nlinarith [pow_nonneg hr0 b]
    have h2 : 0 ≤ (N : ℝ) * r ^ N := mul_nonneg (Nat.cast_nonneg N) (pow_nonneg hr0 N)
    linarith
  have hg := (le_div_iff₀' h1r).mp (geom_sum_le_inv_sub' hr0 hr1 N)
  rw [le_div_iff₀' (pow_pos h1r 2)]
  have hrew : (1 - r) ^ 2 * ∑ b ∈ Finset.range N, (b : ℝ) * r ^ b =
      (1 - r) * ((1 - r) * ∑ b ∈ Finset.range N, (b : ℝ) * r ^ b) := by ring
  rw [hrew]
  exact (mul_le_mul_of_nonneg_left hle_geom h1r.le).trans hg

private lemma tourn_copies_series_le' {n m : ℕ} {δ : ℝ} (_hn1 : 1 ≤ n) (_hm : 1 ≤ m)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∑ b ∈ Finset.range (Nat.clog 2 m),
      13000 * Real.sqrt ((n : ℝ) * (((m + 2 ^ b - 1) / 2 ^ b : ℕ) : ℝ)) *
        ((9 / 10 : ℝ) ^ b / 40) ^ (-2 : ℤ) *
        (Real.log (2 / (δ * (2 : ℝ) ^ (-(b + 9 : ℤ)))) + 1) ≤
      2 * 10 ^ 11 * Real.sqrt ((n : ℝ) * (m : ℝ)) * paperLog (1 / δ) := by
  have hln2 : Real.log 2 ≤ 7 / 10 := log_two_le_seven_tenths
  have hpl_ge1 : 1 ≤ paperLog (1 / δ) := paperLog_ge_one (1 / δ)
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hratio_le : (100 / 81 : ℝ) / Real.sqrt 2 ≤ 9 / 10 := by
    rw [div_le_iff₀ hsq2_pos]
    have hsq : ((100 / 81 : ℝ)) ^ 2 ≤ ((9 / 10 : ℝ) * Real.sqrt 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt zero_le_two]; norm_num
    nlinarith only [hsq, hsq2_pos]
  have hterm : ∀ b ∈ Finset.range (Nat.clog 2 m),
      13000 * Real.sqrt ((n : ℝ) * (((m + 2 ^ b - 1) / 2 ^ b : ℕ) : ℝ)) *
        ((9 / 10 : ℝ) ^ b / 40) ^ (-2 : ℤ) *
        (Real.log (2 / (δ * (2 : ℝ) ^ (-(b + 9 : ℤ)))) + 1) ≤
      10 ^ 9 * Real.sqrt ((n : ℝ) * (m : ℝ)) * paperLog (1 / δ) *
        ((9 / 10 : ℝ) ^ b + (b : ℝ) * (9 / 10 : ℝ) ^ b) := by
    intro b hb
    have hb_lt : b < Nat.clog 2 m := Finset.mem_range.mp hb
    have h2b_lt : 2 ^ b < m := (Nat.lt_clog_iff_pow_lt (by norm_num : 1 < 2)).mp hb_lt
    have hmb_le : (((m + 2 ^ b - 1) / 2 ^ b : ℕ) : ℝ) ≤ 2 * (m : ℝ) / (2 : ℝ) ^ b := by
      have hdiv : ((m + 2 ^ b - 1) / 2 ^ b : ℕ) * 2 ^ b ≤ m + 2 ^ b - 1 := Nat.div_mul_le_self _ _
      have hcast : (((m + 2 ^ b - 1) / 2 ^ b : ℕ) : ℝ) * (2 : ℝ) ^ b ≤ 2 * (m : ℝ) := by
        have hnat : ((m + 2 ^ b - 1) / 2 ^ b) * 2 ^ b ≤ 2 * m := by omega
        exact_mod_cast hnat
      rwa [le_div_iff₀ (pow_pos zero_lt_two b)]
    have hsq_mb : Real.sqrt ((n : ℝ) * (((m + 2 ^ b - 1) / 2 ^ b : ℕ) : ℝ)) ≤
        2 * Real.sqrt ((n : ℝ) * (m : ℝ)) * (1 / Real.sqrt 2) ^ b := by
      have hprod : (n : ℝ) * (((m + 2 ^ b - 1) / 2 ^ b : ℕ) : ℝ) ≤
          2 * ((n : ℝ) * (m : ℝ)) / (2 : ℝ) ^ b := by
        have h := mul_le_mul_of_nonneg_left hmb_le (Nat.cast_nonneg (α := ℝ) n)
        linarith [show (n : ℝ) * (2 * (m : ℝ) / (2 : ℝ) ^ b) = 2 * ((n : ℝ) * (m : ℝ)) / (2 : ℝ) ^ b by ring]
      calc Real.sqrt ((n : ℝ) * (((m + 2 ^ b - 1) / 2 ^ b : ℕ) : ℝ))
          ≤ Real.sqrt (2 * ((n : ℝ) * (m : ℝ)) / (2 : ℝ) ^ b) := Real.sqrt_le_sqrt hprod
        _ = Real.sqrt 2 * Real.sqrt ((n : ℝ) * (m : ℝ)) / Real.sqrt ((2 : ℝ) ^ b) := by
            rw [Real.sqrt_div (by positivity), Real.sqrt_mul zero_le_two]
        _ = Real.sqrt 2 * Real.sqrt ((n : ℝ) * (m : ℝ)) * (1 / Real.sqrt 2) ^ b := by
            have hsq_pow : ∀ k : ℕ, Real.sqrt ((2 : ℝ) ^ k) = (Real.sqrt 2) ^ k := fun k => by
              induction k with
              | zero => simp
              | succ k ih => rw [pow_succ, pow_succ, Real.sqrt_mul (by positivity), ih]
            rw [hsq_pow b, one_div, inv_pow, div_eq_mul_inv]
        _ ≤ 2 * Real.sqrt ((n : ℝ) * (m : ℝ)) * (1 / Real.sqrt 2) ^ b := by
            have hsq2_le2 : Real.sqrt 2 ≤ 2 := by nlinarith only [Real.sq_sqrt zero_le_two, hsq2_pos]
            have hnn : 0 ≤ Real.sqrt ((n : ℝ) * (m : ℝ)) * (1 / Real.sqrt 2) ^ b := by positivity
            nlinarith only [hsq2_le2, hnn]
    have ha_eq : ((9 / 10 : ℝ) ^ b / 40) ^ (-2 : ℤ) = 1600 * (100 / 81 : ℝ) ^ b := by
      rw [_root_.zpow_neg, zpow_ofNat, div_pow, inv_div, ← pow_mul, mul_comm b 2, pow_mul,
        div_eq_mul_inv, ← inv_pow]
      norm_num
    have hpow_le : (1 / Real.sqrt 2) ^ b * (100 / 81 : ℝ) ^ b ≤ (9 / 10 : ℝ) ^ b := by
      rw [← mul_pow]
      have heq : (1 / Real.sqrt 2) * (100 / 81 : ℝ) = (100 / 81 : ℝ) / Real.sqrt 2 := by ring
      rw [heq]
      exact pow_le_pow_left₀ (by positivity) hratio_le b
    have hlog_le : Real.log (2 / (δ * (2 : ℝ) ^ (-(b + 9 : ℤ)))) + 1 ≤
        10 * paperLog (1 / δ) + (b : ℝ) := by
      have hrew : 2 / (δ * (2 : ℝ) ^ (-(b + 9 : ℤ))) = (2 : ℝ) ^ (b + 10) * (1 / δ) := by
        rw [show -(b + 9 : ℤ) = -((b + 9 : ℕ) : ℤ) by push_cast; rfl, _root_.zpow_neg, zpow_natCast]
        have h1 : (2 : ℝ) ^ (b + 10) = 2 * (2 : ℝ) ^ (b + 9) := by rw [pow_succ]; ring
        rw [h1]; field_simp [hδ0.ne']
      rw [hrew, Real.log_mul (by positivity) (by positivity), Real.log_pow]
      have h1 : Real.log (1 / δ) ≤ paperLog (1 / δ) := by
        have := log_le_paperLog_mul_log_two (x := 1 / δ)
        nlinarith only [this, hln2, paperLog_pos (1 / δ)]
      push_cast
      nlinarith only [h1, hln2, hpl_ge1, Nat.cast_nonneg (α := ℝ) b]
    have hlog_le2 : Real.log (2 / (δ * (2 : ℝ) ^ (-(b + 9 : ℤ)))) + 1 ≤
        10 * paperLog (1 / δ) * (1 + (b : ℝ)) := by
      have h1 : (b : ℝ) ≤ 10 * paperLog (1 / δ) * (b : ℝ) := by nlinarith only [hpl_ge1, Nat.cast_nonneg (α := ℝ) b]
      linarith only [hlog_le, h1]
    have hlog_nn : 0 ≤ Real.log (2 / (δ * (2 : ℝ) ^ (-(b + 9 : ℤ)))) + 1 := by
      have hge1 : 1 ≤ 2 / (δ * (2 : ℝ) ^ (-(b + 9 : ℤ))) := by
        rw [one_le_div (by positivity)]
        have hpow : (2 : ℝ) ^ (-(b + 9 : ℤ)) ≤ 1 := by
          rw [show -(b + 9 : ℤ) = -((b + 9 : ℕ) : ℤ) by push_cast; rfl, _root_.zpow_neg, zpow_natCast]
          exact inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
        nlinarith only [hδ0, hδ1, hpow]
      linarith [Real.log_nonneg hge1]
    rw [ha_eq]
    calc 13000 * Real.sqrt ((n : ℝ) * (((m + 2 ^ b - 1) / 2 ^ b : ℕ) : ℝ)) *
            (1600 * (100 / 81 : ℝ) ^ b) * (Real.log (2 / (δ * (2 : ℝ) ^ (-(b + 9 : ℤ)))) + 1)
        ≤ 13000 * (2 * Real.sqrt ((n : ℝ) * (m : ℝ)) * (1 / Real.sqrt 2) ^ b) *
            (1600 * (100 / 81 : ℝ) ^ b) * (10 * paperLog (1 / δ) * (1 + (b : ℝ))) := by
          apply mul_le_mul _ hlog_le2 hlog_nn (by positivity)
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left hsq_mb (by norm_num)
      _ = (416000000 * Real.sqrt ((n : ℝ) * (m : ℝ)) * paperLog (1 / δ) * (1 + (b : ℝ))) *
            ((1 / Real.sqrt 2) ^ b * (100 / 81 : ℝ) ^ b) := by ring
      _ ≤ (416000000 * Real.sqrt ((n : ℝ) * (m : ℝ)) * paperLog (1 / δ) * (1 + (b : ℝ))) *
            (9 / 10 : ℝ) ^ b :=
          mul_le_mul_of_nonneg_left hpow_le (by have := paperLog_pos (1 / δ); positivity)
      _ ≤ 10 ^ 9 * Real.sqrt ((n : ℝ) * (m : ℝ)) * paperLog (1 / δ) *
            ((9 / 10 : ℝ) ^ b + (b : ℝ) * (9 / 10 : ℝ) ^ b) := by
          have hnn : 0 ≤ Real.sqrt ((n : ℝ) * (m : ℝ)) * paperLog (1 / δ) *
              ((9 / 10 : ℝ) ^ b + (b : ℝ) * (9 / 10 : ℝ) ^ b) := by
            have := paperLog_pos (1 / δ); positivity
          linarith only [hnn,
            show (416000000 * Real.sqrt ((n : ℝ) * (m : ℝ)) * paperLog (1 / δ) * (1 + (b : ℝ))) *
                (9 / 10 : ℝ) ^ b =
              416000000 * (Real.sqrt ((n : ℝ) * (m : ℝ)) * paperLog (1 / δ) *
                ((9 / 10 : ℝ) ^ b + (b : ℝ) * (9 / 10 : ℝ) ^ b)) by ring,
            show (10 : ℝ) ^ 9 * Real.sqrt ((n : ℝ) * (m : ℝ)) * paperLog (1 / δ) *
                ((9 / 10 : ℝ) ^ b + (b : ℝ) * (9 / 10 : ℝ) ^ b) =
              1000000000 * (Real.sqrt ((n : ℝ) * (m : ℝ)) * paperLog (1 / δ) *
                ((9 / 10 : ℝ) ^ b + (b : ℝ) * (9 / 10 : ℝ) ^ b)) by ring]
  calc ∑ b ∈ Finset.range (Nat.clog 2 m), _
      ≤ ∑ b ∈ Finset.range (Nat.clog 2 m),
          10 ^ 9 * Real.sqrt ((n : ℝ) * (m : ℝ)) * paperLog (1 / δ) *
            ((9 / 10 : ℝ) ^ b + (b : ℝ) * (9 / 10 : ℝ) ^ b) := Finset.sum_le_sum hterm
    _ = 10 ^ 9 * Real.sqrt ((n : ℝ) * (m : ℝ)) * paperLog (1 / δ) *
          (∑ b ∈ Finset.range (Nat.clog 2 m), (9 / 10 : ℝ) ^ b +
           ∑ b ∈ Finset.range (Nat.clog 2 m), (b : ℝ) * (9 / 10 : ℝ) ^ b) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ 10 ^ 9 * Real.sqrt ((n : ℝ) * (m : ℝ)) * paperLog (1 / δ) * (10 + 100) := by
          apply mul_le_mul_of_nonneg_left _ (by have := paperLog_pos (1 / δ); positivity)
          have h1 := geom_sum_le_inv_sub' (r := (9 / 10 : ℝ)) (by norm_num) (by norm_num) (Nat.clog 2 m)
          have h2 := weighted_geom_sum_le' (r := (9 / 10 : ℝ)) (by norm_num) (by norm_num) (Nat.clog 2 m)
          norm_num at h1 h2
          linarith
    _ ≤ 2 * 10 ^ 11 * Real.sqrt ((n : ℝ) * (m : ℝ)) * paperLog (1 / δ) := by
          have hnn : 0 ≤ Real.sqrt ((n : ℝ) * (m : ℝ)) * paperLog (1 / δ) := by
            have := paperLog_pos (1 / δ); positivity
          linarith only [hnn,
            show 10 ^ 9 * Real.sqrt ((n : ℝ) * (m : ℝ)) * paperLog (1 / δ) * (10 + 100) =
              (110 * 10 ^ 9 : ℝ) * (Real.sqrt ((n : ℝ) * (m : ℝ)) * paperLog (1 / δ)) by ring,
            show 2 * (10 : ℝ) ^ 11 * Real.sqrt ((n : ℝ) * (m : ℝ)) * paperLog (1 / δ) =
              (200 * 10 ^ 9 : ℝ) * (Real.sqrt ((n : ℝ) * (m : ℝ)) * paperLog (1 / δ)) by ring]

variable {n : ℕ} {isOcc : Fin n → Bool}

def sizeCap (m b : ℕ) := (m + 2^b - 1) / 2^b
def factor (b : ℕ) : ℝ := (9/10 : ℝ)^b / 40
def risk (δ : ℝ) (b : ℕ) := δ * (2 : ℝ) ^ (-(b + 9 : ℤ))
def tolerance (ε : ℝ) (b : ℕ) := 2 * factor b * ε

def copyCap (H : FermionicObjective n) (I : Finset (Fin (2*n)))
    (m : ℕ) (ε δ : ℝ) (b : ℕ) :=
  Nat.floor (52000 * Real.sqrt ((n : ℝ) * (sizeCap m b : ℝ)) *
    (factor b) ^ (-2 : ℤ) * (Real.log (2 / risk δ b) + 1) *
    ∑ i ∈ I, (H.commonWeight i / ε) ^ 2)

lemma risk_bounds {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) (b : ℕ) :
    0 < risk δ b ∧ risk δ b < 1 := by
  unfold risk
  refine ⟨by positivity, ?_⟩
  have hpow : (2 : ℝ) ^ (-(b + 9 : ℤ)) ≤ 1 := by
    rw [show -(b + 9 : ℤ) = -((b + 9 : ℕ) : ℤ) by push_cast; rfl, _root_.zpow_neg, zpow_natCast]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
  nlinarith

lemma factor_pos (b : ℕ) : 0 < factor b := by unfold factor; positivity

lemma step_copies (hn : 1 ≤ n) (H : FermionicObjective n) (I : Finset (Fin (2*n)))
    (C : Finset (ExcitationCandidate n isOcc)) {m b : ℕ} (hc : C.card ≤ sizeCap m b)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hδ' : δ < 1) :
    tournamentCopies hn H I C ε (factor b) (risk δ b) ≤ copyCap H I m ε δ b := by
  obtain ⟨hp, hp'⟩ := risk_bounds hδ hδ' b
  have ha := factor_pos b
  have hlog : 0 ≤ Real.log (2 / risk δ b) + 1 :=
    add_nonneg (Real.log_nonneg (by rw [one_le_div hp]; linarith)) zero_le_one
  unfold copyCap
  refine Nat.le_floor ((tournamentCopies_le hn H I C hε ha hp hp').trans ?_)
  gcongr


lemma total_copies (hn : 1 ≤ n) (H : FermionicObjective n) (I : Finset (Fin (2*n)))
    {m : ℕ} (hm : 1 ≤ m) {ε δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    ((∑ b ∈ Finset.range (Nat.clog 2 m), copyCap H I m ε δ b : ℕ) : ℝ) ≤
      8 * 10 ^ 11 * Real.sqrt ((n : ℝ) * m) * paperLog (1/δ) *
        ∑ i ∈ I, (H.commonWeight i / ε)^2 := by
  let F (b : ℕ) := 13000 * Real.sqrt ((n : ℝ) * (sizeCap m b : ℝ)) *
    (factor b) ^ (-2 : ℤ) * (Real.log (2 / risk δ b) + 1)
  let T := ∑ i ∈ I, (H.commonWeight i / ε)^2
  have ht : 0 ≤ T := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb (b : ℕ) : (copyCap H I m ε δ b : ℝ) ≤ F b * (4*T) := by
    obtain ⟨hp, hp'⟩ := risk_bounds hδ hδ' b
    have ha := factor_pos b
    have hlog : 0 ≤ Real.log (2 / risk δ b) + 1 :=
      add_nonneg (Real.log_nonneg (by rw [one_le_div hp]; linarith)) zero_le_one
    unfold copyCap
    refine (Nat.floor_le (mul_nonneg (by positivity) ht)).trans ?_
    unfold F
    exact le_of_eq (by ring)
  have hsum : ∑ b ∈ Finset.range (Nat.clog 2 m), F b ≤
      2 * 10^11 * Real.sqrt ((n : ℝ) * m) * paperLog (1/δ) :=
    tourn_copies_series_le' hn hm hδ hδ'
  rw [Nat.cast_sum]
  refine (Finset.sum_le_sum (fun b _ => hb b)).trans ?_
  rw [← Finset.sum_mul]
  exact (mul_le_mul_of_nonneg_right hsum (by positivity : 0 ≤ 4*T)).trans
    (le_of_eq (by unfold T; ring))

lemma total_risk {δ : ℝ} (hδ : 0 < δ) (r : ℕ) :
    ∑ b ∈ Finset.range r, 97 * risk δ b ≤ δ := by
  have he (b : ℕ) : 97 * risk δ b = (97/512 * δ) * (1/2 : ℝ)^b := by
    unfold risk
    rw [zpow_neg, zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), zpow_natCast, one_div, inv_pow]
    norm_num
    ring
  simp_rw [he]
  rw [← Finset.mul_sum]
  nlinarith [geom_sum_half_le r]

lemma total_loss {ε : ℝ} (hε : 0 < ε) (r : ℕ) :
    ∑ b ∈ Finset.range r, tolerance ε b ≤ ε/2 := by
  have hp : ∑ b ∈ Finset.range r, tolerance ε b =
      (ε / 20) * ∑ b ∈ Finset.range r, (9 / 10 : ℝ) ^ b := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by unfold tolerance factor; ring
  rw [hp]
  have hg := geom_sum_le_inv_sub' (r := (9 / 10 : ℝ)) (by norm_num) (by norm_num) r
  norm_num at hg
  linarith [mul_le_mul_of_nonneg_left hg (div_nonneg hε.le (by norm_num : (0 : ℝ) ≤ 20))]

lemma sizeCap_succ (m b : ℕ) : sizeCap m (b+1) = (sizeCap m b + 1)/2 := by
  have hp : 0 < 2^b := by positivity
  unfold sizeCap
  rw [← Nat.add_div_right _ hp, Nat.div_div_eq_div_mul, pow_succ]
  congr 1; omega


/-- Worst work for the measurements, generation of the per-index estimates,
and the signed-record decision on the surviving set in one round. -/
def workCap (H : FermionicObjective n) (I : Finset (Fin (2*n)))
    (m : ℕ) (ε δ : ℝ) (b : ℕ) :=
  let N := copyCap H I m ε δ b
  let D := Fintype.card H.ι
  let p := Table3Schedule.dyadicPrecisionBits n D N (risk δ b)
  paidWork n D N m p (H.lambdaH / min (factor b * ε) H.lambdaH)

lemma decisionWork_mono {k m : ℕ} (hk : k ≤ m) {P P' : ℕ} (hP : P ≤ P') :
    decisionWork k (decisionWidth k P) ≤ decisionWork m (decisionWidth m P') := by
  have hw : sramWordWidth (decisionWidth k P) ≤ sramWordWidth (decisionWidth m P') :=
    max_le_max le_rfl (by unfold decisionWidth; omega)
  have haddr : sramAddrWidth (3*k) ≤ sramAddrWidth (3*m) :=
    max_le_max le_rfl (Nat.clog_mono_right _ (by omega))
  unfold decisionWork table3ThresholdSortCost preloadCellCost sramMulCost sramAluCost sramMemOpCost
  gcongr

lemma paidWork_mono (n D : ℕ) {N N' K K' p p' : ℕ} (L : ℝ)
    (hN : N ≤ N') (hk : K ≤ K') (hp : p ≤ p') :
    paidWork n D N K p L ≤ paidWork n D N' K' p' L := by
  unfold paidWork
  refine Nat.add_le_add (Nat.add_le_add ?_ ?_) (decisionWork_mono hk ?_)
  · unfold sampleWork realizedShotWorkCap realizedShotBitOpsCap
    gcongr
  · unfold dedicatedRecordCost Dedicated.perCost Dedicated.width ScoreCircuit.dotCost scoreBits
    gcongr
  · unfold dedicatedBits scoreBits
    gcongr

lemma step_work (hn : 1 ≤ n) (H : FermionicObjective n) (I : Finset (Fin (2*n)))
    (C : Finset (ExcitationCandidate n isOcc)) {m b : ℕ} (hm : C.card ≤ m)
    (hc : C.card ≤ sizeCap m b) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hδ' : δ < 1) :
    let N := tournamentCopies hn H I C ε (factor b) (risk δ b)
    let bits := Table3Schedule.dyadicPrecisionBits n (Fintype.card H.ι) N (risk δ b)
    let K := C.toList.length
    paidWork n (Fintype.card H.ι) N K bits (H.lambdaH / min (factor b*ε) H.lambdaH) ≤
      workCap H I m ε δ b := by
  intro N bits K
  have hN := step_copies hn H I C hc hε hδ hδ'
  let D := Fintype.card H.ι
  have hp : bits ≤ Table3Schedule.dyadicPrecisionBits n D (copyCap H I m ε δ b) (risk δ b) := by
    have hpos := (risk_bounds hδ hδ' b).1
    unfold bits Table3Schedule.dyadicPrecisionBits
    refine Nat.add_le_add_right (Nat.clog_mono_right _ (Nat.ceil_mono ?_)) _
    gcongr
  have hk : K ≤ m := by simpa [K] using hm
  exact paidWork_mono n D _ hN hk hp

end WUP.FermionicPool.Tournament
