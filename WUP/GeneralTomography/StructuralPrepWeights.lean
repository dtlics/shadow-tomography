import WUP.GeneralTomography.CompiledCircuitInput

/-! Integer input tables for Taylor and Fejér state preparation. All table entries are
computed in natural arithmetic. Normalization is needed only for the proof of correctness. -/

namespace WUP.GeneralTomography
open WUP.Foundations WUP.BlockEncoding
set_option maxHeartbeats 1000000

/-- A common denominator for the squared Taylor amplitudes. -/
def taylorPrepDen (m den : ℕ) := 2 * den ^ m * m.factorial

def taylorPrepTerm (m num den k : ℕ) :=
  num ^ k * den ^ (m-k) * (m.factorial / k.factorial)

def taylorPrepWeight (m num den : ℕ) (v : QubitVec (h7QLen m)) : ℕ :=
  let k := qubitVecToNat v
  if k ≤ m then taylorPrepTerm m num den k
  else if k = m+1 then taylorPrepDen m den -
    ∑ i ∈ Finset.range (m+1), taylorPrepTerm m num den i
  else 0

lemma taylorPrepTerm_spec {x : ℝ} {m num den k : ℕ} (hden : 0 < den)
    (hx : |x| = (num:ℝ) / den) (hk : k ≤ m) :
    (taylorPrepTerm m num den k:ℝ) =
      (taylorPrepDen m den:ℝ) * (|x|^k / (2 * (k.factorial:ℝ))) := by
  have hfac : 0 < (k.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hdiv : ((m.factorial / k.factorial : ℕ):ℝ) * k.factorial = (m.factorial:ℝ) := by
    exact_mod_cast Nat.div_mul_cancel (Nat.factorial_dvd_factorial hk)
  have hp : (den:ℝ)^(m-k) * (den:ℝ)^k = (den:ℝ)^m := by rw [← pow_add, Nat.sub_add_cancel hk]
  unfold taylorPrepTerm taylorPrepDen
  rw [hx, div_pow]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  field_simp
  rw [← hdiv, ← hp]
  ring

private lemma prepLogBound {z b : ℕ} (h : z ≤ 2 ^ b) : Nat.log 2 z ≤ b := by
  exact (Nat.log_mono_right h).trans_eq (Nat.log_pow one_lt_two _)

lemma taylorPrepDen_le (m den : ℕ) :
    taylorPrepDen m den ≤ 2 ^ (1 + m * (Nat.clog 2 den + Nat.clog 2 m)) := by
  unfold taylorPrepDen
  rw [pow_add, pow_one, mul_comm m, pow_mul, pow_add, mul_pow, ← mul_assoc]
  gcongr
  · exact Nat.le_pow_clog one_lt_two den
  · exact (Nat.factorial_le_pow m).trans (Nat.pow_le_pow_left (Nat.le_pow_clog one_lt_two m) m)


theorem taylorPrepWeight_spec {x : ℝ} (m num den : ℕ)
    (hden : 0 < den) (hx : |x| = (num:ℝ)/den) (hle : |x| ≤ 1/2) :
    ∃ Z : ℝ, 0 < Z ∧
      (∀ v, (taylorPrepWeight m num den v : ℝ) = Z * (taylorAmpVec x m v)^2) ∧
      Nat.log 2 (∑ v, taylorPrepWeight m num den v) ≤ 1 + m * (Nat.clog 2 den + Nat.clog 2 m) := by
  let D := taylorPrepDen m den
  have hD : 0 < (D:ℝ) := by
    unfold D taylorPrepDen
    have := Nat.factorial_pos m
    positivity
  let S := ∑ i ∈ Finset.range (m+1), taylorPrepTerm m num den i
  let R := (1 / 2 : ℝ) * ∑ j ∈ Finset.range (m+1), |x|^j / (j.factorial:ℝ)
  have hR : R ≤ 1 := by
    have h1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h2 : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
      rw [sq, ← Real.exp_add]; norm_num
    have h3 := Real.sum_le_exp_of_nonneg (abs_nonneg x) (m+1)
    have h4 := Real.exp_le_exp.mpr hle
    unfold R
    nlinarith [Real.exp_pos (1/2)]
  have hsum : (S:ℝ) = D * R := by
    unfold S R
    rw [Nat.cast_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [taylorPrepTerm_spec hden hx (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
    unfold D
    ring
  have hSD : S ≤ D := by
    have hr := hsum.le.trans (mul_le_of_le_one_right hD.le hR)
    exact_mod_cast hr
  have hw (v) : (taylorPrepWeight m num den v : ℝ) = (D:ℝ) * (taylorAmpVec x m v)^2 := by
    by_cases hk : qubitVecToNat v ≤ m
    · have hk' : qubitVecToNat v < m+2 := by omega
      simp only [taylorPrepWeight, hk, ↓reduceIte, taylorAmpVec, hk', ↓reduceDIte, taylorAmp]
      rw [Real.sq_sqrt (by positivity)]
      exact taylorPrepTerm_spec hden hx hk
    by_cases hk' : qubitVecToNat v = m+1
    · have hlt : qubitVecToNat v < m+2 := by omega
      simp only [taylorPrepWeight, hk', ↓reduceIte, taylorAmpVec, taylorAmp,
        Nat.lt_succ_self, Nat.not_succ_le_self, ↓reduceDIte]
      change ((D-S : ℕ):ℝ) = D * Real.sqrt (1-R)^2
      rw [Real.sq_sqrt (sub_nonneg.mpr hR), Nat.cast_sub hSD, hsum]
      ring
    · have hlt : ¬ qubitVecToNat v < m+2 := by omega
      simp [taylorPrepWeight, hk, hk', taylorAmpVec, hlt]
  refine ⟨D, hD, hw, prepLogBound (le_trans ?_ (taylorPrepDen_le m den))⟩
  have ht : ((∑ v, taylorPrepWeight m num den v : ℕ):ℝ) = D := by
    rw [Nat.cast_sum]
    simp_rw [hw, ← Finset.mul_sum, taylorAmpVec_sq_sum hle, mul_one]
  exact_mod_cast ht.le

/-- Unnormalized count of tuples in the convolution window. -/
def fejerCount (m : ℕ) : ℕ → ℕ → ℕ
  | 0, j => if j = 0 then 1 else 0
  | c+1, j => ∑ k ∈ Finset.range (j+1), if j-k < m then fejerCount m c k else 0

lemma fejerCount_spec {m : ℕ} (hm : 0 < m) (c j : ℕ) :
    (fejerCount m c j:ℝ) = (m:ℝ)^c * fejerConvCoeff m c j := by
  induction c generalizing j with
  | zero => simp [fejerCount, fejerConvCoeff]
  | succ c ih =>
    rw [fejerCount, Nat.cast_sum, fejerConvCoeff, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs
    · rw [ih, pow_succ]
      field_simp
    · simp

lemma fejerCount_le {j D : ℕ} (m c : ℕ) (hj : j < D) :
    fejerCount m c j ≤ D^c := by
  induction c generalizing j with
  | zero => simp [fejerCount]; split <;> omega
  | succ c ih =>
    rw [fejerCount]
    calc _ ≤ ∑ _k ∈ Finset.range (j+1), D^c := by
           refine Finset.sum_le_sum fun k hk => ?_
           rw [Finset.mem_range] at hk
           split_ifs
           · exact ih (by omega)
           · omega
         _ = (j+1)*D^c := by simp
         _ ≤ D^(c+1) := by rw [pow_succ']; exact Nat.mul_le_mul_right _ hj

def fejerPrepWeight (m c q : ℕ) (v : QubitVec q) := fejerCount m c (qubitVecToNat v) ^ 2

theorem fejerPrepWeight_spec {m c q : ℕ} (hm : 0 < m) (hc : 0 < c) (hD : c*m ≤ 2^q) :
    ∃ Z : ℝ, 0 < Z ∧
      (∀ v, (fejerPrepWeight m c q v : ℝ) = Z * (fejerWindowAmpVec m c q v)^2) ∧
      Nat.log 2 (∑ v, fejerPrepWeight m c q v) ≤ q + 2*c*q := by
  let S := ∑ j ∈ Finset.range (2^q), fejerConvCoeff m c j ^ 2
  have hS : 0 < S := lt_of_lt_of_le (by positivity) (fejerConvCoeff_sq_sum_ge hm hc hD)
  refine ⟨((m:ℝ)^c)^2 * S, by positivity, ?_, prepLogBound ?_⟩
  · intro v
    unfold fejerPrepWeight fejerWindowAmpVec
    rw [Nat.cast_pow, fejerCount_spec hm, div_pow, Real.sq_sqrt hS.le]
    rw [mul_pow]
    field_simp
  · have hcard : Fintype.card (QubitVec q) = 2^q := by
      rw [Fintype.card_congr (qubitVecEquivFin q), Fintype.card_fin]
    calc _ ≤ ∑ _v : QubitVec q, ((2^q)^c)^2 := by
           exact Finset.sum_le_sum fun v _ => Nat.pow_le_pow_left (fejerCount_le m c (qubitVecToNat_lt v)) _
         _ = _ := by
           rw [Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul, pow_add, ← pow_mul, ← pow_mul]
           ring
