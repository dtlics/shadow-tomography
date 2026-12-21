import WUP.ADAPTGradients.StructuralPathFixed
import WUP.ADAPTGradients.StructuralPathCount
import WUP.ADAPTGradients.StructuralL1Oracle
import WUP.ADAPTGradients.StructuralPathArithmetic

/-! Input programs for the three efficiently computable scalars per rotation.
Each program is fixed before precision is selected. The promises concern only
approximation accuracy. Work is computed from the code and its clock. -/
namespace WUP.ADAPTGradients.PathSource
open WUP.Foundations L1Oracle PathCount
set_option maxHeartbeats 1200000


variable {M n w R : ℕ} (t : TermsCore M)

def precision (w M R : ℕ) := 12 + Nat.clog 2 M + Nat.clog 2 R + (w+(w+1)+(w+1))

noncomputable section
variable {a : GradApproxOracleInput 0 0 w} {θ r : Fin M → ℝ} {h : ℝ}

lemma scale_bound (hv : a.Valid) : a.L ≤ (2:ℝ)^(w+(w+1)+(w+1)) := by
  have hT : a.T ≤ (2:ℝ)^(w+1) := by
    unfold GradApproxOracleInput.T ratWordToReal
    rw [num_eq hv.T_num_pos]
    exact (div_le_self (by positivity) (by exact_mod_cast (show 1 ≤ wordToNat a.T_w.den from hv.T_den_pos))).trans
      (by exact_mod_cast (wordToNat_lt a.T_w.num).le)
  have he : a.eps⁻¹ ≤ (2:ℝ)^(w+1) := by
    unfold GradApproxOracleInput.eps ratWordToReal
    rw [num_eq hv.eps_num_pos, inv_div]
    exact (div_le_self (by positivity) (by exact_mod_cast (show 1 ≤ wordToNat a.eps_w.num from num_pos hv.eps_num_pos))).trans
      (by exact_mod_cast (wordToNat_lt a.eps_w.den).le)
  rw [GradApproxOracleInput.L,div_eq_mul_inv,pow_add,pow_add]
  exact mul_le_mul (mul_le_mul hv.lam_le_pow hT hv.T_pos.le (by positivity))
    he (inv_nonneg.mpr hv.eps_pos.le) (by positivity)

lemma precision_spec (hv : a.Valid) (M R : ℕ) :
    let p := precision w M R
    let η := 1/(2:ℝ)^p
    256 * ((max 1 M : ℕ):ℝ) * η ≤ 1 ∧
    (M:ℝ)*(6*η + 120/((2^p:ℕ):ℝ)) + 6/((2^p:ℕ):ℝ) ≤ a.eps/(8*(a.lam*a.T)) ∧
    ((R:ℝ)/((2^p:ℕ):ℝ))*(a.lam*a.T) ≤ a.eps/4 := by
  intro p η
  let z := (2:ℝ) ^ (12 + Nat.clog 2 M + Nat.clog 2 R)
  let l := (2:ℝ) ^ (w+(w+1)+(w+1))
  have hM : ((max 1 M : ℕ):ℝ) ≤ (2:ℝ)^Nat.clog 2 M := by
    exact_mod_cast max_le (Nat.two_pow_pos _) (Nat.le_pow_clog one_lt_two M)
  have hR : (R:ℝ) ≤ (2:ℝ)^Nat.clog 2 R := by exact_mod_cast Nat.le_pow_clog one_lt_two R
  have hzM : 4096*((max 1 M : ℕ):ℝ) ≤ z := by
    unfold z
    rw [pow_add,pow_add]
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))
    rw [show (2:ℝ)^12 = 4096 by norm_num]
    exact mul_le_mul_of_nonneg_left hM (by norm_num : (0:ℝ) ≤ 4096)
  have hzR : 4*(R:ℝ) ≤ z := by
    unfold z
    rw [pow_add,pow_add]
    have h : 1 ≤ (2:ℝ)^Nat.clog 2 M := one_le_pow₀ (by norm_num)
    exact mul_le_mul (by norm_num; linarith) hR (by positivity) (by positivity)
  have hpow : (2:ℝ)^p = z*l := pow_add _ _ _
  have h1 : 1 ≤ l := one_le_pow₀ (by norm_num)
  have h2 : 1 ≤ ((max 1 M : ℕ):ℝ) := by exact_mod_cast le_max_left 1 M
  have h3 : (M:ℝ) ≤ ((max 1 M : ℕ):ℝ) := by exact_mod_cast le_max_right 1 M
  have h4 : (1008*(M:ℝ)+48)*a.L ≤ (2:ℝ)^p := by
    rw [hpow]
    exact mul_le_mul (by linarith) (scale_bound hv) hv.L_pos.le (by positivity)
  have h5 : 4*(R:ℝ)*a.L ≤ (2:ℝ)^p := by
    rw [hpow]
    exact mul_le_mul hzR (scale_bound hv) hv.L_pos.le (by positivity)
  unfold GradApproxOracleInput.L at h4 h5
  have he := hv.eps_pos
  have ht := hv.T_pos
  have hl := hv.lam_pos
  rw [← mul_div_assoc,div_le_iff₀ he] at h4 h5
  unfold η
  push_cast
  refine ⟨?_,?_,?_⟩
  · rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),one_mul,hpow]
    push_cast at hzM h2
    exact le_trans (by linarith) (le_mul_of_one_le_right (by positivity) h1)
  · field_simp
    linarith only [h4]
  · field_simp
    linarith only [h5]

def tables (Q : Fin M → PauliString n) (hv : a.Valid)
    (ht : Represents t θ r (a.T/(R:ℝ))) :
    FinitePathApprox Q θ (a.T/(R:ℝ)) r (1/(2:ℝ)^(precision w M R)) :=
  ⟨fun i => (t.word (precision w M R) i 0:ℝ)/2^(precision w M R),
   fun i => (t.word (precision w M R) i 1:ℝ)/2^(precision w M R),
   fun i => (t.word (precision w M R) i 2:ℝ)/2^(precision w M R),
   by positivity, (precision_spec hv M R).1, ht.cosine _, ht.sine _, ht.radius _⟩

lemma word_bound {p : ℕ} {z : ℤ} {x : ℝ} (hx : |x| ≤ 3)
    (he : |(z:ℝ)/2^p-x| ≤ 1/(2:ℝ)^p) : |z| ≤ 2^(p+2) := by
  have hh := (abs_le.mp he)
  have hp : 0 < (2:ℝ)^p := by positivity
  have hu := (div_le_iff₀ hp).mp (sub_le_iff_le_add.mp hh.2)
  have hl := (le_div_iff₀ hp).mp (le_sub_iff_add_le.mp hh.1)
  have hw : |(z:ℝ)| ≤ (2:ℝ)^(p+2) := by
    rw [abs_le,pow_add]
    have h1 := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := p)
    rw [add_mul,div_mul_cancel₀ _ hp.ne'] at hu
    rw [add_mul,neg_mul,div_mul_cancel₀ _ hp.ne'] at hl
    constructor <;> linarith [mul_le_mul_of_nonneg_right (abs_le.mp hx).1 hp.le,
      mul_le_mul_of_nonneg_right (abs_le.mp hx).2 hp.le]
  exact_mod_cast hw

lemma table_words (Q : Fin M → PauliString n) (hv : a.Valid)
    (ht : Represents t θ r (a.T/(R:ℝ))) (lo : ∀ i, 1 ≤ r i) (hi : ∀ i, r i ≤ Real.exp 1) :
    PathTableWords (tables t Q hv ht) (precision w M R) := by
  intro i
  refine ⟨⟨_,word_bound ((Real.abs_cos_le_one _).trans (by norm_num)) (ht.cosine _ i),rfl⟩,
    ⟨_,word_bound ((Real.abs_sin_le_one _).trans (by norm_num)) (ht.sine _ i),rfl⟩,
    ⟨_,word_bound ?_ (ht.radius _ i),rfl⟩⟩
  rw [abs_of_pos (zero_lt_one.trans_le (lo i))]
  linarith [hi i,Real.exp_one_lt_d9]

end
end WUP.ADAPTGradients.PathSource
