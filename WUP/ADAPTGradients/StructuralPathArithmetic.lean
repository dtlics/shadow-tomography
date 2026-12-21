import WUP.ADAPTGradients.StructuralPathTables

/-! Precision of all normalization products and integer sign thresholds.
Bounds apply also at prefixes of paths with zero probability. -/
namespace WUP.ADAPTGradients
noncomputable section
open WUP.Foundations

set_option maxHeartbeats 900000

def PathFraction (p : ℕ) (x : ℝ) : Prop :=
  ∃ m d : ℕ, 0 < d ∧ m ≤ 2^p ∧ d ≤ 2^p ∧ x = (m:ℝ)/d

namespace PathFraction

variable {p q : ℕ} {x y : ℝ}

lemma mono (hx : PathFraction p x) (h : p ≤ q) : PathFraction q x := by
  obtain ⟨m,d,hd,hm,hd',he⟩ := hx
  have hu := Nat.pow_le_pow_right (by norm_num : 0 < 2) h
  exact ⟨m,d,hd,hm.trans hu,hd'.trans hu,he⟩

lemma abs_of_dyadic (hx : ∃ z : ℤ, |z| ≤ 2^(p+2) ∧ x = (z:ℝ)/(2:ℝ)^p) :
    PathFraction (p+2) |x| := by
  obtain ⟨z,hz,rfl⟩ := hx
  refine ⟨z.natAbs,2^p,Nat.two_pow_pos _,?_,Nat.pow_le_pow_right (by norm_num) (by omega),?_⟩
  · have : (z.natAbs:ℤ) ≤ 2^(p+2) := by rw [Int.natCast_natAbs]; exact hz
    exact_mod_cast this
  · rw [abs_div, abs_of_pos (by positivity : 0 < (2:ℝ)^p)]
    push_cast
    simp

lemma mul (hx : PathFraction p x) (hy : PathFraction q y) : PathFraction (p+q) (x*y) := by
  obtain ⟨m,d,hd,hm,hd',rfl⟩ := hx
  obtain ⟨n,e,he,hn,he',rfl⟩ := hy
  rw [PathFraction,pow_add]
  refine ⟨m*n,d*e,by positivity,Nat.mul_le_mul hm hn,Nat.mul_le_mul hd' he',?_⟩
  push_cast
  ring

lemma inv (hx : PathFraction p x) (h : 0 < x) : PathFraction p x⁻¹ := by
  obtain ⟨m,d,hd,hm,hd',rfl⟩ := hx
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun hh => by simp [hh] at h
  exact ⟨d,m,hm0,hd',hm,inv_div _ _⟩

lemma add (hx : PathFraction p x) (hy : PathFraction q y) : PathFraction (p+q+1) (x+y) := by
  obtain ⟨m,d,hd,hm,hd',rfl⟩ := hx
  obtain ⟨n,e,he,hn,he',rfl⟩ := hy
  rw [PathFraction,pow_succ,pow_add]
  refine ⟨m*e+n*d,d*e,by positivity,?_,?_,?_⟩
  · have h1 := Nat.mul_le_mul hm he'
    have h2 := Nat.mul_le_mul hd' hn
    rw [Nat.mul_comm d] at h2
    omega
  · have := Nat.mul_le_mul hd' he'
    omega
  · push_cast
    field_simp

lemma posPart (hx : PathFraction p |x|) : PathFraction p (max 0 x) := by
  rcases le_total 0 x with h|h
  · rwa [max_eq_right h, ← abs_of_nonneg h]
  · rw [max_eq_left h]
    exact ⟨0,1,by decide,Nat.zero_le _,Nat.two_pow_pos _,by simp⟩

lemma floor_ratio (m d : ℕ) (hd : 0 < d) : Nat.floor ((m:ℝ)/d) = m/d := by
  have h : 0 < (d:ℝ) := by positivity
  apply Nat.floor_eq_iff (by positivity : 0 ≤ (m:ℝ)/d) |>.mpr
  rw [le_div_iff₀ h, div_lt_iff₀ h]
  constructor
  · exact_mod_cast Nat.div_mul_le_self m d
  · exact_mod_cast (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self (m/d))

lemma threshold (hx : PathFraction p x) (b : ℕ) :
    ∃ m d : ℕ, 0 < d ∧ m ≤ 2^p ∧ d ≤ 2^p ∧ x = (m:ℝ)/d ∧
      Nat.floor (x*((2^b:ℕ):ℝ)) = (m*2^b)/d := by
  obtain ⟨m,d,hd,hm,hd',rfl⟩ := hx
  refine ⟨m,d,hd,hm,hd',rfl,?_⟩
  rw [div_mul_eq_mul_div, ← Nat.cast_mul]
  exact floor_ratio _ _ hd

end PathFraction

section Weights
variable {n M p : ℕ} {Q : Fin M → PauliString n} {θ : Fin M → ℝ} {h : ℝ}
    {r : Fin M → ℝ} {δ_a : ℝ} (ap : FinitePathApprox Q θ h r δ_a)
    (hr_lo : ∀ i : Fin M, 1 ≤ r i) (hr_hi : ∀ i : Fin M, r i ≤ Real.exp 1)

def PathTableWords (p : ℕ) :=
  let finite := fun x : ℝ => ∃ z : ℤ, |z| ≤ 2^(p+2) ∧ x = (z:ℝ)/(2:ℝ)^p
  ∀ i, finite (ap.c_hat i) ∧ finite (ap.s_hat i) ∧ finite (ap.r_hat i)

include hr_lo hr_hi in
lemma pathFactors (hw : PathTableWords ap p) (i : Fin M) :
    PathFraction (4*p+9) (finitePathPHat ap i) ∧
    PathFraction (4*p+9) (finitePathPHat ap i / ap.r_hat i) ∧
    ∀ d : Fin 4, PathFraction (6*p+13)
      (finitePathWeights4 ap i d / (∑ j : Fin 4, finitePathWeights4 ap i j)) := by
  obtain ⟨hc,hs,hr⟩ := hw i
  have h₁ := PathFraction.abs_of_dyadic hc
  have h₂ := (PathFraction.abs_of_dyadic hr).mul (PathFraction.abs_of_dyadic hs)
  rw [← abs_mul] at h₂
  have h₃ : PathFraction (3*p+7) (finitePathPHat ap i) := (h₁.add h₂).mono (by omega)
  have hmax := finitePathApprox_bounds ap hr_lo hr_hi i
  have h₄ : 0 < ap.r_hat i := by linarith [hmax.2.1]
  have h₅ : 0 < finitePathPHat ap i := by linarith [hmax.2.2.2.2.2.1]
  have h₆ := PathFraction.abs_of_dyadic hr
  rw [abs_of_pos h₄] at h₆
  refine ⟨h₃.mono (by omega), ?_, ?_⟩
  · rw [div_eq_mul_inv]
    exact (h₃.mul (h₆.inv h₄)).mono (by omega)
  · intro d
    have hwt : PathFraction (2*p+4) (finitePathWeights4 ap i d) := by
      fin_cases d
      · exact h₁.posPart.mono (by omega)
      · exact (PathFraction.posPart (p := p+2) (x := -(ap.c_hat i)) (by rw [abs_neg]; exact h₁)).mono (by omega)
      · exact h₂.posPart.mono (by omega)
      · exact (PathFraction.posPart (p := (p+2)+(p+2)) (x := -(ap.r_hat i * ap.s_hat i))
          (by rw [abs_neg]; exact h₂)).mono (by omega)
    rw [finitePathWeights4_sum, div_eq_mul_inv]
    exact (hwt.mul (h₃.inv h₅)).mono (by omega)

include hr_lo hr_hi in
lemma pathWeightBound (hw : PathTableWords ap p) (b : ℕ) (j : Fin M) (k : ℕ)
    (hk : j.val + 1 + k ≤ M) (a : Fin k → Fin 4) :
    PathFraction (k*(4*p+9)) (finitePathEval4 ap hr_lo hr_hi b j k hk a).weight := by
  induction k with
  | zero =>
    exact ⟨1,1,by decide,by simp,by simp,by simp [finitePathEval4]⟩
  | succ k ih =>
    let i : Fin M := ⟨j.val+1+k, by omega⟩
    have hw' := ih (by omega) (fun x => a ⟨x.val,by omega⟩)
    obtain ⟨hc,hs,_⟩ := pathFactors ap hr_lo hr_hi hw i
    rw [Nat.succ_mul, finitePathEval4, finitePathStep4]
    split
    · exact hw'.mono (Nat.le_add_right _ _)
    · generalize a ⟨k,by omega⟩ = d
      fin_cases d
      · exact hw'.mul hc
      · exact hw'.mul hc
      · exact hw'.mul hs
      · exact hw'.mul hs

lemma pathSignFraction {x : ℝ} (hx : PathFraction p x) :
    PathFraction (p+3) ((1+x/3)/2) := by
  obtain ⟨m,d,hd,hm,hd',rfl⟩ := hx
  refine ⟨3*d+m,6*d,by omega,?_,?_,?_⟩
  · rw [pow_add]; omega
  · rw [pow_add]; omega
  · push_cast
    field_simp
    ring

def PathThreshold (q b : ℕ) (x : ℝ) : Prop :=
  ∃ m d : ℕ, 0 < d ∧ m ≤ 2^q ∧ d ≤ 2^q ∧ x = (m:ℝ)/d ∧
    Nat.floor (x*((2^b:ℕ):ℝ)) = (m*2^b)/d

def PathArithmetic (p b : ℕ) : Prop :=
  (∀ i d, PathThreshold (6*p+13) b
    (finitePathWeights4 ap i d / ∑ j : Fin 4, finitePathWeights4 ap i j)) ∧
  ∀ (j : Fin M) (k : ℕ) (hk : j.val + 1 + k ≤ M) (a : Fin k → Fin 4),
    let w := (finitePathEval4 ap hr_lo hr_hi b j k hk a).weight
    PathFraction (k*(4*p+9)) w ∧ PathThreshold (k*(4*p+9)+3) b ((1+w/3)/2)

theorem pathArithmetic (hw : PathTableWords ap p) (b : ℕ) :
    PathArithmetic ap hr_lo hr_hi p b := by
  refine ⟨fun i d => ((pathFactors ap hr_lo hr_hi hw i).2.2 d).threshold b, ?_⟩
  intro j k hk a
  have hg := pathWeightBound ap hr_lo hr_hi hw b j k hk a
  exact ⟨hg,(pathSignFraction hg).threshold b⟩

end Weights
end
end WUP.ADAPTGradients
