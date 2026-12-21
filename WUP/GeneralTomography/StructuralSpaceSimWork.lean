import WUP.GeneralTomography.StructuralSpaceSelectorWork

noncomputable section
namespace WUP.GeneralTomography
open WUP.Foundations WUP.BlockEncoding SynthesisWork

lemma finiteCtrlWork_le (A : ℕ) :
    ∃ D : ℕ, ∀ {p : ℕ} (R:ℝ), 1024 ≤ R → 1 ≤ p → (p:ℝ) ≤ R^A →
    (structuralSKBitOps 2 p:ℝ) ≤ R^D := by
  let H := (skSramOverhead : ℝ) * finiteConstC * ((2 ^ 2 : ℝ) ^ finitePolyDeg)
  refine ⟨⌈H⌉₊ + A*finitePolyDeg, ?_⟩
  intro p R hR hp hpR
  have hR2 : 2 ≤ R := by linarith
  have hh : H ≤ R^⌈H⌉₊ := (Nat.le_ceil _).trans
    ((show (⌈H⌉₊:ℝ) ≤ (2:ℝ)^⌈H⌉₊ by exact_mod_cast (Nat.lt_two_pow_self (n:=⌈H⌉₊)).le).trans
      (by gcongr))
  refine (structuralSKBitOps_poly 2 p hp).trans ?_
  rw [pow_add, pow_mul]
  exact mul_le_mul hh (pow_le_pow_left₀ (Nat.cast_nonneg _) hpR _) (by positivity) (by positivity)

/-- The denominator enters only through its bit length. -/
theorem finiteSimWork_le (A : ℕ) :
    ∃ D : ℕ, ∀ {p m num den r : ℕ} (R:ℝ), 1024 ≤ R → 1 ≤ p → (p:ℝ) ≤ R^A →
      (m:ℝ) ≤ R^A → (r:ℝ) ≤ R^A → (Nat.clog 2 den:ℝ) ≤ R^A →
      0 < den → 0 < r → |(-(num:ℝ)/den)/(r:ℝ)| ≤ 1/2 →
      (prepWork p (taylorPrepWeight m num (den*r)):ℝ) ≤ R^D := by
  obtain ⟨D,hD⟩ := prepWork_le_R_pow (A+A+1)
  refine ⟨D, ?_⟩
  intro p m num den r R hR hp hpR hm hr hd hd0 hr0 hle
  have hR1 : 1 ≤ R := by linarith
  have hZ : 1 ≤ R^A := one_le_pow₀ hR1
  have hZ2 : R^A ≤ R^(A+A) := pow_le_pow_right₀ hR1 (by omega)
  have hlarge : 6*R^(A+A) ≤ R^(A+A+1) := by
    rw [pow_succ, mul_comm]
    gcongr
    linarith
  have hx : |(-(num:ℝ)/den)/(r:ℝ)| = (num:ℝ)/((den*r:ℕ):ℝ) := by
    rw [neg_div, neg_div, abs_neg, abs_of_nonneg (by positivity), div_div, Nat.cast_mul]
  obtain ⟨_,_,_,hlog⟩ := taylorPrepWeight_spec m num (den*r) (by positivity) hx hle
  apply hD _ R hR hp (hpR.trans (pow_le_pow_right₀ hR1 (by omega)))
  · have ht : (2:ℝ)^h7QLen m ≤ 2*((m:ℝ)+2) := by exact_mod_cast h7QLen_pow_le m
    linarith
  · have hcl (k : ℕ) : Nat.clog 2 k ≤ k :=
      (Nat.clog_le_iff_le_pow one_lt_two).mpr (Nat.lt_two_pow_self.le)
    have hdd : Nat.clog 2 (den*r) ≤ Nat.clog 2 den + r := by
      apply (Nat.clog_le_iff_le_pow one_lt_two).mpr
      rw [pow_add]
      exact Nat.mul_le_mul (Nat.le_pow_clog one_lt_two _) Nat.lt_two_pow_self.le
    have hlog' := Nat.cast_le (α:=ℝ) |>.mpr
      (hlog.trans (Nat.add_le_add (le_refl 1) (Nat.mul_le_mul_left m (Nat.add_le_add hdd (hcl m)))))
    push_cast at hlog'
    have hprod : (m:ℝ)*((Nat.clog 2 den:ℝ)+r+m) ≤ R^A*(R^A+R^A+R^A) := by gcongr
    simp only [mul_add, ← pow_add] at hprod
    linarith

end WUP.GeneralTomography
