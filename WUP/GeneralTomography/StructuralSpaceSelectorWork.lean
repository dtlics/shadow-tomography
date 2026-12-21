import WUP.GeneralTomography.StructuralSpaceFiniteSelector

/-! The common dyadic denominator contributes additively to the bit width of
the integer masses. -/
noncomputable section
namespace WUP.GeneralTomography
open WUP.Foundations SynthesisWork

theorem finiteSlotMass_sum {M q_M : ℕ} (weights : Fin M → ℤ) (l f : ℕ)
    (hq : M ≤ 2^q_M)
    (ha : 0 < (1/2:ℝ)*∑ i, (|(weights i:ℝ)/2^f| + |(l:ℝ)/2^f|)) :
    ((∑ x, finiteSlotMass q_M weights l x : ℕ):ℝ) =
      2*((1/2:ℝ)*∑ i, (|(weights i:ℝ)/2^f| + |(l:ℝ)/2^f|))*2^f := by
  let w := fun i => (weights i:ℝ)/2^f
  let lam := (l:ℝ)/2^f
  have h := finiteSlotMass_eq q_M weights l (2^f) (by positivity) w lam
    (by simp [w]) (by simp [lam]) ha
  rw [Nat.cast_sum]
  simp_rw [h]
  rw [← Finset.mul_sum, slotPrepVec_norm_sq hq w lam ha, mul_one, Nat.cast_pow, Nat.cast_ofNat]

private lemma massLog {m f : ℕ} {Z : ℝ} (hz : 1 ≤ Z) (hf : (f:ℝ) ≤ Z)
    (hm : (m:ℝ) ≤ 2*Z*2^f) :
    (Nat.log 2 m:ℝ) ≤ 4*Z := by
  by_cases hm0 : m = 0
  · subst m; simp; linarith
  have hl : Nat.log 2 m ≤ 1 + ⌈Z⌉₊ + f := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    refine (Nat.pow_log_le_self 2 hm0).trans ?_
    rw [pow_add, pow_add, pow_one]
    rw [← Nat.cast_le (α := ℝ)]
    push_cast
    have hZ : Z ≤ (2:ℝ)^⌈Z⌉₊ := (Nat.le_ceil _).trans
      (by exact_mod_cast (Nat.lt_two_pow_self (n := ⌈Z⌉₊)).le)
    exact hm.trans (by gcongr)
  have hcast : (Nat.log 2 m:ℝ) ≤ 1 + (⌈Z⌉₊:ℝ) + f := by exact_mod_cast hl
  linarith [Nat.ceil_lt_add_one (show 0 ≤ Z by linarith)]

private theorem prepWork_bound (A : ℕ) :
    ∃ D : ℕ, ∀ {p q : ℕ} (w : QubitVec q → ℕ) (R:ℝ),
    1024 ≤ R → 1 ≤ p → (p:ℝ) ≤ R^A → (2:ℝ)^q ≤ 2*R^A →
    (Nat.log 2 (∑ x,w x):ℝ) ≤ 4*R^A → (prepWork p w:ℝ) ≤ R^D := by
  let H := (skSramOverhead : ℝ) * finiteConstC * ((2 ^ 2 : ℝ) ^ finitePolyDeg)
  let C := 2*(128*300*(150:ℝ)^2 + H)
  refine ⟨⌈C⌉₊ + (A + A*10), ?_⟩
  intro p q w R hR hp hpR he hl
  let Z := R^A
  have hR2 : 2 ≤ R := by linarith
  have hR1 : 1 ≤ R := by linarith
  have hz : 1 ≤ Z := one_le_pow₀ hR1
  let L := Nat.log 2 (∑ x, w x)
  change (L:ℝ) ≤ 4*Z at hl
  change (2:ℝ)^q ≤ 2*Z at he
  have hc : C ≤ R^⌈C⌉₊ := (Nat.le_ceil _).trans
    ((show (⌈C⌉₊:ℝ) ≤ (2:ℝ)^⌈C⌉₊ by exact_mod_cast (Nat.lt_two_pow_self (n:=⌈C⌉₊)).le).trans
      (by gcongr))
  have hw : ((max (2 * finiteEntryBits 2 p + 16) (L+7) + 16 : ℕ):ℝ) ≤ 150*Z := by
    unfold finiteEntryBits
    push_cast
    change (p:ℝ) ≤ Z at hpR
    rw [← max_add_add_right]
    apply max_le <;> linarith
  have hs : (structuralSKBitOps 2 p:ℝ) ≤ H*Z^10 := by
    have hc0 := finiteConstC_pos
    refine (structuralSKBitOps_poly 2 p hp).trans ?_
    unfold H finitePolyDeg
    gcongr
  have hZ2 : Z^2 ≤ Z^10 := pow_le_pow_right₀ hz (by decide)
  have hcost := prepWork_le p hp w L le_rfl
  refine (Nat.cast_le.mpr hcost).trans ?_
  unfold prepWorkCap
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat]
  calc
    _ ≤ 2*Z * (128*300*(150*Z)^2 + H*Z^10) := by gcongr
    _ ≤ C * (Z * Z^10) := by
      unfold C
      nlinarith [mul_le_mul_of_nonneg_left hZ2 (show 0 ≤ Z by linarith)]
    _ ≤ R^⌈C⌉₊ * (Z * Z^10) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by rw [pow_add, pow_add R A, pow_mul]

theorem prepWork_le_R_pow (A : ℕ) :
    ∃ D : ℕ, ∀ {p q : ℕ} (w : QubitVec q → ℕ) (R:ℝ),
    1024 ≤ R → 1 ≤ p → (p:ℝ) ≤ R^A → (2:ℝ)^q ≤ R^A →
    (Nat.log 2 (∑ x,w x):ℝ) ≤ R^A → (prepWork p w:ℝ) ≤ R^D := by
  obtain ⟨D,h⟩ := prepWork_bound A
  refine ⟨D, ?_⟩
  intro p q w R hR hp hpR he hl
  exact h w R hR hp hpR (by linarith [show (0:ℝ) < 2^q by positivity])
    (by linarith [show (0:ℝ) < 2^q by positivity])

theorem finiteSlotPrepWork_le (A : ℕ) :
    ∃ D : ℕ, ∀ {M q_M p l f : ℕ} (weights : Fin M → ℤ) (R:ℝ),
    1024 ≤ R → 1 ≤ p → (p:ℝ) ≤ R^A → (f:ℝ) ≤ R^A → (2:ℝ)^q_M ≤ R → M ≤ 2^q_M →
    0 < (1/2:ℝ)*∑ i, (|(weights i:ℝ)/2^f| + |(l:ℝ)/2^f|) →
    (1/2:ℝ)*∑ i, (|(weights i:ℝ)/2^f| + |(l:ℝ)/2^f|) ≤ R^A →
    (prepWork p (finiteSlotMass q_M weights l):ℝ) ≤ R^D := by
  obtain ⟨D,h⟩ := prepWork_bound (A+1)
  refine ⟨D, ?_⟩
  intro M q_M p l f weights R hR hp hpR hfR hqR hq ha haR
  have hr : 1 ≤ R := by linarith
  have hz := one_le_pow₀ (n:=A) hr
  have he : R^A ≤ R^(A+1) := pow_le_pow_right₀ hr (by omega)
  refine h _ R hR hp (hpR.trans he) ?_ ?_
  · rw [pow_succ, mul_comm]
    have he' : R ≤ R^(A+1) := by simpa using pow_le_pow_right₀ hr (show 1 ≤ A+1 by omega)
    gcongr
    exact hqR.trans he'
  · refine (massLog hz hfR ?_).trans (by gcongr)
    rw [finiteSlotMass_sum weights l f hq ha]
    gcongr

end WUP.GeneralTomography
end
