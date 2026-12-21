import WUP.PauliTomography.UniformPilotRows

/-! # Threshold and square-root circuits for the Pauli pilot -/
namespace WUP.PauliTomography
open WUP.Foundations
namespace UniformPilot

def numerator (V : ℕ) (c : NatExpr) : NatExpr :=
  .sub (.mul (.const 2) c) (.const V)

def scaled (e V : ℕ) (c : NatExpr) : NatExpr :=
  .mul (.const (4^e)) (numerator V c)

def active (e V : ℕ) (c : NatExpr) : NatExpr :=
  .le (.const (8*V)) (scaled e V c)

def magnitude (e V : ℕ) (c : NatExpr) : NatExpr :=
  .sqrt (.div (scaled e V c) (.const V))

def pilotPeak (e V : ℕ) : ℕ := (4^e + 8)*(V+1)

lemma pilotPeak_lt (e V : ℕ) : pilotPeak e V < 2^(2*e+4+(V+1)) := by
  have h : 4^e+8 ≤ 2^(2*e+4) := by
    rw [pow_add, pow_mul]
    have h1 : 1 ≤ 4^e := Nat.one_le_pow _ _ (by decide)
    norm_num; omega
  rw [pow_add]
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ h)
    (Nat.mul_lt_mul_of_pos_left Nat.lt_two_pow_self (by positivity))

lemma threshold_iff (e V : ℕ) (hV : 0 < V) (s : ℤ) :
    8 * V ≤ 4^e * s.toNat ↔ (2 : ℤ) * (4 * V) ≤ s * (2^e * 2^e) := by
  rw [← mul_pow]
  norm_num
  by_cases hs : 0 ≤ s
  · have hh : 8 * V ≤ 4^e * s.toNat ↔ (8 : ℤ) * V ≤ 4^e * s := by
      rw [← Int.ofNat_le, Int.natCast_mul, Int.natCast_mul, Int.toNat_of_nonneg hs]
      norm_num
    rw [hh, mul_comm s]
    ring_nf
  · rw [Int.toNat_of_nonpos (by omega), mul_zero]
    have hneg : s * 4^e ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by omega) (by positivity)
    omega

lemma threshold_correct {n V : ℕ} (e : ℕ) (hV : 0 < V) (P : PauliString n)
    (outs : Fin V → Fin n → Qubit × Qubit) :
    (if 8*V ≤ 4^e * (bellTallyInt P outs).toNat then 1 else 0 : ℕ) =
      (detPilotActive e (bellTallyRat hV P outs)).toNat := by
  simp only [detPilotActive, RatPair.leCheck, RatPair.mul, RatPair.sq, RatPair.ofNat,
    RatPair.ofPow2Neg, bellTallyRat, Int.natCast_mul, Int.natCast_pow,
    Nat.cast_ofNat, one_mul, mul_one]
  simp only [threshold_iff e V hV]
  split <;> rename_i hh <;> simp [hh]

theorem arithmetic_spec {V : ℕ} {mem : ℕ → ℕ} {c : NatExpr} {s : ℤ}
    (e : ℕ) (h : 2*(c.eval mem : ℤ) - (V : ℤ) = s) (hc : c.eval mem ≤ V)
    (hp : c.peak mem ≤ V+3) :
    (numerator V c).eval mem = s.toNat ∧
    (active e V c).eval mem = (if 8*V ≤ 4^e*s.toNat then 1 else 0) ∧
    (magnitude e V c).eval mem = pilotMagNat e V s ∧
    (numerator V c).peak mem ≤ pilotPeak e V ∧
    (active e V c).peak mem ≤ pilotPeak e V ∧
    (magnitude e V c).peak mem ≤ pilotPeak e V := by
  have hn : (numerator V c).eval mem = s.toNat := by
    simp only [numerator, NatExpr.eval]; omega
  have ht : s.toNat ≤ V := by omega
  have h1 : 4^e * s.toNat ≤ 4^e * V := Nat.mul_le_mul_left _ ht
  have h2 := Nat.div_le_self (4^e * s.toNat) V
  have h3 := Nat.sqrt_le_self (4^e * s.toNat / V)
  have hd : 8*(V+1) ≤ pilotPeak e V := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  have hk : 4^e ≤ pilotPeak e V := by
    exact le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_right _ (by omega))
  have hh : 4^e * s.toNat ≤ pilotPeak e V := le_trans h1 (Nat.mul_le_mul
    (Nat.le_add_right _ _) (Nat.le_succ _))
  have hn' : (numerator V c).peak mem ≤ pilotPeak e V := by
    simp only [numerator, NatExpr.peak, NatExpr.eval, max_le_iff]; omega
  refine ⟨hn, ?_, ?_, hn', ?_, ?_⟩
  · simp only [active, scaled, NatExpr.eval, hn]
  · simp only [magnitude, scaled, NatExpr.eval, hn, pilotMagNat]
  · simp only [active, scaled, NatExpr.peak, NatExpr.eval, hn, max_le_iff]
    split <;> omega
  · simp only [magnitude, scaled, NatExpr.peak, NatExpr.eval, hn, max_le_iff]
    omega

end UniformPilot
end WUP.PauliTomography
