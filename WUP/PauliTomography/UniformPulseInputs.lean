import WUP.PauliTomography.StructuralMain1Bridge

/-! Binary arithmetic for deterministic pulse compilation. Bounds refer to the
unreduced numerator and denominator that are actually computed. -/
namespace WUP.PauliTomography
open WUP.Foundations

def PulseFits (w : ℕ) (x : RatPair) : Prop :=
  x.num.natAbs < 2^w ∧ x.den < 2^w

def pulseWidth (x : RatPair) : ℕ :=
  max (Nat.clog 2 (x.num.natAbs+1)) (Nat.clog 2 (x.den+1))

theorem pulseWidth_le {w : ℕ} {x : RatPair} :
    pulseWidth x ≤ w ↔ PulseFits w x := by
  simp only [pulseWidth,max_le_iff,Nat.clog_le_iff_le_pow (by decide : 1 < 2),PulseFits]
  omega

namespace PulseFits
variable {w v : ℕ} {x y : RatPair}

theorem mono (h : PulseFits w x) (hle : w ≤ v) : PulseFits v x :=
  pulseWidth_le.mp ((pulseWidth_le.mpr h).trans hle)

private theorem prod {a b : ℕ} (ha : a < 2^w) (hb : b < 2^v) :
    a*b < 2^(w+v) := by
  rw [pow_add]
  exact (Nat.mul_le_mul_right _ ha.le).trans_lt (Nat.mul_lt_mul_of_pos_left hb (by positivity))

theorem mul (hx : PulseFits w x) (hy : PulseFits v y) : PulseFits (w+v) (x.mul y) := by
  simp only [PulseFits,RatPair.mul,Int.natAbs_mul]
  exact ⟨prod hx.1 hy.1, prod hx.2 hy.2⟩

theorem add (hx : PulseFits w x) (hy : PulseFits v y) : PulseFits (w+v+1) (x.add y) := by
  have h1 := prod hx.1 hy.2
  have h2 := prod hy.1 hx.2
  rw [Nat.add_comm v w] at h2
  have h3 := prod hx.2 hy.2
  simp only [PulseFits,RatPair.add,pow_succ]
  constructor
  · refine lt_of_le_of_lt (Int.natAbs_add_le _ _) ?_
    simp only [Int.natAbs_mul,Int.natAbs_natCast]
    omega
  · omega

theorem divNat (hx : PulseFits w x) {R : ℕ} (hR : 1 ≤ R) :
    PulseFits (w+R) (x.divSafe (RatPair.ofNat R)) := by
  have hp : (0 : ℤ) < R := by omega
  have h : R < 2^R := Nat.lt_two_pow_self
  simp only [PulseFits,RatPair.divSafe,RatPair.ofNat,hp.ne',↓reduceDIte,hp,
    Nat.cast_one,mul_one,Int.natAbs_natCast]
  exact ⟨(hx.mono (Nat.le_add_right w R)).1,prod hx.2 h⟩

theorem signedHalf (b : Qubit) : PulseFits 2 ⟨if b = 0 then 1 else -1, 2, by decide⟩ := by
  unfold PulseFits
  fin_cases b <;> decide

theorem slot {m s : ℕ} {c : Fin s → RatPair} {lam : RatPair}
    (hc : ∀ j, PulseFits w (c j)) (hl : PulseFits w lam)
    (g : QubitVec m) (i : Fin (s+m)) :
    PulseFits (3*w+3) (detSlotCoeffRat c lam g i) := by
  unfold detSlotCoeffRat
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]
    exact (hc j).mono (by omega)
  · rw [Fin.append_right]
    exact (hl.mul (signedHalf _)).mono (by omega)

theorem branch {m : ℕ} {c : Fin m → RatPair} {lam t : RatPair}
    (hc : ∀ j, PulseFits w (c j)) (hl : PulseFits w lam)
    (ht : PulseFits w t) (z : QubitVec m) (i : Fin m) :
    PulseFits (3*w+3) (detBranchCoeffRat c lam z t i) :=
  (ht.mul ((hc i).add (hl.mul (signedHalf _)))).mono (by omega)

end PulseFits
end WUP.PauliTomography

