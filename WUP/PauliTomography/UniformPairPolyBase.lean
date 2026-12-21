import WUP.Foundations

/-! Closure rules for nonnegative polynomial bounds on paired controller costs. -/
namespace WUP.PauliTomography.UniformPair

def Poly (f : ℕ → ℕ) := ∃ A d : ℕ, ∀ u : ℕ, f u ≤ A*(u+1)^d
namespace Poly
variable {f g : ℕ → ℕ}

theorem id : Poly (fun x => x) := ⟨1,1,by simp⟩
theorem const (a : ℕ) : Poly (fun _ => a) := ⟨a,0,by simp⟩

theorem add (hf : Poly f) (hg : Poly g) : Poly (fun x => f x + g x) := by
  obtain ⟨a,b,h⟩ := hf
  obtain ⟨c,d,k⟩ := hg
  refine ⟨a+c,max b d,fun u => ?_⟩
  rw [add_mul]
  exact Nat.add_le_add ((h u).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by omega) (le_max_left b d))))
    ((k u).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by omega) (le_max_right b d))))

theorem mul (hf : Poly f) (hg : Poly g) : Poly (fun x => f x * g x) := by
  obtain ⟨a,b,h⟩ := hf
  obtain ⟨c,d,k⟩ := hg
  refine ⟨a*c,b+d,fun u => ?_⟩
  rw [pow_add,mul_mul_mul_comm]
  exact Nat.mul_le_mul (h u) (k u)

theorem pow (d : ℕ) (hf : Poly f) : Poly (fun x => f x ^ d) := by
  obtain ⟨a,b,h⟩ := hf
  refine ⟨a^d,b*d,fun u => ?_⟩
  rw [pow_mul,← mul_pow]
  exact Nat.pow_le_pow_left (h u) d

theorem mono (hg : Poly g) (h : ∀ u, f u ≤ g u) : Poly f := by
  obtain ⟨a,d,hg⟩ := hg
  exact ⟨a,d,fun u => (h u).trans (hg u)⟩

theorem max (hf : Poly f) (hg : Poly g) : Poly (fun x => Max.max (f x) (g x)) :=
  (hf.add hg).mono (fun _ => max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _))

theorem comp (hf : Poly f) (hg : Poly g) : Poly (fun x => f (g x)) := by
  obtain ⟨a,d,hf⟩ := hf
  exact ((const a).mul ((hg.add (const 1)).pow d)).mono (fun u => hf (g u))

end Poly

macro "pair_poly" : tactic =>
  `(tactic| repeat' first | assumption | exact Poly.id | apply Poly.const | apply Poly.add | apply Poly.mul | apply Poly.max | apply Poly.pow)

end WUP.PauliTomography.UniformPair

