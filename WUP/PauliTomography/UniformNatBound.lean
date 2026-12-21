import WUP.PauliTomography.UniformNatExpr

namespace WUP.PauliTomography.NatExpr

private lemma bin_lt {b a c p q u v : ℕ} (hb : 0 < b)
    (hp : p < 2^(b*a)) (hq : q < 2^(b*c)) (hu : u ≤ p) (hv : v ≤ q) :
    max (max p q) (max (u+v+1) (u*v)) < 2^(b*(a+c+1)) := by
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_add, pow_add, pow_add]
  have hz : 1 < 2^b := Nat.one_lt_pow (by omega) (by decide)
  have hprod := Nat.mul_le_mul (show p+1 ≤ 2^(b*a) by omega) (show q+1 ≤ 2^(b*c) by omega)
  have ht : (p+1)*(q+1) < 2^(b*a) * 2^(b*c) * 2^b :=
    lt_of_le_of_lt hprod (lt_mul_of_one_lt_right (by positivity) hz)
  have h := Nat.mul_le_mul hu hv
  rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at ht
  omega

private lemma stretch {p b a c : ℕ} (h : p < 2^(b*a)) (hac : a ≤ c) :
    p < 2^(b*c) := h.trans_le (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hac))

theorem peak_lt {mem : ℕ → ℕ} {b : ℕ} (e : NatExpr) (hb : 0 < b)
    (hl : e.literal < 2^b) (hm : ∀ i < e.span, mem i < 2^b) :
    e.peak mem < 2^(b*e.size) := by
  induction e with
  | const n => simpa [peak, size, literal] using hl
  | load i => simpa [peak, size] using hm i (by simp [span])
  | sqrt x ih =>
    have hx := ih hl hm
    have h := (Nat.sqrt_le_self (eval mem x)).trans (eval_le_peak x mem)
    simp only [peak, size, eval]
    exact lt_of_le_of_lt (max_le le_rfl h) (stretch hx (by omega))
  | mux c t e ic it ie =>
    simp only [literal, span, max_lt_iff] at hl hm
    have hc := ic hl.1.1 (fun i hi => hm i (by omega))
    have ht := it hl.1.2 (fun i hi => hm i (by omega))
    have he := ie hl.2 (fun i hi => hm i (by omega))
    simp only [peak, size, eval, max_lt_iff]
    refine ⟨⟨⟨stretch hc (by omega), stretch ht (by omega)⟩, stretch he (by omega)⟩, ?_⟩
    split
    · exact (eval_le_peak t mem).trans_lt (stretch ht (by omega))
    · exact (eval_le_peak e mem).trans_lt (stretch he (by omega))
  | add x y ix iy | mul x y ix iy | sub x y ix iy | le x y ix iy
  | eq x y ix iy | div x y ix iy =>
    simp only [literal, span, max_lt_iff] at hl hm
    have hx := ix hl.1 (fun i hi => hm i (by omega))
    have hy := iy hl.2 (fun i hi => hm i (by omega))
    have h := bin_lt hb hx hy (eval_le_peak x mem) (eval_le_peak y mem)
    have hd := Nat.div_le_self (eval mem x) (eval mem y)
    simp only [peak, size, eval]
    first | omega | split <;> omega

end WUP.PauliTomography.NatExpr
