import WUP.PauliTomography.UniformPilotRows
import WUP.PauliTomography.UniformRatCompiler
import WUP.PauliTomography.UniformRatBound

/-! Transition updates from two Bell records. The Pauli labels are input words.
    The numerator is a signed difference, with denominator exactly four times
    the repetition count. No cancellation is performed. -/
namespace WUP.PauliTomography
open WUP.Foundations

def rowTallyExpr (n addr V base : ℕ) : RatExpr :=
  ⟨⟨.mul (.const 2) (dynCount n addr V base), .const V⟩, .const (4*V)⟩

def rowTallySize (n V : ℕ) := 5 + V*(3+25*n)
def rowTallySpan (n addr V base : ℕ) := max (addr+n) (base + V*(2*n))
def rowTallyPeak (V : ℕ) := 4*V+3

variable {n addr V J base bp : ℕ} {P : PauliString n} {mem : ℕ → ℕ}
    {ys : Fin V → Fin n → Qubit × Qubit} {xs : Fin J → Fin n → Qubit × Qubit}

theorem rowTallyExpr_bound (n addr V base : ℕ) :
    let e := rowTallyExpr n addr V base
    e.size ≤ rowTallySize n V ∧ e.span ≤ rowTallySpan n addr V base := by
  intro e
  obtain ⟨hs, ha⟩ := dynCount_bounds n addr V base
  simp only [e, rowTallyExpr, RatExpr.size, IntExpr.size, NatExpr.size, rowTallySize,
    RatExpr.span, IntExpr.span, NatExpr.span, rowTallySpan]
  omega

theorem rowTallyExpr_spec (hl : PauliRow mem addr P) (hV : 0 < V)
    (h : BellRows mem base ys) :
    let e := rowTallyExpr n addr V base
    e.Rep mem (bellTallyRat hV P ys) ∧ e.peak mem ≤ rowTallyPeak V := by
  intro e
  obtain ⟨hv, hv', hp⟩ := dynCount_spec hl h
  refine ⟨⟨?_,rfl⟩,?_⟩
  · simpa only [e, rowTallyExpr, IntExpr.eval, NatExpr.eval, Int.natCast_mul, Nat.cast_ofNat,
      bellTallyRat] using hv
  · simp only [e, rowTallyExpr, RatExpr.peak, IntExpr.peak, NatExpr.peak, NatExpr.eval, rowTallyPeak]
    omega

def rowPassCore (p z : RatExpr) : NatExpr :=
  (p.num.scale z.den).le ((IntExpr.ofNat z.num.natAbs).scale (.mul p.den (.const 2)))

def rowPassExpr (n addr J V bp base : ℕ) : NatExpr :=
  let p := rowTallyExpr n addr J bp
  let z := rowTallyExpr n addr V base
  rowPassCore p z

def rowPassSize (n J V : ℕ) := 4*(rowTallySize n J + rowTallySize n V)+20
def rowPassSpan (n addr J V bp base : ℕ) :=
  max (rowTallySpan n addr J bp) (rowTallySpan n addr V base)
def rowPassPeak (J V : ℕ) := 4 * (rowTallyPeak J * rowTallyPeak V)

theorem rowPassExpr_spec (hl : PauliRow mem addr P) (hJ : 0 < J) (hV : 0 < V)
    (hx : BellRows mem bp xs) (hy : BellRows mem base ys) :
    (rowPassExpr n addr J V bp base).eval mem =
      (((bellTallyRat hJ P xs).mul ⟨1,2,by decide⟩).leCheck (bellTallyRat hV P ys).abs).toNat := by
  have hp := (rowTallyExpr_spec hl hJ hx).1
  have hz := (rowTallyExpr_spec hl hV hy).1
  simp [rowPassExpr, rowPassCore, NatExpr.eval, hp.1, hp.2, hz.1, hz.2, RatPair.mul, RatPair.leCheck,
    RatPair.abs, Bool.toNat]

private theorem rowPassCore_peak {p z : RatExpr} {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hp : p.peak mem ≤ a) (hz : z.peak mem ≤ b) :
    (rowPassCore p z).peak mem ≤ 4 * (a*b) := by
  simp only [RatExpr.peak, IntExpr.peak, max_le_iff] at hp hz
  have h1 := Nat.le_mul_of_pos_left b ha
  have h2 := Nat.le_mul_of_pos_right a hb
  have hpp := (p.num.pos.eval_le_peak mem).trans hp.1.1
  have hpn := (p.num.neg.eval_le_peak mem).trans hp.1.2
  have hpd := (p.den.eval_le_peak mem).trans hp.2
  have hzp := (z.num.pos.eval_le_peak mem).trans hz.1.1
  have hzn := (z.num.neg.eval_le_peak mem).trans hz.1.2
  have hzd := (z.den.eval_le_peak mem).trans hz.2
  have hl := Nat.mul_le_mul hpp hzd
  have hr := Nat.mul_le_mul hpn hzd
  have hab : z.num.natAbs.eval mem ≤ b := by simp only [IntExpr.natAbs, NatExpr.eval]; omega
  have hmul : z.num.natAbs.eval mem * (p.den.eval mem * 2) ≤ 2*(a*b) := by
    rw [← Nat.mul_assoc, Nat.mul_comm _ 2, Nat.mul_comm (z.num.natAbs.eval mem)]
    exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul hpd hab)
  simp only [IntExpr.natAbs, NatExpr.eval] at hab hmul
  simp only [rowPassCore, IntExpr.le, IntExpr.scale, IntExpr.ofNat, IntExpr.natAbs,
    NatExpr.peak, NatExpr.eval, max_le_iff, zero_mul]
  split <;> omega

theorem rowPassExpr_peak (hl : PauliRow mem addr P) (hJ : 0 < J) (hV : 0 < V)
    (hx : BellRows mem bp xs) (hy : BellRows mem base ys) :
    (rowPassExpr n addr J V bp base).peak mem ≤ rowPassPeak J V :=
  rowPassCore_peak (by unfold rowTallyPeak; omega) (by unfold rowTallyPeak; omega)
    (rowTallyExpr_spec hl hJ hx).2 (rowTallyExpr_spec hl hV hy).2

theorem rowPassExpr_bound (n addr J V bp base : ℕ) :
    let e := rowPassExpr n addr J V bp base
    e.size ≤ rowPassSize n J V ∧ e.span ≤ rowPassSpan n addr J V bp base := by
  intro e
  have hp := rowTallyExpr_bound n addr J bp
  have hz := rowTallyExpr_bound n addr V base
  simp only [e, rowPassExpr, rowPassCore, IntExpr.le, IntExpr.scale, IntExpr.ofNat, IntExpr.natAbs,
    rowPassSize, rowPassSpan, RatExpr.size, IntExpr.size, NatExpr.size, RatExpr.span, IntExpr.span,
    NatExpr.span, max_le_iff] at hp hz ⊢
  omega

end WUP.PauliTomography

