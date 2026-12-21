import WUP.ADAPTGradients.StructuralL1Oracle
import WUP.ADAPTGradients.StructuralSweepFiniteDraw

/-! The signed normalized Hamiltonian and tied rows can be given as rational
    literals, fixed register programs or products of such inputs. The program
    syntax and its polynomial clock are those of L1Oracle.program_spec. -/
namespace WUP.ADAPTGradients.SweepFinite

inductive Scalar where
  | rat (q : ℚ)
  | prog (r d t : ℕ) (code : L1Oracle.Code (r+3))
  | mul (x y : Scalar)

namespace Scalar

def guardBits (a b : ℚ) : ℕ := Nat.clog 2 (Nat.ceil (|a| + |b| + 3))

def read : Scalar → ℕ → ℚ
  | .rat q, _ => q
  | .prog _ d t c, p => (L1Oracle.signed d t p c : ℚ) / 2^p
  | .mul x y, p =>
    let k := p + guardBits (read x 0) (read y 0)
    read x k * read y k

def Represents (s : Scalar) (x : ℝ) := ∀ p, |(s.read p : ℝ) - x| ≤ 1 / 2^p

lemma rat_spec (q : ℚ) : (rat q).Represents q := by
  intro p
  simp [read]

lemma prog_spec {r d t : ℕ} (c : L1Oracle.Code (r+3)) (x : ℝ)
    (hx : ∀ p, |(L1Oracle.signed d t p c : ℝ) / 2^p - x| ≤ 1 / 2^p) :
    (prog r d t c).Represents x := by
  intro p
  simpa [read] using hx p

lemma mul_spec {s t : Scalar} {x y : ℝ} (hs : s.Represents x) (ht : t.Represents y) :
    (mul s t).Represents (x*y) := by
  intro p
  let g := guardBits (s.read 0) (t.read 0)
  let k := p + g
  have bound : |(s.read 0 : ℝ)| + |(t.read 0 : ℝ)| + 3 ≤ (2:ℝ)^g := by
    have h : |s.read 0| + |t.read 0| + 3 ≤ (2:ℚ)^g :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) (Nat.ceil (|s.read 0| + |t.read 0| + 3)))
    exact_mod_cast h
  have hs0 : |x| ≤ |(s.read 0 : ℝ)| + 1 := by
    have h := hs 0
    rw [pow_zero, div_one, abs_sub_comm] at h
    linarith [abs_sub_abs_le_abs_sub x (s.read 0 : ℝ)]
  have ht0 : |(t.read k : ℝ)| ≤ |(t.read 0 : ℝ)| + 2 := by
    have h := ht 0
    rw [pow_zero, div_one, abs_sub_comm] at h
    have h1 : 1 / (2:ℝ)^k ≤ 1 := div_le_self zero_le_one (one_le_pow₀ one_le_two)
    linarith [abs_sub_abs_le_abs_sub y (t.read 0 : ℝ), ht k,
      abs_sub_abs_le_abs_sub (t.read k : ℝ) y]
  change |((s.read k * t.read k : ℚ) : ℝ) - x*y| ≤ _
  rw [Rat.cast_mul, show (s.read k : ℝ) * t.read k - x * y =
    ((s.read k : ℝ) - x) * t.read k + x * ((t.read k : ℝ) - y) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, mul_comm |x|]
  refine (add_le_add (mul_le_mul_of_nonneg_right (hs k) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right (ht k) (abs_nonneg _))).trans ?_
  rw [← mul_add]
  refine (mul_le_mul_of_nonneg_left (show |(t.read k : ℝ)| + |x| ≤ (2:ℝ)^g by linarith)
    (by positivity : 0 ≤ 1 / (2:ℝ)^k)).trans ?_
  unfold k
  rw [pow_add]
  field_simp
  exact le_rfl

lemma row_spec {T : ℕ} (hT : 0 < T) {s : Fin T → Scalar} {x : Fin T → ℝ}
    (hs : ∀ i, (s i).Represents (x i)) {α : ℝ} (ha : 0 < α) :
    ∑ i, |((s i).read (Trial.termPrecision T (α/2)) : ℝ) - x i| ≤ α/8 := by
  let p := Trial.termPrecision T (α/2)
  have h := (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2)
    (show 0 < 4 * (T:ℝ) / (α/2) by positivity)).mp (Nat.le_ceil _)
  rw [Real.rpow_natCast] at h
  refine (Finset.sum_le_sum (fun i _ => hs i p)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  unfold p Trial.termPrecision
  linarith [(div_le_iff₀ (by positivity : 0 < α/2)).mp h]

end Scalar
end WUP.ADAPTGradients.SweepFinite