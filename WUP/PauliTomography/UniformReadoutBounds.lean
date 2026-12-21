import WUP.PauliTomography.UniformReadout

/-! Reached numeric bounds for packed offsets. No assumptions on unaccessed memory. -/
namespace WUP.PauliTomography
open WUP.Foundations WUP.InfoGain

lemma IntExpr.readSum_peak {m p : ℕ} {mem : ℕ → ℕ} (f : Fin m → IntExpr)
    (h : ∀ i, (f i).peak mem ≤ p) :
    (IntExpr.readSum f).peak mem ≤ m*p := by
  induction m with
  | zero => simp [readSum, ofNat, peak, NatExpr.peak]
  | succ m ih =>
    let x := readSum (fun i : Fin m => f i.castSucc)
    let y := f (Fin.last m)
    have hx : x.peak mem ≤ m*p := ih _ (fun i => h _)
    have hy : y.peak mem ≤ p := h _
    change (x.add y).peak mem ≤ _
    have hp := NatExpr.eval_le_peak x.pos mem
    have hn := NatExpr.eval_le_peak x.neg mem
    have hp' := NatExpr.eval_le_peak y.pos mem
    have hn' := NatExpr.eval_le_peak y.neg mem
    rw [Nat.succ_mul]
    simp only [peak, add, NatExpr.peak, NatExpr.eval, max_le_iff] at hx hy ⊢
    omega

lemma cellExpr_peak {mem : ℕ → ℕ} {addr M : ℕ} {b : Bool} {c : Fin M}
    (h : mem addr = b.toNat) (hc : mem (addr+1) = c.val) :
    (cellExpr addr M).peak mem ≤ 2*M := by
  cases b <;> simp [cellExpr, IntExpr.peak, NatExpr.peak, NatExpr.eval,
    h, hc, max_le_iff] <;> omega

lemma readSumExpr_peak {B N M : ℕ} {mem : ℕ → ℕ} {base : ℕ}
    {shots : Fin B → Fin N → Bool × Fin M} (h : ShotRows mem base shots) :
    (readSumExpr base B N M).peak mem ≤ B*(N*(2*M)) := by
  refine IntExpr.readSum_peak _ (fun i => IntExpr.readSum_peak _ (fun j => ?_))
  exact cellExpr_peak (c := (shots i j).2) (h i j).1 (h i j).2

lemma RatExpr.scalarProduct_peak {x y : RatExpr} {a b : ℕ} {mem : ℕ → ℕ}
    (hx : x.peak mem ≤ a) (hy : y.peak mem ≤ b) (ha : 0 < a) (hb : 0 < b) :
    (x.mul y).peak mem ≤ 2*(a*b) := by
  have h1 := Nat.le_mul_of_pos_left b ha
  have h2 := Nat.le_mul_of_pos_right a hb
  simp only [peak, IntExpr.peak, max_le_iff] at hx hy
  have hm := fun i j (hi : i ≤ a) (hj : j ≤ b) => Nat.mul_le_mul hi hj
  have hpp := hm _ _ ((x.num.pos.eval_le_peak mem).trans hx.1.1) ((y.num.pos.eval_le_peak mem).trans hy.1.1)
  have hpn := hm _ _ ((x.num.pos.eval_le_peak mem).trans hx.1.1) ((y.num.neg.eval_le_peak mem).trans hy.1.2)
  have hnp := hm _ _ ((x.num.neg.eval_le_peak mem).trans hx.1.2) ((y.num.pos.eval_le_peak mem).trans hy.1.1)
  have hnn := hm _ _ ((x.num.neg.eval_le_peak mem).trans hx.1.2) ((y.num.neg.eval_le_peak mem).trans hy.1.2)
  have hd := hm _ _ ((x.den.eval_le_peak mem).trans hx.2) ((y.den.eval_le_peak mem).trans hy.2)
  simp only [peak, IntExpr.peak, mul, IntExpr.mul, NatExpr.peak, NatExpr.eval, max_le_iff]
  omega

def readRawBound (u t B M : ℕ) :=
  B*(4^t*(2*M)) + 2^u + B*(4^t*(2*M))*2^u + 2*B*2^t*M

lemma readoutExpr_peak {B t M a : ℕ} (u : ℕ) {d : RatExpr} {mem : ℕ → ℕ} {base : ℕ}
    {shots : Fin B → Fin (4^t) → Bool × Fin M} (h : ShotRows mem base shots)
    (hd : d.peak mem ≤ a) (ha : 0 < a) :
    (readoutExpr d base u t B M).peak mem ≤ 2*(a*readRawBound u t B M) := by
  refine RatExpr.scalarProduct_peak hd ?_ ha (by unfold readRawBound; positivity)
  let x := readSumExpr base B (4^t) M
  have hx : x.peak mem ≤ B*(4^t*(2*M)) := readSumExpr_peak h
  simp only [IntExpr.peak, max_le_iff] at hx
  have hp := Nat.mul_le_mul_right (2^u) ((x.pos.eval_le_peak mem).trans hx.1)
  have hn := Nat.mul_le_mul_right (2^u) ((x.neg.eval_le_peak mem).trans hx.2)
  change RatExpr.peak mem ⟨x.scale (.const (2^u)), .const (2*B*2^t*M)⟩ ≤ _
  simp only [RatExpr.peak, IntExpr.peak, IntExpr.scale, NatExpr.peak, NatExpr.eval, max_le_iff, readRawBound]
  have := Nat.zero_le (2^u)
  omega

def pairReadoutExpr (d : RatExpr) (base u B M : ℕ) :=
  readoutExpr d base u 0 B M

theorem pairReadoutExpr_rep {mem : ℕ → ℕ} {d : RatExpr} {q : RatPair}
    {base u B M : ℕ} {shots : Fin B → Bool × Fin M}
    (hd : d.Rep mem q) (hb : 0 < B) (hm : 0 < M)
    (h : ∀ i, mem (base+2*i.val) = (shots i).1.toNat ∧ mem (base+2*i.val+1) = (shots i).2.val) :
    (pairReadoutExpr d base u B M).Rep mem (pairReadoutStepRat q u B M hb hm shots) := by
  refine readoutExpr_rep hd hb hm (shots := fun i _ => shots i) ?_
  intro i j
  have hj : j.val = 0 := by have := j.isLt; simp at this; omega
  simpa [hj] using h i

end WUP.PauliTomography

