import WUP.PauliTomography.UniformSchedulePublic

/-! Compositional compilation of natural public parameters into the straight-line
register language. The degree is independent of the parameter values. -/
namespace WUP.PauliTomography.Schedule

set_option maxHeartbeats 1200000

open NatExpr
def Public.read (p : Public) (i : Fin 6) : ℕ :=
  ![p.n, p.M, p.d, p.εExp, p.δExp, p.Λ] i

structure Valid (p : Public) (W : ℕ) : Prop where
  big : 65536 ≤ W
  small : ∀ i, p.read i ≤ W

abbrev Layout := Fin 6 → ℕ

structure Limit (x : NatExpr) (N B : ℕ) : Prop where
  size : x.size ≤ B
  span : x.span ≤ N
  lit : x.literal < 2^B

structure Code (f : Public → ℕ) where
  expr : Layout → ℕ → NatExpr
  deg : ℕ
  pos : 1 ≤ deg
  limit : ∀ {N W} (a : Layout), 65536 ≤ W → (∀ i, a i < N) → Limit (expr a W) N (W^deg)
  ok : ∀ (a : Layout) {p W} (m : ℕ → ℕ), Valid p W → (∀ i, m (a i) = p.read i) →
    (expr a W).eval m = f p

lemma Limit.mono {x : NatExpr} {N A B : ℕ} (h : Limit x N A) (hle : A ≤ B) : Limit x N B :=
  ⟨h.size.trans hle,h.span,h.lit.trans_le (Nat.pow_le_pow_right (by decide) hle)⟩

namespace Code
variable {f g : Public → ℕ}

def arg (i : Fin 6) : Code (fun p => p.read i) where
  expr a _ := .load (a i)
  deg := 1
  pos := le_rfl
  limit := by
    intro N W a h ha
    constructor <;> simp [size,span,literal] <;> first | omega | exact ha _
  ok := fun _ _ _ _ _ h => h i

def val (n : ℕ) : Code (fun _ => n) where
  expr _ _ := .const n
  deg := n+1
  pos := by omega
  limit := by
    intro N W a h ha
    have hn := Nat.lt_two_pow_self (n:=n)
    have hh := Nat.pow_le_pow_left (show 2 ≤ W by omega) n
    have hh' := Nat.pow_le_pow_right (show 0 < W by omega) (show n ≤ n+1 by omega)
    have hle : n ≤ W^(n+1) := by omega
    constructor
    · exact Nat.one_le_pow _ _ (by omega)
    · exact Nat.zero_le _
    · exact Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) hle)
  ok := fun _ _ _ _ _ _ => rfl

private def bin (x : Code f) (y : Code g) (op : NatExpr → NatExpr → NatExpr) (F : ℕ → ℕ → ℕ)
    (hh : ∀ u v, (op u v).size ≤ u.size+v.size+1 ∧
      (op u v).span ≤ max u.span v.span ∧
      (op u v).literal ≤ max u.literal v.literal ∧
      ∀ m, (op u v).eval m = F (u.eval m) (v.eval m)) :
    Code (fun p => F (f p) (g p)) where
  expr a W := op (x.expr a W) (y.expr a W)
  deg := max x.deg y.deg + 1
  pos := by omega
  limit := by
    intro N W a h ha
    have hw : 1 ≤ W := by omega
    have hx := (x.limit a h ha).mono (Nat.pow_le_pow_right hw (le_max_left x.deg y.deg))
    have hy := (y.limit a h ha).mono (Nat.pow_le_pow_right hw (le_max_right x.deg y.deg))
    obtain ⟨hs,hsp,hl,_⟩ := hh (x.expr a W) (y.expr a W)
    have h1 : 1 ≤ W ^ max x.deg y.deg := Nat.one_le_pow _ _ hw
    have h2 := Nat.mul_le_mul_left (W ^ max x.deg y.deg) (show 3 ≤ W by omega)
    constructor
    · rw [pow_succ]; have := hx.size; have := hy.size; omega
    · exact hsp.trans (max_le hx.span hy.span)
    · exact lt_of_le_of_lt hl ((max_lt hx.lit hy.lit).trans_le
        (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right hw (Nat.le_succ _))))
  ok := by
    intro a p W m hv hm
    rw [(hh _ _).2.2.2, x.ok _ _ hv hm, y.ok _ _ hv hm]

def add (x : Code f) (y : Code g) : Code (fun p => f p + g p) :=
  bin x y .add (· + ·) (fun _ _ => ⟨le_rfl,le_rfl,le_rfl,fun _ => rfl⟩)

def sub (x : Code f) (y : Code g) : Code (fun p => f p - g p) :=
  bin x y .sub (· - ·) (fun _ _ => ⟨le_rfl,le_rfl,le_rfl,fun _ => rfl⟩)

def mul (x : Code f) (y : Code g) : Code (fun p => f p * g p) :=
  bin x y .mul (· * ·) (fun _ _ => ⟨le_rfl,le_rfl,le_rfl,fun _ => rfl⟩)

def div (x : Code f) (y : Code g) : Code (fun p => f p / g p) :=
  bin x y .div (· / ·) (fun _ _ => ⟨le_rfl,le_rfl,le_rfl,fun _ => rfl⟩)

def test (x : Code f) (y : Code g) : Code (fun p => if f p ≤ g p then 1 else 0) :=
  bin x y .le (fun u v => if u ≤ v then 1 else 0) (fun _ _ => ⟨le_rfl,le_rfl,le_rfl,fun _ => rfl⟩)

def congr (x : Code f) (h : ∀ p, f p = g p) : Code g where
  expr := x.expr
  deg := x.deg
  pos := x.pos
  limit := x.limit
  ok := fun a _ _ m hv hm => (x.ok a m hv hm).trans (h _)

def mx (x : Code f) (y : Code g) : Code (fun p => max (f p) (g p)) :=
  (x.add (y.sub x)).congr (fun p => by omega)




def lit (n : ℕ) (hn : n ≤ 65536 := by decide) : Code (fun _ => n) where
  expr _ _ := .const n
  deg := 1
  pos := le_rfl
  limit := by
    intro N W a h ha
    rw [pow_one]
    exact ⟨show 1 ≤ W by omega, Nat.zero_le _, (hn.trans h).trans_lt Nat.lt_two_pow_self⟩
  ok := fun _ _ _ _ _ _ => rfl

lemma value_bound (x : Code f) {p : Public} {W : ℕ} (h : Valid p W) :
    f p < 2^(W^(x.deg+x.deg)) := by
  let m := fun i : ℕ => if hi : i < 6 then p.read ⟨i,hi⟩ else 0
  let a : Layout := Fin.val
  have hm : ∀ i, m (a i) = p.read i := fun i => by simp [m, a, i.isLt]
  have hl := x.limit (N := 6) a h.big (fun i => i.isLt)
  have h1 : 1 ≤ W := by have := h.big; omega
  have hw : W ≤ W^x.deg := by simpa using Nat.pow_le_pow_right h1 x.pos
  rw [← x.ok a m h hm, pow_add]
  refine (eval_le_peak _ _).trans_lt ((peak_lt _ (show 0 < W^x.deg by omega) hl.lit ?_).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hl.size)))
  intro i hi
  have hlt := hi.trans_le hl.span
  simp only [m,hlt,↓reduceDIte]
  exact ((h.small _).trans hw).trans_lt Nat.lt_two_pow_self

private lemma scanBound {W K N : ℕ} {x y : NatExpr} (hw : 65536 ≤ W) (hk : W ≤ K)
    (hx : Limit x N K) (hy : y.size ≤ 1 + K*(x.size+5) ∧ y.span ≤ x.span ∧
      y.literal ≤ max x.literal (4^K + 1)) :
    Limit y N (K*K*W) := by
  have hp : 1 ≤ K := by omega
  have hkk := Nat.mul_le_mul_left K hp
  have hbig := Nat.mul_le_mul_left (K*K) (show 8 ≤ W by omega)
  rw [Nat.mul_one] at hkk
  constructor
  · have he := Nat.mul_le_mul_left K hx.size
    have := hy.1
    rw [Nat.mul_add] at this
    omega
  · exact hy.2.1.trans hx.span
  · refine lt_of_le_of_lt hy.2.2 (max_lt ?_ ?_)
    · exact hx.lit.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    · have h4 : 4^K + 1 < 2^(2*K + 2) := by
        rw [pow_add, pow_mul]; norm_num
        have : 0 < 4^K := by positivity
        omega
      exact h4.trans_le (Nat.pow_le_pow_right (by decide) (by omega))

private def scan (x : Code f) (op : NatExpr → ℕ → NatExpr)
    (hop : ∀ e K, (op e K).size ≤ 1 + K*(e.size+5) ∧ (op e K).span ≤ e.span ∧
      (op e K).literal ≤ max e.literal (4^K + 1))
    (hok : ∀ (a : Layout) {p W} (m : ℕ → ℕ), Valid p W → (∀ i, m (a i) = p.read i) →
      (op (x.expr a W) (W^(x.deg+x.deg))).eval m = g p) : Code g where
  expr a W := op (x.expr a W) (W^(x.deg+x.deg))
  deg := (x.deg+x.deg)+(x.deg+x.deg)+1
  pos := by omega
  limit := by
    intro N W a h ha
    have hw : 1 ≤ W := by omega
    have hk : W ≤ W^(x.deg+x.deg) := by
      simpa using Nat.pow_le_pow_right hw (show 1 ≤ x.deg+x.deg from x.pos.trans (Nat.le_add_right _ _))
    rw [pow_succ, pow_add W (x.deg+x.deg)]
    exact scanBound h hk ((x.limit a h ha).mono
      (Nat.pow_le_pow_right hw (Nat.le_add_right _ _))) (hop _ _)
  ok := hok

def clog (x : Code f) (b : ℕ) (hb : 1 < b := by decide) (hu : b ≤ 4 := by decide) :
    Code (fun p => Nat.clog b (f p)) :=
  scan x (logScan b) (logScan_bounds hu) (by
    intro a p W m h hm
    rw [logScan_eval hb, x.ok _ _ h hm, min_eq_right]
    exact Nat.clog_le_of_le_pow ((x.value_bound h).le.trans (Nat.pow_le_pow_left hb _)))

def pow (x : Code f) (b : ℕ) (h : ∀ p W, Valid p W → f p ≤ W^2)
    (hu : b ≤ 4 := by decide) : Code (fun p => b ^ f p) :=
  scan x (powScan b) (powScan_bounds hu) (by
    intro a p W m hv hm
    rw [powScan_eval _ _ ?_, x.ok _ _ hv hm]
    rw [x.ok _ _ hv hm]
    have := x.pos
    have := hv.big
    exact (h _ _ hv).trans (Nat.pow_le_pow_right (by omega) (by omega)))

end Code
end WUP.PauliTomography.Schedule
