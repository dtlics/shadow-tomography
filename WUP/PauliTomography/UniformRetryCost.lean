import WUP.PauliTomography.UniformVoteLoop
import WUP.PauliTomography.UniformVoteRoute

/-! # Size of the retry controller along a single execution -/
namespace WUP.PauliTomography.UniformRetry
open WUP.Foundations

/-- A level with four quarters can call its predecessor twice per quarter.
Count both the calls and up to four activity and four restriction tests.
No unfolding of the outcomes of a measurement is charged as a runtime loop. -/
def treeCalls : ℕ → ℕ
  | 0 => 1
  | r+1 => 8 * treeCalls r + 8

lemma treeCalls_bound (r : ℕ) : treeCalls r + 2 ≤ 3 * (2^r)^3 := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [treeCalls,pow_succ 2 r,mul_pow]
    omega

lemma child_bounds {idx r R E : ℕ} (hi : idx + 4^(r+1) ≤ (2^R)^2)
    (hr : r+1 ≤ R) (he : E ≤ 2^R) :
    (∀ q : Fin 4, idx + q.val * 4^r + 4^r ≤ (2^R)^2) ∧
    (∀ q : Fin 4, (if q.val = 3 then E else 2^(r+1)) ≤ 2^R) := by
  constructor
  · rw [pow_succ] at hi
    intro q
    have := Nat.mul_le_mul_right (4^r) (show q.val ≤ 3 by omega)
    omega
  · intro q
    split
    · exact he
    · exact Nat.pow_le_pow_right (by decide) hr

/-- Work, program size and an allowance for the input words and register file.
The largest packet consists of three rows, with four cells for a binary merge. -/
def gatePrice (m : ℕ) :=
  let N := 3*m+4
  let W := routeWidth m N
  7*routeRegs m + routeRegs m * (40 * (N + W + 2)^2) +
    (N + routeRegs m + 1) * W

theorem gate_price {m p : ℕ} (hp : m ≤ p) {e : NatExpr} (hs : e.size ≤ gateBudget m) :
    NatExpr.syntaxNodes (gate m e) + sramWorstBitOps (gate m e) +
      (2*m + gateBudget m + 1)*branchWidth m ≤ gatePrice p := by
  have hn := (e.compile_resources (gateBudget m) (2*m) (branchWidth m) 0).2.2
  have ha : sramAddrWidth (2*m) ≤ 3*p + 4 := by
    have : Nat.clog 2 (2*m) ≤ 2*m := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
    unfold sramAddrWidth
    omega
  have hr : gateBudget m ≤ routeRegs p := by
    have : gateBudget m ≤ gateBudget p := by unfold gateBudget; gcongr
    unfold routeRegs
    omega
  have hw : branchWidth m ≤ routeWidth p (3*p+4) := by
    have := Nat.mul_le_mul hp (Nat.add_le_add_right hp 1)
    unfold branchWidth routeWidth
    omega
  unfold gatePrice
  dsimp only
  refine Nat.add_le_add (Nat.add_le_add (hn.trans (Nat.mul_le_mul_left _ (hs.trans hr)))
    ((gate_cost hs).2.trans ?_)) ?_
  · gcongr; omega
  · gcongr; omega

theorem route_price {m p N : ℕ} (hp : m ≤ p) (hN : N ≤ 3*p+4)
    {e : NatExpr} (hs : e.size ≤ routeRegs m) :
    NatExpr.syntaxNodes (routeMachine m N e) + sramWorstBitOps (routeMachine m N e) +
      (N + routeRegs m + 1)*routeWidth m N ≤ gatePrice p := by
  have hr : routeRegs m ≤ routeRegs p := by unfold routeRegs gateBudget; gcongr
  have hw : routeWidth m N ≤ routeWidth p (3*p+4) := by unfold routeWidth; gcongr
  obtain ⟨_,hc,hb⟩ := routeMachine_cost hs N
  unfold gatePrice
  dsimp only
  refine Nat.add_le_add (Nat.add_le_add (hc.trans ?_) (hb.trans ?_)) ?_ <;> gcongr

def votePrice (L ν T : ℕ) :=
  let M := max 2 L
  let W := controllerWidth L ν T
  maskCost M (3*M) W + updateCost (3*M) W + (3*M + 32)*W + 64*(M+1)

/-- Per node: activity, inclusion, pass/miss, two vote lanes, two merge
lanes, three unions and first-row reads. The factor 16 covers both the
single tests and the per-position loops. Child kernels are charged separately. -/
def nodePrice (L : ℕ) :=
  let m := 2*max 2 L
  16 * (m+1) * gatePrice m

def controllerBudget (L R T : ℕ) :=
  let M := max 2 L
  T * (M * votePrice L (2^R) T + 3 * (2^R)^3 * nodePrice L)

theorem control_work (L R T : ℕ) :
    T * (max 2 L * votePrice L (2^R) T + treeCalls R * nodePrice L) ≤ controllerBudget L R T := by
  have h := (Nat.le_add_right (treeCalls R) 2).trans (treeCalls_bound R)
  unfold controllerBudget
  dsimp only
  gcongr

private def Poly (f : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∃ A d : ℕ, ∀ U L R T : ℕ, L ≤ U → 2^R ≤ U → T ≤ U → f L R T ≤ A*(U+1)^d

namespace Poly
variable {f g : ℕ → ℕ → ℕ → ℕ}

private theorem idL : Poly (fun L _ _ => L) := by
  refine ⟨1,1,fun U L R T h _ _ => ?_⟩
  simpa using Nat.le_succ_of_le h

private theorem idν : Poly (fun _ R _ => 2^R) := by
  refine ⟨1,1,fun U L R T _ h _ => ?_⟩
  simpa using Nat.le_succ_of_le h

private theorem idT : Poly (fun _ _ T => T) := by
  refine ⟨1,1,fun U L R T _ _ h => ?_⟩
  simpa using Nat.le_succ_of_le h

private theorem const (a : ℕ) : Poly (fun _ _ _ => a) :=
  ⟨a,0,by simp⟩

private theorem add (hf : Poly f) (hg : Poly g) :
    Poly (fun l r t => f l r t + g l r t) := by
  obtain ⟨a,b,h⟩ := hf
  obtain ⟨c,d,k⟩ := hg
  refine ⟨a+c,max b d,fun u l r t x y z => ?_⟩
  rw [add_mul]
  exact Nat.add_le_add ((h u l r t x y z).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by omega) (le_max_left b d))))
    ((k u l r t x y z).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by omega) (le_max_right b d))))

private theorem mul (hf : Poly f) (hg : Poly g) :
    Poly (fun l r t => f l r t * g l r t) := by
  obtain ⟨a,b,h⟩ := hf
  obtain ⟨c,d,k⟩ := hg
  refine ⟨a*c,b+d,fun u l r t x y z => ?_⟩
  rw [pow_add,mul_mul_mul_comm]
  exact Nat.mul_le_mul (h u l r t x y z) (k u l r t x y z)

private theorem mx (hf : Poly f) (hg : Poly g) :
    Poly (fun l r t => max (f l r t) (g l r t)) := by
  obtain ⟨a,b,h⟩ := add hf hg
  exact ⟨a,b,fun u l r t x y z => (max_le (Nat.le_add_right _ _)
    (Nat.le_add_left _ _)).trans (h u l r t x y z)⟩

private theorem clog (hf : Poly f) : Poly (fun l r t => Nat.clog 2 (f l r t)) := by
  obtain ⟨a,b,h⟩ := hf
  refine ⟨a,b,fun u l r t x y z => ?_⟩
  exact (Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le).trans (h u l r t x y z)

private theorem pow (d : ℕ) (hf : Poly f) : Poly (fun l r t => (f l r t)^d) := by
  obtain ⟨a,b,h⟩ := hf
  refine ⟨a^d,b*d,fun u l r t x y z => ?_⟩
  rw [pow_mul,← mul_pow]
  exact Nat.pow_le_pow_left (h u l r t x y z) d
end Poly

set_option maxHeartbeats 800000 in
theorem controller_poly : ∃ A d : ℕ, ∀ U L R T : ℕ, L ≤ U → 2^R ≤ U → T ≤ U →
    controllerBudget L R T ≤ A*(U+1)^d := by
  have hM := Poly.mx (Poly.const 2) Poly.idL
  have hN := Poly.mul (Poly.const 3) hM
  have hw := Poly.add (Poly.add (Poly.add (Poly.add (Poly.add hN Poly.idT) (Poly.mul (Poly.const 2) Poly.idν))
    (Poly.mul (Poly.const 2) hM)) (Poly.mul (Poly.mul (Poly.const 2) Poly.idν) Poly.idT)) (Poly.const 4)
  have hW := Poly.mx (Poly.const 1) hw
  have hA := Poly.mul (Poly.const 4) hW
  have hB := Poly.mul (Poly.const 16) (Poly.pow 2 hW)
  have hC := Poly.add (Poly.mx (Poly.const 1) (Poly.clog hN)) hW
  have hD := Poly.mul hA (Poly.add (Poly.clog (Poly.mx (Poly.const 2) hw)) (Poly.const 1))
  have hWeight := Poly.add (Poly.add (Poly.add (Poly.mul (Poly.const 5) hA) hC) hB) hD
  have hPos := Poly.add (Poly.add hA (Poly.mul hM (Poly.add hWeight hA)))
    (Poly.add hWeight (Poly.add (Poly.mul (Poly.const 4) hA) (Poly.mul (Poly.const 2) hB)))
  have hLoad := Poly.add hA hC
  have hMask := Poly.add hLoad (Poly.add hW (Poly.mx hPos hA))
  have hUpdate := Poly.add hLoad (Poly.add (Poly.add hW (Poly.mx hLoad hA)) (Poly.add hLoad hA))
  have hVote := Poly.add (Poly.add (Poly.add hMask hUpdate) (Poly.mul (Poly.add hN (Poly.const 32)) hw))
    (Poly.mul (Poly.const 64) (Poly.add hM (Poly.const 1)))
  have m := Poly.mul (Poly.const 2) hM
  have n := Poly.add (Poly.mul (Poly.const 3) m) (Poly.const 4)
  have w := Poly.add (Poly.add n (Poly.mul m (Poly.add m (Poly.const 1)))) (Poly.const 2)
  have hGate := Poly.add (Poly.add (Poly.const 1)
    (Poly.mul m (Poly.add (Poly.add (Poly.const 1) (Poly.mul m (Poly.const 2))) (Poly.const 6)))) (Poly.const 8)
  have hRegs := Poly.add (Poly.mul (Poly.const 2) hGate) (Poly.const 4)
  have hPrice := Poly.add (Poly.add (Poly.mul (Poly.const 7) hRegs)
    (Poly.mul hRegs (Poly.mul (Poly.const 40) (Poly.pow 2 (Poly.add (Poly.add n w) (Poly.const 2))))))
    (Poly.mul (Poly.add (Poly.add n hRegs) (Poly.const 1)) w)
  have hNode := Poly.mul (Poly.mul (Poly.const 16) (Poly.add m (Poly.const 1))) hPrice
  exact Poly.mul Poly.idT (Poly.add (Poly.mul hM hVote) (Poly.mul (Poly.mul (Poly.const 3) (Poly.pow 3 Poly.idν)) hNode))

lemma sum_nodes {N W : ℕ} (ν T : ℕ) (m : ℕ) (a : Fin m → ℕ) :
    NatExpr.syntaxNodes (sumProg (N:=N) (W:=W) ν T m a) = 1 + 18*m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumProg,NatExpr.syntaxNodes,ih,weightProg]
    omega

theorem vote_price (L ν T : ℕ) (a : Fin (max 2 L) → ℕ) (i : Fin (max 2 L)) (b c d : ℕ) :
    let N := 3 * max 2 L
    let W := controllerWidth L ν T
    let f := masked (N:=N) (W:=W) ν T a i b
    let g := advance (N:=N) (W:=W) c b d
    sramWorstBitOps f + sramWorstBitOps g + (N + 32)*W +
      (NatExpr.syntaxNodes f + NatExpr.syntaxNodes g) ≤ votePrice L ν T := by
  dsimp only [votePrice]
  rw [(masked_cost _ _ _ _ _).1,(advance_cost _ _ _).1]
  apply Nat.add_le_add_left
  simp only [masked,advance,positions,loadAt,weightProg,ceilProg,NatExpr.syntaxNodes,sum_nodes]
  omega

end WUP.PauliTomography.UniformRetry
