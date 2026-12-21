import WUP.PauliTomography.StructuralMain1AndE4Core
import WUP.InfoGain.Core

/-! Exact public feedback coefficients for the rational rotation path.
The two dot products use the previous cumulative point in place of a
sum of all earlier increments. Numerators and denominators are unreduced. -/
namespace WUP.GeneralTomography.FeedbackWords
open WUP.InfoGain WUP.PauliTomography
set_option maxHeartbeats 1600000

def RatFits (x : RatPair) (b : ℕ) : Prop :=
  x.num.natAbs < 2^b ∧ x.den < 2^b

namespace RatFits
variable {a b c : ℕ} {x y : RatPair}

lemma mono (h : RatFits x a) (hle : a ≤ b) : RatFits x b :=
  let hp := Nat.pow_le_pow_right (by decide : 0 < 2) hle
  ⟨h.1.trans_le hp,h.2.trans_le hp⟩

lemma bitLen (h : RatFits x a) : x.bitLen ≤ 2*a+2 := by
  have hn := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (Nat.succ_le_of_lt h.1)
  have hd := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (Nat.succ_le_of_lt h.2)
  simp only [Nat.succ_eq_add_one] at hn hd
  unfold RatPair.bitLen
  omega

lemma ofNat {n b : ℕ} (hb : 0 < b) (h : n < 2^b) : RatFits (RatPair.ofNat n) b := by
  simpa [RatFits,RatPair.ofNat] using And.intro h (one_lt_pow₀ (by decide : 1 < (2:ℕ)) hb.ne')

lemma neg (h : RatFits x a) : RatFits x.neg a := by
  simpa [RatFits,RatPair.neg] using h

private lemma prod {m n : ℕ} (hm : m < 2^a) (hn : n < 2^b) : m*n < 2^(a+b) := by
  rw [pow_add]
  exact lt_of_le_of_lt (Nat.mul_le_mul_right n hm.le)
    (Nat.mul_lt_mul_of_pos_left hn (by positivity))

lemma mul (hx : RatFits x a) (hy : RatFits y b) : RatFits (x.mul y) (a+b) := by
  simp only [RatFits,RatPair.mul,Int.natAbs_mul]
  exact ⟨prod hx.1 hy.1,prod hx.2 hy.2⟩

lemma sq (h : RatFits x a) : RatFits x.sq (a+a) := h.mul h

lemma add (hx : RatFits x a) (hy : RatFits y b) : RatFits (x.add y) (a+b+1) := by
  unfold RatFits RatPair.add
  rw [pow_succ]
  constructor
  · refine lt_of_le_of_lt (Int.natAbs_add_le _ _) ?_
    simp only [Int.natAbs_mul,Int.natAbs_natCast]
    have h := prod hx.1 hy.2
    have h' := prod hy.1 hx.2
    rw [Nat.add_comm b a] at h'
    omega
  · exact (prod hx.2 hy.2).trans_le (by omega)

lemma sub (hx : RatFits x a) (hy : RatFits y b) : RatFits (x.sub y) (a+b+1) :=
  hx.add hy.neg

lemma divSafe (hx : RatFits x a) (hy : RatFits y b) : RatFits (x.divSafe y) (a+b) := by
  unfold RatPair.divSafe
  split
  · exact ofNat (by
      have := hx.2
      have := x.hden
      by_contra! h
      have ha : a = 0 := by omega
      simp [ha] at *
      omega) (by positivity)
  · split <;> simp only [RatFits,Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_natCast] <;>
      exact ⟨prod hx.1 hy.2,prod hx.2 hy.1⟩

end RatFits

inductive PathExpr where
  | nat (k : ℕ)
  | add (x y : PathExpr)
  | sub (x y : PathExpr)
  | mul (x y : PathExpr)
  | div (x y : PathExpr)

namespace PathExpr

def eval : PathExpr → RatPair
  | .nat k => .ofNat k
  | .add x y => x.eval.add y.eval
  | .sub x y => x.eval.sub y.eval
  | .mul x y => x.eval.mul y.eval
  | .div x y => x.eval.divSafe y.eval

def nodes : PathExpr → ℕ
  | .nat _ => 1
  | .add x y | .sub x y | .mul x y | .div x y => x.nodes+y.nodes+1

def Bounded : PathExpr → ℕ → Prop
  | .nat k, b => k < 2^b
  | .add x y, b | .sub x y, b | .mul x y, b | .div x y, b => x.Bounded b ∧ y.Bounded b

lemma Bounded.mono {e : PathExpr} {b c : ℕ} (h : e.Bounded b) (hle : b ≤ c) : e.Bounded c := by
  induction e with
  | nat k => exact lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hle)
  | add x y hx hy | sub x y hx hy | mul x y hx hy | div x y hx hy =>
    exact ⟨hx h.1,hy h.2⟩

lemma fits (e : PathExpr) {b : ℕ} (hb : 0 < b) (he : e.Bounded b) :
    RatFits e.eval ((b+1)*e.nodes) := by
  induction e with
  | nat k => exact (RatFits.ofNat hb (show k < 2^b from he)).mono (by simp [nodes])
  | add x y hx hy => exact ((hx he.1).add (hy he.2)).mono (by simp only [nodes,mul_add,mul_one]; omega)
  | sub x y hx hy => exact ((hx he.1).sub (hy he.2)).mono (by simp only [nodes,mul_add,mul_one]; omega)
  | mul x y hx hy => exact ((hx he.1).mul (hy he.2)).mono (by simp only [nodes,mul_add,mul_one]; omega)
  | div x y hx hy => exact ((hx he.1).divSafe (hy he.2)).mono (by simp only [nodes,mul_add,mul_one]; omega)

end PathExpr


namespace PathExpr

def point (r s j i : ℕ) : PathExpr :=
  if j = 0 then
    if i = 0 then mul (nat 4) (nat r) else nat 0
  else
    let q := (j-1)/s
    let a := (j-1)%s+1
    let R := sub (mul (nat 4) (nat r)) (mul (nat 2) (nat q))
    let t := mul (div (sub R (nat 2)) R) (div (nat a) (nat s))
    let u := mul t t
    let v := mul (nat 2) t
    let d := add (nat 1) u
    let z := sub (nat 1) u
    let w := sub R (nat 1)
    if i < q then nat 2
    else if i = q then add (nat 1) (div (sub (mul z w) v) d)
    else if i = q+1 then add (sub (nat 0) (nat 1)) (div (add (mul v w) z) d)
    else nat 0

def increment (r s j i : ℕ) : PathExpr :=
  if j = 0 then point r s j i else sub (point r s j i) (point r s (j-1) i)

def total : (m : ℕ) → (Fin m → PathExpr) → PathExpr
  | 0, _ => nat 0
  | m+1, f => add (total m (fun i => f i.castSucc)) (f (Fin.last m))

lemma total_real (m : ℕ) (f : Fin m → PathExpr) :
    (total m f).eval.toReal = ∑ i, (f i).eval.toReal := by
  induction m with
  | zero => simp [total,eval,RatPair.toReal_ofNat]
  | succ m ih =>
    rw [total,eval,RatPair.toReal_add,ih,Fin.sum_univ_castSucc]

lemma total_nodes (m : ℕ) (f : Fin m → PathExpr) (n : ℕ) (h : ∀ i, (f i).nodes ≤ n) :
    (total m f).nodes ≤ 1+m*(n+1) := by
  induction m with
  | zero => simp [total,nodes]
  | succ m ih =>
    rw [total,nodes,Nat.succ_mul]
    have := ih (fun i => f i.castSucc) (fun i => h _)
    have := h (Fin.last m)
    omega

lemma total_bounded (m : ℕ) (f : Fin m → PathExpr) {b : ℕ} (h : ∀ i, (f i).Bounded b) :
    (total m f).Bounded b := by
  induction m with
  | zero => exact (show 0 < 2^b by positivity)
  | succ m ih => exact ⟨ih (fun i => f i.castSucc) (fun i => h _), h _⟩

lemma div_real (x y : RatPair) : (x.divSafe y).toReal = x.toReal / y.toReal := by
  by_cases h : y.num = 0
  · simp [RatPair.divSafe,h,RatPair.toReal,RatPair.ofNat]
  · exact RatPair.toReal_divSafe _ _ h

lemma point_real (r g : ℕ) (γ : ℝ) (j : Fin (g*rotStep r γ+1)) (i : Fin (g+1)) :
    (point r (rotStep r γ) j.val i.val).eval.toReal = rotP r g γ j i := by
  simp only [point,rotP,rotRadius,arcV1,arcV2,sq]
  split_ifs <;>
    simp [*,eval,RatPair.toReal_ofNat,RatPair.toReal_add,RatPair.toReal_sub,
      RatPair.toReal_mul,div_real]

lemma increment_real (r g : ℕ) (γ : ℝ) (j : Fin (g*rotStep r γ+1)) (i : Fin (g+1)) :
    (increment r (rotStep r γ) j.val i.val).eval.toReal = rotp r g γ j i := by
  unfold increment rotp
  split_ifs
  · exact point_real r g γ j i
  · rw [eval,RatPair.toReal_sub]
    exact congrArg₂ (· - ·) (point_real r g γ j i)
      (point_real r g γ ⟨j.val-1,by omega⟩ i)

end PathExpr

open PathExpr

def pathExpr (r g s k j : ℕ) : PathExpr :=
  div (total (g+1) (fun i => mul (increment r s k i.val) (increment r s j i.val)))
    (total (g+1) (fun i => mul (increment r s k i.val) (point r s (k-1) i.val)))

def publicPath (r g s k j : ℕ) : RatPair := (pathExpr r g s k j).eval

theorem publicPath_spec {r g : ℕ} (_hg : 1 ≤ g) (_hgr : g ≤ r)
    (k j : Fin (g * rotStep r (1/2) + 1)) (hk : 1 ≤ k.val) :
    (publicPath r g (rotStep r (1/2)) k.val j.val).toReal = pathCoeff (rotp r g (1/2)) k j := by
  let prev : Fin (g * rotStep r (1/2) + 1) := ⟨k.val-1, by omega⟩
  have hfil : Finset.univ.filter (· < k) = Finset.univ.filter (· ≤ prev) := by
    ext a
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Fin.le_def,Fin.lt_def,prev]
    omega
  have hsum (i : Fin (g+1)) :
      ∑ l ∈ Finset.univ.filter (· < k), rotp r g (1/2) l i = rotP r g (1/2) prev i := by
    rw [hfil]
    exact congrFun (rotP_eq_cumWeight r g (1/2) prev) i
  rw [publicPath,pathExpr,eval,div_real,total_real,total_real,pathCoeff,pathWeight,neg_div_neg_eq]
  unfold pathGram vecDot
  refine congrArg₂ (· / ·) (Finset.sum_congr rfl fun i _ => ?_)
    (Finset.sum_congr rfl fun i _ => ?_)
  · rw [eval,RatPair.toReal_mul,increment_real,increment_real]
  · rw [eval,RatPair.toReal_mul,increment_real,hsum]
    exact congrArg (_ * ·) (point_real r g (1/2) prev i)

lemma point_nodes (r s j i : ℕ) : (point r s j i).nodes ≤ 150 := by
  simp only [point]
  split_ifs <;> norm_num [nodes]

lemma increment_nodes (r s j i : ℕ) : (increment r s j i).nodes ≤ 301 := by
  unfold increment
  split
  · exact (point_nodes _ _ _ _).trans (by decide)
  · rw [nodes]; have := point_nodes r s j i; have := point_nodes r s (j-1) i; omega

lemma pathExpr_nodes (r g s k j : ℕ) : (pathExpr r g s k j).nodes ≤ 1500*(g+1) := by
  rw [pathExpr,nodes]
  have h1 := total_nodes (g+1) (fun i => mul (increment r s k i.val) (increment r s j i.val))
    603 (by intro i; rw [nodes]; have := increment_nodes r s k i.val; have := increment_nodes r s j i.val; omega)
  have h2 := total_nodes (g+1) (fun i => mul (increment r s k i.val) (point r s (k-1) i.val))
    452 (by intro i; rw [nodes]; have := increment_nodes r s k i.val; have := point_nodes r s (k-1) i.val; omega)
  omega


private lemma path_input_lt {v i : ℕ} (hi : i ≤ v*v+v+4) : i < 2^(2*v+5) := by
  have h : v + 1 ≤ 2^v := Nat.lt_two_pow_self
  rw [pow_add, Nat.mul_comm 2 v, pow_mul]
  have h1 := Nat.pow_le_pow_left h 2
  norm_num
  nlinarith

lemma point_bounded {r s j v : ℕ} (hr : r ≤ v) (hs : s ≤ v) (hj : j ≤ v*v)
    (i : ℕ) : (point r s j i).Bounded (2*v+5) := by
  have hq := Nat.div_le_self (j-1) s
  have ha := Nat.mod_le (j-1) s
  have h0 : 0 < 2^(2*v+5) := path_input_lt (by omega)
  have h1 : 1 < 2^(2*v+5) := path_input_lt (by omega)
  have h2 : 2 < 2^(2*v+5) := path_input_lt (by omega)
  have h4 : 4 < 2^(2*v+5) := path_input_lt (by omega)
  have hq' : (j-1)/s < 2^(2*v+5) := path_input_lt (by omega)
  have ha' : (j-1)%s+1 < 2^(2*v+5) := path_input_lt (by omega)
  have hr' : r < 2^(2*v+5) := path_input_lt (by omega)
  have hs' : s < 2^(2*v+5) := path_input_lt (by omega)
  simp only [point]
  split_ifs <;> simp only [Bounded,h0,h1,h2,h4,hq',ha',hr',hs',and_self]

lemma increment_bounded {r s j v : ℕ} (hr : r ≤ v) (hs : s ≤ v) (hj : j ≤ v*v)
    (i : ℕ) : (increment r s j i).Bounded (2*v+5) := by
  unfold increment
  split
  · exact point_bounded hr hs hj i
  · exact ⟨point_bounded hr hs hj i,point_bounded hr hs (by omega) i⟩

lemma pathExpr_bounded {r g s k j v : ℕ} (hr : r ≤ v) (hg : g ≤ v) (hs : s ≤ v)
    (hk : k ≤ g*s) (hj : j ≤ g*s) : (pathExpr r g s k j).Bounded (2*v+5) := by
  have hk' := hk.trans (Nat.mul_le_mul hg hs)
  have hj' := hj.trans (Nat.mul_le_mul hg hs)
  exact ⟨total_bounded _ _ fun i =>
      ⟨increment_bounded hr hs hk' i.val,increment_bounded hr hs hj' i.val⟩,
    total_bounded _ _ fun i =>
      ⟨increment_bounded hr hs hk' i.val,point_bounded hr hs (show k-1 ≤ v*v by omega) i.val⟩⟩

def pathBits (v : ℕ) := 10000*(v+1)^2

theorem publicPath_fits {r g s k j v : ℕ} (hr : r ≤ v) (hg : g ≤ v) (hs : s ≤ v)
    (hk : k ≤ g*s) (hj : j ≤ g*s) : RatFits (publicPath r g s k j) (pathBits v) := by
  refine ((pathExpr r g s k j).fits (by omega) (pathExpr_bounded hr hg hs hk hj)).mono ?_
  calc
    _ ≤ (2*v+5+1)*(1500*(v+1)) := Nat.mul_le_mul_left _ ((pathExpr_nodes _ _ _ _ _).trans (by omega))
    _ ≤ pathBits v := by unfold pathBits; nlinarith

namespace PathExpr

/-- Elementary integer operation count of the direct evaluator. Each leaf
loads a numerator and denominator. Addition uses three products and a sum.
Subtraction also negates a numerator. Safe division tests for zero and sign,
takes an absolute value, multiplies twice, and may negate the numerator. -/
def arith : PathExpr → ℕ
  | .nat _ => 2
  | .add x y => x.arith+y.arith+4
  | .sub x y => x.arith+y.arith+5
  | .mul x y => x.arith+y.arith+2
  | .div x y => x.arith+y.arith+6

lemma arith_le (e : PathExpr) : e.arith ≤ 6*e.nodes := by
  induction e <;> simp only [arith,nodes] <;> omega

/-- All stored intermediate pairs, including the root, fit the stated width. -/
def AllFit : PathExpr → ℕ → Prop
  | .nat k, B => RatFits (.ofNat k) B
  | .add x y, B => RatFits ((x.eval).add y.eval) B ∧ x.AllFit B ∧ y.AllFit B
  | .sub x y, B => RatFits ((x.eval).sub y.eval) B ∧ x.AllFit B ∧ y.AllFit B
  | .mul x y, B => RatFits ((x.eval).mul y.eval) B ∧ x.AllFit B ∧ y.AllFit B
  | .div x y, B => RatFits ((x.eval).divSafe y.eval) B ∧ x.AllFit B ∧ y.AllFit B

lemma allFit (e : PathExpr) {b B : ℕ} (hb : 0 < b) (he : e.Bounded b)
    (h : (b+1)*e.nodes ≤ B) : e.AllFit B := by
  have hroot := (e.fits hb he).mono h
  induction e with
  | nat k => exact hroot
  | add x y hx hy | sub x y hx hy | mul x y hx hy | div x y hx hy =>
    simp only [nodes,mul_add,mul_one] at h
    have hx' : (b+1)*x.nodes ≤ B := by omega
    have hy' : (b+1)*y.nodes ≤ B := by omega
    exact ⟨hroot,hx he.1 hx' ((x.fits hb he.1).mono hx'),
      hy he.2 hy' ((y.fits hb he.2).mono hy')⟩

end PathExpr

theorem publicPath_cost {r g s k j v : ℕ} (hr : r ≤ v) (hg : g ≤ v) (hs : s ≤ v)
    (hk : k ≤ g*s) (hj : j ≤ g*s) :
    (pathExpr r g s k j).arith ≤ 9000*(v+1) ∧
    (pathExpr r g s k j).AllFit (pathBits v) ∧
    (publicPath r g s k j).bitLen ≤ 2*pathBits v+2 := by
  have hn := pathExpr_nodes r g s k j
  refine ⟨(arith_le _).trans (by omega),?_,(publicPath_fits hr hg hs hk hj).bitLen⟩
  apply PathExpr.allFit _ (by omega) (pathExpr_bounded hr hg hs hk hj)
  calc
    _ ≤ (2*v+5+1)*(1500*(v+1)) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ pathBits v := by unfold pathBits; nlinarith

/-- Canonical reduced rational, if a reduced answer is wanted. Resource
bounds refer to the unreduced evaluator, which needs no gcd algorithm. -/
def publicPathRat (r g s k j : ℕ) : ℚ :=
  let z := publicPath r g s k j
  (z.num : ℚ) / z.den

theorem publicPathRat_spec {r g : ℕ} (hg : 1 ≤ g) (hgr : g ≤ r)
    (k j : Fin (g * rotStep r (1/2) + 1)) (hk : 1 ≤ k.val) :
    (publicPathRat r g (rotStep r (1/2)) k.val j.val : ℝ) =
      pathCoeff (rotp r g (1/2)) k j := by
  rw [← publicPath_spec hg hgr k j hk]
  simp [publicPathRat,RatPair.toReal]

end WUP.GeneralTomography.FeedbackWords
