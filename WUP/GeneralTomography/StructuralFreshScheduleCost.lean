import WUP.GeneralTomography.StructuralFreshSchedule
import WUP.GeneralTomography.StructuralFreshPublicPrecision
import WUP.GeneralTomography.StructuralFreshPublicAbort
import WUP.GeneralTomography.StructuralSpacePrecision
import WUP.GeneralTomography.CompiledMain

/-! Integer generation and arithmetic work for the fresh schedule, given
the public level count, stage parameter, and level index. -/
namespace WUP.GeneralTomography.PublicSchedule
open WUP.Foundations WUP.BlockEncoding PrecCalc FreshPredict
set_option maxRecDepth 4096
set_option maxHeartbeats 6500000
set_option exponentiation.threshold 1024

local infixl:65 " ⊞ " => PrecCalc.plus
local infixl:70 " ⊠ " => PrecCalc.times

private def sub (x y : PrecCalc) := op x y (x.val - y.val)
private def quotient (x y : PrecCalc) := op x y (x.val / y.val)
private def larger (x y : PrecCalc) := op x y (max x.val y.val)
private def root (x : PrecCalc) := op x (lit 0) (Nat.sqrt x.val)
private def log4 (x : PrecCalc) := op x (lit 0) (Nat.clog 4 x.val)
private def pow2 (x : PrecCalc) := op x (lit 0) (2^x.val)
private def pow14 (x : PrecCalc) : PrecCalc :=
  let y := x.twicePow
  let z := y.twicePow
  ⟨x.val^14, (z.twicePow ⊠ z ⊠ y).work⟩

structure FreshScheduleRun where
  q : PrecCalc
  X : PrecCalc
  den : PrecCalc
  kX : PrecCalc
  g : PrecCalc
  r : PrecCalc
  s : PrecCalc
  B : PrecCalc
  aStar : PrecCalc
  N : PrecCalc
  C : PrecCalc
  L : PrecCalc
  V : PrecCalc
  bound : PrecCalc
  P : PrecCalc
  p : PrecCalc
  Bv : PrecCalc
  qbit : PrecCalc
  m : PrecCalc
  simR : PrecCalc

def freshScheduleRun (M k_q J j : ℕ) : FreshScheduleRun :=
  let l := sub (sub (lit J) (lit 1)) (lit j)
  let a := lit 12 ⊞ lit 3 ⊠ (lit M).log ⊞ l
  let stages := quotient (sub (a ⊞ lit k_q) (lit 1)) (lit k_q)
  let q := pow2 (lit k_q)
  let X := pow2 a
  let base := lit 20 ⊠ (lit M).twicePow
  let den := base ⊠ lit J ⊠ stages
  let kX := X.log
  let g := lit 2 ⊠ kX ⊞ lit 2
  let r := larger g (lit 10 ⊠ g ⊠ (lit 64 ⊠ q))
  let s := lit 256 ⊠ r
  let B := lit (2^59) ⊠ s
  let aStar := log4 (lit 9216 ⊠ r)
  let N := (g ⊠ s ⊞ lit 1) ⊠ (quotient (sub (den ⊞ base) (lit 1)) base).positive
  let ratio := quotient B s ⊞ lit 2
  let C := larger (lit 256) (lit 16 ⊠ ratio)
  let L := (lit M ⊠ N).log.positive
  let V := root (lit 4096 ⊠ B ⊠ C ⊠ L) ⊞ lit 9
  let bound := root (lit 4096 ⊠ ratio ⊠ C ⊠ L) ⊞ lit 11
  let P := (lit (2^441) ⊠ pow14 (lit M ⊠ X ⊠ q ⊠ den)).log.positive
  let p := lit 3 ⊠ P ⊞ lit 20
  let Bv := P ⊞ lit 1 ⊞ (V ⊞ lit 1).log
  let qbit := (Bv ⊞ lit 2).log
  let m := lit 2 ⊠ (P ⊞ lit 8)
  let simR := lit 8 ⊠ lit M ⊠ bound
  ⟨q, X, den, kX, g, r, s, B, aStar, N, C, L, V, bound, P, p, Bv, qbit, m, simR⟩

theorem freshScheduleRun_formula (M k_q J j : ℕ) :
    let l := J - 1 - j
    let q := 2^k_q
    let X := peelingX M l
    let den := 20*M^2*J*peelingStages M k_q l
    let f := freshSchedule X q
    let N := publicN M (f.g*f.s) den
    let C := publicC f.B f.s
    let L := publicL M N
    let V := publicV f.B C L
    let bound := publicBound f.B f.s C L
    let P := publicPrecision M q X den
    let Bv := P+1+Nat.clog 2 (V+1)
    let u := freshScheduleRun M k_q J j
    (u.q.val, u.X.val, u.den.val, u.kX.val, u.g.val, u.r.val, u.s.val, u.B.val,
      u.aStar.val, u.N.val, u.C.val, u.L.val, u.V.val, u.bound.val, u.P.val,
      u.p.val, u.Bv.val, u.qbit.val, u.m.val, u.simR.val) =
    (q, X, den, f.kX, f.g, f.r, f.s, f.B, f.aStar, N, C, L, V, bound, P,
      3*P+20, Bv, h7QLen Bv, 2*(P+8), 8*M*bound) := by rfl

/-- Charge all terminal expressions, including repeated subcomputations.
An extra sum charges for combining their outputs. -/
def freshScheduleWork (M k_q J j : ℕ) : ℕ :=
  let u := freshScheduleRun M k_q J j
  (u.aStar ⊞ u.p ⊞ u.qbit ⊞ u.m ⊞ u.simR).work

/-- The allocation of a primitive instruction bounds the binary width of
each operand and its result. Ordinary arithmetic, including each multiplication
in repeated squaring, satisfies the cubic bound. A binary shift uses the
second alternative. Both subcomputations are charged in full. -/
theorem freshPrimitive_width (x y : PrecCalc) (z : ℕ)
    (hz : z ≤ (x.val+y.val+16)^3 ∨ z = 2^x.val) :
    let w := (op x y z).work
    x.work + y.work ≤ w ∧ x.val < 2^w ∧ y.val < 2^w ∧ z < 2^w := by
  intro w
  have h := Nat.le_self_pow (by decide : (3:ℕ) ≠ 0) (x.val+y.val+16)
  have hw : x.work+y.work+32*(x.val+y.val+16)^3 = w := rfl
  have hb := Nat.lt_two_pow_self (n:=w)
  refine ⟨by omega, by omega, by omega, ?_⟩
  rcases hz with hz | rfl
  · omega
  · exact Nat.pow_lt_pow_right (by decide) (by omega)

theorem freshLiteral_width (n : ℕ) : n < 2^(lit n).work :=
  (Nat.lt_two_pow_self (n:=n)).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))

variable {R : ℝ} {x y : PrecCalc} {i j : ℕ}

private lemma subFit (h : 1024 ≤ R) (hx : Fits R x i) (hy : Fits R y j) :
    Fits R (sub x y) (3*(max i j+1)+1) :=
  Fits.binary h hx hy ((show x.val-y.val ≤ x.val+y.val+16 by omega).trans
    (Nat.le_self_pow (by decide) _))

private lemma divFit (h : 1024 ≤ R) (hx : Fits R x i) (hy : Fits R y j) :
    Fits R (quotient x y) (3*(max i j+1)+1) :=
  Fits.binary h hx hy ((Nat.div_le_self _ _).trans
    ((show x.val ≤ x.val+y.val+16 by omega).trans (Nat.le_self_pow (by decide) _)))

private lemma maxFit (h : 1024 ≤ R) (hx : Fits R x i) (hy : Fits R y j) :
    Fits R (larger x y) (3*(max i j+1)+1) :=
  Fits.binary h hx hy ((show max x.val y.val ≤ x.val+y.val+16 by omega).trans
    (Nat.le_self_pow (by decide) _))

private lemma rootFit (h : 1024 ≤ R) (hx : Fits R x i) :
    Fits R (root x) (3*(max i 0+1)+1) :=
  Fits.binary h hx (Fits.zero h) ((Nat.sqrt_le_self _).trans
    ((show x.val ≤ x.val+(lit 0).val+16 by omega).trans (Nat.le_self_pow (by decide) _)))

private lemma log4Fit (h : 1024 ≤ R) (hx : Fits R x i) :
    Fits R (log4 x) (3*(max i 0+1)+1) := by
  apply Fits.binary h hx (Fits.zero h)
  have h4 : x.val ≤ 4^x.val := (Nat.lt_two_pow_self (n:=x.val)).le.trans
    (Nat.pow_le_pow_left (by decide) _)
  exact (Nat.clog_le_of_le_pow h4).trans
    ((show x.val ≤ x.val+(lit 0).val+16 by omega).trans (Nat.le_self_pow (by decide) _))

private lemma pow2Fit (h : 1024 ≤ R) (hx : Fits R x i) (hv : (2:ℝ)^x.val ≤ R) :
    Fits R (pow2 x) (3*(max i 0+1)+1) := by
  refine ⟨?_, (Fits.binary (z:=0) h hx (Fits.zero h) (Nat.zero_le _)).2⟩
  change ((2^x.val:ℕ):ℝ) ≤ _
  push_cast
  exact hv.trans (le_self_pow₀ (by linarith) (by omega))

private lemma pow14Fit (h : 1024 ≤ R) (hx : Fits R x i) :
    let d := 3*(max i 0+1)+1
    let e := 3*(max d 0+1)+1
    let f := 3*(max e 0+1)+1
    Fits R (pow14 x) (3*(max (3*(max f e+1)+1) d+1)+1) := by
  intro d e f
  have y := Fits.twicePow h hx
  have z := Fits.twicePow h y
  have hh := Fits.times h (Fits.times h (Fits.twicePow h z) z) y
  refine ⟨?_, hh.2⟩
  change ((x.val^14:ℕ):ℝ) ≤ _
  rw [show x.val^14 = ((x.val^2)^2)^2*(x.val^2)^2*x.val^2 by ring]
  exact hh.1

private theorem workBound {M k_q J j : ℕ}
    (hr : 1024 ≤ R) (hM : (M:ℝ) ≤ R) (hq : (2:ℝ)^k_q ≤ R)
    (hJ : (J:ℝ) ≤ R) (hj : (j:ℝ) ≤ R)
    (hX : (2:ℝ)^peelingAExp M (J-1-j) ≤ R) :
    (freshScheduleWork M k_q J j:ℝ) ≤ R^(10^32:ℕ) := by
  have b {n : ℕ} (h : (n:ℝ) ≤ R) : Fits R (lit n) 2 :=
    Fits.literal (i:=1) hr (by simpa using h)
  have c (n : ℕ) (h : n ≤ 2^441) : Fits R (lit n) 442 := by
    apply Fits.literal (i:=441) hr
    exact le_trans (by exact_mod_cast h : (n:ℝ) ≤ (2:ℝ)^441)
      (pow_le_pow_left₀ (by norm_num) (by linarith) _)
  have hk : (k_q:ℝ) ≤ R := le_trans (by exact_mod_cast (Nat.lt_two_pow_self (n:=k_q)).le) hq
  have l := subFit hr (subFit hr (b hJ) (c 1 (by decide))) (b hj)
  have a := Fits.plus hr (Fits.plus hr (c 12 (by decide))
    (Fits.times hr (c 3 (by decide)) (Fits.log hr (b hM)))) l
  have stages := divFit hr (subFit hr (Fits.plus hr a (b hk)) (c 1 (by decide))) (b hk)
  have q := pow2Fit hr (b hk) hq
  have X := pow2Fit hr a hX
  have base := Fits.times hr (c 20 (by decide)) (Fits.twicePow hr (b hM))
  have den := Fits.times hr (Fits.times hr base (b hJ)) stages
  have g := Fits.plus hr (Fits.times hr (c 2 (by decide)) (Fits.log hr X)) (c 2 (by decide))
  have r := maxFit hr g (Fits.times hr (Fits.times hr (c 10 (by decide)) g)
    (Fits.times hr (c 64 (by decide)) q))
  have s := Fits.times hr (c 256 (by decide)) r
  have B := Fits.times hr (c (2^59) (by decide)) s
  have aStar := log4Fit hr (Fits.times hr (c 9216 (by decide)) r)
  have N := Fits.times hr (Fits.plus hr (Fits.times hr g s) (c 1 (by decide)))
    (Fits.positive hr (divFit hr (subFit hr (Fits.plus hr den base) (c 1 (by decide))) base))
  have ratio := Fits.plus hr (divFit hr B s) (c 2 (by decide))
  have C := maxFit hr (c 256 (by decide)) (Fits.times hr (c 16 (by decide)) ratio)
  have L := Fits.positive hr (Fits.log hr (Fits.times hr (b hM) N))
  have V := Fits.plus hr (rootFit hr (Fits.times hr
    (Fits.times hr (Fits.times hr (c 4096 (by decide)) B) C) L)) (c 9 (by decide))
  have bound := Fits.plus hr (rootFit hr (Fits.times hr
    (Fits.times hr (Fits.times hr (c 4096 (by decide)) ratio) C) L)) (c 11 (by decide))
  have P := Fits.positive hr (Fits.log hr (Fits.times hr (c (2^441) (by decide))
    (pow14Fit hr (Fits.times hr (Fits.times hr (Fits.times hr (b hM) X) q) den))))
  have p := Fits.plus hr (Fits.times hr (c 3 (by decide)) P) (c 20 (by decide))
  have Bv := Fits.plus hr (Fits.plus hr P (c 1 (by decide)))
    (Fits.log hr (Fits.plus hr V (c 1 (by decide))))
  have qbit := Fits.log hr (Fits.plus hr Bv (c 2 (by decide)))
  have m := Fits.times hr (c 2 (by decide)) (Fits.plus hr P (c 8 (by decide)))
  have simR := Fits.times hr (Fits.times hr (c 8 (by decide)) (b hM)) bound
  have total := Fits.plus hr (Fits.plus hr (Fits.plus hr (Fits.plus hr aStar p) qbit) m) simR
  exact total.2.trans (pow_le_pow_right₀ (by linarith) (by decide))

theorem freshScheduleWork_le : ∃ D : ℕ, ∀ {M k_q : ℕ} {ε : ℝ},
    1 ≤ M → 0 < ε → ε ≤ 1 → 2 ≤ (M:ℝ)/ε → 1 ≤ k_q → 2^k_q ≤ max 2 M →
    (∑ j : Fin (peelingLevels ε), (freshScheduleWork M k_q (peelingLevels ε) j.val : ℝ))
      ≤ ((M:ℝ)/ε)^D := by
  refine ⟨29+29*10^32, ?_⟩
  intro M k_q ε hM hε0 hε1 h2 hk hk'
  let A := (M:ℝ)/ε
  let R := A^29
  have hA : 2 ≤ A := h2
  have h1 : 1 ≤ A := by linarith
  have hR : 1024 ≤ R := le_trans (by norm_num : (1024:ℝ) ≤ 2^29)
    (pow_le_pow_left₀ (by norm_num) hA _)
  have ha : A ≤ R := le_self_pow₀ h1 (by decide)
  have hm : (M:ℝ) ≤ R := le_trans ((le_div_iff₀ hε0).mpr
    (mul_le_of_le_one_right (by positivity) hε1)) ha
  have hq : (2:ℝ)^k_q ≤ R :=
    (show (2:ℝ)^k_q ≤ max 2 (M:ℝ) by exact_mod_cast hk').trans (max_le (hA.trans ha) hm)
  have hJ : (peelingLevels ε:ℝ) ≤ R := by
    have hb := (peelingLevels_le_four_paperLog hM hε0 hε1 h2).trans
      (mul_le_mul_of_nonneg_left (paperLog_le_self_of_ge_one h1) (by norm_num))
    refine hb.trans (le_trans ?_ (pow_le_pow_right₀ h1 (by decide : 3 ≤ 29)))
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right
      (le_trans (by norm_num : (4:ℝ) ≤ 2^2) (pow_le_pow_left₀ (by norm_num) hA _))
      (by linarith)
  calc
    _ ≤ ∑ _j : Fin (peelingLevels ε), R^(10^32:ℕ) := by
      apply Finset.sum_le_sum
      intro j _
      have hx := (peeling_polyK_bounds hM hε0 hε1 h2 j.isLt hk
        (kq_le_peelingAExp hk' (peelingLevels ε - 1 - j.val))).2
      unfold peelingX at hx
      push_cast at hx
      exact workBound hR hm hq hJ ((Nat.cast_le.mpr j.isLt.le).trans hJ) hx
    _ = (peelingLevels ε:ℝ)*R^(10^32:ℕ) := by simp
    _ ≤ R*R^(10^32:ℕ) := mul_le_mul_of_nonneg_right hJ (by positivity)
    _ = _ := by rw [pow_add, pow_mul]

end WUP.GeneralTomography.PublicSchedule
