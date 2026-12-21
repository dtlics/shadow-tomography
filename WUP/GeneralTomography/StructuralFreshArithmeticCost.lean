import WUP.GeneralTomography.StructuralFreshFieldConverter
import WUP.GeneralTomography.StructuralFreshGeneratedCost

noncomputable section
namespace WUP.GeneralTomography
open WUP.Foundations WUP.FeedbackInfo WUP.InfoGain WUP.PauliTomography FreshPredict
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
set_option exponentiation.threshold 4096

/-- The store bound from Output.run, with one extra destination word. -/
def freshWordCost (D w K : ℕ) :=
  (K+1) * (40 * (sramAddrWidth (D+1) + RatExpr.width (D+1) w K + 1)^2)

def freshFieldCost (M r g B kX a P : ℕ) :=
  let w := wordBits r g B kX a (P+1)
  let D := cells r g M B
  2*M * freshWordCost D w (fieldNodes r g B) +
    freshWordCost D (2*(w*avgSize r B)+1) (abortSize r g M B)

def freshReportCost (M r g s B a : ℕ) :=
  let L := FreshExpr.reportCost r g s B M a
  M * (L * FreshExpr.unitCost (FreshExpr.frame g s B M) L)

def freshArithmeticCost (M k_q : ℕ) (ε : ℝ) (P : Fin (peelingLevels ε) → ℕ) : ℝ :=
  ∑ j : Fin (peelingLevels ε),
    let l := peelingLevels ε - 1 - j.val
    let q : ℕ := 2^k_q
    let X := peelingX M l
    let fp := freshParams (X : ℝ) (1/(64*(q:ℝ))) 1 true
    (peelingStages M k_q l : ℝ) *
      ((freshReportCost M fp.r fp.g fp.s fp.B fp.aStar : ℝ) +
        freshStageCount q X * (freshFieldCost M fp.r fp.g fp.B fp.kX fp.aStar (P j) : ℝ))

namespace ArithmeticBound

private structure Bound (R n k : ℕ) : Prop where
  big : 300 ≤ R
  le : n ≤ R^k

variable {R n m k l : ℕ}

private lemma small (hr : 300 ≤ R) (hn : n ≤ R) : Bound R n 1 :=
  ⟨hr, by simpa using hn⟩

private lemma plus (a : Bound R n k) (b : Bound R m l) : Bound R (n+m) (k+l+1) := by
  have hr := a.big
  have hx : 1 ≤ R := by omega
  refine ⟨hr, ?_⟩
  rw [pow_succ]
  have ha := a.le.trans (Nat.pow_le_pow_right hx (Nat.le_add_right k l))
  have hb := b.le.trans (Nat.pow_le_pow_right hx (Nat.le_add_left l k))
  exact (Nat.add_le_add ha hb).trans (by rw [← Nat.mul_two]; exact Nat.mul_le_mul_left _ (by omega))

private lemma times (a : Bound R n k) (b : Bound R m l) : Bound R (n*m) (k+l) :=
  ⟨a.big, by rw [pow_add]; exact Nat.mul_le_mul a.le b.le⟩

local infixl:65 " ⊞ " => plus
local infixl:70 " ⊠ " => times

private lemma square (a : Bound R n k) : Bound R (n^2) (k+k) := by
  rw [sq]
  exact a ⊠ a

private lemma addr (a : Bound R n k) : Bound R (sramAddrWidth n) (k+1+1) := by
  have ha := a.big
  have hb := a ⊞ small ha (show 1 ≤ R by omega)
  have hc : Nat.clog 2 n ≤ n := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  exact ⟨ha, le_trans (by unfold sramAddrWidth; omega : sramAddrWidth n ≤ n+1) hb.le⟩

private lemma word (a : Bound R n k) : Bound R (sramWordWidth n) k := by
  have ha := a.big
  exact ⟨ha, max_le (one_le_pow₀ (by omega)) a.le⟩

private lemma constant (hr : 300 ≤ R) (i : ℕ) (h : i ≤ 300 := by decide) : Bound R i 1 :=
  small hr (h.trans hr)

private lemma stage {M r g s B kX a P : ℕ} (hr : 300 ≤ R) (hat : atomSize ≤ R)
    (hm : M ≤ R) (hrr : r ≤ R) (hg : g ≤ R) (hs : s ≤ R) (he : rotStep r 1 = s)
    (hB : B ≤ R) (hx : kX ≤ R) (ha : a ≤ R) (hp : P ≤ R) :
    freshReportCost M r g s B a + freshFieldCost M r g B kX a P ≤ R^4096 := by
  have mm := small hr hm
  have rr := small hr hrr
  have gg := small hr hg
  have ss := small hr hs
  have bb := small hr hB
  have aa := small hr ha
  have tt := gg ⊠ ss ⊞ constant hr 1
  have mem := tt ⊠ bb ⊠ mm
  have geo := constant hr 256 ⊠ (rr ⊞ ss ⊞ constant hr 1)
  have tally := bb ⊠ (mm ⊠ (mem ⊞ constant hr 1) ⊞ constant hr 3) ⊞ constant hr 2
  have prod := tt ⊠ (geo ⊞ constant hr 1) ⊞ constant hr 2
  have num := tt ⊠ (constant hr 2 ⊠ geo ⊞ constant hr 2 ⊠ tally ⊞ prod ⊞ constant hr 5) ⊞ constant hr 2
  have flip := constant hr 4 ⊠ rr ⊞ bb ⊞ constant hr 2 ⊠ aa ⊞ constant hr 40 ⊞ prod ⊞ constant hr 2 ⊠ num
  have L := constant hr 2 ⊠ (mem ⊞ mm ⊞ flip) ⊞ constant hr 8
  have u := word L
  have unit := constant hr 2 ⊠ (constant hr 4 ⊠ u) ⊞ (addr (mem ⊞ mm) ⊞ u) ⊞ u ⊞ constant hr 16 ⊠ square u
  have report := mm ⊠ (L ⊠ unit)
  have st := ss ⊠ bb ⊞ bb
  have D := constant hr 2 ⊠ (tt ⊠ st ⊠ mm)
  have w := constant hr 300 ⊞ rr ⊞ gg ⊠ ss ⊞ st ⊞ small hr hx ⊞ aa ⊞ gg ⊞ (small hr hp ⊞ constant hr 1)
  have avg := constant hr 10 ⊠ st ⊞ constant hr 10
  have at' := small hr hat
  have sum {n m i j : ℕ} (t : Bound R n i) (s' : Bound R m j) :=
    constant hr 3 ⊞ (constant hr 3 ⊠ s' ⊞ constant hr 9) ⊠ t ⊞ (s' ⊞ constant hr 1) ⊠ t ⊠ t
  have term := sum (gg ⊞ constant hr 1) (constant hr 2 ⊠ (at' ⊞ at') ⊞ constant hr 7)
  have coeff := constant hr 10 ⊠ (term ⊞ term) ⊞ constant hr 40
  have tb := constant hr 2 ⊠ (coeff ⊞ (constant hr 2 ⊠ (constant hr 2 ⊠ (avg ⊞ constant hr 3) ⊞ constant hr 7 ⊞ constant hr 3) ⊞ constant hr 7)) ⊞ constant hr 7
  have fn := constant hr 4 ⊠ (constant hr 2 ⊠ (constant hr 19 ⊞ (constant hr 3 ⊠ (sum tt tb ⊞ constant hr 3) ⊞ constant hr 7)) ⊞ constant hr 7) ⊞ constant hr 10
  have an := constant hr 2 ⊞ (((constant hr 6 ⊠ avg ⊞ constant hr 20 ⊞ constant hr 1) ⊠ mm ⊞ constant hr 1 ⊞ constant hr 1) ⊠ tt ⊞ constant hr 1)
  have wc {n m i j : ℕ} (v : Bound R n i) (nodes : Bound R m j) :=
    (nodes ⊞ constant hr 1) ⊠ (constant hr 40 ⊠ square (addr (D ⊞ constant hr 1) ⊞ (constant hr 1 ⊞ (D ⊞ constant hr 1) ⊞ v ⊠ nodes) ⊞ constant hr 1))
  have all := report ⊞ (constant hr 2 ⊠ mm ⊠ wc w fn ⊞ wc (constant hr 2 ⊠ (w ⊠ avg) ⊞ constant hr 1) an)
  simp only [freshFieldCost, wordBits, cells, fieldNodes, fieldSize, termSizeBound, avgSize,
    abortSize, stride, he]
  exact all.le.trans (Nat.pow_le_pow_right (by omega) (by decide))

end ArithmeticBound

theorem freshArithmeticCost_le :
    ∃ D : ℕ, ∀ {M k_q : ℕ} {ε : ℝ}, 1 ≤ M → 0 < ε → ε ≤ 1 → 2 ≤ (M:ℝ)/ε →
      1 ≤ k_q → 2 ^ k_q ≤ max 2 M → ∀ P : Fin (peelingLevels ε) → ℕ,
      (∀ j, (P j : ℝ) ≤ 2048 * paperLog (max 2 ((M:ℝ) *
        peelingX M (peelingLevels ε - 1 - j.val) * ((2^k_q : ℕ) : ℝ) / stageTVBudget M k_q ε j))) →
      freshArithmeticCost M k_q ε P ≤ freshTotalShots M k_q ε * ((M:ℝ)/ε)^D := by
  refine ⟨(160+atomSize)*4096, ?_⟩
  intro M k_q ε hM hε0 hε1 hMeps2 hkq hkq_le P hP
  let x := (M:ℝ)/ε
  have hx : 2 ≤ x := hMeps2
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hxm : (M:ℝ) ≤ x := le_div_self (by positivity) hε0 hε1
  let y := x^(160+atomSize)
  let R := ⌊y⌋₊
  have hy : (2:ℝ)^150*x^2 ≤ y := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hx 150) (sq_nonneg _)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ hx1 (by omega)
  have hx2 : x ≤ x^2 := by nlinarith
  have bound (n : ℕ) (h : (n:ℝ) ≤ (2:ℝ)^150*x^2) : n ≤ R := Nat.le_floor (h.trans hy)
  have hr : 300 ≤ R := bound 300 (by norm_num; linarith)
  have hat : atomSize ≤ R := by
    apply Nat.le_floor
    refine le_trans (b := (2:ℝ)^atomSize) ?_ ?_
    · exact_mod_cast (Nat.lt_two_pow_self (n := atomSize)).le
    · exact (pow_le_pow_left₀ (by norm_num) hx atomSize).trans
        (pow_le_pow_right₀ hx1 (Nat.le_add_left _ _))
  have hsum := (peeling_fresh_resource_bounds hM hε0 hε1 hMeps2 hkq hkq_le
    freshL2EngineSpec_of_feedbackInfo.hC_fresh).2.2
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hsum (by positivity))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  let q : ℕ := 2^k_q
  let l := peelingLevels ε - 1 - j.val
  let X := peelingX M l
  let fp := freshParams (X : ℝ) (1 / (64 * (q : ℝ))) 1 true
  have hq : 2 ≤ q := Nat.le_self_pow (by omega) 2
  have hX2 : 2 ≤ X := le_trans (by norm_num : 2 ≤ 256) (peelingX_ge_bounds M l).2.1
  have hqX : q ≤ X := hkq_le.trans (max_le hX2 (peelingX_ge_bounds M l).2.2)
  have hqr : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hXr : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX2
  have hqx : (q : ℝ) ≤ x := by
    have : (q:ℝ) ≤ max 2 (M:ℝ) := by exact_mod_cast hkq_le
    exact this.trans (max_le hx hxm)
  have hlog := paperLog_le_self_of_ge_one hx1
  have hX : paperLog (X : ℝ) ≤ 18 * x :=
    (peelingAExp_paperLog_bounds hM l).2.2.2.trans_le
      ((peelingAExp_le_18_paperLog_Meps hM hε0 hε1 hMeps2 j).trans
        (mul_le_mul_of_nonneg_left hlog (by norm_num)))
  have hlogq : paperLog (max 2 ((q : ℝ) * X)) ≤ 36 * x := by
    rw [max_eq_right (hqr.trans (le_mul_of_one_le_right (by positivity) (by linarith : (1 : ℝ) ≤ X)))]
    have hqL : paperLog (q : ℝ) ≤ paperLog (X : ℝ) :=
      WUP.Foundations.paperLog_mono (by positivity) (by exact_mod_cast hqX)
    exact (paperLog_mul_le_add (by linarith : (1 : ℝ) ≤ q) (by linarith : (1 : ℝ) ≤ X)).trans
      (by linarith only [hqL,hX])
  obtain ⟨_,_,_,_,_,hk,hg,hrr,hs,hB,ha⟩ := freshParams_peeling_bounds hq hX2
  have hxlog : 0 ≤ paperLog (X:ℝ) := zero_le_one.trans (paperLog_ge_one _)
  have hr' : (fp.r:ℝ) ≤ 5200 * x * (18*x) := hrr.trans (by gcongr)
  have hs' : (fp.s:ℝ) ≤ 2^22 * x * (18*x) := hs.trans (by gcongr)
  have hB' : (fp.B:ℝ) ≤ 2^60 * (2^22 * x * (18*x)) := by
    refine hB.trans (mul_le_mul ?_ hs' (by positivity) (by positivity))
    linarith only [freshEngineLambda_add_le_pow60]
  have hp' : (P j:ℝ) ≤ 2048 * (50 * x) :=
    (hP j).trans (mul_le_mul_of_nonneg_left
      ((stageLogArg_le_paperLog_Meps hM hε0 hε1 hMeps2 hkq hkq_le j).trans
        (mul_le_mul_of_nonneg_left hlog (by norm_num))) (by norm_num))
  have hstage : freshReportCost M fp.r fp.g fp.s fp.B fp.aStar +
      freshFieldCost M fp.r fp.g fp.B fp.kX fp.aStar (P j) ≤ R^4096 := by
    exact ArithmeticBound.stage hr hat (bound M (by linarith only [hx2,hxm,hx]))
      (bound fp.r (by linarith only [hr',hx2,hx])) (bound fp.g (by linarith only [hg,hX,hx2,hx]))
      (bound fp.s (by linarith only [hs',hx2,hx])) rfl
      (bound fp.B (by linarith only [hB',hx2,hx])) (bound fp.kX (by linarith only [hk,hX,hx2,hx]))
      (bound fp.aStar (by linarith only [ha,hlogq,hx2,hx])) (bound (P j) (by linarith only [hp',hx2,hx]))
  have hc : 1 ≤ freshStageCount q X := by
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le freshL2EngineSpec_of_feedbackInfo.hC_fresh
        (one_le_pow₀ (by linarith only [hqr]))) (one_le_pow₀ (paperLog_ge_one _))
  change (peelingStages M k_q l:ℝ) * ((_ : ℝ) + freshStageCount q X * _) ≤
    (peelingStages M k_q l:ℝ) * freshStageCount q X * x^((160+atomSize)*4096)
  conv_rhs => rw [mul_assoc, pow_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg R) (Nat.floor_le (by positivity : 0 ≤ y)) 4096)
    (by linarith only [hc]))
  have hcast := (Nat.cast_le (α := ℝ)).mpr hstage
  rw [Nat.cast_pow R 4096] at hcast
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hcast (by linarith only [hc]))
  conv_rhs => rw [Nat.cast_add (freshReportCost M fp.r fp.g fp.s fp.B fp.aStar), mul_add]
  exact add_le_add (le_mul_of_one_le_left (by positivity) hc) le_rfl

end WUP.GeneralTomography
