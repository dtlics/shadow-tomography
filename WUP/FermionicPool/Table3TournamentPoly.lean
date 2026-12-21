import WUP.FermionicPool.Table3TournamentClass

/-! Explicit polynomial bounds for all stages of the implemented tournament.
R bounds the norm to accuracy ratio and L bounds the binary log failure budget. -/
noncomputable section
namespace WUP.FermionicPool.Tournament
open WUP.Foundations
set_option maxHeartbeats 1800000

def decisionPoly (m W : ℕ) :=
  let A := 1+3*m+W
  m * (5*(4*W)+2*A+16*W^2) +
    ((32*m*W^2+(32*m+24)*W+2*m*A) + ((33*m*m+4*m+4)*W+8*m*m*A))

lemma decision_le (m W : ℕ) (hw : 1 ≤ W) :
    decisionWork m W ≤ decisionPoly m W := by
  have ha : sramAddrWidth (3*m) ≤ 1+3*m :=
    max_le (by omega) ((Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le).trans (by omega))
  unfold decisionPoly decisionWork preloadCellCost table3ThresholdSortCost
    sramAluCost sramMulCost sramMemOpCost sramWordWidth
  simp only [max_eq_right hw]
  gcongr

def copiesPoly (n m R L : ℕ) :=
  8*10^11*(n*m)*L*(2*n*R^2)

def precisionPoly (n D N L b : ℕ) :=
  2*(N+1)*(2*D+4*n^2+1) + (L+(b+9)) + 1

lemma precision_le (n D N L b : ℕ) {δ : ℝ} (hd : 0 < δ)
    (hl : paperLog (1/δ) ≤ L) :
    Table3Schedule.dyadicPrecisionBits n D N (risk δ b) ≤ precisionPoly n D N L b := by
  have hi : 1/δ ≤ (2:ℝ)^L := by
    calc
      _ = (2:ℝ) ^ Real.logb 2 (1/δ) :=
        (Real.rpow_logb (by norm_num) (by norm_num) (by positivity)).symm
      _ ≤ (2:ℝ) ^ (L:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num)
        ((le_max_right _ _).trans hl)
      _ = _ := Real.rpow_natCast _ _
  unfold Table3Schedule.dyadicPrecisionBits precisionPoly
  apply Nat.add_le_add_right
  apply Nat.clog_le_of_le_pow
  rw [Nat.ceil_le, pow_add, pow_add, pow_add]
  let a := 2*(N+1)*(2*D+4*n^2+1)
  have ha : 2*max (N:ℝ) 1*(2*D+4*(n:ℝ)^2+1) ≤ (↑(2^a : ℕ) : ℝ) := by
    refine le_trans ?_ (Nat.cast_le.mpr Nat.lt_two_pow_self.le)
    unfold a
    push_cast
    gcongr
    exact max_le (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) N])
  unfold risk
  rw [zpow_neg, zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), zpow_natCast]
  change _ ≤ (↑(2^a * (2^L * (2^b * 2^9)) : ℕ) : ℝ)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
  have hi' : 1/δ ≤ (↑(2^L : ℕ) : ℝ) := by push_cast; exact hi
  refine le_trans ?_ (mul_le_mul ha (mul_le_mul_of_nonneg_right hi' (by positivity))
    (by positivity) (by positivity))
  push_cast
  norm_num
  field_simp
  ring_nf
  norm_num


variable {n m b R L : ℕ} (H : FermionicObjective n) (I : Finset (Fin (2*n)))
    {ε δ : ℝ}

lemma copies_le_poly (hn : 1 ≤ n) (he : 0 < ε) (hd : 0 < δ) (hd' : δ < 1)
    (hr : H.lambdaH/ε ≤ R) (hl : paperLog (1/δ) ≤ L)
    (hb : b < Nat.clog 2 m) :
    copyCap H I m ε δ b ≤ copiesPoly n m R L := by
  have hm : 1 ≤ m := (Nat.one_le_pow _ _ (by decide : 0 < 2)).trans
    ((Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp hb).le
  have hs : Real.sqrt ((n:ℝ)*m) ≤ n*(m:ℝ) := by
    have hp : 1 ≤ (n:ℝ)*m := by exact_mod_cast Nat.mul_le_mul hn hm
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith⟩
  have ht : ∑ i ∈ I, (H.commonWeight i / ε)^2 ≤ 2*(n:ℝ)*(R:ℝ)^2 := by
    calc
      _ ≤ ∑ _i : Fin (2*n), (R:ℝ)^2 := by
        refine le_trans (Finset.sum_le_sum (g := fun _ => (R:ℝ)^2) ?_) (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) ?_)
        · intro i _
          exact pow_le_pow_left₀ (div_nonneg (H.commonWeight_nonneg i) he.le)
            ((div_le_div_of_nonneg_right (H.commonWeight_le_lambdaH i) he.le).trans hr) _
        · intros; positivity
      _ = _ := by simp
  have hlog := paperLog_pos (1/δ)
  apply (Nat.cast_le (α := ℝ)).mp
  refine le_trans (Nat.cast_le.mpr (Finset.single_le_sum
    (f := copyCap H I m ε δ) (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr hb)))
    ((total_copies hn H I hm hd hd').trans ?_)
  unfold copiesPoly
  push_cast
  gcongr
  norm_num

lemma norm_le_poly (hh : 0 < H.lambdaH) (he : 0 < ε) (hr : H.lambdaH/ε ≤ R)
    (hb : b < Nat.clog 2 m) :
    normBits (2*(H.lambdaH / min (factor b*ε) H.lambdaH)) ≤ 16*(40*m*R+1) := by
  have hpow : (2:ℝ)^b ≤ m := by
    exact_mod_cast ((Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp hb).le
  have hf : 1 / factor b ≤ 40*(m:ℝ) := by
    calc
      _ = 40*((9/10:ℝ)⁻¹)^b := by unfold factor; rw [inv_pow]; ring
      _ ≤ 40*(2:ℝ)^b := by gcongr; norm_num
      _ ≤ _ := by gcongr
  unfold normBits
  refine (Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le).trans ?_
  rw [Nat.ceil_le]
  push_cast
  rw [← mul_assoc]
  norm_num
  have hp := factor_pos b
  rcases le_total (factor b*ε) H.lambdaH with ha|ha
  · rw [min_eq_left ha, show H.lambdaH/(factor b*ε) =
      (1/factor b)*(H.lambdaH/ε) by ring]
    have := mul_le_mul hf hr (by positivity) (by positivity)
    linarith
  · rw [min_eq_right ha, div_self hh.ne']
    nlinarith [show 0 ≤ 40*(m:ℝ)*R by positivity]

def stagePoly (n D m R L b : ℕ) :=
  let N := copiesPoly n m R L
  let Q := 2*N + 4 + 16*(40*m*R+1)
  sampleWork n D N (precisionPoly n D N L b) +
    3*(n*n+(n*n)*(n*n))*Dedicated.perCost Q (2*N) +
    decisionPoly m (decisionWidth m (Q+5))

/-- Each stage charges all index plans, even when its copy budget is zero. -/
theorem stagePoly_includes_plans (n D m R L b : ℕ) :
    2*n * indexPlanWork n ≤ stagePoly n D m R L b := by
  unfold stagePoly
  dsimp only
  unfold sampleWork
  exact le_trans (Nat.le_add_right _ _) ((Nat.le_add_left _ _).trans
    ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))

theorem workCap_poly (hn : 1 ≤ n) (hh : 0 < H.lambdaH)
    (he : 0 < ε) (hd : 0 < δ) (hd' : δ < 1)
    (hr : H.lambdaH/ε ≤ R) (hl : paperLog (1/δ) ≤ L)
    (hb : b < Nat.clog 2 m) :
    workCap H I m ε δ b ≤ stagePoly n (Fintype.card H.ι) m R L b := by
  let D := Fintype.card H.ι
  let N := copiesPoly n m R L
  have hN := copies_le_poly H I hn he hd hd' hr hl hb
  have hp := (precision_le n D (copyCap H I m ε δ b) L b hd hl).trans
    (show precisionPoly n D (copyCap H I m ε δ b) L b ≤ precisionPoly n D N L b by
      unfold precisionPoly N; gcongr)
  have hq := norm_le_poly H hh he hr hb
  unfold workCap stagePoly
  dsimp only
  refine (paidWork_mono n D _ hN le_rfl hp).trans ?_
  unfold paidWork
  refine Nat.add_le_add (Nat.add_le_add le_rfl ?_) ((decisionWork_mono le_rfl
    (show dedicatedBits (2*N) (H.lambdaH / min (factor b*ε) H.lambdaH) ≤ 2*N+4+16*(40*m*R+1)+5 by
      unfold dedicatedBits scoreBits; gcongr)).trans (decision_le _ _ ?_))
  · unfold dedicatedRecordCost Dedicated.perCost Dedicated.width ScoreCircuit.dotCost scoreBits
    gcongr
  · unfold decisionWidth; omega


def roundsPoly (n D m R L : ℕ) := m * stagePoly n D m R L m

theorem rounds_poly (m : ℕ) (hn : 1 ≤ n) (hh : 0 < H.lambdaH)
    (he : 0 < ε) (hd : 0 < δ) (hd' : δ < 1)
    (hr : H.lambdaH/ε ≤ R) (hl : paperLog (1/δ) ≤ L) :
    (∑ b ∈ Finset.range (Nat.clog 2 m), (workCap H I m ε δ b : ℝ)) ≤
      (roundsPoly n (Fintype.card H.ι) m R L : ℝ) := by
  have hm : Nat.clog 2 m ≤ m := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  rw [← Nat.cast_sum, Nat.cast_le]
  refine (Finset.sum_le_sum (g := fun _ => stagePoly n (Fintype.card H.ι) m R L m)
    (fun b hb => (workCap_poly H I hn hh he hd hd' hr hl
      (Finset.mem_range.mp hb)).trans ?_)).trans ?_
  · have hb' := (Finset.mem_range.mp hb).le.trans hm
    unfold stagePoly
    dsimp only
    unfold sampleWork realizedShotWorkCap realizedShotBitOpsCap precisionPoly
    gcongr
  · simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, roundsPoly]
    exact Nat.mul_le_mul_right _ hm

def rowPoly (n D R L : ℕ) := (2*n+1)*roundsPoly n D (2*n^3) R (L+1)

theorem row1Work_poly (hn : 1 ≤ n) (hh : 0 < H.lambdaH)
    (he : 0 < ε) (hd : 0 < δ) (hd' : δ < 1)
    (hr : H.lambdaH/ε ≤ R) (hl : paperLog (1/δ) ≤ L) :
    row1Work H ε δ ≤ (rowPoly n (Fintype.card H.ι) R L : ℝ) := by
  have hl' : paperLog (1/(δ/2)) ≤ ((L+1:ℕ):ℝ) := by
    rw [show 1/(δ/2) = 1/δ*2 by ring, Nat.cast_add, Nat.cast_one]
    refine (paperLog_mul_le ((one_le_div hd).mpr hd'.le) (by norm_num)).trans
      (add_le_add hl ?_)
    rw [paperLog_eq_logb le_rfl, Real.logb_self_eq_one (by norm_num)]
  unfold row1Work rowPoly classWork
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  exact mul_le_mul_of_nonneg_left
    (rounds_poly H _ _ hn hh he (by positivity) (by linarith) hr hl') (by positivity)

end WUP.FermionicPool.Tournament


namespace WUP.FermionicPool.Tournament

set_option maxHeartbeats 2400000 in
theorem roundsPoly_mono {n D m m' R L : ℕ} (hm : m ≤ m') :
    roundsPoly n D m R L ≤ roundsPoly n D m' R L := by
  have hc : copiesPoly n m R L ≤ copiesPoly n m' R L := by unfold copiesPoly; gcongr
  have hp : precisionPoly n D (copiesPoly n m R L) L m ≤
      precisionPoly n D (copiesPoly n m' R L) L m' := by unfold precisionPoly; gcongr
  have hq : 2*copiesPoly n m R L + 4 + 16*(40*m*R+1) ≤
      2*copiesPoly n m' R L + 4 + 16*(40*m'*R+1) := by gcongr
  unfold roundsPoly stagePoly
  dsimp only
  refine Nat.mul_le_mul hm (Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_)
  · unfold sampleWork realizedShotWorkCap realizedShotBitOpsCap
    gcongr
  · unfold Dedicated.perCost Dedicated.width ScoreCircuit.dotCost
    gcongr
  · unfold decisionPoly decisionWidth
    dsimp only
    gcongr

end WUP.FermionicPool.Tournament
