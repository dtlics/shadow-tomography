import WUP.FermionicPool.Table3TournamentRates

/-! # Resource envelope for class-wise and final tournaments -/

noncomputable section
namespace WUP.FermionicPool.Tournament
open WUP.Foundations

variable {n : ℕ} (H : FermionicObjective n)

/-- A common upper bound for every class and the final tournament. -/
def classWork (ε δ : ℝ) : ℝ :=
  ∑ b ∈ Finset.range (Nat.clog 2 (2*n^3)),
    (workCap H Finset.univ (2*n^3) ε (δ/2) b : ℝ)

def row1Work (ε δ : ℝ) : ℝ :=
  (2 * (n : ℝ) + 1) * classWork H ε δ

def classCopies (I : Finset (Fin (2*n))) (ε δ : ℝ) : ℝ :=
  32 * 10^11 * (n : ℝ)^2 * paperLog (1/δ) * ∑ i ∈ I, (H.commonWeight i/ε)^2

def lowIndices (j : Fin (2*n)) : Finset (Fin (2*n)) :=
  Finset.univ.filter (fun i => H.commonWeight i ≤ H.commonWeight j)

theorem classWork_le (I : Finset (Fin (2*n))) {m : ℕ} (hm : m ≤ 2*n^3)
    (ε : ℝ) {δ : ℝ} (hd : 0 < δ) (hd' : δ < 1) :
    (∑ b ∈ Finset.range (Nat.clog 2 m), (workCap H I m ε (δ/2) b : ℝ)) ≤
      classWork H ε δ := by
  unfold classWork
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.clog_mono_right 2 hm)) (fun _ _ _ => Nat.cast_nonneg _))
  apply Finset.sum_le_sum
  intro b _
  obtain ⟨hp, hp'⟩ := risk_bounds (half_pos hd) (by linarith) b
  have ha := factor_pos b
  have hlog : 0 ≤ Real.log (2 / risk (δ/2) b) + 1 :=
    add_nonneg (Real.log_nonneg (by rw [one_le_div hp]; linarith)) zero_le_one
  have hs : sizeCap m b ≤ sizeCap (2*n^3) b :=
    Nat.div_le_div_right (by omega)
  have hsum : (∑ i ∈ I, (H.commonWeight i / ε) ^ 2) ≤
      ∑ i : Fin (2*n), (H.commonWeight i / ε) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  have hN : copyCap H I m ε (δ/2) b ≤ copyCap H Finset.univ (2*n^3) ε (δ/2) b := by
    apply Nat.floor_mono
    gcongr
  have hbits : Table3Schedule.dyadicPrecisionBits n (Fintype.card H.ι)
        (copyCap H I m ε (δ/2) b) (risk (δ/2) b) ≤
      Table3Schedule.dyadicPrecisionBits n (Fintype.card H.ι)
        (copyCap H Finset.univ (2*n^3) ε (δ/2) b) (risk (δ/2) b) := by
    unfold Table3Schedule.dyadicPrecisionBits
    refine Nat.add_le_add_right (Nat.clog_mono_right _ (Nat.ceil_mono ?_)) _
    gcongr
  apply Nat.cast_le.mpr
  exact paidWork_mono n (Fintype.card H.ι) _ hN hm hbits

theorem classCopies_le (I : Finset (Fin (2*n))) {m : ℕ} (hm : m ≤ 2*n^3)
    (ε : ℝ) {δ : ℝ} (hδ0 : 0 < δ) :
    8 * 10 ^ 11 * Real.sqrt ((n : ℝ) * m) * paperLog (1/(δ/2)) *
      (∑ i ∈ I, (H.commonWeight i/ε)^2) ≤ classCopies H I ε δ := by
  have hpl2 : paperLog (1 / (δ / 2)) ≤ 2 * paperLog (1 / δ) := by
    have heq : 1 / (δ / 2) = 2 * (1 / δ) := by field_simp [hδ0.ne']
    rw [heq]; unfold paperLog
    have h1 : 1 ≤ max 1 (Real.logb 2 (1 / δ)) := le_max_left _ _
    refine max_le (by linarith) ?_
    rw [Real.logb_mul (by norm_num) (div_pos one_pos hδ0).ne', Real.logb_self_eq_one (by norm_num)]
    linarith [le_max_right 1 (Real.logb 2 (1 / δ))]
  have hsq : Real.sqrt ((n : ℝ) * m) ≤ 2 * (n : ℝ)^2 := by
    have hc : (m : ℝ) ≤ 2 * (n : ℝ)^3 := by exact_mod_cast hm
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    nlinarith only [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg n),
      pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 4]
  unfold classCopies
  apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 8 * 10 ^ 11))
    hpl2 (paperLog_pos _).le (by positivity)).trans ?_
  exact le_of_eq (by ring)

theorem classCopies_total {ε : ℝ} (hε : 0 < ε) (hlam : 0 < H.lambdaH) (δ : ℝ) :
    (∑ j, classCopies H (lowIndices H j) ε δ) + classCopies H Finset.univ ε δ ≤
      2 * 10^14 * (n : ℝ)^2 * (H.lambdaH / ε)^2 * paperLog (1/δ) := by
  let L := H.lambdaH / ε
  let Ij := lowIndices H
  have hL : 0 < L := div_pos hlam hε
  have hdouble_sum : ∑ j : Fin (2 * n), ∑ i ∈ Ij j, (H.commonWeight i / ε) ^ 2 ≤ 16 * L ^ 2 := by
    have hterm_j : ∀ j : Fin (2 * n), ∑ i ∈ Ij j, (H.commonWeight i / ε) ^ 2 ≤
        (H.commonWeight j / ε) * ∑ i : Fin (2 * n), (H.commonWeight i / ε) := by
      intro j; rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun i hi => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
          mul_nonneg (div_nonneg (H.commonWeight_nonneg j) hε.le)
            (div_nonneg (H.commonWeight_nonneg i) hε.le))
      rw [sq]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (Finset.mem_filter.mp hi).2 hε.le)
        (div_nonneg (H.commonWeight_nonneg i) hε.le)
    have hsum_u : ∑ i : Fin (2 * n), (H.commonWeight i / ε) ≤ 4 * L := by
      rw [← Finset.sum_div]
      calc (∑ i : Fin (2 * n), H.commonWeight i) / ε ≤ (4 * H.lambdaH) / ε :=
            div_le_div_of_nonneg_right H.sum_commonWeight_le hε.le
        _ = 4 * L := by dsimp [L]; ring
    calc ∑ j : Fin (2 * n), ∑ i ∈ Ij j, (H.commonWeight i / ε) ^ 2
        ≤ ∑ j : Fin (2 * n), (H.commonWeight j / ε) * ∑ i : Fin (2 * n), (H.commonWeight i / ε) :=
          Finset.sum_le_sum fun j _ => hterm_j j
      _ = (∑ j : Fin (2 * n), (H.commonWeight j / ε)) * (∑ i : Fin (2 * n), (H.commonWeight i / ε)) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (4 * L) * (4 * L) := mul_le_mul hsum_u hsum_u
          (Finset.sum_nonneg fun i _ => div_nonneg (H.commonWeight_nonneg i) hε.le) (by positivity)
      _ = 16 * L ^ 2 := by ring
  have hsum_sq : ∑ i : Fin (2 * n), (H.commonWeight i / ε) ^ 2 ≤ 4 * L ^ 2 := by
    simp_rw [div_pow, ← Finset.sum_div]
    calc (∑ i : Fin (2 * n), (H.commonWeight i) ^ 2) / ε ^ 2
        ≤ (4 * H.lambdaH ^ 2) / ε ^ 2 := div_le_div_of_nonneg_right H.sum_commonWeight_sq_le (sq_nonneg ε)
      _ = 4 * L ^ 2 := by dsimp [L]; rw [div_pow]; ring
  unfold classCopies
  rw [← Finset.mul_sum, ← mul_add]
  have hp := paperLog_pos (1/δ)
  refine (mul_le_mul_of_nonneg_left (add_le_add hdouble_sum hsum_sq)
    (by positivity : (0 : ℝ) ≤ 32 * 10^11 * (n : ℝ)^2 * paperLog (1/δ))).trans ?_
  calc
    _ = 64 * 10^12 * (n : ℝ)^2 * (H.lambdaH / ε)^2 * paperLog (1/δ) := by unfold L; ring
    _ ≤ _ := by gcongr ?_ * _ * _ * _; norm_num

end WUP.FermionicPool.Tournament
