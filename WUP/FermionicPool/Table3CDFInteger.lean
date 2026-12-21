import WUP.FermionicPool.Table3ShotsBase
import WUP.FermionicPool.UpperFullList

/-! # Exact integer evaluation of the dyadic term weights -/

namespace WUP.FermionicPool.CDFInteger

open WUP.Foundations WUP.GeneralTomography

variable {D : ℕ}

/-- Difference of adjacent integer CDF entries at precision `p`. -/
def weight (v : Fin D → ℕ) (p : ℕ) (j : Fin D) : ℕ :=
  ((∑ l : Fin D, if l.val < j.val + 1 then v l else 0) * 2 ^ p / (∑ l, v l)) -
  ((∑ l : Fin D, if l.val < j.val then v l else 0) * 2 ^ p / (∑ l, v l))

private theorem total_eq (v : Fin D → ℕ) (q : ProbDistribution (Fin D))
    {d : ℝ} (hd : 0 < d) (hq : ∀ a, (q a : ℝ) = (v a : ℝ) / d) :
    ((∑ a, v a : ℕ) : ℝ) = d := by
  have hn : (∑ a, (q a : ℝ)) = 1 := q.normalized
  simp_rw [hq] at hn
  rw [← Finset.sum_div, div_eq_iff hd.ne', one_mul] at hn
  rw [Nat.cast_sum]
  exact hn

theorem total_pos (v : Fin D → ℕ) (q : ProbDistribution (Fin D))
    (h : ∃ d : ℝ, 0 < d ∧ ∀ a, (q a : ℝ) = (v a : ℝ) / d) :
    0 < ∑ a, v a := by
  obtain ⟨d, hd, hq⟩ := h
  have hp : 0 < ((∑ a, v a : ℕ) : ℝ) := (total_eq v q hd hq).symm ▸ hd
  exact_mod_cast hp

private theorem div_floor (a b : ℕ) (hb : 0 < b) :
    a / b = Nat.floor ((a : ℝ) / (b : ℝ)) := by
  have hbr : 0 < (b : ℝ) := by exact_mod_cast hb
  symm
  apply (Nat.floor_eq_iff (div_nonneg (Nat.cast_nonneg a) hbr.le)).mpr
  constructor
  · rw [le_div_iff₀ hbr]
    exact_mod_cast Nat.div_mul_le_self a b
  · rw [div_lt_iff₀ hbr]
    exact_mod_cast (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self (a / b))

theorem prefix_eq (v : Fin D → ℕ) (q : ProbDistribution (Fin D))
    (h : ∃ d : ℝ, 0 < d ∧ ∀ a, (q a : ℝ) = (v a : ℝ) / d)
    (p : ℕ) (k : Fin (D + 1)) :
    (∑ l : Fin D, if l.val < k.val then v l else 0) * 2 ^ p / (∑ l, v l) =
      Nat.floor (cumProb q k * (2 : ℝ) ^ p) := by
  rw [div_floor _ _ (total_pos v q h)]
  obtain ⟨d, hd, hq⟩ := h
  have hc : cumProb q k =
      ((∑ l : Fin D, if l.val < k.val then v l else 0 : ℕ) : ℝ) / d := by
    rw [cumProb, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hlt : a.val < k.val <;> simp [hlt, hq]
  rw [hc, div_mul_eq_mul_div, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, total_eq v q hd hq]

/-- Normalization determines the denominator, including at the final endpoint. -/
theorem weight_eq (v : Fin D → ℕ) (q : ProbDistribution (Fin D))
    (h : ∃ d : ℝ, 0 < d ∧ ∀ a, (q a : ℝ) = (v a : ℝ) / d)
    (p : ℕ) (j : Fin D) :
    weight v p j = roundCumProbWeightNat q p j := by
  have hhi := prefix_eq v q h p j.succ
  have hlo := prefix_eq v q h p j.castSucc
  simp only [Fin.val_succ, Fin.val_castSucc] at hhi hlo
  unfold weight roundCumProbWeightNat
  rw [hhi, hlo]
  dsimp only
  split_ifs with hlast
  · rw [hlast, cumProb_last, one_mul]
    have he : (2 : ℝ) ^ p = ((2 ^ p : ℕ) : ℝ) := by simp
    rw [he, Nat.floor_natCast]
  · rfl

variable {n : ℕ} (H : FermionicObjective n)

noncomputable def indexVector (i : Fin (2 * n)) (v : H.ι → ℕ)
    (j : Fin (Fintype.card H.ι)) : ℕ :=
  if i ∈ H.supp ((Fintype.equivFin H.ι).symm j) then v ((Fintype.equivFin H.ι).symm j) else 0

noncomputable def objectiveVector (v : H.ι → ℕ) (j : Fin (Fintype.card H.ι)) : ℕ :=
  v ((Fintype.equivFin H.ι).symm j)

section Index

variable (i : Fin (2 * n)) (hi : 0 < H.commonWeight i)
    (v : H.ι → ℕ) (hv : ∃ d : ℝ, 0 < d ∧ ∀ a, |H.coeff a| = (v a : ℝ) / d)

include hv in
theorem indexProportional :
    ∃ d : ℝ, 0 < d ∧ ∀ j,
      (ProbDistribution.congr (Fintype.equivFin H.ι) (H.indexTermDist i hi) j : ℝ) =
        (indexVector H i v j : ℝ) / d := by
  obtain ⟨d, hd, hcoeff⟩ := hv
  refine ⟨d * H.commonWeight i, mul_pos hd hi, fun j => ?_⟩
  let a := (Fintype.equivFin H.ι).symm j
  change (if i ∈ H.supp a then |H.coeff a| / H.commonWeight i else 0) =
    ((if i ∈ H.supp a then v a else 0 : ℕ) : ℝ) / _
  by_cases hm : i ∈ H.supp a <;> simp [hm, hcoeff, div_div]

include hi hv in
theorem indexVector_pos : 0 < ∑ j, indexVector H i v j :=
  total_pos _ _ (indexProportional H i hi v hv)

include hv in
theorem indexWeight_eq (p : ℕ) (j : Fin (Fintype.card H.ι)) :
    weight (indexVector H i v) p j =
      roundCumProbWeightNat (ProbDistribution.congr (Fintype.equivFin H.ι)
        (H.indexTermDist i hi)) p j :=
  weight_eq _ _ (indexProportional H i hi v hv) p j

end Index

section Objective

variable (hlam : 0 < H.lambdaH)
    (v : H.ι → ℕ) (hv : ∃ d : ℝ, 0 < d ∧ ∀ a, |H.coeff a| = (v a : ℝ) / d)

include hv in
theorem objectiveProportional :
    ∃ d : ℝ, 0 < d ∧ ∀ j,
      (ProbDistribution.congr (Fintype.equivFin H.ι) (objectiveTermDist H hlam) j : ℝ) =
        (objectiveVector H v j : ℝ) / d := by
  obtain ⟨d, hd, hcoeff⟩ := hv
  refine ⟨d * H.lambdaH, mul_pos hd hlam, fun j => ?_⟩
  let a := (Fintype.equivFin H.ι).symm j
  change |H.coeff a| / H.lambdaH = (v a : ℝ) / _
  rw [hcoeff, div_div]

include hlam hv in
theorem objectiveVector_pos : 0 < ∑ j, objectiveVector H v j :=
  total_pos _ _ (objectiveProportional H hlam v hv)

include hv in
theorem objectiveWeight_eq (p : ℕ) (j : Fin (Fintype.card H.ι)) :
    weight (objectiveVector H v) p j =
      roundCumProbWeightNat (ProbDistribution.congr (Fintype.equivFin H.ι)
        (objectiveTermDist H hlam)) p j :=
  weight_eq _ _ (objectiveProportional H hlam v hv) p j

end Objective

end WUP.FermionicPool.CDFInteger
