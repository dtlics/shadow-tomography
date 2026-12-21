import WUP.PauliTomography.StructuralMain1Bridge
import WUP.PauliTomography.PairCompiledCore

namespace WUP.PauliTomography
open BigOperators Set WUP.Foundations WUP.WeakMeasurement WUP.InfoGain WUP.FeedbackInfo

def pairVoteMeanRat {V : ℕ} (uExp : ℕ) (x : Fin V → Qubit) : RatPair :=
  ((RatPair.sumFin fun j => RatPair.ofInt (if x j = 0 then 1 else -1)).divSafe
    ((RatPair.ofNat 2).mul (RatPair.ofPow2Neg uExp))).divSafe (RatPair.ofNat V)

lemma pairVoteMeanRat_toReal {V : ℕ} (uExp : ℕ) (x : Fin V → Qubit) :
    (pairVoteMeanRat uExp x).toReal = (V : ℝ)⁻¹ *
      ∑ j : Fin V, WUP.WeakMeasurement.qubitSign (x j) / (2 * (2 : ℝ) ^ (-(uExp : ℤ))) := by
  unfold pairVoteMeanRat
  simp only [RatPair.toReal_divSafe_all, RatPair.toReal_mul, RatPair.toReal_sumFin,
    RatPair.toReal_ofNat, RatPair.toReal_ofPow2Neg, RatPair.toReal_ofInt,
    WUP.WeakMeasurement.qubitSign, apply_ite Int.cast, Int.cast_neg, Int.cast_one, Nat.cast_ofNat]
  rw [← Finset.sum_div, div_eq_mul_inv _ (V : ℝ), mul_comm]

noncomputable def detPairPred {m r : ℕ} (Y : Fin (2 * rotStep r 1 + 1) → Fin m → RatPair)
    (j : Fin (2 * rotStep r 1 + 1)) (i : Fin m) : RatPair :=
  pathPredRat r 2 (fun k => Y ⟨k.val, by rw [rotStep_one_eq]; exact k.isLt⟩ i)
    ⟨j.val, by rw [← rotStep_one_eq]; exact j.isLt⟩

lemma detPairPred_toReal {m r : ℕ} (hr : 2 ≤ r)
    (Y : Fin (2 * rotStep r 1 + 1) → Fin m → RatPair)
    (y : Fin (2 * rotStep r 1 + 1) → Fin m → ℝ)
    (h : ∀ k i, (Y k i).toReal = y k i)
    (j : Fin (2 * rotStep r 1 + 1)) (hj : 0 < j.val) :
    (fun i => (detPairPred Y j i).toReal) = pathPred (rotp r 2 1) y j := by
  funext i
  unfold detPairPred pathPred
  rw [pathPredRat_toReal (by norm_num : 1 ≤ 2) hr _ j hj]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [h]

noncomputable def detPairReading {n m G : ℕ} (a : ℝ) (tExp uExp : ℕ)
    (bun : PairSavedBundle n m G) (p z : Fin m → RatPair) (k : ℕ)
    (out : pairTransitionStepV a ((2 : ℝ) ^ (-(uExp : ℤ))) bun k) (i : Fin m) : RatPair :=
  let B := if k = 0 then rotStep (pauliR a) 1 * pairB a else pairB a
  let M := if k = 0 then max 1 (Nat.ceil (1 / bun.t)) else max 1 (Nat.ceil (1 / ((2 : ℝ) ^ (-(uExp : ℤ)))))
  let e : (Σ _ : Fin m, Fin 1) ≃ Fin (∑ _ : Fin m, (1 : ℕ)) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma])
  have hB : 0 < B := by
    have hr : 1 ≤ pauliR a := le_max_left 1 _
    dsimp only [B, pairB]
    rw [rotStep_one_eq]
    split_ifs
    · exact Nat.mul_pos (by omega) (le_max_left 1 _)
    · exact le_max_left 1 _
  have hM : 0 < M := by dsimp only [M]; split_ifs <;> exact le_max_left 1 _
  pairReadoutStepRat (if k = 0 then (p i).divSafe (z i) else RatPair.ofNat 1)
    (if k = 0 then tExp else uExp) B M hB hM (fun l => out l (e ⟨i, 0⟩))

lemma detPairReading_toReal {n m G : ℕ} (a : ℝ) (tExp uExp : ℕ)
    (bun : PairSavedBundle n m G) (ht : bun.t = (2 : ℝ) ^ (-(tExp : ℤ)))
    (p z : Fin m → RatPair) (k : ℕ)
    (out : pairTransitionStepV a ((2 : ℝ) ^ (-(uExp : ℤ))) bun k) (i : Fin m) :
    (detPairReading a tExp uExp bun p z k out i).toReal =
      pairStepReading a ((2 : ℝ) ^ (-(uExp : ℤ))) bun
        (fun j => (p j).toReal) (fun j => (z j).toReal) k out i := by
  let e : (Σ _ : Fin m, Fin 1) ≃ Fin (∑ _ : Fin m, (1 : ℕ)) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma])
  have hf : Finset.univ.filter (fun q => (e.symm q).1 = i) = {e ⟨i, 0⟩} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rw [← e.symm_apply_eq]
    generalize e.symm q = x
    rcases x with ⟨j, l⟩
    have hl : l = 0 := Subsingleton.elim _ _
    simp [hl]
  unfold detPairReading pairStepReading
  dsimp only
  rw [pairReadoutStepRat_toReal]
  have hd : (if k = 0 then (p i).divSafe (z i) else RatPair.ofNat 1).toReal =
      if k = 0 then (p i).toReal / (z i).toReal else 1 := by
    split_ifs <;> simp [RatPair.toReal_divSafe_all, RatPair.toReal_ofNat]
  have hu : (2 : ℝ) ^ (-((if k = 0 then tExp else uExp : ℕ) : ℤ)) =
      if k = 0 then bun.t else (2 : ℝ) ^ (-(uExp : ℤ)) := by split_ifs <;> simp [ht]
  rw [hd, hu]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hf, Finset.sum_singleton]
  simp [e]

end WUP.PauliTomography
