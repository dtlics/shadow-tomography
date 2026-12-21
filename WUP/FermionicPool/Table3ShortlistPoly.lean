import WUP.FermionicPool.Table3DedicatedShortlist

noncomputable section
namespace WUP.FermionicPool.Dedicated
open WUP.Foundations Table3Schedule
set_option maxHeartbeats 1200000

/-- A polynomial majorant for generating the shortlist, including the
    sampling, sign routing, preparation and stable RAM ranking. -/
def shortPoly (n D L d : ℕ) : ℝ :=
  let X := n + D + L + d
  let N := 10^17 * X^5
  let K := n*n + (n*n)*(n*n)
  let W := 2*N + 16*L + 10 + 8 + 3*K
  ((N * realizedShotWorkCap n D (2*(2*n)^3+1) (250*10^17*X) + firstPost n D N : ℕ) : ℝ)
    + dedicatedRecordWork n (2*N) L + ((256*(K+1)^2*W^2 : ℕ) : ℝ)

lemma candidateCount (n : ℕ) (isOcc : Fin n → Bool) :
    (Finset.univ : Finset (ExcitationCandidate n isOcc)).toList.length ≤
      n*n + (n*n)*(n*n) := by
  classical
  rw [Finset.length_toList, Finset.card_univ, Fintype.card_congr ExcitationCandidate.equivSubtype,
    Fintype.card_sum]
  have h (α : Type) [Fintype α] (p : α → Prop) [Fintype (Subtype p)] :
      Fintype.card (Subtype p) ≤ Fintype.card α :=
    Fintype.card_le_of_injective _ Subtype.val_injective
  refine Nat.add_le_add ((h _ _).trans ?_) ((h _ _).trans ?_) <;>
    simp only [Fintype.card_prod, Fintype.card_fin, le_refl]

theorem shortlistWork_poly {n : ℕ} (hn : 2 ≤ n) (isOcc : Fin n → Bool)
    (H : FermionicObjective n) {ε δ : ℝ} (hε : 0 < ε) (hL : 1 ≤ H.lambdaH / ε)
    (hLn : H.lambdaH / ε < (n : ℝ)) (hd : 0 < δ) (hd' : δ < 1)
    {d : ℕ} (hld : paperLog (1/δ) ≤ d) :
    shortlistWork isOcc H ε δ ≤
      shortPoly n (Fintype.card H.ι) ⌈H.lambdaH/ε⌉₊ d := by
  let L := H.lambdaH/ε
  let D := Fintype.card H.ι
  let X := (n:ℝ) + D + L + paperLog (1/δ)
  let Y := n + D + ⌈L⌉₊ + d
  let N := firstN H ε δ
  let U := 10^17 * Y^5
  let K := (Finset.univ : Finset (ExcitationCandidate n isOcc)).toList.length
  let J := n*n + (n*n)*(n*n)
  have hJ : K ≤ J := candidateCount n isOcc
  have hL' : 0 < L := by linarith
  have hD := Nat.cast_nonneg (α := ℝ) D
  have hlog := paperLog_ge_one (1/δ)
  have hXY : X ≤ Y := by
    unfold X Y
    push_cast
    gcongr; apply Nat.le_ceil
  have hX : L ≤ X := by unfold X; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hlog' : paperLog ((n:ℝ)/(L*δ)) ≤ 10*X := by
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hv := paperLog_mul_le hn' (show 1 ≤ 1/δ by rw [one_le_div hd]; linarith)
    rw [mul_one_div] at hv
    have hm := paperLog_mono (by positivity : 0 < (n:ℝ)/(L*δ))
      (div_le_div_of_nonneg_left (by positivity) hd (by nlinarith : δ ≤ L*δ))
    unfold X
    linarith [paperLog_le_two_mul hn']
  have hN : (N:ℝ) ≤ 10^17 * X^5 := by
    have hr := stageRates hn H hε hL hLn hd hd'
    have hs : 0 ≤ secondN H ε δ := by
      have := paperLog_pos (1 / (δ/2))
      unfold secondN
      dsimp only
      positivity
    have ht : 0 < paperLog ((n:ℝ)/(L*δ)) := paperLog_pos _
    calc
      _ ≤ 3 * 10^13 * L^4 * paperLog ((n:ℝ)/(L*δ)) :=
        (le_add_of_nonneg_right hs).trans hr
      _ ≤ 3 * 10^13 * X^4 * (10*X) := by gcongr
      _ = 3 * 10^14 * X^5 := by ring
      _ ≤ _ := by have := hL'.trans_le hX; gcongr; norm_num
  have hu : N ≤ U := by
    apply (Nat.cast_le (α := ℝ)).mp
    unfold U
    push_cast
    exact hN.trans (by have := hL'.trans_le hX; gcongr; norm_num)
  have hp : dyadicPrecisionBits n D N δ ≤ 250*10^17*Y := by
    apply (Nat.cast_le (α := ℝ)).mp
    have ht := dyadicPrecisionBits_poly_le n D N hn hL hd hd' (by norm_num : (1:ℝ) ≤ 10^17) hN
    push_cast
    exact ht.trans (by gcongr; norm_num)
  have hW : decisionWidth K (dedicatedBits (2*N) L) ≤
      2*U + 16*⌈L⌉₊ + 10 + 8 + 3*J := by
    have hb : dedicatedBits (2*N) L ≤ 2*U + 16*⌈L⌉₊ + 10 := by
      apply (Nat.cast_le (α := ℝ)).mp
      push_cast
      refine (dedicatedBits_le _ hL).trans ?_
      push_cast
      gcongr
      exact Nat.le_ceil _
    unfold decisionWidth
    gcongr
  unfold shortlistWork shortPoly
  dsimp only
  refine add_le_add (add_le_add (Nat.cast_le.mpr ?_) ?_)
    (Nat.cast_le.mpr ((dedicatedTopK_cost K (dedicatedBits (2*N) L)).trans ?_))
  · unfold firstWork
    dsimp only
    refine Nat.add_le_add (Nat.mul_le_mul hu ?_)
      (Nat.mul_le_mul_left _ (pairsSelPost_mono le_rfl le_rfl hu))
    unfold realizedShotWorkCap realizedShotBitOpsCap
    gcongr
  · refine (dedicatedRecordCost_le n (2*N) hL).trans ?_
    refine dedicatedRecordWork_mono (by positivity) (by positivity) hL'.le le_rfl ?_ (Nat.le_ceil _)
    have hNU : (N : ℝ) ≤ U := Nat.cast_le.mpr hu
    unfold U Y at hNU
    push_cast at hNU ⊢
    gcongr
  · gcongr

end WUP.FermionicPool.Dedicated
