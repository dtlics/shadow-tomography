import WUP.FermionicPool.Table3EmpiricalRates
import WUP.FermionicPool.Table3JointDecision
import WUP.FermionicPool.Table3Structural

/-! # Rows 1 and 2 with a finite full-list termination path
The acquisition transcript retains the empirical signs. A fixed Boolean circuit
takes these signs and the objective numerators to RAM. The final program
unpacks the inputs and computes the signed gradients and maximizing index.
-/
noncomputable section
namespace WUP.FermionicPool
open BigOperators Matrix WUP.Foundations
open scoped Classical ComplexOrder Kronecker RealInnerProductSpace Matrix.Norms.L2Operator
set_option maxHeartbeats 1600000

private lemma jointPoly {n N M Post : ℕ} (hn : 2 ≤ n)
    (D : ℕ) {L δ a y C : ℝ} (hL : 1 ≤ L) (hd : 0 < δ) (hd' : δ < 1)
    (ha : 0 ≤ a) (han : a ≤ n) (hy : 0 < y) (hyn : y ≤ 2 + n)
    (hc : C ≤ 10 ^ 16)
    (hN : (N : ℝ) ≤ C * a ^ 2 * L ^ 2 * paperLog (y / δ))
    (hM : M ≤ 2 * (2 * n) ^ 3 + 1)
    (hPost : Post ≤ 512 * (2 * n) ^ 6 * (N + 1)) :
    ((N * realizedShotWorkCap n D M (Table3Schedule.dyadicPrecisionBits n D N δ) + Post : ℕ) : ℝ)
      ≤ rows12Work n D L (paperLog (1 / δ)) := by
  let X := (n : ℝ) + D + L + paperLog (1 / δ)
  have hd1 := paperLog_ge_one (1 / δ)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have haX : a ≤ X := by unfold X; linarith [Nat.cast_nonneg (α := ℝ) D]
  have hLX : L ≤ X := by unfold X; linarith [Nat.cast_nonneg (α := ℝ) D]
  have hX : 0 ≤ X := ha.trans haX
  have hlog : paperLog (y / δ) ≤ 10 * X := by
    have h₁ := paperLog_mono (div_pos hy hd) (div_le_div_of_nonneg_right hyn hd.le)
    have h₂ := paperLog_mul_le (show (1 : ℝ) ≤ 2 + n by linarith)
      (show 1 ≤ 1 / δ by rw [one_le_div hd]; exact hd'.le)
    rw [mul_one_div] at h₂
    unfold X
    linarith [paperLog_le_two_mul (show (1 : ℝ) ≤ 2 + n by linarith), Nat.cast_nonneg (α := ℝ) D]
  have hN' : (N : ℝ) ≤ 10 ^ 17 * X ^ 5 := by
    have hlog0 := paperLog_pos (y / δ)
    calc
      _ ≤ C * a ^ 2 * L ^ 2 * paperLog (y / δ) := hN
      _ ≤ (10 : ℝ) ^ 16 * X ^ 2 * X ^ 2 * (10 * X) := by gcongr
      _ = _ := by ring
  have hp := dyadicPrecisionBits_poly_le n D N hn hL hd hd' (by norm_num : (1 : ℝ) ≤ 10 ^ 17) hN'
  have hM' : (M : ℝ) ≤ 2 * (2 * (n : ℝ)) ^ 3 + 1 := by exact_mod_cast hM
  have hPost' : (Post : ℝ) ≤ 512 * (2 * (n : ℝ)) ^ 6 * (10 ^ 17 * X ^ 5 + 1) := by
    refine le_trans (Nat.cast_le.mpr hPost) ?_
    push_cast
    gcongr
  unfold realizedShotWorkCap realizedShotBitOpsCap rows12Work
  push_cast
  gcongr

private lemma jointLog {x y δ : ℝ} (hd : 0 < δ) (hd' : δ < 1)
    (hx : 0 < x) (hy : 1 ≤ y) (hxy : x ≤ 8 * y) :
    paperLog (x / (δ / 2)) ≤ 8 * paperLog (y / δ) := by
  have h : x / (δ / 2) ≤ 16 * (y / δ) := by
    rw [div_le_iff₀ (by positivity : 0 < δ / 2)]
    field_simp
    linarith
  have h₁ := paperLog_mono (by positivity) h
  have h₂ := paperLog_mul_le (by norm_num : (1 : ℝ) ≤ 16)
    (show 1 ≤ y / δ by rw [one_le_div hd]; linarith)
  have h₃ : paperLog 16 = 4 := by
    rw [paperLog_eq_logb (by norm_num), show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num,
      Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    norm_num
  linarith [paperLog_ge_one (y / δ)]

private lemma jointRate {a a' L x y δ C : ℝ} (hd : 0 < δ) (hd' : δ < 1)
    (ha : 0 ≤ a') (ha' : a' ≤ 8 * a) (hC : 0 ≤ C)
    (hx : 0 < x) (hy : 1 ≤ y) (hxy : x ≤ 8 * y) :
    C * a' ^ 2 * (8 * L) ^ 2 * paperLog (x / (δ / 2)) ≤
      (32768 * C) * a ^ 2 * L ^ 2 * paperLog (y / δ) := by
  have hp := paperLog_pos (x / (δ / 2))
  have hl := jointLog hd hd' hx hy hxy
  calc
    _ ≤ C * (8 * a) ^ 2 * (8 * L) ^ 2 * (8 * paperLog (y / δ)) := by gcongr
    _ = _ := by ring

private lemma jointMin {n L : ℝ} (hn : 1 ≤ n) :
    min n (8 * L) ≤ 8 * min n L := by
  rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 8)]
  exact min_le_min (by linarith) le_rfl

private lemma jointTransfer {α : Type} [Fintype α] {p : ProbDistribution α}
    {E F : α → Prop} {dE : DecidablePred E} {dF : DecidablePred F}
    {r : ℝ} (h : r ≤ @probEvent α _ p E dE) (hEF : ∀ x, E x → F x) :
    r ≤ @probEvent α _ p F dF :=
  h.trans (@probEvent_mono α _ p E F dE dF hEF)

private lemma jointCompile (lib : PureShotLibrary)
    {n B N M Post : ℕ} {Out : Type} {H : FermionicObjective n}
    {δ copies work : ℝ} (hd : 0 < δ)
    (S : Table3Schedule H Out B) (hB : S.Bounded N M Post)
    (E : MState (QubitVec n) → Out → Prop)
    (hc : (N : ℝ) ≤ copies)
    (hw : ((N * realizedShotWorkCap n (Fintype.card H.ι) M
      (Table3Schedule.dyadicPrecisionBits n (Fintype.card H.ι) N δ) + Post : ℕ) : ℝ) ≤ work)
    (hi : ∀ ρ : MState (QubitVec n),
      1 - δ / 2 ≤ probEvent (S.toIdeal.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
        (fun τ => E ρ (AdaptiveBatchProtocol.transcriptOut τ))) :
    Rows12Spec (S.toPureCliffordRealizedWith lib
      (Table3Schedule.dyadicPrecisionBits n (Fintype.card H.ι) N δ)) copies work δ E := by
  classical
  let p := Table3Schedule.dyadicPrecisionBits n (Fintype.card H.ι) N δ
  have hp : 1 ≤ p := Nat.succ_pos _
  obtain ⟨ht, hcop, hpk, hor, hwork, htv⟩ :=
    Table3Schedule.toPureCliffordRealizedWith_sound lib S p hp hB
  refine ⟨ht, fun τ => (Nat.cast_le.mpr (hcop τ)).trans hc, hpk, hor,
    fun τ => (Nat.cast_le.mpr (hwork τ)).trans hw, fun ρ => ?_⟩
  have hsl := Table3Schedule.dyadicPrecisionBits_slack_le n (Fintype.card H.ι) N hd
  have h := (abs_sub_le_iff.mp ((htv ρ (E ρ)).trans hsl)).2
  exact (show 1 - δ ≤ (1 - δ / 2) - δ / 2 by linarith).trans
    ((sub_le_sub (hi ρ) le_rfl).trans (sub_le_comm.mp h))


def JointRows12 {n : ℕ} (B : ℕ) (isOcc : Fin n → Bool)
    (H : FermionicObjective n) (ε δ copies : ℝ) : Prop :=
  let work := rows12Work n (Fintype.card H.ι) (H.lambdaH / ε) (paperLog (1 / δ))
  ∃ (N : ℕ) (mode : Bool) (S : Table3Schedule H (Rows12Scores (2*N) n) B),
    let P := S.toPureCliffordRealized (Table3Schedule.dyadicPrecisionBits n (Fintype.card H.ι) N δ)
    (N : ℝ) ≤ copies ∧ Rows12Spec P copies work δ (empiricalGood H ε mode) ∧
    JointDecision H ε δ copies work mode P isOcc

theorem table3_row1_joint
    {n : ℕ} (hn : 2 ≤ n) {isOcc : Fin n → Bool}
    (hne : (Finset.univ : Finset (ExcitationCandidate n isOcc)).Nonempty)
    (H : FermionicObjective n) (hlam : 0 < H.lambdaH)
    {ε δ : ℝ} (hε : 0 < ε) (hL : 1 ≤ H.lambdaH / ε) (hd : 0 < δ) (hd' : δ < 1) :
    let L := H.lambdaH / ε
    let s := min (n : ℝ) L
    JointRows12 1 isOcc H ε δ ((32768 * 10 ^ 9) * (n : ℝ) ^ 2 * L ^ 2 * paperLog ((2 + s) / δ)) := by
  intro L s
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have heq : H.lambdaH / (ε / 8) = 8 * L := by unfold L; field_simp
  have h4 : 1 ≤ H.lambdaH / (ε / 8) := by rw [heq]; linarith
  obtain ⟨N, mode, S, hN, hB, hi⟩ :=
    row1FullListEmpirical_exists hn H hlam (by positivity : 0 < ε / 8) h4
      (div_pos hd zero_lt_two) (by linarith)
  rw [heq] at hN
  have hs : 1 ≤ s := le_min (by linarith) hL
  have hsn : s ≤ n := min_le_left _ _
  have hs4 : 0 ≤ min (n : ℝ) (8 * L) := le_min (by positivity) (by positivity)
  have hmin : min (n : ℝ) (8 * L) ≤ 8 * s := jointMin (by linarith)
  have hc : (N : ℝ) ≤ (32768 * 10 ^ 9) * (n : ℝ) ^ 2 * L ^ 2 * paperLog ((2 + s) / δ) :=
    hN.trans (jointRate hd hd' (by positivity) (by linarith) (by positivity)
      (by linarith) (by linarith) (by linarith))

  let work := rows12Work n (Fintype.card H.ι) L (paperLog (1 / δ))
  let P := S.toPureCliffordRealized (Table3Schedule.dyadicPrecisionBits n (Fintype.card H.ι) N δ)
  refine ⟨N, mode, S, hc, ?_⟩
  suffices hr : Rows12Spec P ((32768 * 10 ^ 9) * (n : ℝ) ^ 2 * L ^ 2 * paperLog ((2 + s) / δ)) work δ (empiricalGood H ε mode) from
    ⟨hr, jointDecision_exists hn hne H hlam hε hL mode P hc hr⟩
  refine jointCompile pureShotLibrary hd S hB (empiricalGood H ε mode) hc ?_ ?_
  · refine jointPoly hn _ hL hd hd' (by positivity) le_rfl (by linarith) (by linarith)
      (by norm_num) hc (by omega) ?_
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega)
      (Nat.pow_le_pow_right (by omega) (by omega)))
  · intro ρ
    refine jointTransfer (hi ρ) ?_
    intro t ht
    simpa only [empiricalGood, show ε / 8 / 2 = ε / 16 by ring] using ht

theorem table3_row2_joint
    {n : ℕ} (hn : 2 ≤ n) {isOcc : Fin n → Bool}
    (hne : (Finset.univ : Finset (ExcitationCandidate n isOcc)).Nonempty)
    (H : FermionicObjective n) (hlam : 0 < H.lambdaH)
    {ε δ : ℝ} (hε : 0 < ε) (hL : 1 ≤ H.lambdaH / ε) (hd : 0 < δ) (hd' : δ < 1) :
    let L := H.lambdaH / ε
    let s := min (n : ℝ) L
    JointRows12 2 isOcc H ε δ ((32768 * (3 * 10 ^ 8)) * s ^ 2 * L ^ 2 * paperLog ((n : ℝ) / δ)) := by
  intro L s
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have heq : H.lambdaH / (ε / 8) = 8 * L := by unfold L; field_simp
  have h4 : 1 ≤ H.lambdaH / (ε / 8) := by rw [heq]; linarith
  obtain ⟨N, mode, S, hN, hB, hi⟩ :=
    row2FullListEmpirical_exists hn H hlam (by positivity : 0 < ε / 8) h4
      (div_pos hd zero_lt_two) (by linarith)
  rw [heq] at hN
  have hs : 1 ≤ s := le_min (by linarith) hL
  have hsn : s ≤ n := min_le_left _ _
  have hs4 : 0 ≤ min (n : ℝ) (8 * L) := le_min (by positivity) (by positivity)
  have hmin : min (n : ℝ) (8 * L) ≤ 8 * s := jointMin (by linarith)
  have hc : (N : ℝ) ≤ (32768 * (3 * 10 ^ 8)) * s ^ 2 * L ^ 2 * paperLog ((n : ℝ) / δ) :=
    hN.trans (jointRate hd hd' hs4 hmin (by positivity)
      (by linarith) (by linarith) (by linarith))

  let work := rows12Work n (Fintype.card H.ι) L (paperLog (1 / δ))
  let P := S.toPureCliffordRealized (Table3Schedule.dyadicPrecisionBits n (Fintype.card H.ι) N δ)
  refine ⟨N, mode, S, hc, ?_⟩
  suffices hr : Rows12Spec P ((32768 * (3 * 10 ^ 8)) * s ^ 2 * L ^ 2 * paperLog ((n : ℝ) / δ)) work δ (empiricalGood H ε mode) from
    ⟨hr, jointDecision_exists hn hne H hlam hε hL mode P hc hr⟩
  refine jointCompile pureShotLibrary hd S hB (empiricalGood H ε mode) hc ?_ ?_
  · refine jointPoly hn _ hL hd hd' (by linarith) hsn (by linarith) (by linarith)
      (by norm_num) hc le_rfl ?_
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega)
      (Nat.pow_le_pow_right (by omega) (by omega)))
  · intro ρ
    refine jointTransfer (hi ρ) ?_
    intro t ht
    simpa only [empiricalGood, show ε / 8 / 2 = ε / 16 by ring] using ht

end WUP.FermionicPool
