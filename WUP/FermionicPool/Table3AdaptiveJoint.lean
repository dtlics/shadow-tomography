import WUP.FermionicPool.Table3AdaptiveRates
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

private lemma jointCompile
    {n B N M Post : ℕ} {Out : Type} {H : FermionicObjective n}
    {δ copies work : ℝ} (hd : 0 < δ)
    (S : Table3Schedule H Out B) (hB : ∀ p : ℕ, 1 ≤ p → S.Executed p N M Post)
    (E : MState (QubitVec n) → Out → Prop)
    (hc : (N : ℝ) ≤ copies)
    (hw : ((N * realizedShotWorkCap n (Fintype.card H.ι) M
      (Table3Schedule.dyadicPrecisionBits n (Fintype.card H.ι) N δ) + Post : ℕ) : ℝ) ≤ work)
    (hi : ∀ ρ : MState (QubitVec n),
      1 - δ / 2 ≤ probEvent (S.toIdeal.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
        (fun τ => E ρ (AdaptiveBatchProtocol.transcriptOut τ))) :
    ∃ P : Table3Controller n B Out,
      Table3Schedule.ShotTreeSound (Fintype.card H.ι)
        (Table3Schedule.dyadicPrecisionBits n (Fintype.card H.ι) N δ)
        N M Post P.erase S.toIdeal ∧ Rows12Spec P.erase copies work δ E := by
  classical
  let p := Table3Schedule.dyadicPrecisionBits n (Fintype.card H.ι) N δ
  have hp : 1 ≤ p := Nat.succ_pos _
  obtain ⟨P,h⟩ := hB p hp
  refine ⟨P,h,?_⟩
  obtain ⟨ht, hcop, hpk, hor, hwork, htv⟩ := h
  refine ⟨ht, fun τ => (Nat.cast_le.mpr (hcop τ)).trans hc, hpk, hor,
    fun τ => (Nat.cast_le.mpr (hwork τ)).trans hw, fun ρ => ?_⟩
  have hsl := Table3Schedule.dyadicPrecisionBits_slack_le n (Fintype.card H.ι) N hd
  have h := (abs_sub_le_iff.mp ((htv ρ (E ρ)).trans hsl)).2
  exact (show 1 - δ ≤ (1 - δ / 2) - δ / 2 by linarith).trans
    ((sub_le_sub (hi ρ) le_rfl).trans (sub_le_comm.mp h))


def adaptiveWork (n D : ℕ) (L δ copies : ℝ) (post : ℕ → ℕ) : ℝ :=
  rows12Work n D L (paperLog (1 / δ)) + post ⌈copies⌉₊

def AdaptiveJointRows12 {n : ℕ} (B : ℕ) (isOcc : Fin n → Bool)
    (H : FermionicObjective n) (ε δ copies : ℝ) (post : ℕ → ℕ) : Prop :=
  let work := adaptiveWork n (Fintype.card H.ι) (H.lambdaH / ε) δ copies post
  ∃ (N : ℕ) (mode : Bool) (S : Table3Schedule H (Rows12Scores (2*N) n) B)
      (P : Table3Controller n B (Rows12Scores (2*N) n)),
    (N : ℝ) ≤ copies ∧
    Table3Schedule.ShotTreeSound (Fintype.card H.ι)
      (Table3Schedule.dyadicPrecisionBits n (Fintype.card H.ι) N δ)
      N (2 * (2*n)^3+1) (post N) P.erase S.toIdeal ∧
    Rows12Spec P.erase copies work δ (empiricalGood H ε mode) ∧
    JointDecision H ε δ copies work mode P.erase isOcc

theorem row1_adaptive_of_fixed
    {n : ℕ} (hn : 2 ≤ n) {isOcc : Fin n → Bool}
    (hne : (Finset.univ : Finset (ExcitationCandidate n isOcc)).Nonempty)
    (H : FermionicObjective n) (hlam : 0 < H.lambdaH)
    {ε δ : ℝ} (hε : 0 < ε) (hL : 1 ≤ H.lambdaH / ε) (hd : 0 < δ) (hd' : δ < 1)
    (fixedPost matchPost : ℕ → ℕ) (hm : Monotone fixedPost) (hk : Monotone matchPost)
    (hf : FixedAdaptive1 H fixedPost) (hmatch : MatchingAdaptive H (ε/8) (δ/2) matchPost) :
    let L := H.lambdaH / ε
    let s := min (n : ℝ) L
    AdaptiveJointRows12 1 isOcc H ε δ ((32768 * 10 ^ 9) * (n : ℝ) ^ 2 * L ^ 2 * paperLog ((2 + s) / δ))
      (fun N => 2*n*fixedPost N + matchPost N) := by
  intro L s
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have heq : H.lambdaH / (ε / 8) = 8 * L := by unfold L; field_simp
  have h4 : 1 ≤ H.lambdaH / (ε / 8) := by rw [heq]; linarith
  obtain ⟨N, mode, S, hN, hB, hi⟩ :=
    row1FullListAdaptive_exists hn H hlam (by positivity : 0 < ε / 8) h4
      (div_pos hd zero_lt_two) (by linarith) fixedPost matchPost hm hf hmatch
  rw [heq] at hN
  have hs : 1 ≤ s := le_min (by linarith) hL
  have hsn : s ≤ n := min_le_left _ _
  have hs4 : 0 ≤ min (n : ℝ) (8 * L) := le_min (by positivity) (by positivity)
  have hmin : min (n : ℝ) (8 * L) ≤ 8 * s := jointMin (by linarith)
  have hc : (N : ℝ) ≤ (32768 * 10 ^ 9) * (n : ℝ) ^ 2 * L ^ 2 * paperLog ((2 + s) / δ) :=
    hN.trans (jointRate hd hd' (by positivity) (by linarith) (by positivity)
      (by linarith) (by linarith) (by linarith))
  let copies : ℝ := (32768 * 10 ^ 9) * (n : ℝ) ^ 2 * L ^ 2 * paperLog ((2 + s) / δ)
  let post := fun k => 2*n*fixedPost k + matchPost k
  let work := adaptiveWork n (Fintype.card H.ι) L δ copies post
  have hb : ∀ p : ℕ, 1 ≤ p → S.Executed p N (2*(2*n)^3+1) (post N) :=
    fun p hp => (hB p hp).mono le_rfl (by omega) le_rfl
  have hw : ((N * realizedShotWorkCap n (Fintype.card H.ι) (2*(2*n)^3+1)
      (Table3Schedule.dyadicPrecisionBits n (Fintype.card H.ι) N δ) + post N : ℕ) : ℝ) ≤ work := by
    rw [Nat.cast_add]
    have hN' : N ≤ ⌈copies⌉₊ := Nat.cast_le.mp (hc.trans (Nat.le_ceil _))
    refine add_le_add ?_ (Nat.cast_le.mpr (Nat.add_le_add
      (Nat.mul_le_mul_left _ (hm hN')) (hk hN')))
    have hp := jointPoly (Post := 0) (M := 2*(2*n)^3+1) hn (Fintype.card H.ι)
      hL hd hd' (by positivity) le_rfl (by linarith) (by linarith)
      (by norm_num) hc le_rfl (Nat.zero_le _)
    rw [Nat.add_zero] at hp
    exact hp
  have hi' : ∀ ρ : MState (QubitVec n),
      1 - δ / 2 ≤ probEvent (S.toIdeal.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
        (fun τ => empiricalGood H ε mode ρ (AdaptiveBatchProtocol.transcriptOut τ)) := by
    intro ρ
    refine jointTransfer (hi ρ) ?_
    intro t ht
    simpa only [empiricalGood, show ε / 8 / 2 = ε / 16 by ring] using ht
  obtain ⟨P,hP,hr⟩ := jointCompile hd S hb (empiricalGood H ε mode) hc hw hi'
  exact ⟨N,mode,S,P,hc,hP,hr,jointDecision_exists hn hne H hlam hε hL mode P.erase hc hr⟩

theorem row2_adaptive_of_fixed
    {n : ℕ} (hn : 2 ≤ n) {isOcc : Fin n → Bool}
    (hne : (Finset.univ : Finset (ExcitationCandidate n isOcc)).Nonempty)
    (H : FermionicObjective n) (hlam : 0 < H.lambdaH)
    {ε δ : ℝ} (hε : 0 < ε) (hL : 1 ≤ H.lambdaH / ε) (hd : 0 < δ) (hd' : δ < 1)
    (fixedPost matchPost : ℕ → ℕ) (hm : Monotone fixedPost) (hk : Monotone matchPost)
    (hf : FixedAdaptive2 H fixedPost) (hmatch : MatchingAdaptive H (ε/8) (δ/2) matchPost) :
    let L := H.lambdaH / ε
    let s := min (n : ℝ) L
    AdaptiveJointRows12 2 isOcc H ε δ ((32768 * (3 * 10 ^ 8)) * s ^ 2 * L ^ 2 * paperLog ((n : ℝ) / δ))
      (fun N => 2*n*fixedPost N + matchPost N) := by
  intro L s
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have heq : H.lambdaH / (ε / 8) = 8 * L := by unfold L; field_simp
  have h4 : 1 ≤ H.lambdaH / (ε / 8) := by rw [heq]; linarith
  obtain ⟨N, mode, S, hN, hB, hi⟩ :=
    row2FullListAdaptive_exists hn H hlam (by positivity : 0 < ε / 8) h4
      (div_pos hd zero_lt_two) (by linarith) fixedPost matchPost hm hf hmatch
  rw [heq] at hN
  have hs : 1 ≤ s := le_min (by linarith) hL
  have hsn : s ≤ n := min_le_left _ _
  have hs4 : 0 ≤ min (n : ℝ) (8 * L) := le_min (by positivity) (by positivity)
  have hmin : min (n : ℝ) (8 * L) ≤ 8 * s := jointMin (by linarith)
  have hc : (N : ℝ) ≤ (32768 * (3 * 10 ^ 8)) * s ^ 2 * L ^ 2 * paperLog ((n : ℝ) / δ) :=
    hN.trans (jointRate hd hd' hs4 hmin (by positivity)
      (by linarith) (by linarith) (by linarith))
  let copies : ℝ := (32768 * (3 * 10 ^ 8)) * s ^ 2 * L ^ 2 * paperLog ((n : ℝ) / δ)
  let post := fun k => 2*n*fixedPost k + matchPost k
  let work := adaptiveWork n (Fintype.card H.ι) L δ copies post
  have hb : ∀ p : ℕ, 1 ≤ p → S.Executed p N (2*(2*n)^3+1) (post N) :=
    fun p hp => (hB p hp).mono le_rfl (by omega) le_rfl
  have hw : ((N * realizedShotWorkCap n (Fintype.card H.ι) (2*(2*n)^3+1)
      (Table3Schedule.dyadicPrecisionBits n (Fintype.card H.ι) N δ) + post N : ℕ) : ℝ) ≤ work := by
    rw [Nat.cast_add]
    have hN' : N ≤ ⌈copies⌉₊ := Nat.cast_le.mp (hc.trans (Nat.le_ceil _))
    refine add_le_add ?_ (Nat.cast_le.mpr (Nat.add_le_add
      (Nat.mul_le_mul_left _ (hm hN')) (hk hN')))
    have hp := jointPoly (Post := 0) (M := 2*(2*n)^3+1) hn (Fintype.card H.ι)
      hL hd hd' (by linarith) hsn (by linarith) (by linarith)
      (by norm_num) hc le_rfl (Nat.zero_le _)
    rw [Nat.add_zero] at hp
    exact hp
  have hi' : ∀ ρ : MState (QubitVec n),
      1 - δ / 2 ≤ probEvent (S.toIdeal.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
        (fun τ => empiricalGood H ε mode ρ (AdaptiveBatchProtocol.transcriptOut τ)) := by
    intro ρ
    refine jointTransfer (hi ρ) ?_
    intro t ht
    simpa only [empiricalGood, show ε / 8 / 2 = ε / 16 by ring] using ht
  obtain ⟨P,hP,hr⟩ := jointCompile hd S hb (empiricalGood H ε mode) hc hw hi'
  exact ⟨N,mode,S,P,hc,hP,hr,jointDecision_exists hn hne H hlam hε hL mode P.erase hc hr⟩

end WUP.FermionicPool
