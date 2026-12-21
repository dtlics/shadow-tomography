import WUP.FermionicPool.Table3ShotCompiler
import WUP.FermionicPool.Table3Normalized
import WUP.FermionicPool.Table3Row12Selection

/-! # Structural Table 3 rows 1 and 2

Reserve half of the probability budget for dyadic sampling. For signed lists
also reserve half of the word error budget for fixed-point quantization.
The tree certificate covers quantum steps. The signed decoder has its own
RAM certificate for normalized, quantized inputs. Other classical decisions
use the bounds supplied by the original schedules.
-/
noncomputable section
namespace WUP.FermionicPool

open BigOperators Matrix WUP.Foundations
open scoped Classical ComplexOrder Kronecker RealInnerProductSpace Matrix.Norms.L2Operator

/-- Common work majorant for both sampling schedules, before final decoding. -/
def rows12Work (n D L d : ℝ) : ℝ :=
  let X := n + D + L + d
  let N := 10 ^ 17 * X ^ 5
  let M := 2 * (2 * n) ^ 3 + 1
  let p := 250 * 10 ^ 17 * X
  N * ((16 * n ^ 2 + 18 * n + 4) +
    (20000 * (D + M + n + 1) ^ 2 * (p + D + M + n + 48) ^ 2 +
     1000000000 * (p + D + M + n + 48) ^ 8)) +
    512 * (2 * n) ^ 6 * (N + 1)

private lemma rows12Poly {n N M Post : ℕ} (hn : 2 ≤ n)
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

private lemma rows12Log {x y δ : ℝ} (hd : 0 < δ) (hd' : δ < 1)
    (hx : 0 < x) (hy : 1 ≤ y) (hxy : x ≤ 4 * y) :
    paperLog (x / (δ / 2)) ≤ 4 * paperLog (y / δ) := by
  have h : x / (δ / 2) ≤ 8 * (y / δ) := by
    rw [div_le_iff₀ (by positivity : 0 < δ / 2)]
    field_simp
    linarith
  have h₁ := paperLog_mono (by positivity) h
  have h₂ := paperLog_mul_le (by norm_num : (1 : ℝ) ≤ 8)
    (show 1 ≤ y / δ by rw [one_le_div hd]; linarith)
  have h₃ : paperLog 8 = 3 := by
    rw [paperLog_eq_logb (by norm_num), show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num,
      Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    norm_num
  linarith [paperLog_ge_one (y / δ)]

private lemma rows12ListRate {a a' L x y δ C : ℝ} (hd : 0 < δ) (hd' : δ < 1)
    (ha : 0 ≤ a') (ha' : a' ≤ 4 * a) (hC : 0 ≤ C)
    (hx : 0 < x) (hy : 1 ≤ y) (hxy : x ≤ 4 * y) :
    C * a' ^ 2 * (4 * L) ^ 2 * paperLog (x / (δ / 2)) ≤
      (1024 * C) * a ^ 2 * L ^ 2 * paperLog (y / δ) := by
  have hp := paperLog_pos (x / (δ / 2))
  have hl := rows12Log hd hd' hx hy hxy
  calc
    _ ≤ C * (4 * a) ^ 2 * (4 * L) ^ 2 * (4 * paperLog (y / δ)) := by gcongr
    _ = _ := by ring

private lemma rows12Min {n L : ℝ} (hn : 1 ≤ n) :
    min n (4 * L) ≤ 4 * min n L := by
  rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 4)]
  exact min_le_min (by linarith) le_rfl

private lemma rows12SelRate {a L y δ C : ℝ} (hd : 0 < δ) (hd' : δ < 1)
    (hC : 0 ≤ C) (hy : 1 ≤ y) :
    C * a ^ 2 * L ^ 2 * paperLog (y / (δ / 2)) ≤
      (4 * C) * a ^ 2 * L ^ 2 * paperLog (y / δ) := by
  have hl := rows12Log hd hd' (show 0 < y by linarith) hy (by linarith)
  calc
    _ ≤ C * a ^ 2 * L ^ 2 * (4 * paperLog (y / δ)) := by gcongr
    _ = _ := by ring

/-- Worst-case transcript resources and success on the same distribution. -/
def Rows12Spec {n B : ℕ} {Out : Type}
    (P : CostedBatchProtocol (QubitVec n) Out B) (copies work δ : ℝ)
    (E : MState (QubitVec n) → Out → Prop) : Prop :=
  IsPureCliffordRealizedTree P ∧
  (∀ τ : P.Transcript, (P.transcriptCopies τ : ℝ) ≤ copies) ∧
  (∀ τ : P.Transcript, P.transcriptPeakQubits τ ≤ B * n) ∧
  (∀ τ : P.Transcript, P.transcriptOracleCalls τ = 0) ∧
  (∀ τ : P.Transcript, (P.transcriptWork τ : ℝ) ≤ work) ∧
  ∀ ρ : MState (QubitVec n),
    1 - δ ≤ probEvent (P.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
      (fun τ => E ρ (CostedBatchProtocol.transcriptOut τ))

private lemma rows12Transfer {α : Type} [Fintype α] {p : ProbDistribution α}
    {E F : α → Prop} {dE : DecidablePred E} {dF : DecidablePred F}
    {r : ℝ} (h : r ≤ @probEvent α _ p E dE) (hEF : ∀ x, E x → F x) :
    r ≤ @probEvent α _ p F dF :=
  h.trans (@probEvent_mono α _ p E F dE dF hEF)

private lemma rows12Compile (lib : PureShotLibrary)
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

def Rows12Selection {n : ℕ} (B : ℕ) (isOcc : Fin n → Bool) (H : FermionicObjective n)
    (ε δ copies : ℝ) : Prop :=
  ∃ P : CostedBatchProtocol (QubitVec n) (ExcitationCandidate n isOcc) B,
    Rows12Spec P copies (rows12Work n (Fintype.card H.ι) (H.lambdaH / ε) (paperLog (1 / δ))) δ
      (fun ρ out => ∀ c : ExcitationCandidate n isOcc, |c.grad H ρ| ≤ |out.grad H ρ| + ε)

theorem row1SelectionStructuralWith (lib : PureShotLibrary)
    {n : ℕ} (hn : 2 ≤ n) {isOcc : Fin n → Bool}
    (hne : (Finset.univ : Finset (ExcitationCandidate n isOcc)).Nonempty)
    (H : FermionicObjective n) (hlam : 0 < H.lambdaH)
    {ε δ : ℝ} (hε : 0 < ε) (hL : 1 ≤ H.lambdaH / ε) (hd : 0 < δ) (hd' : δ < 1) :
    let L := H.lambdaH / ε
    Rows12Selection 1 isOcc H ε δ ((4 * 10 ^ 14) * (n : ℝ) ^ 2 * L ^ 2 * paperLog (1 / δ)) := by
  intro L
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨N, S, hN, hB, hi⟩ :=
    row1SelectionSched_exists hn hne H hlam hε hL (div_pos hd zero_lt_two) (by linarith)
  have hy : (1 : ℝ) ≤ 1 := le_rfl
  have hc : (N : ℝ) ≤ (4 * 10 ^ 14) * (n : ℝ) ^ 2 * L ^ 2 * paperLog (1 / δ) :=
    hN.trans (rows12SelRate hd hd' (by positivity) hy)
  refine ⟨_, rows12Compile lib hd S hB _ hc ?_ (fun ρ => rows12Transfer (hi ρ) (fun _ h => h))⟩
  exact rows12Poly hn _ hL hd hd' (by positivity) le_rfl one_pos (by linarith)
    (by norm_num) hc (by omega) le_rfl

theorem row2SelectionStructuralWith (lib : PureShotLibrary)
    {n : ℕ} (hn : 2 ≤ n) {isOcc : Fin n → Bool}
    (hne : (Finset.univ : Finset (ExcitationCandidate n isOcc)).Nonempty)
    (H : FermionicObjective n) (hlam : 0 < H.lambdaH)
    {ε δ : ℝ} (hε : 0 < ε) (hL : 1 ≤ H.lambdaH / ε) (hd : 0 < δ) (hd' : δ < 1) :
    let L := H.lambdaH / ε
    let s := min (n : ℝ) L
    Rows12Selection 2 isOcc H ε δ ((4 * 10 ^ 15) * s ^ 2 * L ^ 2 * paperLog (((n : ℝ) / s) / δ)) := by
  intro L s
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨N, S, hN, hB, hi⟩ :=
    row2SelectionSched_exists hn hne H hlam hε hL (div_pos hd zero_lt_two) (by linarith)
  have hs : 1 ≤ s := le_min (by linarith) hL
  have hsn : s ≤ n := min_le_left _ _
  have hy : 1 ≤ (n : ℝ) / s := (one_le_div (by linarith : 0 < s)).mpr hsn
  have hyn : (n : ℝ) / s ≤ 2 + n :=
    (div_le_self (by positivity) hs).trans (by linarith)
  have hs0 : 0 < s := by linarith
  rw [show (n : ℝ) / (s * (δ / 2)) = (n : ℝ) / s / (δ / 2) by field_simp] at hN
  have hc : (N : ℝ) ≤ (4 * 10 ^ 15) * s ^ 2 * L ^ 2 * paperLog (((n : ℝ) / s) / δ) :=
    hN.trans (rows12SelRate hd hd' (by positivity) hy)
  refine ⟨_, rows12Compile lib hd S hB _ hc ?_ (fun ρ => rows12Transfer (hi ρ) (fun _ h => h))⟩
  exact rows12Poly hn _ hL hd hd' (by linarith) hsn (by linarith) hyn
    (by norm_num) hc le_rfl le_rfl

abbrev Rows12Words (n : ℕ) := Finset (Fin (2 * n)) → ℝ
abbrev Rows12Answer {n : ℕ} (isOcc : Fin n → Bool) :=
  (ExcitationCandidate n isOcc → ℝ) × ExcitationCandidate n isOcc

def Rows12Good {n : ℕ} {isOcc : Fin n → Bool} (H : FermionicObjective n) (ε : ℝ)
    (ρ : MState (QubitVec n)) (out : Rows12Answer isOcc) : Prop :=
  (∀ c : ExcitationCandidate n isOcc, |out.1 c - c.grad H ρ| ≤ ε / 2) ∧
  (∀ c : ExcitationCandidate n isOcc, |c.grad H ρ| ≤ |out.2.grad H ρ| + ε)

def Rows12WordsGood {n : ℕ} (H : FermionicObjective n) (ε : ℝ)
    (ρ : MState (QubitVec n)) (w : Rows12Words n) : Prop :=
  ∀ T : Finset (Fin (2 * n)), (T.card = 2 ∨ T.card = 4) →
    |w T - gradVal H.mat ρ (majoranaWordHerm n T)| ≤ ε / 8

/-- The output protocol is the actual compiled schedule with the specified decoder. -/
def Rows12Decoded (lib : PureShotLibrary) {n : ℕ} (B : ℕ) {isOcc : Fin n → Bool}
    (H : FermionicObjective n) (ε δ copies : ℝ)
    (b : ℕ) (g : Rows12Words n → Rows12Answer isOcc) : Prop :=
  ∃ (N : ℕ) (S : Table3Schedule H (Rows12Words n) B),
    Rows12Spec ((Table3Schedule.schedMap g b S).toPureCliffordRealizedWith lib
      (Table3Schedule.dyadicPrecisionBits n (Fintype.card H.ι) N δ))
      copies (rows12Work n (Fintype.card H.ι) (H.lambdaH / ε) (paperLog (1 / δ)) + b)
      δ (Rows12Good H ε)

private lemma compileRows12Decoded (lib : PureShotLibrary)
    {n B N M Post : ℕ} {isOcc : Fin n → Bool} {H : FermionicObjective n}
    {ε δ copies : ℝ} (hd : 0 < δ)
    (S : Table3Schedule H (Rows12Words n) B) (hB : S.Bounded N M Post)
    (b : ℕ) (g : Rows12Words n → Rows12Answer isOcc)
    (hg : ∀ w ρ, Rows12WordsGood H ε ρ w → Rows12Good H ε ρ (g w))
    (hc : (N : ℝ) ≤ copies)
    (hw : ((N * realizedShotWorkCap n (Fintype.card H.ι) M
      (Table3Schedule.dyadicPrecisionBits n (Fintype.card H.ι) N δ) + Post : ℕ) : ℝ) ≤
        rows12Work n (Fintype.card H.ι) (H.lambdaH / ε) (paperLog (1 / δ)))
    (hi : ∀ ρ : MState (QubitVec n),
      1 - δ / 2 ≤ probEvent (S.toIdeal.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
        (fun τ => Rows12WordsGood H ε ρ (AdaptiveBatchProtocol.transcriptOut τ))) :
    Rows12Decoded lib B H ε δ copies b g := by
  classical
  refine ⟨N, S, rows12Compile lib hd _ (Table3Schedule.schedMap_bounded g b hB)
    (Rows12Good H ε) hc ?_ ?_⟩
  · rw [← Nat.add_assoc, Nat.cast_add]
    exact add_le_add hw le_rfl
  · intro ρ
    rw [probEvent_protocol_eq (Table3Schedule.schedMap_toIdeal g b S) _ (Rows12Good H ε ρ),
      probEvent_protocolMap (E := Rows12Good H ε ρ)]
    exact (hi ρ).trans (probEvent_mono _ fun _ h => hg _ ρ h)

theorem row1DecodedWith (lib : PureShotLibrary)
    {n : ℕ} (hn : 2 ≤ n) {isOcc : Fin n → Bool}
    (H : FermionicObjective n) (hlam : 0 < H.lambdaH)
    {ε δ : ℝ} (hε : 0 < ε) (hL : 1 ≤ H.lambdaH / ε) (hd : 0 < δ) (hd' : δ < 1)
    (b : ℕ) (g : Rows12Words n → Rows12Answer isOcc)
    (hg : ∀ w ρ, Rows12WordsGood H ε ρ w → Rows12Good H ε ρ (g w)) :
    let L := H.lambdaH / ε
    let s := min (n : ℝ) L
    Rows12Decoded lib 1 H ε δ ((1024 * 10 ^ 9) * (n : ℝ) ^ 2 * L ^ 2 * paperLog ((2 + s) / δ)) b g := by
  intro L s
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have heq : H.lambdaH / (ε / 4) = 4 * L := by unfold L; field_simp
  have h4 : 1 ≤ H.lambdaH / (ε / 4) := by rw [heq]; linarith
  obtain ⟨N, S, hN, hB, hi⟩ :=
    row1FullListWordSched_exists hn H hlam (by positivity : 0 < ε / 4) h4
      (div_pos hd zero_lt_two) (by linarith)
  rw [heq] at hN
  have hs : 1 ≤ s := le_min (by linarith) hL
  have hsn : s ≤ n := min_le_left _ _
  have hs4 : 0 ≤ min (n : ℝ) (4 * L) := le_min (by positivity) (by positivity)
  have hmin : min (n : ℝ) (4 * L) ≤ 4 * s := rows12Min (by linarith)
  have hc : (N : ℝ) ≤ (1024 * 10 ^ 9) * (n : ℝ) ^ 2 * L ^ 2 * paperLog ((2 + s) / δ) :=
    hN.trans (rows12ListRate hd hd' (by positivity) (by linarith) (by positivity)
      (by linarith) (by linarith) (by linarith))
  refine compileRows12Decoded lib hd S hB b g hg hc ?_ ?_
  · refine rows12Poly hn _ hL hd hd' (by positivity) le_rfl (by linarith) (by linarith)
      (by norm_num) hc (by omega) ?_
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega)
      (Nat.pow_le_pow_right (by omega) (by omega)))
  · intro ρ
    refine rows12Transfer (hi ρ) ?_
    intro t ht
    simpa only [Rows12WordsGood, show ε / 4 / 2 = ε / 8 by ring] using ht

theorem row2DecodedWith (lib : PureShotLibrary)
    {n : ℕ} (hn : 2 ≤ n) {isOcc : Fin n → Bool}
    (H : FermionicObjective n) (hlam : 0 < H.lambdaH)
    {ε δ : ℝ} (hε : 0 < ε) (hL : 1 ≤ H.lambdaH / ε) (hd : 0 < δ) (hd' : δ < 1)
    (b : ℕ) (g : Rows12Words n → Rows12Answer isOcc)
    (hg : ∀ w ρ, Rows12WordsGood H ε ρ w → Rows12Good H ε ρ (g w)) :
    let L := H.lambdaH / ε
    let s := min (n : ℝ) L
    Rows12Decoded lib 2 H ε δ ((1024 * (3 * 10 ^ 8)) * s ^ 2 * L ^ 2 * paperLog ((n : ℝ) / δ)) b g := by
  intro L s
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have heq : H.lambdaH / (ε / 4) = 4 * L := by unfold L; field_simp
  have h4 : 1 ≤ H.lambdaH / (ε / 4) := by rw [heq]; linarith
  obtain ⟨N, S, hN, hB, hi⟩ :=
    row2FullListWordSched_exists hn H hlam (by positivity : 0 < ε / 4) h4
      (div_pos hd zero_lt_two) (by linarith)
  rw [heq] at hN
  have hs : 1 ≤ s := le_min (by linarith) hL
  have hsn : s ≤ n := min_le_left _ _
  have hs4 : 0 ≤ min (n : ℝ) (4 * L) := le_min (by positivity) (by positivity)
  have hmin : min (n : ℝ) (4 * L) ≤ 4 * s := rows12Min (by linarith)
  have hc : (N : ℝ) ≤ (1024 * (3 * 10 ^ 8)) * s ^ 2 * L ^ 2 * paperLog ((n : ℝ) / δ) :=
    hN.trans (rows12ListRate hd hd' hs4 hmin (by positivity)
      (by linarith) (by linarith) (by linarith))
  refine compileRows12Decoded lib hd S hB b g hg hc ?_ ?_
  · refine rows12Poly hn _ hL hd hd' (by linarith) hsn (by linarith) (by linarith)
      (by norm_num) hc le_rfl ?_
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega)
      (Nat.pow_le_pow_right (by omega) (by omega)))
  · intro ρ
    refine rows12Transfer (hi ρ) ?_
    intro t ht
    simpa only [Rows12WordsGood, show ε / 4 / 2 = ε / 8 by ring] using ht

/-- A single finite-precision program, including its actual charged cost,
decodes every branch of the chosen schedule. -/
def Rows12List (lib : PureShotLibrary) {n : ℕ} (B : ℕ) (isOcc : Fin n → Bool)
    (H : FermionicObjective n) (ε δ copies : ℝ) : Prop :=
  ∃ (b : ℕ) (g : Rows12Words n → Rows12Answer isOcc),
    (b : ℝ) ≤ normalizedArgmaxWork n (H.lambdaH / ε) ∧ IsNormalizedArgmax H ε b g ∧
    Rows12Decoded lib B H ε δ copies b g

theorem table3_row1_structural_compiled_with (lib : PureShotLibrary)
    {n : ℕ} (hn : 2 ≤ n) {isOcc : Fin n → Bool}
    (hne : (Finset.univ : Finset (ExcitationCandidate n isOcc)).Nonempty)
    (H : FermionicObjective n) (hlam : 0 < H.lambdaH)
    {ε δ : ℝ} (hε : 0 < ε) (hL : 1 ≤ H.lambdaH / ε) (hd : 0 < δ) (hd' : δ < 1) :
    let L := H.lambdaH / ε
    let s := min (n : ℝ) L
    Rows12List lib 1 isOcc H ε δ
      ((1024 * 10 ^ 9) * (n : ℝ) ^ 2 * L ^ 2 * paperLog ((2 + s) / δ)) ∧
    Rows12Selection 1 isOcc H ε δ
      ((4 * 10 ^ 14) * (n : ℝ) ^ 2 * L ^ 2 * paperLog (1 / δ)) := by
  obtain ⟨b, g, hb, hcert, hg⟩ := normalizedArgmax_exists hn hne H hlam hε hL
  exact ⟨⟨b, g, hb, hcert, row1DecodedWith lib hn H hlam hε hL hd hd' b g hg⟩,
    row1SelectionStructuralWith lib hn hne H hlam hε hL hd hd'⟩

theorem table3_row2_structural_compiled_with (lib : PureShotLibrary)
    {n : ℕ} (hn : 2 ≤ n) {isOcc : Fin n → Bool}
    (hne : (Finset.univ : Finset (ExcitationCandidate n isOcc)).Nonempty)
    (H : FermionicObjective n) (hlam : 0 < H.lambdaH)
    {ε δ : ℝ} (hε : 0 < ε) (hL : 1 ≤ H.lambdaH / ε) (hd : 0 < δ) (hd' : δ < 1) :
    let L := H.lambdaH / ε
    let s := min (n : ℝ) L
    Rows12List lib 2 isOcc H ε δ
      ((1024 * (3 * 10 ^ 8)) * s ^ 2 * L ^ 2 * paperLog ((n : ℝ) / δ)) ∧
    Rows12Selection 2 isOcc H ε δ
      ((4 * 10 ^ 15) * s ^ 2 * L ^ 2 * paperLog (((n : ℝ) / s) / δ)) := by
  obtain ⟨b, g, hb, hcert, hg⟩ := normalizedArgmax_exists hn hne H hlam hε hL
  exact ⟨⟨b, g, hb, hcert, row2DecodedWith lib hn H hlam hε hL hd hd' b g hg⟩,
    row2SelectionStructuralWith lib hn hne H hlam hε hL hd hd'⟩

end WUP.FermionicPool

