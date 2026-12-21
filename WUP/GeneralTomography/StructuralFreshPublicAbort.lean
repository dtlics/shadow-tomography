import WUP.GeneralTomography.StructuralFreshH5Field
import WUP.GeneralTomography.StructuralFreshPredictAbort
import WUP.GeneralTomography.StructuralSpaceSlotParams

/-! Integer thresholds for fresh feedback. Round the public safety margin
upwards before performing any prefix tests. -/
namespace WUP.GeneralTomography.FreshPredict
open WUP.Foundations WUP.WeakMeasurement WUP.BlockEncoding WUP.FeedbackInfo WUP.PauliTomography
open scoped Matrix.Norms.L2Operator

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

def publicC (B s : ℕ) := max 256 (16*(B/s+2))
def publicL (M N : ℕ) := max 1 (Nat.clog 2 (M*N))
def publicV (B C L : ℕ) := Nat.sqrt (4096*B*C*L)+9
def publicBound (B s C L : ℕ) := Nat.sqrt (4096*(B/s+2)*C*L)+11
def publicN (M T den : ℕ) := (T+1)*max 1 (PublicSchedule.ceilRatio den (20*M^2))

lemma publicN_eq {M den : ℕ} (hM : 1 ≤ M) (hd : 1 ≤ den) (T : ℕ) :
    publicN M T den =
    (T+1)*max 1 ⌈1 / (20*(M:ℝ)^2 * (1/(den:ℝ)))⌉₊ := by
  unfold publicN
  rw [← PublicSchedule.ceilRatio_spec _ _ (by positivity)]
  congr 3
  push_cast
  field_simp

private lemma sqrt_bounds (b c l : ℕ) :
    let z := 64 * Real.sqrt (b:ℝ) * Real.sqrt ((c:ℝ)*l)
    let v := Nat.sqrt (4096*b*c*l)
    (v:ℝ) ≤ z ∧ z ≤ (v:ℝ)+1 := by
  intro z v
  have hz : z^2 = ((4096*b*c*l:ℕ):ℝ) := by
    unfold z
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    push_cast
    ring
  have ha : (v:ℝ)^2 ≤ z^2 := by
    rw [hz]
    exact_mod_cast (show v^2 ≤ 4096*b*c*l by rw [sq]; exact Nat.sqrt_le _)
  have hb : z^2 < ((v:ℝ)+1)^2 := by
    rw [hz]
    exact_mod_cast (show 4096*b*c*l < (v+1)^2 by rw [sq]; exact Nat.lt_succ_sqrt _)
  have hz0 : 0 ≤ z := by unfold z; positivity
  constructor <;> nlinarith [Nat.cast_nonneg (α:=ℝ) v]

private lemma ratio {B s : ℕ} (hs : 1 ≤ s) (hB : B = ⌈freshEngineLambda * s⌉₊) :
    freshEngineLambda + 1 ≤ ((B/s:ℕ):ℝ)+2 ∧
    ((B/s:ℕ):ℝ)+2 ≤ 2*(freshEngineLambda+1) := by
  have hu := freshEngineLambda_ge_one
  have hsR : (1:ℝ) ≤ s := by exact_mod_cast hs
  have h1 : freshEngineLambda*(s:ℝ) ≤ B := by rw [hB]; exact Nat.le_ceil _
  have h2 : (B:ℝ) < freshEngineLambda*s + 1 := by rw [hB]; exact Nat.ceil_lt_add_one (by positivity)
  have h3 : ((B/s:ℕ):ℝ)*s ≤ B := by exact_mod_cast Nat.div_mul_le_self B s
  have h4 : (B:ℝ) < (((B/s:ℕ):ℝ)+1)*s := by
    exact_mod_cast (Nat.div_lt_iff_lt_mul hs).mp (Nat.lt_succ_self (B/s))
  constructor
  · have : freshEngineLambda < ((B/s:ℕ):ℝ)+1 :=
      lt_of_mul_lt_mul_right (h1.trans_lt h4) (by positivity)
    linarith
  · have : ((B/s:ℕ):ℝ) ≤ freshEngineLambda+1 :=
      le_of_mul_le_mul_right (by linarith) (by positivity : 0 < (s:ℝ))
    linarith


private lemma product {B s : ℕ} (hs : 1 ≤ s) (hB : B = ⌈freshEngineLambda * s⌉₊) (M N : ℕ) :
    let C := max 256 (4*(2*Real.sqrt (freshEngineLambda+1))^2)
    let L := paperLog ((M*N:ℕ):ℝ)
    let U := (publicC B s:ℝ)*(publicL M N:ℝ)
    C*L ≤ U ∧ U ≤ 4*(C*L) := by
  intro C L U
  have hΛ := freshEngineLambda_ge_one
  obtain ⟨h1,h2⟩ := ratio hs hB
  have hc : C ≤ (publicC B s:ℝ) ∧ (publicC B s:ℝ) ≤ 2*C := by
    unfold C publicC
    rw [mul_pow, Real.sq_sqrt (by positivity), Nat.cast_max]
    push_cast
    have h3 := le_max_left (256:ℝ) (4*(2^2*(freshEngineLambda+1)))
    have h4 := le_max_right (256:ℝ) (4*(2^2*(freshEngineLambda+1)))
    constructor
    · exact max_le_max le_rfl (by linarith)
    · exact max_le (by linarith) (le_trans (by linarith only [h2]) (mul_le_mul_of_nonneg_left h4 (by norm_num : (0:ℝ) ≤ 2)))
  have hl : L ≤ (publicL M N:ℝ) ∧ (publicL M N:ℝ) ≤ 2*L := by
    have hL1 : 1 ≤ L := paperLog_ge_one _
    have hLg : Real.logb 2 ((M*N:ℕ):ℝ) ≤ L := logb_two_le_paperLog _
    unfold publicL
    rw [Nat.cast_max, Nat.cast_one, ← PublicSchedule.logb_clog]
    constructor
    · exact max_le_max le_rfl (Nat.le_ceil _)
    · refine max_le (by linarith) ?_
      have hh := Nat.ceil_lt_add_one (by linarith : 0 ≤ L)
      exact (Nat.cast_le.mpr (Nat.ceil_mono hLg)).trans (by linarith)
  have hL0 : 0 ≤ L := (paperLog_pos _).le
  have hC0 : 0 ≤ C := le_trans (by norm_num : (0:ℝ) ≤ 256) (le_max_left _ _)
  exact ⟨mul_le_mul hc.1 hl.1 hL0 (by positivity),
    (mul_le_mul hc.2 hl.2 (by positivity) (by positivity)).trans_eq (by ring)⟩


theorem public_limits {M q X : ℕ} (_hM : 1 ≤ M) (hq2 : 2 ≤ q) (hX2 : 2 ≤ X) (ξ_stage : ℝ) :
    let η : ℝ := 1 / (64 * (q : ℝ))
    let fp := freshParams (X : ℝ) η 1 true
    let T := fp.g * fp.s
    let N_ab := (T+1)*max 1 ⌈1/(20*(M:ℝ)^2*ξ_stage)⌉₊
    let C := max 256 (4*(2*Real.sqrt (freshEngineLambda+1))^2)
    let L := paperLog ((M*N_ab:ℕ):ℝ)
    let V0 := 64 * Real.sqrt (fp.B:ℝ) * Real.sqrt (C*L) + 8
    let L0 := 64 * Real.sqrt (freshEngineLambda+1) * Real.sqrt (C*L) + 9
    let V := publicV fp.B (publicC fp.B fp.s) (publicL M N_ab)
    let A := publicBound fp.B fp.s (publicC fp.B fp.s) (publicL M N_ab)
    1 ≤ V ∧ 1 ≤ A ∧ (V:ℝ) ≤ 4*V0 ∧ (A:ℝ) ≤ 4*L0 := by
  intro η fp T N C L V0 L0 V A
  have hs : 1 ≤ fp.s := (freshParams_peeling_bounds hq2 hX2).2.2.2.1
  have hb : fp.B = ⌈freshEngineLambda*(fp.s:ℝ)⌉₊ := rfl
  let c := publicC fp.B fp.s
  let l := publicL M N
  have hprod : (c:ℝ)*l ≤ 4*(C*L) := (product hs hb M N).2
  have hCL : Real.sqrt ((c:ℝ)*l) ≤ 2*Real.sqrt (C*L) := by
    refine (Real.sqrt_le_sqrt hprod).trans_eq ?_
    rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hr : Real.sqrt (((fp.B/fp.s:ℕ):ℝ)+2) ≤ 2*Real.sqrt (freshEngineLambda+1) := by
    have h := (ratio hs hb).2
    refine (Real.sqrt_le_sqrt (h.trans (show _ ≤ 4*(freshEngineLambda+1) by
      linarith [freshEngineLambda_ge_one]))).trans_eq ?_
    rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]]
  refine ⟨by unfold V publicV; omega, by unfold A publicBound; omega, ?_, ?_⟩
  · change ((Nat.sqrt (4096*fp.B*c*l)+9:ℕ):ℝ) ≤ _
    rw [Nat.cast_add, Nat.cast_ofNat]
    have h := (sqrt_bounds fp.B c l).1
    unfold V0
    nlinarith only [h, mul_le_mul_of_nonneg_left hCL (Real.sqrt_nonneg (fp.B:ℝ)),
      mul_nonneg (Real.sqrt_nonneg (fp.B:ℝ)) (Real.sqrt_nonneg (C*L))]
  · change ((Nat.sqrt (4096*(fp.B/fp.s+2)*c*l)+11:ℕ):ℝ) ≤ _
    rw [Nat.cast_add, Nat.cast_ofNat]
    have h := (sqrt_bounds (fp.B/fp.s+2) c l).1
    rw [Nat.cast_add, Nat.cast_ofNat] at h
    unfold L0
    nlinarith only [h, mul_le_mul hr hCL (Real.sqrt_nonneg _) (by positivity)]

open Classical in
theorem public_abort_prob_le {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (hM : 1 ≤ M) {q X : ℕ} (hq2 : 2 ≤ q) (hX2 : 2 ≤ X)
    (tests : Fin M → QuantumTest d) (hR_norm : ∀ i, ‖(tests i).R.mat‖ ≤ 1 / 2)
    {ξ_stage : ℝ} (hξ : 0 < ξ_stage) (ω : MState d) :
    let η : ℝ := 1 / (64 * (q : ℝ))
    let fp := freshParams (X : ℝ) η 1 true
    let T := fp.g * fp.s
    let N := (T+1)*max 1 ⌈1/(20*(M:ℝ)^2*ξ_stage)⌉₊
    let S := freshFeedbackSpec tests (X : ℝ) η 1
    probEvent (S.toFeedbackProtocol ω).stepLaw
      (fun rec => freshAborted S (publicC fp.B fp.s) (publicL M N) (T+1) le_rfl rec = true) ≤ ξ_stage/2 := by
  intro η fp T N S
  have hs : 1 ≤ fp.s := (freshParams_peeling_bounds hq2 hX2).2.2.2.1
  have hb : fp.B = ⌈freshEngineLambda*(fp.s:ℝ)⌉₊ := rfl
  have hprod := (product hs hb M N).1
  refine le_trans (probEvent_mono _ ?_) (freshFeedback_hoeffding_abort_prob_le hM hq2 hX2 tests hR_norm hξ ω)
  intro rec ha
  by_contra hh
  have hfalse := freshAborted_false_bound S _ _ (T+1) le_rfl rec (Bool.eq_false_iff.mpr hh)
  have he := (aborted_iff S (publicC fp.B fp.s) (publicL M N) (T+1) le_rfl rec).mpr
    (fun j i => (hfalse j i).trans (div_le_div_of_nonneg_right hprod (Nat.cast_nonneg _)))
  exact Bool.noConfusion (he.symm.trans ha)

theorem public_preabort_field_le {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (hM : 1 ≤ M) {q X : ℕ} (hq2 : 2 ≤ q) (hX2 : 2 ≤ X)
    (tests : Fin M → QuantumTest d) {ξ_stage : ℝ} (_hξ : 0 < ξ_stage)
    (k : Fin ((WUP.FeedbackInfo.freshParams (X : ℝ) (1 / (64 * (q : ℝ))) 1 true).g *
      WUP.InfoGain.rotStep (WUP.FeedbackInfo.freshParams (X : ℝ) (1 / (64 * (q : ℝ))) 1 true).r 1 + 1))
    (h : WUP.FeedbackInfo.DepPrefix (freshFeedbackSpec tests (X : ℝ) (1 / (64 * (q : ℝ))) 1).StepOut k.val) :
    let η : ℝ := 1 / (64 * (q : ℝ))
    let fp := WUP.FeedbackInfo.freshParams (X : ℝ) η 1 true
    let T := fp.g * fp.s
    let N_ab : ℕ := (T + 1) * max 1 ⌈1 / (20 * (M : ℝ) ^ 2 * ξ_stage)⌉₊
    let C := publicC fp.B fp.s
    let L := publicL M N_ab
    let S := freshFeedbackSpec tests (X : ℝ) η 1
    freshAborted S C L k.val (Nat.le_of_lt k.isLt) h = false →
    let y_past := S.yPastOfPrefix (Nat.le_of_lt k.isLt) h
    let y_ext : Fin (T + 1) → Fin M → ℝ :=
      fun j i => if hj : j.val < k.val then y_past ⟨j.val, hj⟩ i else 0
    let cHat : Fin M → ℝ := WUP.InfoGain.pathPred (WUP.InfoGain.rotp fp.r fp.g 1) y_ext k
    let uk : ℝ := WUP.FeedbackInfo.freshStepU (X : ℝ) η 1 true k
    let v : Fin M → ℝ := fun i => if k.val = 0 then 0 else 32 * uk * (cHat i - 1 / 4)
    let V := publicV fp.B C L
    let A := publicBound fp.B fp.s C L
    uk * (1 + (V:ℝ)) ≤ (A:ℝ) ∧ ∀ i, |v i| ≤ (V:ℝ) := by
  intro η fp T N_ab C L S hab y_past y_ext cHat uk v V A
  obtain ⟨_, hg1, hgr, hs1, hB1, _, _, _, _, _, _⟩ := freshParams_peeling_bounds hq2 hX2
  have hu_bds := freshStepU_mul_sqrtB_le hq2 hX2 k
  have hu1 : uk ≤ 1 := hu_bds.2.1
  have hb : fp.B = ⌈freshEngineLambda*(fp.s:ℝ)⌉₊ := rfl
  have hV : (V:ℝ) ≤ 64 * Real.sqrt (fp.B:ℝ) * Real.sqrt ((C:ℝ)*L) + 9 := by
    unfold V publicV
    rw [Nat.cast_add, Nat.cast_ofNat]
    linarith only [(sqrt_bounds fp.B C L).1]
  have hV' : 64 * Real.sqrt (fp.B:ℝ) * Real.sqrt ((C:ℝ)*L) + 8 ≤ (V:ℝ) := by
    unfold V publicV
    rw [Nat.cast_add, Nat.cast_ofNat]
    linarith only [(sqrt_bounds fp.B C L).2]
  have hA : 64*Real.sqrt (((fp.B/fp.s:ℕ):ℝ)+2)* Real.sqrt ((C:ℝ)*L) + 10 ≤ (A:ℝ) := by
    have hh := (sqrt_bounds (fp.B/fp.s+2) C L).2
    rw [Nat.cast_add, Nat.cast_ofNat] at hh
    unfold A publicBound
    rw [Nat.cast_add,Nat.cast_ofNat]
    linarith only [hh]
  constructor
  · have hmul := mul_le_mul_of_nonneg_right
      (hu_bds.2.2.trans (Real.sqrt_le_sqrt (ratio hs1 hb).1)) (Real.sqrt_nonneg ((C:ℝ)*L))
    change uk * Real.sqrt (fp.B:ℝ) * _ ≤ _ at hmul
    have hm := mul_le_mul_of_nonneg_left hV (show 0 ≤ uk from hu_bds.1.le)
    linarith only [hm,hmul,hA,hu1]
  let c_μ := 2*Real.sqrt (freshEngineLambda+1)
  let L_ab := paperLog ((M*N_ab:ℕ):ℝ)
  let C_ab := ((C:ℝ)*L)/L_ab
  have hl : 0 < L_ab := paperLog_pos _
  have hCL : C_ab * L_ab = (C:ℝ)*L := div_mul_cancel₀ _ hl.ne'
  have hc : max 256 (4*c_μ^2) ≤ C_ab := (le_div_iff₀ hl).mpr (product hs1 hb M N_ab).1
  intro i
  by_cases hk0 : k.val = 0
  · simp only [v, hk0, ↓reduceIte, abs_zero]
    dsimp only [V]
    positivity
  · have hk_pos : 0 < k.val := Nat.pos_of_ne_zero hk0
    have hN_ab1 : 1 ≤ N_ab := Nat.mul_pos (Nat.succ_pos T) (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
    have hhoeff := hoeffding_abort_threshold_bound (M := M) (N := N_ab) (s := fp.B)
      hM hN_ab1 hB1 (by positivity : 0 ≤ c_μ) ((le_max_right _ _).trans hc) ((le_max_left _ _).trans hc)
    let a_vec : Fin k.val → ℝ := fun l =>
      WUP.InfoGain.pathCoeff (WUP.InfoGain.rotp fp.r fp.g 1) k ⟨l.val, lt_trans l.isLt k.isLt⟩
    let u_vec : Fin k.val → ℝ := fun l =>
      WUP.FeedbackInfo.freshStepU (X : ℝ) η 1 true ⟨l.val, lt_trans l.isLt k.isLt⟩
    have ha_sum : ∑ l : Fin k.val, |a_vec l| ≤ 2 * (fp.B : ℝ) := by
      have hrot := WUP.InfoGain.rotp_coeff_l1_bound hg1 hgr zero_lt_one le_rfl k hk_pos
      have hbij : ∑ l : Fin k.val, |a_vec l| =
          ∑ l ∈ Finset.univ.filter (· < k), |WUP.InfoGain.pathCoeff (WUP.InfoGain.rotp fp.r fp.g 1) k l| := by
        refine Finset.sum_bij (fun l _ => ⟨l.val, lt_trans l.isLt k.isLt⟩)
          (fun l _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.isLt⟩)
          (fun _ _ _ _ h => Fin.ext (by injection h))
          (fun l hl => ⟨⟨l.val, (Finset.mem_filter.mp hl).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun _ _ => rfl)
      rw [hbij]
      have hs_le_B : (WUP.InfoGain.rotStep fp.r 1 : ℝ) ≤ (fp.B : ℝ) := by
        change (fp.s : ℝ) ≤ (fp.B : ℝ)
        have h1 : WUP.FeedbackInfo.freshEngineLambda * (fp.s : ℝ) ≤ (fp.B : ℝ) := Nat.le_ceil _
        have hΛ := freshEngineLambda_ge_one
        nlinarith [Nat.cast_nonneg (α := ℝ) fp.s]
      exact hrot.trans (by linarith)
    have hu_ratio : ∀ l : Fin k.val, a_vec l ≠ 0 → 0 < u_vec l ∧ uk ≤ 2 * u_vec l := fun l hne =>
      rotp_freshStepU_ratio_le_two hq2 hX2 k ⟨l.val, lt_trans l.isLt k.isLt⟩ hk_pos l.isLt hne
    have hno_ab : ∀ l i, (2 * u_vec l * y_past l i) ^ 2 ≤ C_ab * L_ab / (fp.B : ℝ) :=
      by rw [hCL]; exact freshAborted_false_bound S C L k.val (Nat.le_of_lt k.isLt) h hab
    have hpred_eq : ∀ i : Fin M, cHat i = ∑ l : Fin k.val, a_vec l * y_past l i := fun i => by
      dsimp only [cHat, WUP.InfoGain.pathPred]
      refine (Finset.sum_bij (fun l _ => ⟨l.val, lt_trans l.isLt k.isLt⟩)
        (fun l _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.isLt⟩)
        (fun _ _ _ _ h => Fin.ext (by injection h))
        (fun l hl => ⟨⟨l.val, (Finset.mem_filter.mp hl).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun l _ => by dsimp only [a_vec, y_ext]; simp [l.isLt])).symm
    have hmain := (hhoeff.2.2 a_vec u_vec y_past hu_bds.1.le (by norm_num : (0 : ℝ) ≤ 2) (by positivity)
      ha_sum hu_ratio hno_ab hu_bds.2.2).1 i
    have hv_eq : ∀ i, v i = 32 * uk * ((∑ l : Fin k.val, a_vec l * y_past l i) - 1 / 4) := fun i => by
      dsimp only [v]; simp only [hk0, ↓reduceIte, hpred_eq i]
    rw [hv_eq]
    refine hmain.trans ?_
    change 32 * 2 * Real.sqrt (C_ab * (fp.B : ℝ) * L_ab) + 8 * uk ≤ V
    rw [show C_ab * (fp.B : ℝ) * L_ab = (fp.B : ℝ) * (C_ab * L_ab) by ring,
      hCL, Real.sqrt_mul (Nat.cast_nonneg _)]
    linarith only [hu1,hV']


def publicCutoff (w K : ℕ) (x : RatExpr) (C L B : ℕ) : NatExpr :=
  cutoffExpr x (min (C*L*(x.den.eval (fun _ => 0))^2 / B) (2^(2*(w*K))))

theorem publicCutoff_eq (w K : ℕ) (x : RatExpr) (C L B : ℕ) (hB : 1 ≤ B) :
    publicCutoff w K x C L B = cutoff w K x ((C:ℝ)*L/B) := by
  have h : ∀ u : ℕ, C*L*u^2 / B = ⌊(C:ℝ)*L/B*(u:ℝ)^2⌋₊ := by
    intro u
    suffices h : ∀ n : ℕ, n ≤ C*L*u^2 / B ↔ n ≤ ⌊(C:ℝ)*L/B*(u:ℝ)^2⌋₊ from le_antisymm ((h _).mp le_rfl) ((h _).mpr le_rfl)
    intro n
    rw [Nat.le_div_iff_mul_le hB, Nat.le_floor_iff (by positivity), div_mul_eq_mul_div,
      le_div_iff₀ (by positivity)]
    norm_cast
  unfold publicCutoff cutoff
  rw [h]

def publicAvg (r M B : ℕ) (b : ℕ → ℕ) (m : ℕ → Fin M → ℕ) (j : ℕ) (i : Fin M) : RatExpr :=
  let obs := fun l : Fin (b j) =>
    let z := 2*((j*(256*r*B+B)+l.val)*M+i.val)
    NatExpr.add (.mul (.load z) (.const (2 * m j i)))
      (.add (.mul (.const 2) (.load (z+1))) (.const 1))
  ⟨⟨addAll obs, .mul (.const (b j)) (.mul (.const 2) (.const (m j i)))⟩,
    .mul (.const (b j)) (.const (m j i))⟩

def publicAbortExpr (r M B : ℕ) (b : ℕ → ℕ) (m : ℕ → Fin M → ℕ) (w C L t : ℕ) : NatExpr :=
  .le (.const 1) (addAll fun j : Fin t => addAll fun i : Fin M =>
    publicCutoff w (10*(256*r*B+B)+10) (publicAvg r M B b m j.val i) C L B)

theorem publicAbortExpr_eq {r g M B : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (S : StateIndepFeedbackSpec d r g M B 1) (w C L t : ℕ) (hB : 1 ≤ B) :
    publicAbortExpr r M B S.B_nat S.M_cell w C L t = abortExpr S w C L t := by
  have hs : WUP.InfoGain.rotStep r 1 = 256*r := by simp [WUP.InfoGain.rotStep]
  simp only [publicAbortExpr, abortExpr, publicCutoff_eq _ _ _ _ _ _ hB,
    avgSize, stride, avg, delta, hs]
  unfold obs loc stride
  simp only [hs]
  rfl

end WUP.GeneralTomography.FreshPredict


