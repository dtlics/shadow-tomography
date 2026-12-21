import WUP.FeedbackInfo.Coupling

/-!
# Averaged-Holevo General Feedback Estimator Rates (WUP.FeedbackInfo.RatesGeneralAveraged)

Strengthens `WUP.FeedbackInfo.RatesGeneral.prop_feedback_rates_general` to the exact averaged
Holevo hypothesis of Lemma D.1 (`sec_information.tex:113-125`, `eq:pauli-rank-moment`) and
Proposition C.2 (`sec_estimator.tex:185-242`), resolving Repair Item 16:

1. `FeedbackProtocol.coupledYPast`: the actual coupled past readout history along an
   `AdaptiveSignCoupling asc` of `P`.
2. `prop_feedback_rates_general_averaged`: derives all three Proposition C.2 guarantees assuming
   ONLY the actual coupled-history public-data averaged Holevo bound
   `∑ ω, (asc.pub ω) * ∑ t, (q t) * I_Hol(uniformSigns; τ t (P.coupledYPast asc ω · j)) ≤ C_hol * ξ_j^2 * E_j`
   (never evaluating `τ` at unreachable histories outside the process, and using `E_j` rather than `W`).
3. `prop_feedback_rates_general_averaged_canonical`: specialization at `buildAdaptiveSignCoupling`.
4. `prop_feedback_rates_general_from_uniform`: derivation showing the stronger uniform-in-`enc`,
   `W`-bounded hypothesis implies the averaged condition.
-/

noncomputable section

namespace WUP.FeedbackInfo

open BigOperators Matrix MeasureTheory Set WUP.Foundations WUP.InfoGain
open scoped ComplexOrder Kronecker HermitianMat RealInnerProductSpace

section FeedbackRatesGeneralAveraged

/-- Telescoping sum over `Finset.Ico a b` for `a ≤ b`. -/
private lemma sum_Ico_sub_telescope_avg (g : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ j ∈ Finset.Ico a b, (g (j + 1) - g j) = g b - g a := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; simp
  | succ b ih =>
    by_cases h : a ≤ b
    · rw [Finset.sum_Ico_succ_top h, ih h]; ring
    · have ha : a = b + 1 := by omega
      subst ha; simp

/-- Actual coupled past readout history `y_{<j}` realized along an `AdaptiveSignCoupling asc`
    at public-randomness outcome `ω : asc.Ω_pub` and sign vector `sv : SignVec P.totalBits`. -/
def FeedbackProtocol.coupledYPast {r g m B : ℕ} {γ : ℝ} (P : FeedbackProtocol r g m B γ)
    (asc : AdaptiveSignCoupling P.totalBits P.M_flat P.hM_flat P.muFlat P.hmuFlat)
    (ω : asc.Ω_pub) (sv : SignVec P.totalBits) (j : Fin (g * rotStep r γ + 1)) :
    Fin j.val → Fin m → ℝ :=
  P.yPastOf (P.bitToStepEquiv (asc.decodeHist P.totalBits le_rfl ω sv)) j

/-! ### Private Coupling & Decomposition Helpers -/

private abbrev cP_asc {r g m B : ℕ} {γ : ℝ} (P : FeedbackProtocol r g m B γ)
    (asc : AdaptiveSignCoupling P.totalBits P.M_flat P.hM_flat P.muFlat P.hmuFlat) :
    @ProbDistribution (asc.Ω_pub × SignVec P.totalBits) (@instFintypeProd _ _ asc.instFin _) :=
  let _ := asc.instFin
  probBind asc.pub (fun _ => uniformSigns P.totalBits)

private abbrev cTrOf {r g m B : ℕ} {γ : ℝ} (P : FeedbackProtocol r g m B γ)
    (asc : AdaptiveSignCoupling P.totalBits P.M_flat P.hM_flat P.muFlat P.hmuFlat)
    (ω : asc.Ω_pub) (sv : SignVec P.totalBits) : DepPrefix P.StepOut (g * rotStep r γ + 1) :=
  P.bitToStepEquiv (asc.decodeHist P.totalBits le_rfl ω sv)

private abbrev cCoeff {r g m B : ℕ} {γ : ℝ} (P : FeedbackProtocol r g m B γ)
    (asc : AdaptiveSignCoupling P.totalBits P.M_flat P.hM_flat P.muFlat P.hmuFlat)
    (ω : asc.Ω_pub) (a : Fin P.totalBits) : ℝ :=
  let k := P.bitStep a
  let i := P.bitCoord a
  P.d_mult k i * asc.uBit ω a /
    (2 * P.u k * (P.B_nat k.val : ℝ) * Real.sqrt (P.N_cnt k.val i : ℝ))

private abbrev cNVal {r g m B : ℕ} {γ : ℝ} (P : FeedbackProtocol r g m B γ)
    (asc : AdaptiveSignCoupling P.totalBits P.M_flat P.hM_flat P.muFlat P.hmuFlat)
    (ω : asc.Ω_pub) (k : Fin (g * rotStep r γ + 1)) (i : Fin m) (sv : SignVec P.totalBits) : ℝ :=
  ∑ a ∈ Finset.univ.filter (fun a : Fin P.totalBits => P.bitStep a = k ∧ P.bitCoord a = i),
    cCoeff P asc ω a * signCoord a sv

private abbrev cYVal {r g m B : ℕ} {γ : ℝ} (P : FeedbackProtocol r g m B γ)
    (asc : AdaptiveSignCoupling P.totalBits P.M_flat P.hM_flat P.muFlat P.hmuFlat)
    (ω : asc.Ω_pub) (k : Fin (g * rotStep r γ + 1)) (i : Fin m) (sv : SignVec P.totalBits) : ℝ :=
  P.yOf (cTrOf P asc ω sv) k i

private abbrev cZVal {r g m B : ℕ} {γ : ℝ} (P : FeedbackProtocol r g m B γ)
    (asc : AdaptiveSignCoupling P.totalBits P.M_flat P.hM_flat P.muFlat P.hmuFlat)
    (ω : asc.Ω_pub) (k : Fin (g * rotStep r γ + 1)) (i : Fin m) (sv : SignVec P.totalBits) : ℝ :=
  cYVal P asc ω k i sv - P.hVal k (P.yPastOf (cTrOf P asc ω sv) k) i - cNVal P asc ω k i sv

private abbrev cWShot {r g m B : ℕ} {γ : ℝ} (P : FeedbackProtocol r g m B γ)
    (asc : AdaptiveSignCoupling P.totalBits P.M_flat P.hM_flat P.muFlat P.hmuFlat)
    (k : Fin (g * rotStep r γ + 1)) (l : Fin (P.B_nat k.val)) (i : Fin m)
    (ω : asc.Ω_pub) (sv : SignVec P.totalBits) : ℝ :=
  (1 / Real.sqrt (P.N_cnt k.val i : ℝ)) *
    (∑ q ∈ Finset.univ.filter (fun q : Fin (P.S_shot k.val) => P.shotCoord k.val q = i),
      (signVal (depGet k.val k.isLt (cTrOf P asc ω sv) l q).1 +
       cellMidpoint (P.M_shot k.val q) (depGet k.val k.isLt (cTrOf P asc ω sv) l q).2 -
       signCoord (P.bitIdx k l q) sv * asc.uBit ω (P.bitIdx k l q))) -
  probExpect (P.shotLaw k (P.yPastOf (cTrOf P asc ω sv) k)) (fun y => P.shotSignSum k.val y i)

private lemma c_hlaw_tr {r g m B : ℕ} {γ : ℝ} (P : FeedbackProtocol r g m B γ)
    (asc : AdaptiveSignCoupling P.totalBits P.M_flat P.hM_flat P.muFlat P.hmuFlat)
    (F : DepPrefix P.StepOut (g * rotStep r γ + 1) → ℝ) :
    let _ := asc.instFin
    probExpect (cP_asc P asc) (fun q => F (cTrOf P asc q.1 q.2)) = probExpect P.stepLaw F := by
  let _ := asc.instFin
  dsimp only [cTrOf, cP_asc]
  rw [asc.hdecode_law P.totalBits le_rfl (fun h => F (P.bitToStepEquiv h))]
  exact P.probExpect_bitLaw_eq_stepLaw F

private lemma c_hyPast_prefix {r g m B : ℕ} {γ : ℝ} (P : FeedbackProtocol r g m B γ)
    (asc : AdaptiveSignCoupling P.totalBits P.M_flat P.hM_flat P.muFlat P.hmuFlat)
    (k : Fin (g * rotStep r γ + 1)) (ω : asc.Ω_pub) (sv : SignVec P.totalBits) :
    P.yPastOf (cTrOf P asc ω sv) k =
      P.yPastOfPrefix (Nat.le_of_lt k.isLt)
        (P.bitToStepPrefix k.val (Nat.le_of_lt k.isLt)
          (asc.decodeHist (P.stepStart k.val) (P.stepStart_mono (Nat.le_of_lt k.isLt)) ω sv)) := by
  funext j i
  dsimp only [FeedbackProtocol.yPastOf, FeedbackProtocol.yOf, FeedbackProtocol.yPastOfPrefix, cTrOf,
    FeedbackProtocol.bitToStepEquiv, Equiv.coe_fn_mk]
  rw [P.depGet_bitToStepPrefix le_rfl j.val (by omega),
    P.depGet_bitToStepPrefix (Nat.le_of_lt k.isLt) j.val j.isLt]
  congr 1; funext l q; unfold FeedbackProtocol.extractStepOut
  dsimp only
  rw [← asc.decodeHist_take le_rfl (P.stepStart k.val) (P.stepStart_mono (Nat.le_of_lt k.isLt)) ω sv,
    depGet_depTake]

private lemma c_hyOf_prefix {r g m B : ℕ} {γ : ℝ} (P : FeedbackProtocol r g m B γ)
    (asc : AdaptiveSignCoupling P.totalBits P.M_flat P.hM_flat P.muFlat P.hmuFlat)
    (k : Fin (g * rotStep r γ + 1)) (ω : asc.Ω_pub) (sv : SignVec P.totalBits) (i : Fin m) :
    P.yOf (cTrOf P asc ω sv) k i =
      P.stepReadout k (P.extractStepOut k le_rfl
        (asc.decodeHist (P.stepStart (k.val + 1)) (P.stepStart_mono k.isLt) ω sv)) i := by
  dsimp only [FeedbackProtocol.yOf, cTrOf, FeedbackProtocol.bitToStepEquiv, Equiv.coe_fn_mk]
  rw [P.depGet_bitToStepPrefix le_rfl k.val k.isLt]
  congr 1; funext l q; unfold FeedbackProtocol.extractStepOut; dsimp only
  rw [← asc.decodeHist_take le_rfl (P.stepStart (k.val + 1)) (P.stepStart_mono k.isLt) ω sv,
    depGet_depTake]

private lemma c_hBk_pos {r g m B : ℕ} {γ : ℝ} (hs_pos : 0 < (rotStep r γ : ℝ)) (hB_r : 0 < (B : ℝ))
    (P : FeedbackProtocol r g m B γ) (k : Fin (g * rotStep r γ + 1)) :
    (0 : ℝ) < (P.B_nat k.val : ℝ) := by
  unfold FeedbackProtocol.B_nat; split_ifs
  · push_cast; exact mul_pos hs_pos hB_r
  · exact hB_r


private lemma c_hcoeff_sq {r g m B : ℕ} {γ : ℝ}
    (hs_pos : 0 < (rotStep r γ : ℝ)) (hB_r : 0 < (B : ℝ))
    (P : FeedbackProtocol r g m B γ)
    (asc : AdaptiveSignCoupling P.totalBits P.M_flat P.hM_flat P.muFlat P.hmuFlat)
    (ω : asc.Ω_pub) (k : Fin (g * rotStep r γ + 1)) (i : Fin m) :
    ∑ a ∈ Finset.univ.filter (fun a : Fin P.totalBits => P.bitStep a = k ∧ P.bitCoord a = i),
      (cCoeff P asc ω a) ^ 2 ≤
      4 / ((P.u k) ^ 2 * ((if k.val = 0 then rotStep r γ * B else B : ℕ) : ℝ)) := by
  let s := rotStep r γ
  let T := g * s
  let K := P.totalBits
  revert ω k i
  intro ω k i
  have hset_ki : ∀ (k : Fin (T + 1)) (i : Fin m),
      (Finset.univ.filter (fun a : Fin K => P.bitStep a = k ∧ P.bitCoord a = i)) =
      ((Finset.univ : Finset (Fin (P.B_nat k.val))) ×ˢ
        (Finset.univ.filter (fun q : Fin (P.S_shot k.val) => P.shotCoord k.val q = i))).image
        (fun lq => P.bitIdx k lq.1 lq.2) := fun k i => by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_product]
    constructor
    · rintro ⟨hk, hci⟩
      refine ⟨(Fin.cast (by rw [hk]) (P.bitShot a), Fin.cast (by rw [hk]) (P.bitPos a)), ?_, ?_⟩
      · have hgen : ∀ (k' : Fin (T + 1)) (q' : Fin (P.S_shot k'.val)) (hk' : k' = k),
            P.shotCoord k'.val q' = i → P.shotCoord k.val (Fin.cast (by rw [hk']) q') = i := by
          intro k' q' hk' hq'; subst k'; exact hq'
        exact hgen (P.bitStep a) (P.bitPos a) hk hci
      · conv_rhs => rw [← P.bitIdx_eta a]
        have hgen : ∀ (k' : Fin (T + 1)) (l' : Fin (P.B_nat k'.val)) (q' : Fin (P.S_shot k'.val))
            (hk' : k' = k),
            P.bitIdx k (Fin.cast (by rw [hk']) l') (Fin.cast (by rw [hk']) q') = P.bitIdx k' l' q' := by
          intro k' l' q' hk'; subst k'; rfl
        exact hgen (P.bitStep a) (P.bitShot a) (P.bitPos a) hk
    · rintro ⟨⟨l, q⟩, hq, rfl⟩
      exact ⟨P.bitStep_bitIdx k l q, by rw [P.bitCoord_bitIdx]; exact hq⟩
  have hinj_ki : ∀ (k : Fin (T + 1)) (x y : Fin (P.B_nat k.val) × Fin (P.S_shot k.val)),
      P.bitIdx k x.1 x.2 = P.bitIdx k y.1 y.2 → x = y := fun k ⟨l₁, q₁⟩ ⟨l₂, q₂⟩ heq => by
    have hl : l₁.val = l₂.val := by
      have h1 := congrArg (fun x => (P.bitShot x).val) heq
      simpa only [P.bitShot_bitIdx_val] using h1
    have hq : q₁.val = q₂.val := by
      have h2 := congrArg (fun x => (P.bitPos x).val) heq
      simpa only [P.bitPos_bitIdx_val] using h2
    exact Prod.ext (Fin.ext hl) (Fin.ext hq)
  have hcard_filt : (Finset.univ.filter (fun a : Fin K => P.bitStep a = k ∧ P.bitCoord a = i)).card =
      P.B_nat k.val * P.N_cnt k.val i := by
    rw [hset_ki k i, Finset.card_image_of_injective _ (hinj_ki k)]
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, P.card_filter_shotCoord]
  have hN_pos : (0 : ℝ) < (P.N_cnt k.val i : ℝ) := Nat.cast_pos.mpr (P.hN_cnt k.val i)
  have hterm : ∀ a ∈ Finset.univ.filter (fun a : Fin K => P.bitStep a = k ∧ P.bitCoord a = i),
      (cCoeff P asc ω a) ^ 2 ≤ 4 / ((P.u k) ^ 2 * (P.B_nat k.val : ℝ) ^ 2 * (P.N_cnt k.val i : ℝ)) := by
    intro a ha
    have hk : P.bitStep a = k := (Finset.mem_filter.mp ha).2.1
    have hi : P.bitCoord a = i := (Finset.mem_filter.mp ha).2.2
    dsimp only [cCoeff]; rw [hk, hi]
    have hd_sq : (P.d_mult k i) ^ 2 ≤ 4 := by
      have := P.hd_mult_bound k i; rw [abs_le] at this; nlinarith
    have hu_sq : (asc.uBit ω a) ^ 2 ≤ 4 := by
      have := asc.huBit_bounds ω a; nlinarith
    rw [div_pow, mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hN_pos.le]
    have hnum : (P.d_mult k i) ^ 2 * (asc.uBit ω a) ^ 2 ≤ 16 := by nlinarith [sq_nonneg (P.d_mult k i), sq_nonneg (asc.uBit ω a)]
    have hden_pos : 0 < 2 ^ 2 * (P.u k) ^ 2 * (P.B_nat k.val : ℝ) ^ 2 * (P.N_cnt k.val i : ℝ) := by
      have := P.hu_pos k; have := c_hBk_pos hs_pos hB_r P k; positivity
    calc (P.d_mult k i) ^ 2 * (asc.uBit ω a) ^ 2 /
          (2 ^ 2 * (P.u k) ^ 2 * (P.B_nat k.val : ℝ) ^ 2 * (P.N_cnt k.val i : ℝ))
        ≤ 16 / (2 ^ 2 * (P.u k) ^ 2 * (P.B_nat k.val : ℝ) ^ 2 * (P.N_cnt k.val i : ℝ)) :=
          div_le_div_of_nonneg_right hnum hden_pos.le
      _ = 4 / ((P.u k) ^ 2 * (P.B_nat k.val : ℝ) ^ 2 * (P.N_cnt k.val i : ℝ)) := by ring
  calc ∑ a ∈ Finset.univ.filter (fun a : Fin K => P.bitStep a = k ∧ P.bitCoord a = i), (cCoeff P asc ω a) ^ 2
      ≤ ∑ _a ∈ Finset.univ.filter (fun a : Fin K => P.bitStep a = k ∧ P.bitCoord a = i),
          4 / ((P.u k) ^ 2 * (P.B_nat k.val : ℝ) ^ 2 * (P.N_cnt k.val i : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = ((P.B_nat k.val * P.N_cnt k.val i : ℕ) : ℝ) *
          (4 / ((P.u k) ^ 2 * (P.B_nat k.val : ℝ) ^ 2 * (P.N_cnt k.val i : ℝ))) := by
        rw [Finset.sum_const, hcard_filt, nsmul_eq_mul]
    _ = 4 / ((P.u k) ^ 2 * (P.B_nat k.val : ℝ)) := by
        push_cast; have := P.hu_pos k; have := c_hBk_pos hs_pos hB_r P k; field_simp [this.ne', hN_pos.ne']
    _ = 4 / ((P.u k) ^ 2 * ((if k.val = 0 then rotStep r γ * B else B : ℕ) : ℝ)) := rfl


private lemma c_hz_eq_W {r g m B : ℕ} {γ : ℝ}
    (hs_pos : 0 < (rotStep r γ : ℝ)) (hB_r : 0 < (B : ℝ))
    (P : FeedbackProtocol r g m B γ)
    (asc : AdaptiveSignCoupling P.totalBits P.M_flat P.hM_flat P.muFlat P.hmuFlat)
    (ω : asc.Ω_pub) (k : Fin (g * rotStep r γ + 1)) (i : Fin m) (sv : SignVec P.totalBits) :
    cZVal P asc ω k i sv = (P.d_mult k i / (2 * P.u k * (P.B_nat k.val : ℝ))) *
      ∑ l : Fin (P.B_nat k.val), cWShot P asc k l i ω sv := by
  let s := rotStep r γ
  let T := g * s
  let K := P.totalBits
  revert ω k i sv
  intro ω k i sv
  have hn_eq : cNVal P asc ω k i sv =
      (P.d_mult k i / (2 * P.u k * (P.B_nat k.val : ℝ))) *
        ∑ l : Fin (P.B_nat k.val), (1 / Real.sqrt (P.N_cnt k.val i : ℝ)) *
          ∑ q ∈ Finset.univ.filter (fun q : Fin (P.S_shot k.val) => P.shotCoord k.val q = i),
            signCoord (P.bitIdx k l q) sv * asc.uBit ω (P.bitIdx k l q) := by
    dsimp only [cNVal]
    rw [Finset.mul_sum]
    have hbij : ∑ a ∈ Finset.univ.filter (fun a : Fin K => P.bitStep a = k ∧ P.bitCoord a = i),
          cCoeff P asc ω a * signCoord a sv =
        ∑ lq ∈ (Finset.univ : Finset (Fin (P.B_nat k.val))) ×ˢ
          (Finset.univ.filter (fun q : Fin (P.S_shot k.val) => P.shotCoord k.val q = i)),
          cCoeff P asc ω (P.bitIdx k lq.1 lq.2) * signCoord (P.bitIdx k lq.1 lq.2) sv := by
      have hset : (Finset.univ.filter (fun a : Fin K => P.bitStep a = k ∧ P.bitCoord a = i)) =
          ((Finset.univ : Finset (Fin (P.B_nat k.val))) ×ˢ
            (Finset.univ.filter (fun q : Fin (P.S_shot k.val) => P.shotCoord k.val q = i))).image
            (fun lq => P.bitIdx k lq.1 lq.2) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_product]
        constructor
        · rintro ⟨hk, hci⟩
          refine ⟨(Fin.cast (by rw [hk]) (P.bitShot a), Fin.cast (by rw [hk]) (P.bitPos a)), ?_, ?_⟩
          · have hgen : ∀ (k' : Fin (T + 1)) (q' : Fin (P.S_shot k'.val)) (hk' : k' = k),
                P.shotCoord k'.val q' = i → P.shotCoord k.val (Fin.cast (by rw [hk']) q') = i := by
              intro k' q' hk' hq'; subst k'; exact hq'
            exact hgen (P.bitStep a) (P.bitPos a) hk hci
          · conv_rhs => rw [← P.bitIdx_eta a]
            have hgen : ∀ (k' : Fin (T + 1)) (l' : Fin (P.B_nat k'.val)) (q' : Fin (P.S_shot k'.val))
                (hk' : k' = k),
                P.bitIdx k (Fin.cast (by rw [hk']) l') (Fin.cast (by rw [hk']) q') = P.bitIdx k' l' q' := by
              intro k' l' q' hk'; subst k'; rfl
            exact hgen (P.bitStep a) (P.bitShot a) (P.bitPos a) hk
        · rintro ⟨⟨l, q⟩, hq, rfl⟩
          exact ⟨P.bitStep_bitIdx k l q, by rw [P.bitCoord_bitIdx]; exact hq⟩
      rw [hset, Finset.sum_image]
      intro ⟨l₁, q₁⟩ _ ⟨l₂, q₂⟩ _ heq
      have hl : l₁.val = l₂.val := by
        have h1 := congrArg (fun x => (P.bitShot x).val) heq
        simpa only [P.bitShot_bitIdx_val] using h1
      have hq : q₁.val = q₂.val := by
        have h2 := congrArg (fun x => (P.bitPos x).val) heq
        simpa only [P.bitPos_bitIdx_val] using h2
      exact Prod.ext (Fin.ext hl) (Fin.ext hq)
    rw [hbij, Finset.sum_product]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hci : P.shotCoord k.val q = i := (Finset.mem_filter.mp hq).2
    dsimp only [cCoeff]; rw [P.bitStep_bitIdx, P.bitCoord_bitIdx, hci]; ring
  dsimp only [cZVal, cYVal, FeedbackProtocol.yOf, FeedbackProtocol.stepReadout,
    FeedbackProtocol.shotReadoutSum, FeedbackProtocol.hVal, cWShot]
  rw [hn_eq]
  have hBk_ne : (P.B_nat k.val : ℝ) ≠ 0 := (c_hBk_pos hs_pos hB_r P k).ne'
  have hu_ne : P.u k ≠ 0 := (P.hu_pos k).ne'
  have hconst : P.d_mult k i / (2 * P.u k) *
        probExpect (P.shotLaw k (P.yPastOf (cTrOf P asc ω sv) k)) (fun y => P.shotSignSum k.val y i) =
      (P.d_mult k i / (2 * P.u k * (P.B_nat k.val : ℝ))) *
        ∑ _l : Fin (P.B_nat k.val),
          probExpect (P.shotLaw k (P.yPastOf (cTrOf P asc ω sv) k)) (fun y => P.shotSignSum k.val y i) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hBk_ne, hu_ne]
  rw [hconst, ← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  congr 1; refine Finset.sum_congr rfl fun l _ => ?_
  rw [sub_right_comm, ← mul_sub, ← Finset.sum_sub_distrib]


private lemma c_hW_orth {r g m B : ℕ} {γ : ℝ}
    (P : FeedbackProtocol r g m B γ)
    (asc : AdaptiveSignCoupling P.totalBits P.M_flat P.hM_flat P.muFlat P.hmuFlat)
    (k : Fin (g * rotStep r γ + 1)) (l : Fin (P.B_nat k.val)) (i : Fin m)
    (G : asc.Ω_pub → SignVec P.totalBits → ℝ)
    (hG : ∀ ω sv ω' sv',
        (∀ b : Fin P.totalBits, b.val < P.stepStart k.val + l.val * P.S_shot k.val →
          asc.uBit ω b = asc.uBit ω' b ∧ sv b = sv' b) →
        asc.decodeHist (P.stepStart k.val + l.val * P.S_shot k.val) (by
          have h1 := P.stepStart_mono k.isLt; rw [P.stepStart_succ] at h1
          have h2 : l.val * P.S_shot k.val ≤ P.stepBits k.val := Nat.mul_le_mul_right _ (Nat.le_of_lt l.isLt)
          dsimp only [FeedbackProtocol.totalBits] at h1 ⊢; omega) ω sv =
        asc.decodeHist (P.stepStart k.val + l.val * P.S_shot k.val) (by
          have h1 := P.stepStart_mono k.isLt; rw [P.stepStart_succ] at h1
          have h2 : l.val * P.S_shot k.val ≤ P.stepBits k.val := Nat.mul_le_mul_right _ (Nat.le_of_lt l.isLt)
          dsimp only [FeedbackProtocol.totalBits] at h1 ⊢; omega) ω' sv' →
        G ω sv = G ω' sv') :
    let _ := asc.instFin
    probExpect (cP_asc P asc) (fun p => G p.1 p.2 * cWShot P asc k l i p.1 p.2) = 0 := by
  let _ := asc.instFin
  let s := rotStep r γ
  let T := g * s
  let K := P.totalBits
  let P_asc := cP_asc P asc
  let m₀ := P.stepStart k.val + l.val * P.S_shot k.val
  have hmd : m₀ + P.S_shot k.val ≤ K := by
    have h1 : (l.val + 1) * P.S_shot k.val ≤ P.stepBits k.val := Nat.mul_le_mul_right _ l.isLt
    have h2 : P.stepStart (k.val + 1) ≤ K := P.stepStart_mono k.isLt
    rw [P.stepStart_succ] at h2
    have h3 : (l.val + 1) * P.S_shot k.val = l.val * P.S_shot k.val + P.S_shot k.val := by ring
    dsimp only [m₀]; omega
  -- Split `cWShot P asc = H_part - Z_part`
  let H_part : DepPrefix (BitCellOut P.M_flat) (m₀ + P.S_shot k.val) → ℝ := fun h' =>
    let h_step_k := P.bitToStepPrefix k.val (Nat.le_of_lt k.isLt)
      (depTake (P.stepStart k.val) (by dsimp only [m₀]; omega) h')
    let Q := P.shotLaw k (P.yPastOfPrefix (Nat.le_of_lt k.isLt) h_step_k)
    (1 / Real.sqrt (P.N_cnt k.val i : ℝ)) *
      (∑ q ∈ Finset.univ.filter (fun q : Fin (P.S_shot k.val) => P.shotCoord k.val q = i),
        let yc := depGet (m₀ + q.val) (by omega) h'
        (signVal yc.1 + cellMidpoint (P.M_shot k.val q) (Fin.cast (P.M_flat_bitIdx k l q) yc.2))) -
    probExpect Q (fun y => P.shotSignSum k.val y i)
  let Z_part : asc.Ω_pub → SignVec K → ℝ := fun ω sv =>
    (1 / Real.sqrt (P.N_cnt k.val i : ℝ)) *
      ∑ q ∈ Finset.univ.filter (fun q : Fin (P.S_shot k.val) => P.shotCoord k.val q = i),
        signCoord (P.bitIdx k l q) sv * asc.uBit ω (P.bitIdx k l q)
  have hW_split : ∀ ω sv,
      cWShot P asc k l i ω sv = H_part (asc.decodeHist (m₀ + P.S_shot k.val) hmd ω sv) - Z_part ω sv := by
    intro ω sv
    have hy_eq : P.yPastOf (cTrOf P asc ω sv) k = P.yPastOfPrefix (Nat.le_of_lt k.isLt)
        (P.bitToStepPrefix k.val (Nat.le_of_lt k.isLt)
          (depTake (P.stepStart k.val) (by dsimp only [m₀]; omega) (asc.decodeHist (m₀ + P.S_shot k.val) hmd ω sv))) := by
      rw [c_hyPast_prefix P asc k ω sv, asc.decodeHist_take hmd (P.stepStart k.val) (by dsimp only [m₀]; omega) ω sv]
    have hget_eq : ∀ q : Fin (P.S_shot k.val),
        depGet k.val k.isLt (cTrOf P asc ω sv) l q =
          let yc := depGet (m₀ + q.val) (by omega) (asc.decodeHist (m₀ + P.S_shot k.val) hmd ω sv)
          (yc.1, Fin.cast (P.M_flat_bitIdx k l q) yc.2) := fun q => by
      dsimp only [cTrOf, FeedbackProtocol.bitToStepEquiv, Equiv.coe_fn_mk]
      rw [P.depGet_bitToStepPrefix le_rfl k.val k.isLt]
      unfold FeedbackProtocol.extractStepOut; dsimp only
      rw [← asc.decodeHist_take le_rfl (m₀ + P.S_shot k.val) hmd ω sv, depGet_depTake]; rfl
    dsimp only [cWShot, H_part, Z_part]
    rw [hy_eq]; simp_rw [hget_eq, Finset.sum_sub_distrib, mul_sub]; ring
  have h1 : probExpect P_asc (fun p => G p.1 p.2 * cWShot P asc k l i p.1 p.2) =
      probExpect P_asc (fun p => G p.1 p.2 * H_part (asc.decodeHist (m₀ + P.S_shot k.val) hmd p.1 p.2)) -
      probExpect P_asc (fun p => G p.1 p.2 * Z_part p.1 p.2) := by
    simp_rw [hW_split, mul_sub]; rw [probExpect_sub]
  rw [h1]
  -- Part 1: `E[G * H_part] = 0` via `asc.hblock_cond_expect` + `P.depTailExpect_shot`!
  have hH_zero : probExpect P_asc (fun p => G p.1 p.2 * H_part (asc.decodeHist (m₀ + P.S_shot k.val) hmd p.1 p.2)) = 0 := by
    rw [asc.hblock_cond_expect m₀ (P.S_shot k.val) hmd G H_part hG]
    have htail0 : ∀ h_m : DepPrefix (BitCellOut P.M_flat) m₀,
        depTailExpect P.bitKernel m₀ (P.S_shot k.val) h_m H_part = 0 := by
      intro h_m
      let h_step_k := P.bitToStepPrefix k.val (Nat.le_of_lt k.isLt)
        (depTake (P.stepStart k.val) (Nat.le_add_right _ _) h_m)
      let Q := P.shotLaw k (P.yPastOfPrefix (Nat.le_of_lt k.isLt) h_step_k)
      have hcongr := depTailExpect_congr P.bitKernel m₀ (P.S_shot k.val) h_m
        (F := H_part)
        (G := fun h' =>
          (1 / Real.sqrt (P.N_cnt k.val i : ℝ)) *
            (∑ q ∈ Finset.univ.filter (fun q : Fin (P.S_shot k.val) => P.shotCoord k.val q = i),
              let yc := depGet (m₀ + q.val) (by omega) h'
              (signVal yc.1 + cellMidpoint (P.M_shot k.val q) (Fin.cast (P.M_flat_bitIdx k l q) yc.2))) -
          probExpect Q (fun y => P.shotSignSum k.val y i))
        (fun h' hh' => by
          dsimp only [H_part, Q, h_step_k]
          have ht : depTake (P.stepStart k.val) (by dsimp only [m₀]; omega) h' =
              depTake (P.stepStart k.val) (Nat.le_add_right _ _) h_m := by
            rw [← hh', depTake_depTake]
          rw [ht])
      rw [hcongr]
      have hshot := P.depTailExpect_shot k l h_m (fun s =>
        P.shotReadoutSum k.val s i - probExpect Q (fun y => P.shotSignSum k.val y i))
      dsimp only [FeedbackProtocol.shotReadoutSum] at hshot
      rw [hshot, probExpect_sub, probExpect_const]
      have hread : probExpect (P.oneShotDist k.val Q) (fun s =>
          (1 / Real.sqrt (P.N_cnt k.val i : ℝ)) *
            ∑ q ∈ Finset.univ.filter (fun q : Fin (P.S_shot k.val) => P.shotCoord k.val q = i),
              (signVal (s q).1 + cellMidpoint (P.M_shot k.val q) (s q).2)) =
          probExpect Q (fun y => P.shotSignSum k.val y i) := by
        have hsplit : (fun s : P.ShotVal k.val =>
            (1 / Real.sqrt (P.N_cnt k.val i : ℝ)) *
              ∑ q ∈ Finset.univ.filter (fun q : Fin (P.S_shot k.val) => P.shotCoord k.val q = i),
                (signVal (s q).1 + cellMidpoint (P.M_shot k.val q) (s q).2)) =
            fun s => P.shotSignSum k.val (fun q => (s q).1) i +
              (1 / Real.sqrt (P.N_cnt k.val i : ℝ)) *
                ∑ q ∈ Finset.univ.filter (fun q : Fin (P.S_shot k.val) => P.shotCoord k.val q = i),
                  cellMidpoint (P.M_shot k.val q) (s q).2 := funext fun s => by
          unfold FeedbackProtocol.shotSignSum; rw [Finset.sum_add_distrib, mul_add]
        rw [hsplit, probExpect_add, P.probExpect_oneShotDist_sign k.val Q (fun y => P.shotSignSum k.val y i),
          probExpect_smul]
        have hcell0 : probExpect (P.oneShotDist k.val Q) (fun s =>
            ∑ q ∈ Finset.univ.filter (fun q : Fin (P.S_shot k.val) => P.shotCoord k.val q = i),
              cellMidpoint (P.M_shot k.val q) (s q).2) = 0 := by
          unfold probExpect
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_eq_zero fun q _ => P.probExpect_oneShotDist_cellMidpoint k.val Q q
        rw [hcell0, mul_zero, add_zero]
      rw [hread, sub_self]
    have hzero : (fun p : asc.Ω_pub × SignVec K => G p.1 p.2 *
        depTailExpect P.bitKernel m₀ (P.S_shot k.val) (asc.decodeHist m₀ (by omega) p.1 p.2) H_part) =
        fun _ => 0 := funext fun p => by rw [htail0, mul_zero]
    change probExpect P_asc (fun p => G p.1 p.2 *
        depTailExpect P.bitKernel m₀ (P.S_shot k.val) (asc.decodeHist m₀ (by omega) p.1 p.2) H_part) = 0
    rw [hzero, probExpect_const]
  -- Part 2: `E[G * Z_part] = 0` by `flipSign a` involution for every `a = bitIdx k l q ≥ m₀`!
  have hZ_zero : probExpect P_asc (fun p => G p.1 p.2 * Z_part p.1 p.2) = 0 := by
    dsimp only [Z_part, P_asc]
    rw [probExpect_bind]
    refine Finset.sum_eq_zero fun ω _ => mul_eq_zero_of_right _ ?_
    unfold probExpect
    simp_rw [mul_left_comm (G ω _), Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun q _ => ?_
    let a : Fin K := P.bitIdx k l q
    have ha_ge : m₀ ≤ a.val := by dsimp only [a, m₀, FeedbackProtocol.bitIdx]; omega
    have hG_inv : ∀ sv : SignVec K, G ω (flipSign a sv) = G ω sv := fun sv =>
      hG ω (flipSign a sv) ω sv
        (fun b hb => ⟨rfl, by unfold flipSign; simp [show b ≠ a by intro h; subst h; omega]⟩)
        (asc.hdecode_causal m₀ (by omega) ω a ha_ge sv)
    have hneg : ∑ sv : SignVec K, (uniformSigns K sv : ℝ) *
          ((1 / Real.sqrt (P.N_cnt k.val i : ℝ)) * (G ω sv * (signCoord a sv * asc.uBit ω a))) =
        - ∑ sv : SignVec K, (uniformSigns K sv : ℝ) *
          ((1 / Real.sqrt (P.N_cnt k.val i : ℝ)) * (G ω sv * (signCoord a sv * asc.uBit ω a))) := by
      conv_lhs => rw [← Equiv.sum_comp (flipSignEquiv a)]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun sv _ => ?_
      have hu : (uniformSigns K (flipSign a sv) : ℝ) = (uniformSigns K sv : ℝ) := rfl
      have hs : signCoord a (flipSign a sv) = -signCoord a sv := by
        unfold signCoord flipSign; simp; cases sv a <;> simp [signVal]
      change (uniformSigns K (flipSign a sv) : ℝ) *
          ((1 / Real.sqrt (P.N_cnt k.val i : ℝ)) * (G ω (flipSign a sv) * (signCoord a (flipSign a sv) * asc.uBit ω a))) = _
      rw [hu, hG_inv sv, hs]; ring
    linarith
  rw [hH_zero, hZ_zero, sub_zero]


private lemma c_hz_orth {r g m B : ℕ} {γ : ℝ}
    (hs_pos : 0 < (rotStep r γ : ℝ)) (hB_r : 0 < (B : ℝ))
    (P : FeedbackProtocol r g m B γ)
    (asc : AdaptiveSignCoupling P.totalBits P.M_flat P.hM_flat P.muFlat P.hmuFlat)
    (k₁ k₂ : Fin (g * rotStep r γ + 1)) (hne : k₁ ≠ k₂) (i : Fin m) :
    let _ := asc.instFin
    probExpect (cP_asc P asc) (fun p => cZVal P asc p.1 k₁ i p.2 * cZVal P asc p.1 k₂ i p.2) = 0 := by
  let _ := asc.instFin
  let s := rotStep r γ
  let T := g * s
  let K := P.totalBits
  let P_asc := cP_asc P asc
  revert k₁ k₂ hne i
  have hlt : ∀ k₁ k₂ : Fin (T + 1), k₁ < k₂ → ∀ i : Fin m,
      probExpect P_asc (fun p => cZVal P asc p.1 k₁ i p.2 * cZVal P asc p.1 k₂ i p.2) = 0 := by
    intro k₁ k₂ hk12 i
    have hsum : (fun p : asc.Ω_pub × SignVec K => cZVal P asc p.1 k₁ i p.2 * cZVal P asc p.1 k₂ i p.2) =
        fun p => ∑ l : Fin (P.B_nat k₂.val),
          (cZVal P asc p.1 k₁ i p.2 * (P.d_mult k₂ i / (2 * P.u k₂ * (P.B_nat k₂.val : ℝ)))) *
            cWShot P asc k₂ l i p.1 p.2 := funext fun p => by
      rw [c_hz_eq_W hs_pos hB_r P asc p.1 k₂ i p.2, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by ring
    rw [hsum]; unfold probExpect; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun l _ => ?_
    refine c_hW_orth P asc k₂ l i (fun ω sv => cZVal P asc ω k₁ i sv * (P.d_mult k₂ i / (2 * P.u k₂ * (P.B_nat k₂.val : ℝ)))) ?_
    intro ω sv ω' sv' hagree hhist
    congr 1
    have hle_K : P.stepStart k₂.val + l.val * P.S_shot k₂.val ≤ K := by
      have h1 := P.stepStart_mono k₂.isLt; rw [P.stepStart_succ] at h1
      have h2 : l.val * P.S_shot k₂.val ≤ P.stepBits k₂.val := Nat.mul_le_mul_right _ (Nat.le_of_lt l.isLt)
      dsimp only [K, T, s, FeedbackProtocol.totalBits] at h1 ⊢; omega
    have hk1_le : P.stepStart (k₁.val + 1) ≤ P.stepStart k₂.val + l.val * P.S_shot k₂.val :=
      le_trans (P.stepStart_mono hk12) (Nat.le_add_right _ _)
    have htake1 : asc.decodeHist (P.stepStart (k₁.val + 1)) (P.stepStart_mono k₁.isLt) ω sv =
        asc.decodeHist (P.stepStart (k₁.val + 1)) (P.stepStart_mono k₁.isLt) ω' sv' := by
      rw [← asc.decodeHist_take hle_K (P.stepStart (k₁.val + 1)) hk1_le ω sv,
        ← asc.decodeHist_take hle_K (P.stepStart (k₁.val + 1)) hk1_le ω' sv', hhist]
    have htake0 : asc.decodeHist (P.stepStart k₁.val) (P.stepStart_mono (Nat.le_of_lt k₁.isLt)) ω sv =
        asc.decodeHist (P.stepStart k₁.val) (P.stepStart_mono (Nat.le_of_lt k₁.isLt)) ω' sv' := by
      rw [← asc.decodeHist_take (P.stepStart_mono k₁.isLt) (P.stepStart k₁.val) (P.stepStart_mono (Nat.le_succ k₁.val)) ω sv,
        ← asc.decodeHist_take (P.stepStart_mono k₁.isLt) (P.stepStart k₁.val) (P.stepStart_mono (Nat.le_succ k₁.val)) ω' sv', htake1]
    have hy_eq : cYVal P asc ω k₁ i sv = cYVal P asc ω' k₁ i sv' := by
      dsimp only [cYVal]; rw [c_hyOf_prefix P asc k₁ ω sv i, c_hyOf_prefix P asc k₁ ω' sv' i, htake1]
    have hh_eq : P.hVal k₁ (P.yPastOf (cTrOf P asc ω sv) k₁) i = P.hVal k₁ (P.yPastOf (cTrOf P asc ω' sv') k₁) i := by
      rw [c_hyPast_prefix P asc k₁ ω sv, c_hyPast_prefix P asc k₁ ω' sv', htake0]
    have hn_eq : cNVal P asc ω k₁ i sv = cNVal P asc ω' k₁ i sv' := by
      dsimp only [cNVal]
      refine Finset.sum_congr rfl fun a ha => ?_
      have hstep_a : P.bitStep a = k₁ := (Finset.mem_filter.mp ha).2.1
      have ha_lt : a.val < P.stepStart k₂.val + l.val * P.S_shot k₂.val := by
        have := (P.bitStep_spec a).2; rw [hstep_a] at this; omega
      have h := hagree a ha_lt
      dsimp only [cCoeff, signCoord]; rw [h.1, h.2]
    dsimp only [cZVal]; rw [hy_eq, hh_eq, hn_eq]
  intro k₁ k₂ hne i
  rcases lt_or_gt_of_ne hne with h | h
  · exact hlt k₁ k₂ h i
  · rw [show (fun p : asc.Ω_pub × SignVec K => cZVal P asc p.1 k₁ i p.2 * cZVal P asc p.1 k₂ i p.2) =
        fun p => cZVal P asc p.1 k₂ i p.2 * cZVal P asc p.1 k₁ i p.2 from funext fun p => mul_comm _ _]
    exact hlt k₂ k₁ h i


private lemma c_hmu_sq_le {r g m B : ℕ} {γ : ℝ}
    (P : FeedbackProtocol r g m B γ)
    (asc : AdaptiveSignCoupling P.totalBits P.M_flat P.hM_flat P.muFlat P.hmuFlat)
    (k : Fin (g * rotStep r γ + 1)) (l : Fin (P.B_nat k.val))
    (q : Fin (P.S_shot k.val)) (c : ℝ) :
    let _ := asc.instFin
    let μ_at : Fin (P.S_shot k.val) → asc.Ω_pub → SignVec P.totalBits → ℝ := fun q ω sv =>
      P.muFlat (P.bitIdx k l q).val (asc.decodeHist (P.bitIdx k l q).val (Nat.le_of_lt (P.bitIdx k l q).isLt) ω sv)
    probExpect (cP_asc P asc) (fun p => (μ_at q p.1 p.2 - c) ^ 2) ≤
      probExpect P.stepLaw (fun h =>
        let Q := P.shotLaw k (P.yPastOf h k)
        probExpect Q (fun y => (signFullMean Q q (fun r' => y r'.1) - c) ^ 2)) := by
  let _ := asc.instFin
  let s := rotStep r γ
  let T := g * s
  let K := P.totalBits
  let P_asc := cP_asc P asc
  let m₀ := P.stepStart k.val + l.val * P.S_shot k.val
  have hmd : m₀ + P.S_shot k.val ≤ K := by
    have h1 : (l.val + 1) * P.S_shot k.val ≤ P.stepBits k.val := Nat.mul_le_mul_right _ l.isLt
    have h2 : P.stepStart (k.val + 1) ≤ K := P.stepStart_mono k.isLt
    rw [P.stepStart_succ] at h2
    have h3 : (l.val + 1) * P.S_shot k.val = l.val * P.S_shot k.val + P.S_shot k.val := by ring
    dsimp only [m₀]; omega
  intro _ μ_at
  revert q c
  intro q c
  let a := P.bitIdx k l q
  have ha_le : a.val ≤ m₀ + P.S_shot k.val := by dsimp only [a, m₀, FeedbackProtocol.bitIdx]; omega
  let F_q : DepPrefix (BitCellOut P.M_flat) (m₀ + P.S_shot k.val) → ℝ :=
    fun h' => (P.muFlat a.val (depTake a.val ha_le h') - c) ^ 2
  have h1 : probExpect P_asc (fun p => (μ_at q p.1 p.2 - c) ^ 2) =
      probExpect (probBind asc.pub fun _ => uniformSigns K) (fun p => (1 : ℝ) *
        F_q (asc.decodeHist (m₀ + P.S_shot k.val) hmd p.1 p.2)) := by
    change probExpect (probBind asc.pub fun _ => uniformSigns K) (fun p => (μ_at q p.1 p.2 - c) ^ 2) = _
    congr 1; funext p; rw [one_mul]; dsimp only [μ_at, F_q]
    rw [asc.decodeHist_take hmd a.val ha_le p.1 p.2]
  rw [h1, asc.hblock_cond_expect m₀ (P.S_shot k.val) hmd (fun _ _ => 1) F_q (fun _ _ _ _ _ _ => rfl)]
  have htail : ∀ h_m : DepPrefix (BitCellOut P.M_flat) m₀,
      let h_step_k := P.bitToStepPrefix k.val (Nat.le_of_lt k.isLt)
        (depTake (P.stepStart k.val) (Nat.le_add_right _ _) h_m)
      let Q := P.shotLaw k (P.yPastOfPrefix (Nat.le_of_lt k.isLt) h_step_k)
      depTailExpect P.bitKernel m₀ (P.S_shot k.val) h_m F_q ≤
      probExpect Q (fun y => (signFullMean Q q (fun r' => y r'.1) - c) ^ 2) := by
    intro h_m h_step_k Q
    have hcongr := depTailExpect_congr P.bitKernel m₀ (P.S_shot k.val) h_m
      (F := F_q)
      (G := fun h' => (signPrefMean Q q.isLt (fun t : Fin q.val => (depGet (m₀ + t.val) (by omega) h').1) - c) ^ 2)
      (fun h' hh' => by
        dsimp only [F_q]
        congr 2; unfold FeedbackProtocol.muFlat
        simp only [a.isLt, ↓reduceDIte]
        have hstep_eq : P.bitStep a = k := P.bitStep_bitIdx k l q
        have hshot_eq : (P.bitShot a).val = l.val := P.bitShot_bitIdx_val k l q
        have hpos_eq : (P.bitPos a).val = q.val := P.bitPos_bitIdx_val k l q
        have hgen : ∀ (k' : Fin (T + 1)) (l' : Fin (P.B_nat k'.val)) (q' : Fin (P.S_shot k'.val))
            (hk'_le : P.stepStart k'.val ≤ a.val)
            (ht_lt : ∀ t : Fin q'.val, P.stepStart k'.val + l'.val * P.S_shot k'.val + t.val < a.val),
            k' = k → l'.val = l.val → q'.val = q.val →
            signPrefMean
              (P.shotLaw k' (P.yPastOfPrefix (Nat.le_of_lt k'.isLt)
                (P.bitToStepPrefix k'.val (Nat.le_of_lt k'.isLt)
                  (depTake (P.stepStart k'.val) hk'_le (depTake a.val ha_le h')))))
              q'.isLt
              (fun t : Fin q'.val => (depGet (P.stepStart k'.val + l'.val * P.S_shot k'.val + t.val) (ht_lt t)
                (depTake a.val ha_le h')).1) =
            signPrefMean Q q.isLt (fun t : Fin q.val => (depGet (m₀ + t.val) (by omega) h').1) := by
          intro k' l' q' hk'_le ht_lt hk' hl' hq'
          subst k'
          have hl_fin : l' = l := Fin.ext hl'
          have hq_fin : q' = q := Fin.ext hq'
          subst l'; subst q'
          have hhist_eq : P.bitToStepPrefix k.val (Nat.le_of_lt k.isLt)
              (depTake (P.stepStart k.val) hk'_le (depTake a.val ha_le h')) = h_step_k := by
            dsimp only [h_step_k]; rw [depTake_depTake, ← hh', depTake_depTake]
          have hpre_eq : (fun t : Fin q.val => (depGet (P.stepStart k.val + l.val * P.S_shot k.val + t.val) (ht_lt t)
              (depTake a.val ha_le h')).1) =
              (fun t : Fin q.val => (depGet (m₀ + t.val) (by omega) h').1) := by
            funext t; rw [depGet_depTake]
          rw [hhist_eq, hpre_eq]
        exact hgen (P.bitStep a) (P.bitShot a) (P.bitPos a) _ _ hstep_eq hshot_eq hpos_eq)
    rw [hcongr]
    have hshot := P.depTailExpect_shot k l h_m (fun s =>
      (signPrefMean Q q.isLt (fun t : Fin q.val => (s ⟨t.val, by omega⟩).1) - c) ^ 2)
    rw [hshot, P.probExpect_oneShotDist_sign k.val Q
      (fun y => (signPrefMean Q q.isLt (fun t : Fin q.val => y ⟨t.val, by omega⟩) - c) ^ 2)]
    exact signPrefMean_sq_le_signFullMean Q q c
  calc probExpect (probBind asc.pub fun _ => uniformSigns K) (fun p => 1 * depTailExpect P.bitKernel m₀ (P.S_shot k.val)
          (asc.decodeHist m₀ (by omega) p.1 p.2) F_q)
      ≤ probExpect P_asc (fun p =>
          let h_step_k := P.bitToStepPrefix k.val (Nat.le_of_lt k.isLt)
            (depTake (P.stepStart k.val) (Nat.le_add_right _ _) (asc.decodeHist m₀ (by omega) p.1 p.2))
          let Q := P.shotLaw k (P.yPastOfPrefix (Nat.le_of_lt k.isLt) h_step_k)
          probExpect Q (fun y => (signFullMean Q q (fun r' => y r'.1) - c) ^ 2)) :=
        probExpect_mono P_asc fun p => by rw [one_mul]; exact htail _
    _ = probExpect P_asc (fun p =>
          let Q := P.shotLaw k (P.yPastOf (cTrOf P asc p.1 p.2) k)
          probExpect Q (fun y => (signFullMean Q q (fun r' => y r'.1) - c) ^ 2)) := by
        congr 1; funext p
        rw [c_hyPast_prefix P asc k p.1 p.2, asc.decodeHist_take (by omega) (P.stepStart k.val) (Nat.le_add_right _ _) p.1 p.2]
    _ = probExpect P.stepLaw (fun h =>
          let Q := P.shotLaw k (P.yPastOf h k)
          probExpect Q (fun y => (signFullMean Q q (fun r' => y r'.1) - c) ^ 2)) :=
        c_hlaw_tr P asc (fun h =>
          let Q := P.shotLaw k (P.yPastOf h k)
          probExpect Q (fun y => (signFullMean Q q (fun r' => y r'.1) - c) ^ 2))


private lemma c_hcoord_L2 {r g m B : ℕ} {γ : ℝ}
    (P : FeedbackProtocol r g m B γ)
    (asc : AdaptiveSignCoupling P.totalBits P.M_flat P.hM_flat P.muFlat P.hmuFlat)
    (k : Fin (g * rotStep r γ + 1)) (l : Fin (P.B_nat k.val))
    (d' : Fin (P.S_shot k.val) → ℝ) (i : Fin m) :
    let _ := asc.instFin
    probExpect (cP_asc P asc) (fun p => (cWShot P asc k l i p.1 p.2) ^ 2) ≤
      3 * (probExpect P.stepLaw (fun h =>
            let Q := P.shotLaw k (P.yPastOf h k)
            ∑ q ∈ Finset.univ.filter (fun q : Fin (P.S_shot k.val) => P.shotCoord k.val q = i),
              probExpect Q (fun y =>
                let μ := signFullMean Q q (fun r' => y r'.1)
                (μ - d' q) ^ 2 + μ ^ 2 / (P.N_cnt k.val i : ℝ))) +
           (P.N_cnt k.val i : ℝ) / ((P.M_cell k.val i : ℝ) ^ 2)) := by
  let _ := asc.instFin
  let s := rotStep r γ
  let T := g * s
  let K := P.totalBits
  let P_asc := cP_asc P asc
  let m₀ := P.stepStart k.val + l.val * P.S_shot k.val
  have hmd : m₀ + P.S_shot k.val ≤ K := by
    have h1 : (l.val + 1) * P.S_shot k.val ≤ P.stepBits k.val := Nat.mul_le_mul_right _ l.isLt
    have h2 : P.stepStart (k.val + 1) ≤ K := P.stepStart_mono k.isLt
    rw [P.stepStart_succ] at h2
    have h3 : (l.val + 1) * P.S_shot k.val = l.val * P.S_shot k.val + P.S_shot k.val := by ring
    dsimp only [m₀]; omega
  revert i
  intro i
  let S_i := Finset.univ.filter (fun q : Fin (P.S_shot k.val) => P.shotCoord k.val q = i)
  have hS_i_card : S_i.card = P.N_cnt k.val i := P.card_filter_shotCoord k.val i
  have hN_pos : (0 : ℝ) < (P.N_cnt k.val i : ℝ) := Nat.cast_pos.mpr (P.hN_cnt k.val i)
  let c_past : asc.Ω_pub → SignVec K → ℝ := fun ω sv =>
    probExpect (P.shotLaw k (P.yPastOf (cTrOf P asc ω sv) k)) (fun y => P.shotSignSum k.val y i) -
    (1 / Real.sqrt (P.N_cnt k.val i : ℝ)) * ∑ q ∈ S_i, d' q
  let X_shot : asc.Ω_pub → SignVec K → ℝ := fun ω sv =>
    (1 / Real.sqrt (P.N_cnt k.val i : ℝ)) * ∑ q ∈ S_i,
      (signVal (depGet k.val k.isLt (cTrOf P asc ω sv) l q).1 +
       cellMidpoint (P.M_shot k.val q) (depGet k.val k.isLt (cTrOf P asc ω sv) l q).2 -
       signCoord (P.bitIdx k l q) sv * asc.uBit ω (P.bitIdx k l q) - d' q)
  have hWX : ∀ ω sv, cWShot P asc k l i ω sv = X_shot ω sv - c_past ω sv := fun ω sv => by
    dsimp only [cWShot, X_shot, c_past, S_i]
    simp_rw [Finset.sum_sub_distrib, mul_sub]; ring
  have hc_orth : probExpect P_asc (fun p => c_past p.1 p.2 * cWShot P asc k l i p.1 p.2) = 0 := by
    refine c_hW_orth P asc k l i c_past fun ω sv ω' sv' _ hhist => ?_
    dsimp only [c_past]
    rw [c_hyPast_prefix P asc k ω sv, c_hyPast_prefix P asc k ω' sv']
    have hm₀_le : P.stepStart k.val + l.val * P.S_shot k.val ≤ K := by dsimp only [m₀] at hmd; omega
    have ht : asc.decodeHist (P.stepStart k.val) (P.stepStart_mono (Nat.le_of_lt k.isLt)) ω sv =
        asc.decodeHist (P.stepStart k.val) (P.stepStart_mono (Nat.le_of_lt k.isLt)) ω' sv' := by
      rw [← asc.decodeHist_take hm₀_le (P.stepStart k.val) (Nat.le_add_right _ _) ω sv,
        ← asc.decodeHist_take hm₀_le (P.stepStart k.val) (Nat.le_add_right _ _) ω' sv', hhist]
    rw [ht]
  have hW_le_X : probExpect P_asc (fun p => (cWShot P asc k l i p.1 p.2) ^ 2) ≤
      probExpect P_asc (fun p => (X_shot p.1 p.2) ^ 2) := by
    have hdiff : ∀ ω sv, (X_shot ω sv) ^ 2 - (cWShot P asc k l i ω sv) ^ 2 =
        2 * (c_past ω sv * cWShot P asc k l i ω sv) + (c_past ω sv) ^ 2 := fun ω sv => by
      rw [hWX ω sv]; ring
    have hE : probExpect P_asc (fun p => (X_shot p.1 p.2) ^ 2) -
        probExpect P_asc (fun p => (cWShot P asc k l i p.1 p.2) ^ 2) =
        2 * probExpect P_asc (fun p => c_past p.1 p.2 * cWShot P asc k l i p.1 p.2) +
          probExpect P_asc (fun p => (c_past p.1 p.2) ^ 2) := by
      rw [← probExpect_sub]
      simp_rw [hdiff]
      rw [probExpect_add, probExpect_smul]
    rw [hc_orth, mul_zero, zero_add] at hE
    linarith [probExpect_nonneg P_asc (fun p => sq_nonneg (c_past p.1 p.2))]
  -- Decompose `X_shot = A1 + A2 + A3` via `coupling_discrepancy_identity`!
  let μ_at : Fin (P.S_shot k.val) → asc.Ω_pub → SignVec K → ℝ := fun q ω sv =>
    P.muFlat (P.bitIdx k l q).val (asc.decodeHist (P.bitIdx k l q).val (Nat.le_of_lt (P.bitIdx k l q).isLt) ω sv)
  let Y_at : Fin (P.S_shot k.val) → asc.Ω_pub → SignVec K → ℝ := fun q ω sv =>
    signVal (asc.decodeHist ((P.bitIdx k l q).val + 1) (P.bitIdx k l q).isLt ω sv).2.1
  let D'_at : Fin (P.S_shot k.val) → asc.Ω_pub → SignVec K → ℝ := fun q ω sv =>
    asc.decodeD' (P.bitIdx k l q) ω sv
  let err_at : Fin (P.S_shot k.val) → asc.Ω_pub → SignVec K → ℝ := fun q ω sv =>
    cellMidpoint (P.M_flat (P.bitIdx k l q).val)
      (asc.decodeHist ((P.bitIdx k l q).val + 1) (P.bitIdx k l q).isLt ω sv).2.2 -
    D'_at q ω sv
  let A1 : asc.Ω_pub → SignVec K → ℝ := fun ω sv =>
    (1 / Real.sqrt (P.N_cnt k.val i : ℝ)) * ∑ q ∈ S_i, (μ_at q ω sv - d' q)
  let A2 : asc.Ω_pub → SignVec K → ℝ := fun ω sv =>
    (1 / Real.sqrt (P.N_cnt k.val i : ℝ)) * ∑ q ∈ S_i, (-μ_at q ω sv * Y_at q ω sv * D'_at q ω sv)
  let A3 : asc.Ω_pub → SignVec K → ℝ := fun ω sv =>
    (1 / Real.sqrt (P.N_cnt k.val i : ℝ)) * ∑ q ∈ S_i, err_at q ω sv
  have hX_split : ∀ ω sv, X_shot ω sv = A1 ω sv + A2 ω sv + A3 ω sv := by
    intro ω sv
    dsimp only [X_shot, A1, A2, A3]
    rw [← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun q _ => ?_
    let a := P.bitIdx k l q
    have hdisc := coupling_discrepancy_identity (μ_at q ω sv) (Y_at q ω sv) (D'_at q ω sv)
      (cellMidpoint (P.M_flat a.val) (asc.decodeHist (a.val + 1) a.isLt ω sv).2.2)
    have hZ := asc.hdecode_Z a ω sv
    have hget_a : depGet k.val k.isLt (cTrOf P asc ω sv) l q =
        ((asc.decodeHist (a.val + 1) a.isLt ω sv).2.1,
         Fin.cast (P.M_flat_bitIdx k l q) (asc.decodeHist (a.val + 1) a.isLt ω sv).2.2) := by
      have hpair_eq : depGet a.val a.isLt (asc.decodeHist K le_rfl ω sv) =
          (asc.decodeHist (a.val + 1) a.isLt ω sv).2 := by
        have h1 := depGet_depTake a.val (Nat.lt_succ_self a.val) a.isLt (asc.decodeHist K le_rfl ω sv)
        rw [asc.decodeHist_take le_rfl (a.val + 1) a.isLt ω sv] at h1
        rcases h_eq : asc.decodeHist (a.val + 1) a.isLt ω sv with ⟨h_pre, x⟩
        rw [h_eq, depGet_succ_eq] at h1
        exact h1.symm
      dsimp only [cTrOf, FeedbackProtocol.bitToStepEquiv, Equiv.coe_fn_mk]
      rw [P.depGet_bitToStepPrefix le_rfl k.val k.isLt]
      change ((depGet a.val a.isLt (asc.decodeHist K le_rfl ω sv)).1,
        Fin.cast (P.M_flat_bitIdx k l q) (depGet a.val a.isLt (asc.decodeHist K le_rfl ω sv)).2) = _
      rw [hpair_eq]
    have hcell_eq : cellMidpoint (P.M_shot k.val q)
        (Fin.cast (P.M_flat_bitIdx k l q) (asc.decodeHist (a.val + 1) a.isLt ω sv).2.2) =
        cellMidpoint (P.M_flat a.val) (asc.decodeHist (a.val + 1) a.isLt ω sv).2.2 := by
      unfold cellMidpoint
      rw [Fin.val_cast]
      congr 2
      exact congrArg (Nat.cast (R := ℝ)) (P.M_flat_bitIdx k l q).symm
    rw [hget_a]; dsimp only; rw [hcell_eq]
    change Y_at q ω sv + cellMidpoint (P.M_flat a.val) (asc.decodeHist (a.val + 1) a.isLt ω sv).2.2 -
      signCoord a sv * asc.uBit ω a - d' q = _
    rw [← hZ]
    dsimp only [err_at]
    linarith
  have hX_sq_le : probExpect P_asc (fun p => (X_shot p.1 p.2) ^ 2) ≤
      3 * (probExpect P_asc (fun p => (A1 p.1 p.2) ^ 2) +
           probExpect P_asc (fun p => (A2 p.1 p.2) ^ 2) +
           probExpect P_asc (fun p => (A3 p.1 p.2) ^ 2)) := by
    rw [← probExpect_add, ← probExpect_add, ← probExpect_smul]
    refine probExpect_mono P_asc fun p => ?_
    rw [hX_split p.1 p.2]
    nlinarith [sq_nonneg (A1 p.1 p.2 - A2 p.1 p.2), sq_nonneg (A2 p.1 p.2 - A3 p.1 p.2),
      sq_nonneg (A3 p.1 p.2 - A1 p.1 p.2)]
  have hμ_sq_le := c_hmu_sq_le P asc k l
  have hA1_le : probExpect P_asc (fun p => (A1 p.1 p.2) ^ 2) ≤
      probExpect P.stepLaw (fun h =>
        let Q := P.shotLaw k (P.yPastOf h k)
        ∑ q ∈ S_i, probExpect Q (fun y => (signFullMean Q q (fun r' => y r'.1) - d' q) ^ 2)) := by
    have hpt : ∀ ω sv, (A1 ω sv) ^ 2 ≤ ∑ q ∈ S_i, (μ_at q ω sv - d' q) ^ 2 := fun ω sv => by
      dsimp only [A1]
      rw [mul_pow, one_div, inv_pow, Real.sq_sqrt hN_pos.le]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq S_i (fun _ => (1 : ℝ)) (fun q => μ_at q ω sv - d' q)
      simp only [one_mul, one_pow, Finset.sum_const, hS_i_card, nsmul_eq_mul, mul_one] at hcs
      rw [inv_mul_le_iff₀ hN_pos]; exact hcs
    calc probExpect P_asc (fun p => (A1 p.1 p.2) ^ 2)
        ≤ probExpect P_asc (fun p => ∑ q ∈ S_i, (μ_at q p.1 p.2 - d' q) ^ 2) :=
          probExpect_mono P_asc fun p => hpt p.1 p.2
      _ = ∑ q ∈ S_i, probExpect P_asc (fun p => (μ_at q p.1 p.2 - d' q) ^ 2) := by
          unfold probExpect; simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      _ ≤ ∑ q ∈ S_i, probExpect P.stepLaw (fun h =>
            let Q := P.shotLaw k (P.yPastOf h k)
            probExpect Q (fun y => (signFullMean Q q (fun r' => y r'.1) - d' q) ^ 2)) :=
          Finset.sum_le_sum fun q _ => hμ_sq_le q (d' q)
      _ = probExpect P.stepLaw (fun h =>
            let Q := P.shotLaw k (P.yPastOf h k)
            ∑ q ∈ S_i, probExpect Q (fun y => (signFullMean Q q (fun r' => y r'.1) - d' q) ^ 2)) := by
          unfold probExpect; rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
  -- Term 2: `E[A2²]` via `asc.hD'_orth_past` (cross terms vanish!) + `hμ_sq_le` at `c = 0`!
  have hA2_le : probExpect P_asc (fun p => (A2 p.1 p.2) ^ 2) ≤
      probExpect P.stepLaw (fun h =>
        let Q := P.shotLaw k (P.yPastOf h k)
        ∑ q ∈ S_i, probExpect Q (fun y => (signFullMean Q q (fun r' => y r'.1)) ^ 2 / (P.N_cnt k.val i : ℝ))) := by
    have hcross : ∀ q₁ q₂ : Fin (P.S_shot k.val), q₁ < q₂ →
        probExpect P_asc (fun p =>
          (-μ_at q₁ p.1 p.2 * Y_at q₁ p.1 p.2 * D'_at q₁ p.1 p.2) *
          (-μ_at q₂ p.1 p.2 * Y_at q₂ p.1 p.2 * D'_at q₂ p.1 p.2)) = 0 := by
      intro q₁ q₂ hq12
      let a₁ := P.bitIdx k l q₁
      let a₂ := P.bitIdx k l q₂
      have ha12 : a₁.val < a₂.val := by dsimp only [a₁, a₂, FeedbackProtocol.bitIdx]; omega
      have hrew : (fun p : asc.Ω_pub × SignVec K =>
          (-μ_at q₁ p.1 p.2 * Y_at q₁ p.1 p.2 * D'_at q₁ p.1 p.2) *
          (-μ_at q₂ p.1 p.2 * Y_at q₂ p.1 p.2 * D'_at q₂ p.1 p.2)) =
          fun p => ((-μ_at q₁ p.1 p.2 * Y_at q₁ p.1 p.2 * D'_at q₁ p.1 p.2) *
            (-μ_at q₂ p.1 p.2 * Y_at q₂ p.1 p.2)) * asc.decodeD' a₂ p.1 p.2 :=
        funext fun p => by dsimp only [D'_at, a₂]; ring
      rw [hrew]
      change probExpect (probBind asc.pub fun _ => uniformSigns K) _ = 0
      refine asc.hD'_orth_past a₂
        (fun ω sv => (-μ_at q₁ ω sv * Y_at q₁ ω sv * D'_at q₁ ω sv) * (-μ_at q₂ ω sv * Y_at q₂ ω sv))
        fun ω sv ω' sv' hagree hhist hy2 => ?_
      have h1 := hagree a₁ ha12
      have ht1 : asc.decodeHist a₁.val (Nat.le_of_lt a₁.isLt) ω sv =
          asc.decodeHist a₁.val (Nat.le_of_lt a₁.isLt) ω' sv' := by
        rw [← asc.decodeHist_take (Nat.le_of_lt a₂.isLt) a₁.val (Nat.le_of_lt ha12) ω sv,
          ← asc.decodeHist_take (Nat.le_of_lt a₂.isLt) a₁.val (Nat.le_of_lt ha12) ω' sv', hhist]
      have ht1s : asc.decodeHist (a₁.val + 1) a₁.isLt ω sv =
          asc.decodeHist (a₁.val + 1) a₁.isLt ω' sv' := by
        rw [← asc.decodeHist_take (Nat.le_of_lt a₂.isLt) (a₁.val + 1) ha12 ω sv,
          ← asc.decodeHist_take (Nat.le_of_lt a₂.isLt) (a₁.val + 1) ha12 ω' sv', hhist]
      dsimp only [μ_at, Y_at, D'_at]
      rw [ht1, ht1s, h1.2.2, hhist, hy2]
    have hA2_orth : probExpect P_asc (fun p => (A2 p.1 p.2) ^ 2) =
        (1 / (P.N_cnt k.val i : ℝ)) * ∑ q ∈ S_i,
          probExpect P_asc (fun p => (-μ_at q p.1 p.2 * Y_at q p.1 p.2 * D'_at q p.1 p.2) ^ 2) := by
      have hexp : ∀ ω sv, (A2 ω sv) ^ 2 = (1 / (P.N_cnt k.val i : ℝ)) *
          ∑ q₁ ∈ S_i, ∑ q₂ ∈ S_i,
            (-μ_at q₁ ω sv * Y_at q₁ ω sv * D'_at q₁ ω sv) *
            (-μ_at q₂ ω sv * Y_at q₂ ω sv * D'_at q₂ ω sv) := fun ω sv => by
        dsimp only [A2]
        rw [mul_pow, one_div, inv_pow, Real.sq_sqrt hN_pos.le, ← one_div, sq, Finset.sum_mul]
        congr 1; refine Finset.sum_congr rfl fun q₁ _ => Finset.mul_sum _ _ _
      simp_rw [hexp]
      rw [probExpect_smul]; congr 1
      unfold probExpect; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q₁ _ => ?_
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single q₁]
      · refine Finset.sum_congr rfl fun p _ => by ring
      · intro q₂ _ hne
        rcases lt_or_gt_of_ne hne with h | h
        · rw [show (∑ p : asc.Ω_pub × SignVec K, (P_asc p : ℝ) *
              ((-μ_at q₁ p.1 p.2 * Y_at q₁ p.1 p.2 * D'_at q₁ p.1 p.2) *
               (-μ_at q₂ p.1 p.2 * Y_at q₂ p.1 p.2 * D'_at q₂ p.1 p.2))) =
            (∑ p : asc.Ω_pub × SignVec K, (P_asc p : ℝ) *
              ((-μ_at q₂ p.1 p.2 * Y_at q₂ p.1 p.2 * D'_at q₂ p.1 p.2) *
               (-μ_at q₁ p.1 p.2 * Y_at q₁ p.1 p.2 * D'_at q₁ p.1 p.2))) from
            Finset.sum_congr rfl fun p _ => by ring]
          exact hcross q₂ q₁ h
        · exact hcross q₁ q₂ h
      · intro hnot; exact absurd (by assumption) hnot
    rw [hA2_orth]
    have hdiag : ∀ q ∈ S_i,
        probExpect P_asc (fun p => (-μ_at q p.1 p.2 * Y_at q p.1 p.2 * D'_at q p.1 p.2) ^ 2) ≤
        probExpect P.stepLaw (fun h =>
          let Q := P.shotLaw k (P.yPastOf h k)
          probExpect Q (fun y => (signFullMean Q q (fun r' => y r'.1)) ^ 2)) := by
      intro q _
      have hpt : ∀ ω sv, (-μ_at q ω sv * Y_at q ω sv * D'_at q ω sv) ^ 2 ≤ (μ_at q ω sv - 0) ^ 2 := fun ω sv => by
        have hY : (Y_at q ω sv) ^ 2 = 1 := by
          dsimp only [Y_at]
          cases (asc.decodeHist ((P.bitIdx k l q).val + 1) (P.bitIdx k l q).isLt ω sv).2.1 <;> simp [signVal]
        have hD : (D'_at q ω sv) ^ 2 ≤ 1 := by
          have := asc.hdecode_D'_bounds (P.bitIdx k l q) ω sv; nlinarith
        calc (-μ_at q ω sv * Y_at q ω sv * D'_at q ω sv) ^ 2
            = (μ_at q ω sv) ^ 2 * (Y_at q ω sv) ^ 2 * (D'_at q ω sv) ^ 2 := by ring
          _ ≤ (μ_at q ω sv) ^ 2 * 1 * 1 := by rw [hY]; nlinarith [sq_nonneg (μ_at q ω sv)]
          _ = (μ_at q ω sv - 0) ^ 2 := by ring
      exact (probExpect_mono P_asc fun p => hpt p.1 p.2).trans (by
        simpa only [sub_zero] using hμ_sq_le q 0)
    calc (1 / (P.N_cnt k.val i : ℝ)) * ∑ q ∈ S_i,
            probExpect P_asc (fun p => (-μ_at q p.1 p.2 * Y_at q p.1 p.2 * D'_at q p.1 p.2) ^ 2)
        ≤ (1 / (P.N_cnt k.val i : ℝ)) * ∑ q ∈ S_i, probExpect P.stepLaw (fun h =>
            let Q := P.shotLaw k (P.yPastOf h k)
            probExpect Q (fun y => (signFullMean Q q (fun r' => y r'.1)) ^ 2)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hdiag) (by positivity)
      _ = probExpect P.stepLaw (fun h =>
            let Q := P.shotLaw k (P.yPastOf h k)
            ∑ q ∈ S_i, probExpect Q (fun y => (signFullMean Q q (fun r' => y r'.1)) ^ 2 / (P.N_cnt k.val i : ℝ))) := by
          unfold probExpect; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun h _ =>
            Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun y _ => by ring
  -- Term 3: `E[A3²] ≤ N_cnt k i / (M_cell k i)²` pointwise!
  have hA3_le : probExpect P_asc (fun p => (A3 p.1 p.2) ^ 2) ≤
      (P.N_cnt k.val i : ℝ) / ((P.M_cell k.val i : ℝ) ^ 2) := by
    have hpt : ∀ ω sv, (A3 ω sv) ^ 2 ≤ (P.N_cnt k.val i : ℝ) / ((P.M_cell k.val i : ℝ) ^ 2) := fun ω sv => by
      dsimp only [A3]
      rw [mul_pow, one_div, inv_pow, Real.sq_sqrt hN_pos.le]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq S_i (fun _ => (1 : ℝ)) (fun q => err_at q ω sv)
      simp only [one_mul, one_pow, Finset.sum_const, hS_i_card, nsmul_eq_mul, mul_one] at hcs
      have herr : ∑ q ∈ S_i, (err_at q ω sv) ^ 2 ≤
          (P.N_cnt k.val i : ℝ) / ((P.M_cell k.val i : ℝ) ^ 2) := by
        calc ∑ q ∈ S_i, (err_at q ω sv) ^ 2
            ≤ ∑ _q ∈ S_i, (1 / (P.M_cell k.val i : ℝ)) ^ 2 := by
              refine Finset.sum_le_sum fun q hq => ?_
              have hci : P.shotCoord k.val q = i := (Finset.mem_filter.mp hq).2
              have he := asc.hdecode_round_err (P.bitIdx k l q) ω sv
              have hMeq : P.M_flat (P.bitIdx k l q).val = P.M_cell k.val i := by
                rw [P.M_flat_bitIdx k l q]; unfold FeedbackProtocol.M_shot; rw [hci]
              have he' : |err_at q ω sv| ≤ 1 / (P.M_cell k.val i : ℝ) :=
                calc |err_at q ω sv| ≤ 1 / (P.M_flat (P.bitIdx k l q).val : ℝ) := he
                  _ = 1 / (P.M_cell k.val i : ℝ) := by rw [hMeq]
              exact sq_le_sq.mpr (by rwa [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (P.M_cell k.val i : ℝ))])
          _ = (P.N_cnt k.val i : ℝ) / ((P.M_cell k.val i : ℝ) ^ 2) := by
              rw [Finset.sum_const, hS_i_card, nsmul_eq_mul]; ring
      calc (P.N_cnt k.val i : ℝ)⁻¹ * (∑ q ∈ S_i, err_at q ω sv) ^ 2
          ≤ (P.N_cnt k.val i : ℝ)⁻¹ * ((P.N_cnt k.val i : ℝ) * ∑ q ∈ S_i, (err_at q ω sv) ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hN_pos.le)
        _ = ∑ q ∈ S_i, (err_at q ω sv) ^ 2 := by field_simp [hN_pos.ne']
        _ ≤ (P.N_cnt k.val i : ℝ) / ((P.M_cell k.val i : ℝ) ^ 2) := herr
    exact (probExpect_mono P_asc fun p => hpt p.1 p.2).trans (le_of_eq (probExpect_const P_asc _))
  -- Combine all 3 terms!
  have hcomb := hW_le_X.trans hX_sq_le
  have hadd12 : probExpect P.stepLaw (fun h =>
        let Q := P.shotLaw k (P.yPastOf h k)
        ∑ q ∈ S_i, probExpect Q (fun y => (signFullMean Q q (fun r' => y r'.1) - d' q) ^ 2)) +
      probExpect P.stepLaw (fun h =>
        let Q := P.shotLaw k (P.yPastOf h k)
        ∑ q ∈ S_i, probExpect Q (fun y => (signFullMean Q q (fun r' => y r'.1)) ^ 2 / (P.N_cnt k.val i : ℝ))) =
      probExpect P.stepLaw (fun h =>
        let Q := P.shotLaw k (P.yPastOf h k)
        ∑ q ∈ S_i, probExpect Q (fun y =>
          (signFullMean Q q (fun r' => y r'.1) - d' q) ^ 2 +
            (signFullMean Q q (fun r' => y r'.1)) ^ 2 / (P.N_cnt k.val i : ℝ))) := by
    rw [← probExpect_add]; congr 1; funext h
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun q _ => (probExpect_add _ _ _).symm
  linarith


private lemma c_hz_L2 {r g m B : ℕ} {γ : ℝ}
    (hs_pos : 0 < (rotStep r γ : ℝ)) (hB_r : 0 < (B : ℝ))
    (P : FeedbackProtocol r g m B γ)
    (asc : AdaptiveSignCoupling P.totalBits P.M_flat P.hM_flat P.muFlat P.hmuFlat)
    (W C_noise : ℝ) (E : Fin (g * rotStep r γ + 1) → ℝ)
    (hW_le_E : ∀ k, W ≤ E k)
    (hnoise_cond : ∀ k : Fin (g * rotStep r γ + 1),
      ∃ d' : Fin (P.S_shot k.val) → ℝ,
        probExpect P.stepLaw (fun h =>
          let Q := P.shotLaw k (P.yPastOf h k)
          ∑ q : Fin (P.S_shot k.val), probExpect Q (fun y =>
            let μ := signFullMean Q q (fun r' => y r'.1)
            (μ - d' q) ^ 2 + μ ^ 2 / (P.N_cnt k.val (P.shotCoord k.val q) : ℝ))) ≤
          C_noise * (P.u k) ^ 2 * E k)
    (hmesh : ∀ k : Fin (g * rotStep r γ + 1),
      ∑ i : Fin m, (P.N_cnt k.val i : ℝ) / ((P.M_cell k.val i : ℝ) ^ 2) ≤ (P.u k) ^ 2 * W)
    (k : Fin (g * rotStep r γ + 1)) :
    let _ := asc.instFin
    ((if k.val = 0 then rotStep r γ * B else B : ℕ) : ℝ) *
      (∑ ω : asc.Ω_pub, (asc.pub ω : ℝ) * ∑ sv : SignVec P.totalBits, (uniformSigns P.totalBits sv : ℝ) *
        ∑ i : Fin m, (cZVal P asc ω k i sv) ^ 2) ≤ (3 * (C_noise + 1)) * E k := by
  intro _
  let s := rotStep r γ
  let T := g * s
  let K := P.totalBits
  let P_asc := cP_asc P asc
  let C_z : ℝ := 3 * (C_noise + 1)
  obtain ⟨d', hd'_bound⟩ := hnoise_cond k
  have hshot_L2 : ∀ l : Fin (P.B_nat k.val),
      probExpect P_asc (fun p => ∑ i : Fin m, (cWShot P asc k l i p.1 p.2) ^ 2) ≤
        C_z * (P.u k) ^ 2 * E k := by
    intro l
    have hsum_i : probExpect P_asc (fun p => ∑ i : Fin m, (cWShot P asc k l i p.1 p.2) ^ 2) =
        ∑ i : Fin m, probExpect P_asc (fun p => (cWShot P asc k l i p.1 p.2) ^ 2) := by
      unfold probExpect; simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    rw [hsum_i]
    have hfib : ∑ i : Fin m, probExpect P.stepLaw (fun h =>
          let Q := P.shotLaw k (P.yPastOf h k)
          ∑ q ∈ Finset.univ.filter (fun q : Fin (P.S_shot k.val) => P.shotCoord k.val q = i),
            probExpect Q (fun y =>
              let μ := signFullMean Q q (fun r' => y r'.1)
              (μ - d' q) ^ 2 + μ ^ 2 / (P.N_cnt k.val i : ℝ))) =
        probExpect P.stepLaw (fun h =>
          let Q := P.shotLaw k (P.yPastOf h k)
          ∑ q : Fin (P.S_shot k.val), probExpect Q (fun y =>
            let μ := signFullMean Q q (fun r' => y r'.1)
            (μ - d' q) ^ 2 + μ ^ 2 / (P.N_cnt k.val (P.shotCoord k.val q) : ℝ))) := by
      unfold probExpect; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun h _ => ?_
      rw [← Finset.mul_sum]; congr 1
      have hcong : ∀ i : Fin m,
          ∑ q ∈ Finset.univ.filter (fun q : Fin (P.S_shot k.val) => P.shotCoord k.val q = i),
            probExpect (P.shotLaw k (P.yPastOf h k)) (fun y =>
              let μ := signFullMean (P.shotLaw k (P.yPastOf h k)) q (fun r' => y r'.1)
              (μ - d' q) ^ 2 + μ ^ 2 / (P.N_cnt k.val i : ℝ)) =
          ∑ q ∈ Finset.univ.filter (fun q : Fin (P.S_shot k.val) => P.shotCoord k.val q = i),
            probExpect (P.shotLaw k (P.yPastOf h k)) (fun y =>
              let μ := signFullMean (P.shotLaw k (P.yPastOf h k)) q (fun r' => y r'.1)
              (μ - d' q) ^ 2 + μ ^ 2 / (P.N_cnt k.val (P.shotCoord k.val q) : ℝ)) := fun i =>
        Finset.sum_congr rfl fun q hq => by rw [(Finset.mem_filter.mp hq).2]
      refine (Finset.sum_congr rfl fun i _ => hcong i).trans ?_
      exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
    calc ∑ i : Fin m, probExpect P_asc (fun p => (cWShot P asc k l i p.1 p.2) ^ 2)
        ≤ ∑ i : Fin m, 3 * (probExpect P.stepLaw (fun h =>
              let Q := P.shotLaw k (P.yPastOf h k)
              ∑ q ∈ Finset.univ.filter (fun q : Fin (P.S_shot k.val) => P.shotCoord k.val q = i),
                probExpect Q (fun y =>
                  let μ := signFullMean Q q (fun r' => y r'.1)
                  (μ - d' q) ^ 2 + μ ^ 2 / (P.N_cnt k.val i : ℝ))) +
            (P.N_cnt k.val i : ℝ) / ((P.M_cell k.val i : ℝ) ^ 2)) := Finset.sum_le_sum fun i _ => c_hcoord_L2 P asc k l d' i
      _ = 3 * (probExpect P.stepLaw (fun h =>
              let Q := P.shotLaw k (P.yPastOf h k)
              ∑ q : Fin (P.S_shot k.val), probExpect Q (fun y =>
                let μ := signFullMean Q q (fun r' => y r'.1)
                (μ - d' q) ^ 2 + μ ^ 2 / (P.N_cnt k.val (P.shotCoord k.val q) : ℝ))) +
            ∑ i : Fin m, (P.N_cnt k.val i : ℝ) / ((P.M_cell k.val i : ℝ) ^ 2)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, hfib]
      _ ≤ 3 * (C_noise * (P.u k) ^ 2 * E k + (P.u k) ^ 2 * W) :=
          mul_le_mul_of_nonneg_left (add_le_add hd'_bound (hmesh k)) (by norm_num)
      _ ≤ 3 * (C_noise * (P.u k) ^ 2 * E k + (P.u k) ^ 2 * E k) := by
          gcongr; exact hW_le_E k
      _ = C_z * (P.u k) ^ 2 * E k := by dsimp only [C_z]; ring
  -- Cross-shot orthogonality within step `k`: `E[cWShot P asc k l₁ i * cWShot P asc k l₂ i] = 0` for `l₁ ≠ l₂`!
  have hW_shot_orth : ∀ (i : Fin m) (l₁ l₂ : Fin (P.B_nat k.val)), l₁ ≠ l₂ →
      probExpect P_asc (fun p => cWShot P asc k l₁ i p.1 p.2 * cWShot P asc k l₂ i p.1 p.2) = 0 := by
    have hlt : ∀ (i : Fin m) (l₁ l₂ : Fin (P.B_nat k.val)), l₁ < l₂ →
        probExpect P_asc (fun p => cWShot P asc k l₁ i p.1 p.2 * cWShot P asc k l₂ i p.1 p.2) = 0 := by
      intro i l₁ l₂ hl12
      refine c_hW_orth P asc k l₂ i (cWShot P asc k l₁ i) fun ω sv ω' sv' hagree hhist => ?_
      have hm2_le : P.stepStart k.val + l₂.val * P.S_shot k.val ≤ K := by
        have h2 := P.stepStart_mono k.isLt; rw [P.stepStart_succ] at h2
        have h3 : l₂.val * P.S_shot k.val ≤ P.stepBits k.val := Nat.mul_le_mul_right _ (Nat.le_of_lt l₂.isLt)
        dsimp only [K, T, s, FeedbackProtocol.totalBits] at h2 ⊢; omega
      have hm1_le : P.stepStart k.val + (l₁.val + 1) * P.S_shot k.val ≤ P.stepStart k.val + l₂.val * P.S_shot k.val :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ hl12) _
      have hm0_le : P.stepStart k.val ≤ P.stepStart k.val + l₂.val * P.S_shot k.val := Nat.le_add_right _ _
      have htake0 : asc.decodeHist (P.stepStart k.val) (P.stepStart_mono (Nat.le_of_lt k.isLt)) ω sv =
          asc.decodeHist (P.stepStart k.val) (P.stepStart_mono (Nat.le_of_lt k.isLt)) ω' sv' := by
        rw [← asc.decodeHist_take hm2_le (P.stepStart k.val) hm0_le ω sv,
          ← asc.decodeHist_take hm2_le (P.stepStart k.val) hm0_le ω' sv', hhist]
      dsimp only [cWShot]
      rw [c_hyPast_prefix P asc k ω sv, c_hyPast_prefix P asc k ω' sv', htake0]
      congr 2
      refine Finset.sum_congr rfl fun q _ => ?_
      let a := P.bitIdx k l₁ q
      have ha_lt : a.val < P.stepStart k.val + l₂.val * P.S_shot k.val := by
        have h1 : l₁.val * P.S_shot k.val + q.val < (l₁.val + 1) * P.S_shot k.val := by
          have : (l₁.val + 1) * P.S_shot k.val = l₁.val * P.S_shot k.val + P.S_shot k.val := by ring
          omega
        dsimp only [a, FeedbackProtocol.bitIdx]; omega
      have h1 := hagree a ha_lt
      have hget : depGet k.val k.isLt (cTrOf P asc ω sv) l₁ q = depGet k.val k.isLt (cTrOf P asc ω' sv') l₁ q := by
        have hpair_eq : depGet a.val a.isLt (asc.decodeHist K le_rfl ω sv) =
            depGet a.val a.isLt (asc.decodeHist K le_rfl ω' sv') := by
          rw [← depGet_depTake a.val ha_lt hm2_le (asc.decodeHist K le_rfl ω sv),
            ← depGet_depTake a.val ha_lt hm2_le (asc.decodeHist K le_rfl ω' sv'),
            asc.decodeHist_take le_rfl (P.stepStart k.val + l₂.val * P.S_shot k.val) hm2_le ω sv,
            asc.decodeHist_take le_rfl (P.stepStart k.val + l₂.val * P.S_shot k.val) hm2_le ω' sv',
            hhist]
        dsimp only [cTrOf, FeedbackProtocol.bitToStepEquiv, Equiv.coe_fn_mk]
        rw [P.depGet_bitToStepPrefix le_rfl k.val k.isLt, P.depGet_bitToStepPrefix le_rfl k.val k.isLt]
        change ((depGet a.val a.isLt (asc.decodeHist K le_rfl ω sv)).1,
          Fin.cast (P.M_flat_bitIdx k l₁ q) (depGet a.val a.isLt (asc.decodeHist K le_rfl ω sv)).2) =
          ((depGet a.val a.isLt (asc.decodeHist K le_rfl ω' sv')).1,
          Fin.cast (P.M_flat_bitIdx k l₁ q) (depGet a.val a.isLt (asc.decodeHist K le_rfl ω' sv')).2)
        rw [hpair_eq]
      rw [hget]; dsimp only [signCoord]; rw [h1.1, h1.2]
    intro i l₁ l₂ hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact hlt i l₁ l₂ h
    · rw [show (fun p : asc.Ω_pub × SignVec K => cWShot P asc k l₁ i p.1 p.2 * cWShot P asc k l₂ i p.1 p.2) =
          fun p => cWShot P asc k l₂ i p.1 p.2 * cWShot P asc k l₁ i p.1 p.2 from funext fun p => mul_comm _ _]
      exact hlt i l₂ l₁ h
  -- Now evaluate `B_k * E[‖z_k‖²]`!
  have hrewrite_E : (∑ ω : asc.Ω_pub, (asc.pub ω : ℝ) * ∑ sv : SignVec K, (uniformSigns K sv : ℝ) *
        ∑ i : Fin m, (cZVal P asc ω k i sv) ^ 2) =
      probExpect P_asc (fun p => ∑ i : Fin m, (cZVal P asc p.1 k i p.2) ^ 2) := by
    dsimp only [P_asc]; rw [probExpect_bind]; rfl
  rw [hrewrite_E]
  have hz_i_sq : ∀ i : Fin m,
      probExpect P_asc (fun p => (cZVal P asc p.1 k i p.2) ^ 2) ≤
        (1 / ((P.u k) ^ 2 * (P.B_nat k.val : ℝ) ^ 2)) *
          ∑ l : Fin (P.B_nat k.val), probExpect P_asc (fun p => (cWShot P asc k l i p.1 p.2) ^ 2) := by
    intro i
    have hexp : probExpect P_asc (fun p => (cZVal P asc p.1 k i p.2) ^ 2) =
        (P.d_mult k i / (2 * P.u k * (P.B_nat k.val : ℝ))) ^ 2 *
          ∑ l : Fin (P.B_nat k.val), probExpect P_asc (fun p => (cWShot P asc k l i p.1 p.2) ^ 2) := by
      have h1 : (fun p : asc.Ω_pub × SignVec K => (cZVal P asc p.1 k i p.2) ^ 2) =
          fun p => (P.d_mult k i / (2 * P.u k * (P.B_nat k.val : ℝ))) ^ 2 *
            ∑ l₁ : Fin (P.B_nat k.val), ∑ l₂ : Fin (P.B_nat k.val),
              cWShot P asc k l₁ i p.1 p.2 * cWShot P asc k l₂ i p.1 p.2 := funext fun p => by
        rw [c_hz_eq_W hs_pos hB_r P asc p.1 k i p.2, mul_pow]
        congr 1; rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun l₁ _ => Finset.mul_sum _ _ _
      rw [h1, probExpect_smul]; congr 1
      unfold probExpect; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l₁ _ => ?_
      rw [Finset.sum_comm, Finset.sum_eq_single l₁]
      · refine Finset.sum_congr rfl fun p _ => by ring
      · intro l₂ _ hne; exact hW_shot_orth i l₁ l₂ hne.symm
      · simp
    rw [hexp]
    have hcoef : (P.d_mult k i / (2 * P.u k * (P.B_nat k.val : ℝ))) ^ 2 ≤
        1 / ((P.u k) ^ 2 * (P.B_nat k.val : ℝ) ^ 2) := by
      have hd_sq : (P.d_mult k i) ^ 2 ≤ 4 := by
        have := P.hd_mult_bound k i; rw [abs_le] at this; nlinarith
      have hden_pos : 0 < 4 * (P.u k) ^ 2 * (P.B_nat k.val : ℝ) ^ 2 := by
        have := P.hu_pos k; have := c_hBk_pos hs_pos hB_r P k; positivity
      calc (P.d_mult k i / (2 * P.u k * (P.B_nat k.val : ℝ))) ^ 2
          = (P.d_mult k i) ^ 2 / (4 * (P.u k) ^ 2 * (P.B_nat k.val : ℝ) ^ 2) := by ring
        _ ≤ 4 / (4 * (P.u k) ^ 2 * (P.B_nat k.val : ℝ) ^ 2) := div_le_div_of_nonneg_right hd_sq hden_pos.le
        _ = 1 / ((P.u k) ^ 2 * (P.B_nat k.val : ℝ) ^ 2) := by ring
    exact mul_le_mul_of_nonneg_right hcoef (Finset.sum_nonneg fun _ _ => probExpect_nonneg P_asc fun _ => sq_nonneg _)
  have hsum_z : probExpect P_asc (fun p => ∑ i : Fin m, (cZVal P asc p.1 k i p.2) ^ 2) =
      ∑ i : Fin m, probExpect P_asc (fun p => (cZVal P asc p.1 k i p.2) ^ 2) := by
    unfold probExpect; simp_rw [Finset.mul_sum]; exact Finset.sum_comm
  rw [hsum_z]
  calc ((if k.val = 0 then rotStep r γ * B else B : ℕ) : ℝ) *
          ∑ i : Fin m, probExpect P_asc (fun p => (cZVal P asc p.1 k i p.2) ^ 2)
      ≤ (P.B_nat k.val : ℝ) * ∑ i : Fin m, (1 / ((P.u k) ^ 2 * (P.B_nat k.val : ℝ) ^ 2)) *
          ∑ l : Fin (P.B_nat k.val), probExpect P_asc (fun p => (cWShot P asc k l i p.1 p.2) ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hz_i_sq i) (c_hBk_pos hs_pos hB_r P k).le
    _ = (1 / ((P.u k) ^ 2 * (P.B_nat k.val : ℝ))) *
          ∑ l : Fin (P.B_nat k.val), probExpect P_asc (fun p => ∑ i : Fin m, (cWShot P asc k l i p.1 p.2) ^ 2) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        have hswap : ∀ l : Fin (P.B_nat k.val),
            ∑ i : Fin m, probExpect P_asc (fun p => (cWShot P asc k l i p.1 p.2) ^ 2) =
            probExpect P_asc (fun p => ∑ i : Fin m, (cWShot P asc k l i p.1 p.2) ^ 2) := fun l => by
          unfold probExpect; rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
        simp_rw [hswap]
        have hBne := (c_hBk_pos hs_pos hB_r P k).ne'; have hune := (P.hu_pos k).ne'
        field_simp [hBne, hune]
    _ ≤ (1 / ((P.u k) ^ 2 * (P.B_nat k.val : ℝ))) *
          ∑ _l : Fin (P.B_nat k.val), C_z * (P.u k) ^ 2 * E k :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => hshot_L2 l) (by positivity)
    _ = C_z * E k := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hBne := (c_hBk_pos hs_pos hB_r P k).ne'; have hune := (P.hu_pos k).ne'
        field_simp [hBne, hune]


private lemma c_hfuture_zero {r g m B : ℕ} {γ : ℝ}
    (hs_pos : 0 < (rotStep r γ : ℝ)) (hB_r : 0 < (B : ℝ))
    (P : FeedbackProtocol r g m B γ)
    (asc : AdaptiveSignCoupling P.totalBits P.M_flat P.hM_flat P.muFlat P.hmuFlat)
    (m_step : ∀ j : Fin (g * rotStep r γ + 1), (Fin j.val → Fin m → ℝ) → Fin m → ℝ)
    (b : Fin m → ℝ)
    (j k : Fin (g * rotStep r γ + 1)) (hjk : j ≤ k) (i : Fin m) :
    probExpect P.stepLaw (fun h =>
      (m_step j (P.yPastOf h j) i - b i) * (P.yOf h k i - P.hVal k (P.yPastOf h k) i)) = 0 := by
  let _ := asc.instFin
  let s := rotStep r γ
  let T := g * s
  let K := P.totalBits
  let P_asc := cP_asc P asc
  let f_step : DepPrefix P.StepOut (T + 1) → Fin (T + 1) → Fin m → ℝ :=
    fun h k i => m_step k (P.yPastOf h k) i - b i
  let f_val : asc.Ω_pub → Fin (T + 1) → Fin m → SignVec K → ℝ :=
    fun ω k i sv => m_step k (P.yPastOf (cTrOf P asc ω sv) k) i - b i
  change probExpect P.stepLaw (fun h => f_step h j i * (P.yOf h k i - P.hVal k (P.yPastOf h k) i)) = 0
  revert j k hjk i
  intro j k hjk i
  rw [← c_hlaw_tr P asc]
  have hdecomp : ∀ ω sv, P.yOf (cTrOf P asc ω sv) k i - P.hVal k (P.yPastOf (cTrOf P asc ω sv) k) i =
      cNVal P asc ω k i sv + cZVal P asc ω k i sv := fun ω sv => by dsimp only [cZVal, cYVal]; ring
  have h1 : probExpect P_asc (fun p => f_step (cTrOf P asc p.1 p.2) j i *
        (P.yOf (cTrOf P asc p.1 p.2) k i - P.hVal k (P.yPastOf (cTrOf P asc p.1 p.2) k) i)) =
      probExpect P_asc (fun p => f_val p.1 j i p.2 * cNVal P asc p.1 k i p.2) +
      probExpect P_asc (fun p => f_val p.1 j i p.2 * cZVal P asc p.1 k i p.2) := by
    rw [← probExpect_add]; congr 1; funext p; rw [hdecomp]; dsimp only [f_val, f_step]; ring
  rw [h1]
  have hf_dep : ∀ (l : Fin (P.B_nat k.val)) ω sv ω' sv',
      (∀ b : Fin K, b.val < P.stepStart k.val + l.val * P.S_shot k.val → asc.uBit ω b = asc.uBit ω' b ∧ sv b = sv' b) →
      asc.decodeHist (P.stepStart k.val + l.val * P.S_shot k.val) (by
        have h2 := P.stepStart_mono k.isLt; rw [P.stepStart_succ] at h2
        have h3 : l.val * P.S_shot k.val ≤ P.stepBits k.val := Nat.mul_le_mul_right _ (Nat.le_of_lt l.isLt)
        dsimp only [K, T, s, FeedbackProtocol.totalBits] at h2 ⊢; omega) ω sv =
      asc.decodeHist (P.stepStart k.val + l.val * P.S_shot k.val) (by
        have h2 := P.stepStart_mono k.isLt; rw [P.stepStart_succ] at h2
        have h3 : l.val * P.S_shot k.val ≤ P.stepBits k.val := Nat.mul_le_mul_right _ (Nat.le_of_lt l.isLt)
        dsimp only [K, T, s, FeedbackProtocol.totalBits] at h2 ⊢; omega) ω' sv' →
      f_val ω j i sv = f_val ω' j i sv' := by
    intro l ω sv ω' sv' _ hhist
    dsimp only [f_val]; rw [c_hyPast_prefix P asc j ω sv, c_hyPast_prefix P asc j ω' sv']
    have hle_K : P.stepStart k.val + l.val * P.S_shot k.val ≤ K := by
      have h2 := P.stepStart_mono k.isLt; rw [P.stepStart_succ] at h2
      have h3 : l.val * P.S_shot k.val ≤ P.stepBits k.val := Nat.mul_le_mul_right _ (Nat.le_of_lt l.isLt)
      dsimp only [K, T, s, FeedbackProtocol.totalBits] at h2 ⊢; omega
    have hj_le : P.stepStart j.val ≤ P.stepStart k.val + l.val * P.S_shot k.val :=
      le_trans (P.stepStart_mono hjk) (Nat.le_add_right _ _)
    have ht : asc.decodeHist (P.stepStart j.val) (P.stepStart_mono (Nat.le_of_lt j.isLt)) ω sv =
        asc.decodeHist (P.stepStart j.val) (P.stepStart_mono (Nat.le_of_lt j.isLt)) ω' sv' := by
      rw [← asc.decodeHist_take hle_K (P.stepStart j.val) hj_le ω sv,
        ← asc.decodeHist_take hle_K (P.stepStart j.val) hj_le ω' sv', hhist]
    rw [ht]
  have hfn0 : probExpect P_asc (fun p => f_val p.1 j i p.2 * cNVal P asc p.1 k i p.2) = 0 := by
    dsimp only [cNVal, P_asc]; rw [probExpect_bind]
    refine Finset.sum_eq_zero fun ω _ => mul_eq_zero_of_right _ ?_
    unfold probExpect; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a ha => ?_
    have hstep_a : P.bitStep a = k := (Finset.mem_filter.mp ha).2.1
    have ha_ge : P.stepStart j.val ≤ a.val := by
      have := (P.bitStep_spec a).1; rw [hstep_a] at this
      exact le_trans (P.stepStart_mono hjk) this
    have hf_inv : ∀ sv : SignVec K, f_val ω j i (flipSign a sv) = f_val ω j i sv := fun sv => by
      dsimp only [f_val]; rw [c_hyPast_prefix P asc j ω (flipSign a sv), c_hyPast_prefix P asc j ω sv,
        asc.hdecode_causal (P.stepStart j.val) _ ω a ha_ge sv]
    have hneg : ∑ sv : SignVec K, (uniformSigns K sv : ℝ) * (f_val ω j i sv * (cCoeff P asc ω a * signCoord a sv)) =
        - ∑ sv : SignVec K, (uniformSigns K sv : ℝ) * (f_val ω j i sv * (cCoeff P asc ω a * signCoord a sv)) := by
      conv_lhs => rw [← Equiv.sum_comp (flipSignEquiv a)]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun sv _ => ?_
      have hu : (uniformSigns K (flipSign a sv) : ℝ) = (uniformSigns K sv : ℝ) := rfl
      have hs : signCoord a (flipSign a sv) = -signCoord a sv := by
        unfold signCoord flipSign; simp; cases sv a <;> simp [signVal]
      change (uniformSigns K (flipSign a sv) : ℝ) *
          (f_val ω j i (flipSign a sv) * (cCoeff P asc ω a * signCoord a (flipSign a sv))) = _
      rw [hu, hf_inv sv, hs]; ring
    linarith
  have hfz0 : probExpect P_asc (fun p => f_val p.1 j i p.2 * cZVal P asc p.1 k i p.2) = 0 := by
    have hsum : (fun p : asc.Ω_pub × SignVec K => f_val p.1 j i p.2 * cZVal P asc p.1 k i p.2) =
        fun p => ∑ l : Fin (P.B_nat k.val),
          (f_val p.1 j i p.2 * (P.d_mult k i / (2 * P.u k * (P.B_nat k.val : ℝ)))) *
            cWShot P asc k l i p.1 p.2 := funext fun p => by
      rw [c_hz_eq_W hs_pos hB_r P asc p.1 k i p.2, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by ring
    rw [hsum]; unfold probExpect; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun l _ =>
      c_hW_orth P asc k l i (fun ω sv => f_val ω j i sv * (P.d_mult k i / (2 * P.u k * (P.B_nat k.val : ℝ))))
        (fun ω sv ω' sv' hagree hhist => by rw [hf_dep l ω sv ω' sv' hagree hhist])
  rw [hfn0, hfz0, add_zero]


private lemma c_hN_le {r g m B : ℕ} {γ : ℝ}
    (hs_pos : 0 < (rotStep r γ : ℝ)) (hB_r : 0 < (B : ℝ))
    (P : FeedbackProtocol r g m B γ)
    (asc : AdaptiveSignCoupling P.totalBits P.M_flat P.hM_flat P.muFlat P.hmuFlat)
    (m_step : ∀ j : Fin (g * rotStep r γ + 1), (Fin j.val → Fin m → ℝ) → Fin m → ℝ)
    (b : Fin m → ℝ)
    (hm0 : ∀ y_past, m_step 0 y_past = b) :
    let _ := asc.instFin
    let T := g * rotStep r γ
    let p := rotp r g γ
    let f_step : DepPrefix P.StepOut (T + 1) → Fin (T + 1) → Fin m → ℝ :=
      fun h k i => m_step k (P.yPastOf h k) i - b i
    let f_val : asc.Ω_pub → Fin (T + 1) → Fin m → SignVec P.totalBits → ℝ :=
      fun ω k i sv => m_step k (P.yPastOf (cTrOf P asc ω sv) k) i - b i
    let C_corr : ℝ := |∑ ω : asc.Ω_pub, (asc.pub ω : ℝ) * ∑ sv : SignVec P.totalBits, (uniformSigns P.totalBits sv : ℝ) *
      ∑ q : Fin (g + 1), ∑ i : Fin m,
        driftMatrix p (fun k i' => f_val ω k i' sv) ⟨T, Nat.lt_succ_self T⟩ q i *
          ∑ k : Fin (T + 1), p k q * cNVal P asc ω k i sv|
    let Rem : ℝ := |probExpect (cP_asc P asc) (fun x => ∑ q : Fin (g + 1), ∑ i : Fin m,
        driftMatrix p (fun k i' => f_val x.1 k i' x.2) ⟨T, Nat.lt_succ_self T⟩ q i *
          ∑ k : Fin (T + 1), p k q * cZVal P asc x.1 k i x.2)|
    2 * |∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
      ∑ k ∈ Finset.univ.filter (· < j),
        pathGram p j k * probExpect P.stepLaw (fun h =>
          vecDot (f_step h j) (fun i => P.yOf h k i - P.hVal k (P.yPastOf h k) i))| ≤
      2 * C_corr + 2 * Rem := by
  intro _ T p f_step f_val C_corr Rem
  let s := rotStep r γ
  let K := P.totalBits
  let P_asc := cP_asc P asc
  have hfull_eq : ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
        ∑ k ∈ Finset.univ.filter (· < j),
          pathGram p j k * probExpect P.stepLaw (fun h =>
            vecDot (f_step h j) (fun i => P.yOf h k i - P.hVal k (P.yPastOf h k) i)) =
      probExpect P.stepLaw (fun h => ∑ q : Fin (g + 1), ∑ i : Fin m,
        driftMatrix p (f_step h) ⟨T, Nat.lt_succ_self T⟩ q i *
          ∑ k : Fin (T + 1), p k q * (P.yOf h k i - P.hVal k (P.yPastOf h k) i)) := by
    have hstep1 : ∀ j : Fin (T + 1),
        ∑ k ∈ Finset.univ.filter (· < j),
          pathGram p j k * probExpect P.stepLaw (fun h =>
            vecDot (f_step h j) (fun i => P.yOf h k i - P.hVal k (P.yPastOf h k) i)) =
        ∑ k : Fin (T + 1),
          pathGram p j k * probExpect P.stepLaw (fun h =>
            vecDot (f_step h j) (fun i => P.yOf h k i - P.hVal k (P.yPastOf h k) i)) := fun j => by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hnot => ?_
      have hjk : j ≤ k := by simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot; exact hnot
      have h0 : probExpect P.stepLaw (fun h => vecDot (f_step h j) (fun i => P.yOf h k i - P.hVal k (P.yPastOf h k) i)) = 0 := by
        unfold vecDot probExpect; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_eq_zero fun i _ => c_hfuture_zero hs_pos hB_r P asc m_step b j k hjk i
      rw [h0, mul_zero]
    simp_rw [hstep1]
    have h0_row : ∑ k : Fin (T + 1), pathGram p 0 k * probExpect P.stepLaw (fun h =>
        vecDot (f_step h 0) (fun i => P.yOf h k i - P.hVal k (P.yPastOf h k) i)) = 0 :=
      Finset.sum_eq_zero fun k _ => by
        have : ∀ h i, f_step h 0 i = 0 := fun h i => by dsimp only [f_step]; rw [hm0]; ring
        have h0 : probExpect P.stepLaw (fun h => vecDot (f_step h 0) (fun i => P.yOf h k i - P.hVal k (P.yPastOf h k) i)) = 0 := by
          unfold vecDot; simp_rw [this, zero_mul, Finset.sum_const_zero]; exact probExpect_const _ 0
        rw [h0, mul_zero]
    have hadd0 : ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
          ∑ k : Fin (T + 1), pathGram p j k * probExpect P.stepLaw (fun h =>
            vecDot (f_step h j) (fun i => P.yOf h k i - P.hVal k (P.yPastOf h k) i)) =
        ∑ j : Fin (T + 1), ∑ k : Fin (T + 1), pathGram p j k * probExpect P.stepLaw (fun h =>
          vecDot (f_step h j) (fun i => P.yOf h k i - P.hVal k (P.yPastOf h k) i)) := by
      have hsplit : (Finset.univ : Finset (Fin (T + 1))) =
          insert 0 (Finset.univ.filter fun j : Fin (T + 1) => 0 < j.val) := by
        ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff,
          Fin.ext_iff, Fin.val_zero]; exact Nat.eq_zero_or_pos j.val
      symm
      calc ∑ j : Fin (T + 1), ∑ k : Fin (T + 1), pathGram p j k * probExpect P.stepLaw (fun h =>
              vecDot (f_step h j) (fun i => P.yOf h k i - P.hVal k (P.yPastOf h k) i))
          = ∑ j ∈ insert 0 (Finset.univ.filter fun j : Fin (T + 1) => 0 < j.val),
              ∑ k : Fin (T + 1), pathGram p j k * probExpect P.stepLaw (fun h =>
                vecDot (f_step h j) (fun i => P.yOf h k i - P.hVal k (P.yPastOf h k) i)) :=
            Finset.sum_congr hsplit fun _ _ => rfl
        _ = _ := by rw [Finset.sum_insert (by simp), h0_row, zero_add]
    rw [hadd0]
    -- Algebraic rearrangement: `∑_j ∑_k (∑_q p_j q * p_k q) (∑_i f_j i * (y_k i - h_k i)) = ∑_q ∑_i F_T q i * ∑_k p_k q (y_k i - h_k i)`
    unfold probExpect
    have hpull_h : ∑ j : Fin (T + 1), ∑ k : Fin (T + 1), pathGram p j k *
          ∑ h : DepPrefix P.StepOut (T + 1), (P.stepLaw h : ℝ) *
            vecDot (f_step h j) (fun i => P.yOf h k i - P.hVal k (P.yPastOf h k) i) =
        ∑ h : DepPrefix P.StepOut (T + 1), (P.stepLaw h : ℝ) *
          ∑ j : Fin (T + 1), ∑ k : Fin (T + 1), pathGram p j k *
            vecDot (f_step h j) (fun i => P.yOf h k i - P.hVal k (P.yPastOf h k) i) := by
      trans ∑ j : Fin (T + 1), ∑ h : DepPrefix P.StepOut (T + 1),
          (P.stepLaw h : ℝ) * ∑ k : Fin (T + 1), pathGram p j k *
            vecDot (f_step h j) (fun i => P.yOf h k i - P.hVal k (P.yPastOf h k) i)
      · refine Finset.sum_congr rfl fun j _ => ?_
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h _ => ?_
        refine Finset.sum_congr rfl fun k _ => by ring
      · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun h _ => (Finset.mul_sum _ _ _).symm
    rw [hpull_h]
    refine Finset.sum_congr rfl fun h _ => ?_; congr 1
    unfold driftMatrix pathGram vecDot
    have hall : Finset.univ.filter (· ≤ (⟨T, Nat.lt_succ_self T⟩ : Fin (g * rotStep r γ + 1))) = Finset.univ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.le_def]
      exact Nat.lt_succ_iff.mp j.isLt
    dsimp only
    have hR_eq :
        (∑ q : Fin (g + 1), ∑ i : Fin m,
          (∑ j ∈ Finset.univ.filter (· ≤ (⟨T, Nat.lt_succ_self T⟩ : Fin (g * rotStep r γ + 1))),
            p j q * f_step h j i) *
            ∑ k : Fin (T + 1), p k q * (P.yOf h k i - P.hVal k (P.yPastOf h k) i)) =
        ∑ q : Fin (g + 1), ∑ i : Fin m,
          (∑ j : Fin (T + 1), p j q * f_step h j i) *
            ∑ k : Fin (T + 1), p k q * (P.yOf h k i - P.hVal k (P.yPastOf h k) i) :=
      Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun i _ => by rw [hall]
    rw [hR_eq]
    calc ∑ j : Fin (T + 1), ∑ k : Fin (T + 1),
            (∑ q : Fin (g + 1), p j q * p k q) *
              ∑ i : Fin m, f_step h j i * (P.yOf h k i - P.hVal k (P.yPastOf h k) i)
        = ∑ j : Fin (T + 1), ∑ k : Fin (T + 1), ∑ q : Fin (g + 1), ∑ i : Fin m,
            (p j q * f_step h j i) * (p k q * (P.yOf h k i - P.hVal k (P.yPastOf h k) i)) := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ q : Fin (g + 1), ∑ i : Fin m,
            (∑ j : Fin (T + 1), p j q * f_step h j i) *
              ∑ k : Fin (T + 1), p k q * (P.yOf h k i - P.hVal k (P.yPastOf h k) i) := by
          conv_rhs =>
            arg 2; ext q; arg 2; ext i; rw [Finset.sum_mul]
            arg 2; ext j; rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => ?_
          conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [hfull_eq, ← c_hlaw_tr P asc]
  have hsplit_nz : probExpect P_asc (fun x => ∑ q : Fin (g + 1), ∑ i : Fin m,
        driftMatrix p (f_step (cTrOf P asc x.1 x.2)) ⟨T, Nat.lt_succ_self T⟩ q i *
          ∑ k : Fin (T + 1), p k q * (P.yOf (cTrOf P asc x.1 x.2) k i - P.hVal k (P.yPastOf (cTrOf P asc x.1 x.2) k) i)) =
      (∑ ω : asc.Ω_pub, (asc.pub ω : ℝ) * ∑ sv : SignVec K, (uniformSigns K sv : ℝ) *
        ∑ q : Fin (g + 1), ∑ i : Fin m,
          driftMatrix p (fun k i' => f_val ω k i' sv) ⟨T, Nat.lt_succ_self T⟩ q i *
            ∑ k : Fin (T + 1), p k q * cNVal P asc ω k i sv) +
      probExpect P_asc (fun x => ∑ q : Fin (g + 1), ∑ i : Fin m,
        driftMatrix p (fun k i' => f_val x.1 k i' x.2) ⟨T, Nat.lt_succ_self T⟩ q i *
          ∑ k : Fin (T + 1), p k q * cZVal P asc x.1 k i x.2) := by
    have hpt : ∀ ω sv,
        (∑ q : Fin (g + 1), ∑ i : Fin m,
          driftMatrix p (f_step (cTrOf P asc ω sv)) ⟨T, Nat.lt_succ_self T⟩ q i *
            ∑ k : Fin (T + 1), p k q * (P.yOf (cTrOf P asc ω sv) k i - P.hVal k (P.yPastOf (cTrOf P asc ω sv) k) i)) =
        (∑ q : Fin (g + 1), ∑ i : Fin m,
          driftMatrix p (fun k i' => f_val ω k i' sv) ⟨T, Nat.lt_succ_self T⟩ q i *
            ∑ k : Fin (T + 1), p k q * cNVal P asc ω k i sv) +
        (∑ q : Fin (g + 1), ∑ i : Fin m,
          driftMatrix p (fun k i' => f_val ω k i' sv) ⟨T, Nat.lt_succ_self T⟩ q i *
            ∑ k : Fin (T + 1), p k q * cZVal P asc ω k i sv) := fun ω sv => by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun q _ => ?_
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_add, ← Finset.sum_add_distrib]; congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [cZVal, cYVal]; ring
    simp_rw [hpt]; rw [probExpect_add]; congr 1
    dsimp only [P_asc]; rw [probExpect_bind]; rfl
  rw [hsplit_nz]
  have htri := abs_add_le
    (∑ ω : asc.Ω_pub, (asc.pub ω : ℝ) * ∑ sv : SignVec K, (uniformSigns K sv : ℝ) *
      ∑ q : Fin (g + 1), ∑ i : Fin m,
        driftMatrix p (fun k i' => f_val ω k i' sv) ⟨T, Nat.lt_succ_self T⟩ q i *
          ∑ k : Fin (T + 1), p k q * cNVal P asc ω k i sv)
    (probExpect P_asc (fun x => ∑ q : Fin (g + 1), ∑ i : Fin m,
      driftMatrix p (fun k i' => f_val x.1 k i' x.2) ⟨T, Nat.lt_succ_self T⟩ q i *
        ∑ k : Fin (T + 1), p k q * cZVal P asc x.1 k i x.2))
  linarith


private lemma c_hC_le {r g m B : ℕ} {γ : ℝ}
    (hg : 1 ≤ g) (hgr : g ≤ r) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hs_pos : 0 < (rotStep r γ : ℝ)) (hB_r : 0 < (B : ℝ))
    (P : FeedbackProtocol r g m B γ)
    (ξ : Fin (g * rotStep r γ + 1) → ℝ) (u_star : ℝ)
    (hu_le : ∀ k, P.u k ≤ u_star)
    (hξ_pos : ∀ k, 0 < ξ k) (hξ_le_u : ∀ k, ξ k ≤ P.u k)
    (hξ_mono : Monotone ξ)
    (hξ_step : ∀ k j, k < j → pathGram (rotp r g γ) j k ≠ 0 → ξ j ≤ 2 * ξ k)
    (b : Fin m → ℝ) (v W C_noise C_β C_T C_hol Λ : ℝ)
    (hW_nn : 0 ≤ W) (hCnoise : 0 ≤ C_noise) (hCβ : 0 ≤ C_β) (hCT : 0 ≤ C_T) (hChol : 0 ≤ C_hol)
    (hΛ : 1 ≤ Λ) (hB : Λ * (rotStep r γ : ℝ) ≤ (B : ℝ))
    (hsu : (rotStep r γ : ℝ) * u_star ^ 2 ≤ 1 / (16 * (1 + C_β)))
    (m_step : ∀ j : Fin (g * rotStep r γ + 1), (Fin j.val → Fin m → ℝ) → Fin m → ℝ)
    (hm0 : ∀ y_past, m_step 0 y_past = b)
    (V_step : ∀ j : Fin (g * rotStep r γ + 1), (Fin j.val → Fin m → ℝ) → ℝ)
    (hV_ge : ∀ j : Fin (g * rotStep r γ + 1), 0 < j.val → ∀ y_past, v ≤ V_step j y_past)
    (hβ_bound : ∀ (j : Fin (g * rotStep r γ + 1)), 0 < j.val →
      let E_j : ℝ := W + probExpect P.stepLaw (fun h =>
        V_step j (P.yPastOf h j) - v + vecNormSq (fun i => m_step j (P.yPastOf h j) i - b i))
      probExpect P.stepLaw (fun h =>
        vecNormSq (fun i => P.hVal j (P.yPastOf h j) i - m_step j (P.yPastOf h j) i)) ≤
        C_β * (P.u j) ^ 4 * E_j)
    (hnoise_cond : ∀ (k : Fin (g * rotStep r γ + 1)),
      let E_k : ℝ := if k.val = 0 then W
        else W + probExpect P.stepLaw (fun h =>
          V_step k (P.yPastOf h k) - v + vecNormSq (fun i => m_step k (P.yPastOf h k) i - b i))
      ∃ d' : Fin (P.S_shot k.val) → ℝ,
        probExpect P.stepLaw (fun h =>
          let Q := P.shotLaw k (P.yPastOf h k)
          ∑ q : Fin (P.S_shot k.val), probExpect Q (fun y =>
            let μ := signFullMean Q q (fun r' => y r'.1)
            (μ - d' q) ^ 2 + μ ^ 2 / (P.N_cnt k.val (P.shotCoord k.val q) : ℝ))) ≤
          C_noise * (P.u k) ^ 2 * E_k)
    (hmesh : ∀ k : Fin (g * rotStep r γ + 1),
      ∑ i : Fin m, (P.N_cnt k.val i : ℝ) / ((P.M_cell k.val i : ℝ) ^ 2) ≤ (P.u k) ^ 2 * W)
    {d_rep : Fin (g * rotStep r γ) → Type}
    [∀ j', Fintype (d_rep j')] [∀ j', DecidableEq (d_rep j')]
    (opts : ∀ j' : Fin (g * rotStep r γ),
      StepReplayOption (j'.val + 1) m (ξ ⟨j'.val + 1, by omega⟩) γ (d_rep j'))
    (hopt_mean : ∀ (j' : Fin (g * rotStep r γ)) (y_past : Fin (j'.val + 1) → Fin m → ℝ) (i : Fin m),
      (opts j').avgExpVal (r := r) (g := g) (γ := γ) ⟨j'.val + 1, by omega⟩
        (ξ ⟨j'.val + 1, by omega⟩) y_past ((opts j').driftOp i).mat =
        m_step ⟨j'.val + 1, by omega⟩ y_past i - b i)
    (hopt_sq : ∀ (j' : Fin (g * rotStep r γ)),
      let j : Fin (g * rotStep r γ + 1) := ⟨j'.val + 1, by omega⟩
      let E_j : ℝ := W + probExpect P.stepLaw (fun h =>
        V_step j (P.yPastOf h j) - v + vecNormSq (fun i => m_step j (P.yPastOf h j) i - b i))
      probExpect P.stepLaw (fun h =>
        ∑ i : Fin m, (opts j').avgExpVal (r := r) (g := g) (γ := γ) j (ξ j)
          (P.yPastOf h j) (((opts j').driftOp i).mat * ((opts j').driftOp i).mat)) ≤
        C_T * E_j)
    (asc : AdaptiveSignCoupling P.totalBits P.M_flat P.hM_flat P.muFlat P.hmuFlat)
    (hopt_hol : ∀ (j' : Fin (g * rotStep r γ)) (Stop : Type) (instFin : Fintype Stop)
      (q : @ProbDistribution Stop instFin)
      (τ : Stop → (Fin (j'.val + 1) → Fin m → ℝ) → MState (d_rep j'))
      (T_op : Fin m → HermitianMat (d_rep j') ℂ),
      opts j' = StepReplayOption.holevo Stop instFin q τ T_op →
      let j : Fin (g * rotStep r γ + 1) := ⟨j'.val + 1, by omega⟩
      let E_j : ℝ := W + probExpect P.stepLaw (fun h =>
        V_step j (P.yPastOf h j) - v + vecNormSq (fun i => m_step j (P.yPastOf h j) i - b i))
      let _ := asc.instFin
      let _ := instFin
      ∑ ω : asc.Ω_pub, (asc.pub ω : ℝ) *
        ∑ t : Stop, (q t : ℝ) * WUP.InfoGain.holevoInfo (uniformSigns P.totalBits)
          (fun sv => τ t (P.coupledYPast asc ω sv j)) ≤
        C_hol * (ξ j) ^ 2 * E_j) :
    let _ := asc.instFin
    let s := rotStep r γ
    let T := g * s
    let p := rotp r g γ
    let C_z : ℝ := 3 * (C_noise + 1)
    let C_su : ℝ := 1 / (16 * (1 + C_β))
    let E : Fin (T + 1) → ℝ := fun k =>
      if k.val = 0 then W
      else W + probExpect P.stepLaw (fun h =>
        V_step k (P.yPastOf h k) - v + vecNormSq (fun i => m_step k (P.yPastOf h k) i - b i))
    let D : ℝ := (s : ℝ) * W + ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val), E j
    let f_step : DepPrefix P.StepOut (T + 1) → Fin (T + 1) → Fin m → ℝ :=
      fun h k i => m_step k (P.yPastOf h k) i - b i
    let A : ℝ := probExpect P.stepLaw (fun h => frobSq (driftMatrix p (f_step h) ⟨T, Nat.lt_succ_self T⟩))
    let f_val : asc.Ω_pub → Fin (T + 1) → Fin m → SignVec P.totalBits → ℝ :=
      fun ω k i sv => m_step k (P.yPastOf (cTrOf P asc ω sv) k) i - b i
    |∑ ω : asc.Ω_pub, (asc.pub ω : ℝ) * ∑ sv : SignVec P.totalBits, (uniformSigns P.totalBits sv : ℝ) *
      ∑ q : Fin (g + 1), ∑ i : Fin m,
        driftMatrix p (fun k i' => f_val ω k i' sv) ⟨T, Nat.lt_succ_self T⟩ q i *
          ∑ k : Fin (T + 1), p k q * cNVal P asc ω k i sv| ≤
      feedbackNoiseConst 4 C_z C_β C_su C_T C_hol * γ * Real.sqrt ((A + γ ^ 2 * D) * D / Λ) := by
  intro _ s T p C_z C_su E D f_step A f_val
  let K := P.totalBits
  let P_asc := cP_asc P asc
  let β_val : asc.Ω_pub → Fin (T + 1) → Fin m → SignVec K → ℝ :=
    fun ω k i sv => P.hVal k (P.yPastOf (cTrOf P asc ω sv) k) i - m_step k (P.yPastOf (cTrOf P asc ω sv) k) i
  have hCz_nn : 0 ≤ C_z := by dsimp only [C_z]; positivity
  have hCsu_nn : 0 ≤ C_su := by dsimp only [C_su]; positivity
  have hE0 : E 0 = W := rfl
  have he_nn : ∀ (j : Fin (T + 1)), 0 < j.val → ∀ h,
      0 ≤ V_step j (P.yPastOf h j) - v + vecNormSq (fun i => m_step j (P.yPastOf h j) i - b i) := fun j hj h =>
    add_nonneg (sub_nonneg.mpr (hV_ge j hj _)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hW_le_E : ∀ k : Fin (T + 1), W ≤ E k := fun k => by
    dsimp only [E]; split_ifs with hk0
    · exact le_rfl
    · linarith [probExpect_nonneg P.stepLaw (he_nn k (Nat.pos_of_ne_zero hk0))]
  have hE_nn : ∀ k : Fin (T + 1), 0 ≤ E k := fun k => le_trans hW_nn (hW_le_E k)
  have hnoise_cond' : ∀ k : Fin (T + 1),
      ∃ d' : Fin (P.S_shot k.val) → ℝ,
        probExpect P.stepLaw (fun h =>
          let Q := P.shotLaw k (P.yPastOf h k)
          ∑ q : Fin (P.S_shot k.val), probExpect Q (fun y =>
            let μ := signFullMean Q q (fun r' => y r'.1)
            (μ - d' q) ^ 2 + μ ^ 2 / (P.N_cnt k.val (P.shotCoord k.val q) : ℝ))) ≤
          C_noise * (P.u k) ^ 2 * E k := hnoise_cond
  have hy_decomp : ∀ ω k i sv,
      b i + f_val ω k i sv + β_val ω k i sv + cNVal P asc ω k i sv + cZVal P asc ω k i sv =
        cYVal P asc ω k i sv := fun _ _ _ _ => by dsimp only [f_val, β_val, cZVal]; ring
  let C_corr : ℝ := |∑ ω : asc.Ω_pub, (asc.pub ω : ℝ) * ∑ sv : SignVec K, (uniformSigns K sv : ℝ) *
    ∑ q : Fin (g + 1), ∑ i : Fin m,
      driftMatrix p (fun k i' => f_val ω k i' sv) ⟨T, Nat.lt_succ_self T⟩ q i *
        ∑ k : Fin (T + 1), p k q * cNVal P asc ω k i sv|
  let d_of : ∀ (j' : ℕ), Decidable (j' < g * rotStep r γ) → Type := fun j' h =>
    match h with
    | Decidable.isTrue hj' => d_rep ⟨j', hj'⟩
    | Decidable.isFalse _ => Unit
  let instFin_of : ∀ (j' : ℕ) (h : Decidable (j' < g * rotStep r γ)), Fintype (d_of j' h) := fun j' h =>
    match h with
    | Decidable.isTrue _ => inferInstance
    | Decidable.isFalse _ => inferInstance
  let instDec_of : ∀ (j' : ℕ) (h : Decidable (j' < g * rotStep r γ)), DecidableEq (d_of j' h) := fun j' h =>
    match h with
    | Decidable.isTrue _ => inferInstance
    | Decidable.isFalse _ => inferInstance
  let specs_of : ∀ (ω : asc.Ω_pub) (j' : ℕ) (h : Decidable (j' < g * rotStep r γ)),
      @ReplayStepSpec K m (d_of j' h) (instFin_of j' h) (instDec_of j' h) := fun ω j' h =>
    match h with
    | Decidable.isTrue hj' => (opts ⟨j', hj'⟩).toReplayStepSpec (r := r) (g := g) (γ := γ)
        ⟨j' + 1, Nat.succ_lt_succ hj'⟩ (ξ ⟨j' + 1, Nat.succ_lt_succ hj'⟩) (cYVal P asc ω)
    | Decidable.isFalse _ => ReplayStepSpec.holevo Unit inferInstance (ProbDistribution.constant ())
        (fun _ _ => MState.pure ({ vec := fun _ => 1, normalized' := by simp } : Ket Unit))
  let T_of : ∀ (ω : asc.Ω_pub) (j' : ℕ) (h : Decidable (j' < g * rotStep r γ)),
      Fin m → HermitianMat (d_of j' h) ℂ := fun _ j' h =>
    match h with
    | Decidable.isTrue hj' => (opts ⟨j', hj'⟩).driftOp
    | Decidable.isFalse _ => fun _ => 0
  let d_ext : asc.Ω_pub → ℕ → Type := fun _ j' => d_of j' (Nat.decLt j' (g * rotStep r γ))
  let instFin_ext : ∀ ω j', Fintype (d_ext ω j') := fun _ j' => instFin_of j' (Nat.decLt j' (g * rotStep r γ))
  let instDec_ext : ∀ ω j', DecidableEq (d_ext ω j') := fun _ j' => instDec_of j' (Nat.decLt j' (g * rotStep r γ))
  let specs : ∀ ω j', @ReplayStepSpec K m (d_ext ω j') (instFin_ext ω j') (instDec_ext ω j') :=
    fun ω j' => specs_of ω j' (Nat.decLt j' (g * rotStep r γ))
  let T_op : ∀ ω j', Fin m → HermitianMat (d_ext ω j') ℂ :=
    fun ω j' => T_of ω j' (Nat.decLt j' (g * rotStep r γ))
  have hdec_elim : ∀ (j' : ℕ) (hj' : j' < g * rotStep r γ)
      (Q : Decidable (j' < g * rotStep r γ) → Prop),
      Q (Decidable.isTrue hj') → Q (Nat.decLt j' (g * rotStep r γ)) := fun j' hj' Q hQ => by
    have h : Nat.decLt j' (g * rotStep r γ) = Decidable.isTrue hj' := by
      cases Nat.decLt j' (g * rotStep r γ) with
      | isFalse hno => exact absurd hj' hno
      | isTrue _ => rfl
    rw [h]; exact hQ
  have hA_asc : ∑ ω : asc.Ω_pub, (asc.pub ω : ℝ) * ∑ sv : SignVec K, (uniformSigns K sv : ℝ) *
      frobSq (driftMatrix (rotp r g γ) (fun k i => f_val ω k i sv) ⟨g * rotStep r γ, Nat.lt_succ_self _⟩) = A := by
    have h1 : probExpect P_asc (fun x => frobSq (driftMatrix p (f_step (cTrOf P asc x.1 x.2)) ⟨T, Nat.lt_succ_self T⟩)) = A :=
      c_hlaw_tr P asc (fun h => frobSq (driftMatrix p (f_step h) ⟨T, Nat.lt_succ_self T⟩))
    rw [← h1]; dsimp only [P_asc]; rw [probExpect_bind]; rfl
  have hC_le : C_corr ≤ feedbackNoiseConst 4 C_z C_β C_su C_T C_hol * γ *
      Real.sqrt ((A + γ ^ 2 * D) * D / Λ) := by
    have hfb := @lem_feedback_noise r g K m γ Λ B hg hgr hγ0 hγ1 hΛ hB asc.Ω_pub asc.instFin asc.pub
      P.bitStep P.bitCoord (cCoeff P asc) P.u ξ u_star C_su P.hu_pos hu_le hsu hCsu_nn
      hξ_pos hξ_le_u hξ_mono hξ_step 4 C_z C_β C_T C_hol (by norm_num) hCz_nn hCβ hCT hChol
      (c_hcoeff_sq hs_pos hB_r P asc) b f_val β_val (cZVal P asc)
      (fun ω i s₁ s₂ => by dsimp only [f_val]; rw [hm0, hm0])
      (fun ω i s₁ s₂ => by
        dsimp only [β_val]; rw [hm0, hm0]
        congr 2; funext j; exact Fin.elim0 j)
      W E hE0 hW_nn hE_nn (c_hz_L2 hs_pos hB_r P asc W C_noise E hW_le_E hnoise_cond' hmesh)
      (fun j hj => by
        have h1 := hβ_bound j hj
        dsimp only at h1
        rw [← c_hlaw_tr P asc] at h1
        have hE_eq : E j = W + probExpect P.stepLaw (fun h =>
            V_step j (P.yPastOf h j) - v + vecNormSq (fun i => m_step j (P.yPastOf h j) i - b i)) := by
          dsimp only [E]; simp [hj.ne']
        rw [hE_eq]
        dsimp only [cP_asc] at h1; rw [probExpect_bind] at h1
        exact h1)
      d_ext instFin_ext instDec_ext specs T_op
      -- hcausal
      (fun ω j' hj' a ha =>
        hdec_elim j' hj'
          (fun dec =>
            let _ := instFin_of j' dec
            let _ := instDec_of j' dec
            ∀ t s, (specs_of ω j' dec).stateAt t (flipSign a s) = (specs_of ω j' dec).stateAt t s)
          (by
            dsimp only [specs_of, d_of, instFin_of, instDec_of]
            have hy_eq : ∀ (sv : SignVec K) (k : Fin (T + 1)), k.val < j' + 1 → ∀ i : Fin m,
                cYVal P asc ω k i (flipSign a sv) = cYVal P asc ω k i sv := fun sv k hk i => by
              dsimp only [cYVal]; rw [c_hyOf_prefix P asc k ω (flipSign a sv) i, c_hyOf_prefix P asc k ω sv i]
              have ha_ge : P.stepStart (k.val + 1) ≤ a.val := by
                have h1 := (P.bitStep_spec a).1
                exact le_trans (P.stepStart_mono (by omega)) h1
              rw [asc.hdecode_causal (P.stepStart (k.val + 1)) _ ω a ha_ge sv]
            have hpred_eq : ∀ sv : SignVec K,
                pathPred (rotp r g γ) (fun k i => cYVal P asc ω k i (flipSign a sv)) ⟨j' + 1, by omega⟩ =
                pathPred (rotp r g γ) (fun k i => cYVal P asc ω k i sv) ⟨j' + 1, by omega⟩ := fun sv => by
              funext i; unfold pathPred; refine Finset.sum_congr rfl fun k hk => ?_
              have hlt : k.val < j' + 1 := Finset.mem_filter.mp hk |>.2
              dsimp only; rw [hy_eq sv k hlt i]
            cases hopt_j : opts ⟨j', hj'⟩ with
            | field σ₀ H₀ T_op' α' =>
              dsimp only [StepReplayOption.toReplayStepSpec, ReplayStepSpec.StopType]
              intro t sv
              dsimp only [ReplayStepSpec.stateAt, ReplayStepSpec.fieldH]
              have h1 : ∀ i, pathPred (rotp r g γ) (fun k i' => cYVal P asc ω k i' (flipSign a sv)) ⟨j' + 1, by omega⟩ i =
                  pathPred (rotp r g γ) (fun k i' => cYVal P asc ω k i' sv) ⟨j' + 1, by omega⟩ i := fun i => congrFun (hpred_eq sv) i
              simp_rw [h1, hpred_eq sv]
            | holevo Stop instFin q τ T_op' =>
              dsimp only [StepReplayOption.toReplayStepSpec, ReplayStepSpec.StopType]
              intro t sv
              dsimp only [ReplayStepSpec.stateAt]
              congr 1; funext k i; exact hy_eq sv ⟨k.val, lt_trans k.isLt (Nat.succ_lt_succ hj')⟩ k.isLt i))
      -- hdrift_mean
      (fun ω j' hj' i sv =>
        hdec_elim j' hj'
          (fun dec =>
            let _ := instFin_of j' dec
            let _ := instDec_of j' dec
            (specs_of ω j' dec).stepAvg (fun t =>
              (((specs_of ω j' dec).stateAt t sv).m * (T_of ω j' dec i).mat).trace.re) =
              f_val ω ⟨j' + 1, Nat.succ_lt_succ hj'⟩ i sv)
          (by
            dsimp only [specs_of, T_of, d_of, instFin_of, instDec_of]
            have h1 := hopt_mean ⟨j', hj'⟩ (P.yPastOf (cTrOf P asc ω sv) ⟨j' + 1, by omega⟩) i
            have hpred_match : pathPred (rotp r g γ) (fun k i' => cYVal P asc ω k i' sv) ⟨j' + 1, by omega⟩ =
                pathPred (rotp r g γ) (fun k i' => if hk : k.val < j' + 1 then P.yPastOf (cTrOf P asc ω sv) ⟨j' + 1, by omega⟩ ⟨k.val, hk⟩ i' else 0) ⟨j' + 1, by omega⟩ := by
              funext i'; unfold pathPred; refine Finset.sum_congr rfl fun k hk => ?_
              have hlt : k.val < j' + 1 := (Finset.mem_filter.mp hk).2
              simp [hlt, cYVal, FeedbackProtocol.yPastOf]
            cases hopt_j : opts ⟨j', hj'⟩ with
            | field σ₀ H₀ T_op' α' =>
              rw [hopt_j] at h1
              dsimp only [StepReplayOption.toReplayStepSpec, ReplayStepSpec.stepAvg, ReplayStepSpec.stateAt,
                ReplayStepSpec.fieldH, StepReplayOption.avgExpVal, StepReplayOption.driftOp] at h1 ⊢
              have h1' : ∀ i', pathPred (rotp r g γ) (fun k i'' => cYVal P asc ω k i'' sv) ⟨j' + 1, by omega⟩ i' =
                  pathPred (rotp r g γ) (fun k i'' => if hk : k.val < j' + 1 then P.yPastOf (cTrOf P asc ω sv) ⟨j' + 1, by omega⟩ ⟨k.val, hk⟩ i'' else 0) ⟨j' + 1, by omega⟩ i' :=
                fun i' => congrFun hpred_match i'
              simp_rw [h1', hpred_match]; exact h1
            | holevo Stop instFin q τ T_op' =>
              rw [hopt_j] at h1
              dsimp only [StepReplayOption.toReplayStepSpec, ReplayStepSpec.stepAvg, ReplayStepSpec.stateAt,
                StepReplayOption.avgExpVal, StepReplayOption.driftOp] at h1 ⊢
              have hy : (fun (k : Fin (j' + 1)) (i' : Fin m) => cYVal P asc ω ⟨k.val, lt_trans k.isLt (Nat.succ_lt_succ hj')⟩ i' sv) =
                  P.yPastOf (cTrOf P asc ω sv) ⟨j' + 1, Nat.succ_lt_succ hj'⟩ := rfl
              rw [hy]; exact h1))
      -- hdrift_sq
      (fun j' hj' => by
        have h1 := hopt_sq ⟨j', hj'⟩
        dsimp only at h1
        rw [← c_hlaw_tr P asc] at h1
        have hE_eq : E ⟨j' + 1, Nat.succ_lt_succ hj'⟩ = W + probExpect P.stepLaw (fun h =>
            V_step ⟨j' + 1, Nat.succ_lt_succ hj'⟩ (P.yPastOf h ⟨j' + 1, Nat.succ_lt_succ hj'⟩) - v +
              vecNormSq (fun i => m_step ⟨j' + 1, Nat.succ_lt_succ hj'⟩ (P.yPastOf h ⟨j' + 1, Nat.succ_lt_succ hj'⟩) i - b i)) := by
          dsimp only [E]; simp
        rw [← hE_eq] at h1
        refine le_trans (le_of_eq ?_) h1
        dsimp only [cP_asc]; rw [probExpect_bind]; unfold probExpect
        refine Finset.sum_congr rfl fun ω _ => ?_
        apply congrArg ((asc.pub ω : ℝ) * ·)
        refine hdec_elim j' hj'
          (fun dec =>
            let _ := instFin_of j' dec
            let _ := instDec_of j' dec
            (specs_of ω j' dec).stepAvg (fun t => ∑ i : Fin m, ∑ s : SignVec K, (uniformSigns K s : ℝ) *
                (((specs_of ω j' dec).stateAt t s).m * ((T_of ω j' dec i).mat * (T_of ω j' dec i).mat)).trace.re) =
              ∑ s : SignVec K, (uniformSigns K s : ℝ) * ∑ i : Fin m,
                (opts ⟨j', hj'⟩).avgExpVal (r := r) (g := g) (γ := γ) ⟨j' + 1, Nat.succ_lt_succ hj'⟩
                  (ξ ⟨j' + 1, Nat.succ_lt_succ hj'⟩) (P.yPastOf (cTrOf P asc ω s) ⟨j' + 1, Nat.succ_lt_succ hj'⟩)
                  (((opts ⟨j', hj'⟩).driftOp i).mat * ((opts ⟨j', hj'⟩).driftOp i).mat)) ?_
        dsimp only [specs_of, T_of, d_of, instFin_of, instDec_of]
        cases hopt_j : opts ⟨j', hj'⟩ with
        | field σ₀ H₀ T_op' α' =>
          let spec_f : ReplayStepSpec K m (d_rep ⟨j', hj'⟩) :=
            ReplayStepSpec.field σ₀ H₀ (32 * (ξ ⟨j' + 1, Nat.succ_lt_succ hj'⟩) ^ 2 / γ)
              (fun i' sv => pathPred (rotp r g γ) (fun k i'' => cYVal P asc ω k i'' sv) ⟨j' + 1, Nat.succ_lt_succ hj'⟩ i')
              T_op' (fun sv => α' (pathPred (rotp r g γ) (fun k i'' => cYVal P asc ω k i'' sv) ⟨j' + 1, Nat.succ_lt_succ hj'⟩))
          have hint : ∀ (i : Fin m) (sv : SignVec K),
              IntervalIntegrable (fun t : ℝ => (uniformSigns K sv : ℝ) *
                ((evolveState (ReplayStepSpec.fieldH σ₀ H₀ (32 * (ξ ⟨j' + 1, Nat.succ_lt_succ hj'⟩) ^ 2 / γ)
                  (fun i' sv' => pathPred (rotp r g γ) (fun k i'' => cYVal P asc ω k i'' sv') ⟨j' + 1, Nat.succ_lt_succ hj'⟩ i')
                  T_op' (fun sv' => α' (pathPred (rotp r g γ) (fun k i'' => cYVal P asc ω k i'' sv') ⟨j' + 1, Nat.succ_lt_succ hj'⟩)) sv) t σ₀).m *
                  ((T_op' i).mat * (T_op' i).mat)).trace.re) volume 0 1 := fun i sv =>
            (continuous_const.mul (continuous_stateAt_trace spec_f sv ((T_op' i).mat * (T_op' i).mat))).intervalIntegrable 0 1
          have hint_i : ∀ i : Fin m,
              IntervalIntegrable (fun t : ℝ => ∑ sv : SignVec K, (uniformSigns K sv : ℝ) *
                ((evolveState (ReplayStepSpec.fieldH σ₀ H₀ (32 * (ξ ⟨j' + 1, Nat.succ_lt_succ hj'⟩) ^ 2 / γ)
                  (fun i' sv' => pathPred (rotp r g γ) (fun k i'' => cYVal P asc ω k i'' sv') ⟨j' + 1, Nat.succ_lt_succ hj'⟩ i')
                  T_op' (fun sv' => α' (pathPred (rotp r g γ) (fun k i'' => cYVal P asc ω k i'' sv') ⟨j' + 1, Nat.succ_lt_succ hj'⟩)) sv) t σ₀).m *
                  ((T_op' i).mat * (T_op' i).mat)).trace.re) volume 0 1 := fun i =>
            (continuous_finsetSum _ fun sv _ =>
              continuous_const.mul (continuous_stateAt_trace spec_f sv ((T_op' i).mat * (T_op' i).mat))).intervalIntegrable 0 1
          dsimp only [StepReplayOption.toReplayStepSpec, ReplayStepSpec.stepAvg, ReplayStepSpec.stateAt,
            StepReplayOption.avgExpVal, StepReplayOption.driftOp]
          rw [intervalIntegral.integral_finsetSum (fun i _ => hint_i i)]
          have hinner : ∀ i : Fin m,
              (∫ x in (0 : ℝ)..1, ∑ sv : SignVec K, (uniformSigns K sv : ℝ) *
                ((evolveState (ReplayStepSpec.fieldH σ₀ H₀ (32 * (ξ ⟨j' + 1, Nat.succ_lt_succ hj'⟩) ^ 2 / γ)
                  (fun i' sv' => pathPred (rotp r g γ) (fun k i'' => cYVal P asc ω k i'' sv') ⟨j' + 1, Nat.succ_lt_succ hj'⟩ i')
                  T_op' (fun sv' => α' (pathPred (rotp r g γ) (fun k i'' => cYVal P asc ω k i'' sv') ⟨j' + 1, Nat.succ_lt_succ hj'⟩)) sv) x σ₀).m *
                  ((T_op' i).mat * (T_op' i).mat)).trace.re) =
              ∑ sv : SignVec K, (uniformSigns K sv : ℝ) *
                ∫ x in (0 : ℝ)..1, ((evolveState (ReplayStepSpec.fieldH σ₀ H₀ (32 * (ξ ⟨j' + 1, Nat.succ_lt_succ hj'⟩) ^ 2 / γ)
                  (fun i' sv' => pathPred (rotp r g γ) (fun k i'' => cYVal P asc ω k i'' sv') ⟨j' + 1, Nat.succ_lt_succ hj'⟩ i')
                  T_op' (fun sv' => α' (pathPred (rotp r g γ) (fun k i'' => cYVal P asc ω k i'' sv') ⟨j' + 1, Nat.succ_lt_succ hj'⟩)) sv) x σ₀).m *
                  ((T_op' i).mat * (T_op' i).mat)).trace.re := fun i => by
            rw [intervalIntegral.integral_finsetSum (fun sv _ => hint i sv)]
            exact Finset.sum_congr rfl fun sv _ => intervalIntegral.integral_const_mul _ _
          simp_rw [hinner]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun sv _ => ?_
          rw [← Finset.mul_sum]
          apply congrArg ((uniformSigns K sv : ℝ) * ·)
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp only [ReplayStepSpec.fieldH]
          have hpred_match : pathPred (rotp r g γ) (fun k i' => cYVal P asc ω k i' sv) ⟨j' + 1, Nat.succ_lt_succ hj'⟩ =
              pathPred (rotp r g γ) (fun k i' => if hk : k.val < j' + 1 then P.yPastOf (cTrOf P asc ω sv) ⟨j' + 1, Nat.succ_lt_succ hj'⟩ ⟨k.val, hk⟩ i' else 0) ⟨j' + 1, Nat.succ_lt_succ hj'⟩ := by
            funext i'; unfold pathPred; refine Finset.sum_congr rfl fun k hk => ?_
            have hlt : k.val < j' + 1 := (Finset.mem_filter.mp hk).2
            simp [hlt, cYVal, FeedbackProtocol.yPastOf]
          have h1' : ∀ i', pathPred (rotp r g γ) (fun k i'' => cYVal P asc ω k i'' sv) ⟨j' + 1, Nat.succ_lt_succ hj'⟩ i' =
              pathPred (rotp r g γ) (fun k i'' => if hk : k.val < j' + 1 then P.yPastOf (cTrOf P asc ω sv) ⟨j' + 1, Nat.succ_lt_succ hj'⟩ ⟨k.val, hk⟩ i'' else 0) ⟨j' + 1, Nat.succ_lt_succ hj'⟩ i' :=
            fun i' => congrFun hpred_match i'
          simp_rw [h1', hpred_match]
        | holevo Stop instFin q τ T_op' =>
          let _ := instFin
          dsimp only [StepReplayOption.toReplayStepSpec, ReplayStepSpec.stepAvg, ReplayStepSpec.stateAt,
            StepReplayOption.avgExpVal, StepReplayOption.driftOp]
          have hy : ∀ sv, (fun (k : Fin (j' + 1)) (i' : Fin m) =>
              cYVal P asc ω ⟨k.val, lt_trans k.isLt (Nat.succ_lt_succ hj')⟩ i' sv) =
              P.yPastOf (cTrOf P asc ω sv) ⟨j' + 1, Nat.succ_lt_succ hj'⟩ := fun _ => rfl
          simp_rw [hy, Finset.mul_sum]
          calc ∑ t : Stop, ∑ i : Fin m, ∑ sv : SignVec K,
                  (q t : ℝ) * ((uniformSigns K sv : ℝ) * (((τ t (P.yPastOf (cTrOf P asc ω sv) ⟨j' + 1, Nat.succ_lt_succ hj'⟩)).m *
                    ((T_op' i).mat * (T_op' i).mat)).trace.re))
              = ∑ i : Fin m, ∑ t : Stop, ∑ sv : SignVec K, _ := Finset.sum_comm
            _ = ∑ i : Fin m, ∑ sv : SignVec K, ∑ t : Stop, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ sv : SignVec K, ∑ i : Fin m, ∑ t : Stop, _ := Finset.sum_comm
            _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
      -- hopt
      (fun j' hj' =>
        hdec_elim j' hj'
          (fun dec =>
            let _ := instFin_of j' dec
            let _ := instDec_of j' dec
            (∀ ω, ∃ (σ₀ : @MState (d_of j' dec) (instFin_of j' dec) (instDec_of j' dec)) (H₀ : HermitianMat (d_of j' dec) ℂ) (α : SignVec K → ℝ),
              specs_of ω j' dec =
                @ReplayStepSpec.field K m (d_of j' dec) (instFin_of j' dec) (instDec_of j' dec) σ₀ H₀
                  (32 * (ξ ⟨j' + 1, Nat.succ_lt_succ hj'⟩) ^ 2 / γ)
                  (fun i s => pathPred (rotp r g γ)
                    (fun k i' => b i' + f_val ω k i' s + β_val ω k i' s + cNVal P asc ω k i' s + cZVal P asc ω k i' s)
                    ⟨j' + 1, Nat.succ_lt_succ hj'⟩ i)
                  (T_of ω j' dec) α) ∨
            ((∀ ω, (specs_of ω j' dec).isHolevo) ∧
              ∑ ω : asc.Ω_pub, (asc.pub ω : ℝ) * (specs_of ω j' dec).stepAvg
                (fun t => WUP.InfoGain.holevoInfo (uniformSigns K) ((specs_of ω j' dec).stateAt t)) ≤
                C_hol * (ξ ⟨j' + 1, Nat.succ_lt_succ hj'⟩) ^ 2 * E ⟨j' + 1, Nat.succ_lt_succ hj'⟩))
          (by
            dsimp only [specs_of, T_of, d_of, instFin_of, instDec_of]
            cases hopt_j : opts ⟨j', hj'⟩ with
            | field σ₀ H₀ T_op' α' =>
              left; intro ω
              refine ⟨σ₀, H₀, fun sv => α' (pathPred (rotp r g γ) (fun k i' => cYVal P asc ω k i' sv) ⟨j' + 1, Nat.succ_lt_succ hj'⟩), ?_⟩
              dsimp only [StepReplayOption.toReplayStepSpec, StepReplayOption.driftOp]
              congr 1; funext i sv
              have hy_fn : (fun k i' => cYVal P asc ω k i' sv) =
                  (fun k i' => b i' + f_val ω k i' sv + β_val ω k i' sv + cNVal P asc ω k i' sv + cZVal P asc ω k i' sv) :=
                funext fun k => funext fun i' => (hy_decomp ω k i' sv).symm
              exact congrArg (fun fn => pathPred (rotp r g γ) fn ⟨j' + 1, Nat.succ_lt_succ hj'⟩ i) hy_fn
            | holevo Stop instFin q τ T_op' =>
              right
              constructor
              · intro ω; trivial
              · let _ := instFin
                dsimp only [StepReplayOption.toReplayStepSpec, ReplayStepSpec.stepAvg, ReplayStepSpec.stateAt]
                exact hopt_hol ⟨j', hj'⟩ Stop instFin q τ T_op' hopt_j))
    dsimp only at hfb
    rw [hA_asc] at hfb
    exact hfb
  exact hC_le


private lemma c_hpt_sum {r g m B : ℕ} {γ : ℝ}
    (hg : 1 ≤ g) (hgr : g ≤ r) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (P : FeedbackProtocol r g m B γ)
    (b : Fin m → ℝ) (V_ω v W : ℝ)
    (m_step : ∀ j : Fin (g * rotStep r γ + 1), (Fin j.val → Fin m → ℝ) → Fin m → ℝ)
    (hm0 : ∀ y_past, m_step 0 y_past = b)
    (V_step : ∀ j : Fin (g * rotStep r γ + 1), (Fin j.val → Fin m → ℝ) → ℝ)
    (hV_ge : ∀ j : Fin (g * rotStep r γ + 1), 0 < j.val → ∀ y_past, v ≤ V_step j y_past)
    (hΔ_bound : ∀ (j : Fin (g * rotStep r γ + 1)), 0 < j.val → ∀ (y_past : Fin j.val → Fin m → ℝ),
      let y_ext : Fin (g * rotStep r γ + 1) → Fin m → ℝ :=
        fun k i => if hk : k.val < j.val then y_past ⟨k.val, hk⟩ i else 0
      let cHat := pathPred (rotp r g γ) y_ext j
      let Δ_j := (V_step j y_past + ∑ i : Fin m, (m_step j y_past i - cHat i) ^ 2) -
        (V_ω + ∑ i : Fin m, (b i - cHat i) ^ 2)
      let e_j := V_step j y_past - v + vecNormSq (fun i => m_step j y_past i - b i)
      Δ_j ≤ γ * (W + e_j) / 8)
    (h : DepPrefix P.StepOut (g * rotStep r γ + 1)) :
    let s := rotStep r γ
    let T := g * s
    let p := rotp r g γ
    let f_step : DepPrefix P.StepOut (T + 1) → Fin (T + 1) → Fin m → ℝ :=
      fun h k i => m_step k (P.yPastOf h k) i - b i
    let β₀ : Fin m → ℝ := fun i => P.hVal 0 (fun j => Fin.elim0 j) i - b i
    frobSq (driftMatrix p (f_step h) ⟨T, Nat.lt_succ_self T⟩) +
    (27 / 32 : ℝ) * ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
      pathWeight p j * (V_step j (P.yPastOf h j) - v + vecNormSq (f_step h j)) ≤
    (∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
      pathWeight p j * (V_ω - v + γ * W / 8)) -
    2 * ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
      ∑ k ∈ Finset.univ.filter (· < j),
        pathGram p j k * vecDot (f_step h j) (fun i => P.yOf h k i - P.hVal k (P.yPastOf h k) i) -
    2 * ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
      pathGram p j 0 * vecDot (f_step h j) β₀ -
    2 * ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
      ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val ∧ k < j),
        pathGram p j k * vecDot (f_step h j)
          (fun i => P.hVal k (P.yPastOf h k) i - m_step k (P.yPastOf h k) i) := by
  intro s T p f_step β₀
  have hsched := circular_rotation_schedule r g γ hg hgr hγ0 hγ1
  have he_nn : ∀ (j : Fin (T + 1)), 0 < j.val → ∀ h',
      0 ≤ V_step j (P.yPastOf h' j) - v + vecNormSq (fun i => m_step j (P.yPastOf h' j) i - b i) := fun j hj h' =>
    add_nonneg (sub_nonneg.mpr (hV_ge j hj _)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  revert h
  intro h
  have hstep_j : ∀ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
      frobSq (driftMatrix p (f_step h) j) - frobSq (driftMatrix p (f_step h) ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩) +
        (27 / 32 : ℝ) * (pathWeight p j * (V_step j (P.yPastOf h j) - v + vecNormSq (f_step h j))) ≤
      pathWeight p j * (V_ω - v + γ * W / 8) -
      2 * ∑ k ∈ Finset.univ.filter (· < j),
        pathGram p j k * vecDot (f_step h j) (fun i => P.yOf h k i - P.hVal k (P.yPastOf h k) i) -
      2 * (pathGram p j 0 * vecDot (f_step h j) β₀) -
      2 * ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val ∧ k < j),
        pathGram p j k * vecDot (f_step h j)
          (fun i => P.hVal k (P.yPastOf h k) i - m_step k (P.yPastOf h k) i) := by
    intro j hj
    have hjpos : 0 < j.val := (Finset.mem_filter.mp hj).2
    have hgeom := hsched.2.1 j hjpos
    have hw_pos : 0 < pathWeight p j := lt_of_lt_of_le (by positivity) hgeom.2.2.2.2.1
    have hp_sq_le : vecNormSq (p j) ≤ pathWeight p j / 32 := hgeom.2.2.2.2.2.2.2.1
    have haff := affine_path_unified_bound p b (fun k => m_step k (P.yPastOf h k)) (P.yOf h)
      j hjpos hw_pos.ne' V_ω (V_step j (P.yPastOf h j))
    have hpred_eq : pathPred (rotp r g γ) (P.yOf h) j =
        pathPred (rotp r g γ) (fun k i => if hk : k.val < j.val then P.yPastOf h j ⟨k.val, hk⟩ i else 0) j := by
      funext i; unfold pathPred; refine Finset.sum_congr rfl fun k hk => ?_
      have hlt : k.val < j.val := (Finset.mem_filter.mp hk).2
      simp [hlt, FeedbackProtocol.yPastOf]
    have hΔ := hΔ_bound j hjpos (P.yPastOf h j)
    dsimp only at hΔ
    rw [← hpred_eq] at hΔ
    have he_ge_f : vecNormSq (f_step h j) ≤ V_step j (P.yPastOf h j) - v + vecNormSq (f_step h j) := by
      linarith [hV_ge j hjpos (P.yPastOf h j)]
    have he_nn' : 0 ≤ V_step j (P.yPastOf h j) - v + vecNormSq (f_step h j) := he_nn j hjpos h
    have hsplit_k : ∑ k ∈ Finset.univ.filter (· < j),
          pathGram p j k * vecDot (f_step h j) (fun i => P.yOf h k i - m_step k (P.yPastOf h k) i) =
        (∑ k ∈ Finset.univ.filter (· < j),
          pathGram p j k * vecDot (f_step h j) (fun i => P.yOf h k i - P.hVal k (P.yPastOf h k) i)) +
        pathGram p j 0 * vecDot (f_step h j) β₀ +
        ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val ∧ k < j),
          pathGram p j k * vecDot (f_step h j)
            (fun i => P.hVal k (P.yPastOf h k) i - m_step k (P.yPastOf h k) i) := by
      have hadd : ∀ k : Fin (T + 1),
          vecDot (f_step h j) (fun i => P.yOf h k i - m_step k (P.yPastOf h k) i) =
          vecDot (f_step h j) (fun i => P.yOf h k i - P.hVal k (P.yPastOf h k) i) +
          vecDot (f_step h j) (fun i => P.hVal k (P.yPastOf h k) i - m_step k (P.yPastOf h k) i) := fun k => by
        unfold vecDot; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      simp_rw [hadd, mul_add, Finset.sum_add_distrib]
      rw [add_assoc]; congr 1
      have hfilt_split : Finset.univ.filter (· < j) =
          insert 0 (Finset.univ.filter fun k : Fin (T + 1) => 0 < k.val ∧ k < j) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, Fin.val_zero, Fin.lt_def]
        constructor
        · intro hk; rcases Nat.eq_zero_or_pos k.val with h0 | hp
          · left; exact h0
          · right; exact ⟨hp, hk⟩
        · rintro (h0 | ⟨_, hk⟩)
          · omega
          · exact hk
      have hnot0 : (0 : Fin (T + 1)) ∉ Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val ∧ k < j) := by simp
      rw [hfilt_split, Finset.sum_insert hnot0]
      congr 1; congr 1
      have hβ0_eq : (fun i => P.hVal 0 (P.yPastOf h 0) i - m_step 0 (P.yPastOf h 0) i) = β₀ := by
        funext i; dsimp only [β₀]; rw [hm0]; congr 2; funext x; exact Fin.elim0 x
      rw [hβ0_eq]
    dsimp only at haff
    rw [hsplit_k] at haff
    have hfn_nn : 0 ≤ vecNormSq (f_step h j) := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hwp_nn : 0 ≤ vecNormSq (p j) := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h1 : vecNormSq (p j) * vecNormSq (f_step h j) ≤
        (pathWeight p j / 32) * (V_step j (P.yPastOf h j) - v + vecNormSq (f_step h j)) :=
      mul_le_mul hp_sq_le he_ge_f hfn_nn (by positivity)
    have h2 : pathWeight p j * ((V_step j (P.yPastOf h j) + ∑ i : Fin m, (m_step j (P.yPastOf h j) i - pathPred p (P.yOf h) j i) ^ 2) -
        (V_ω + ∑ i : Fin m, (b i - pathPred p (P.yOf h) j i) ^ 2)) ≤
        pathWeight p j * (γ * W / 8) + (1 / 8 : ℝ) * (pathWeight p j * (V_step j (P.yPastOf h j) - v + vecNormSq (f_step h j))) := by
      have hΔw := mul_le_mul_of_nonneg_left hΔ hw_pos.le
      have hγ_le : pathWeight p j * (γ * (V_step j (P.yPastOf h j) - v + vecNormSq (f_step h j)) / 8) ≤
          (1 / 8 : ℝ) * (pathWeight p j * (V_step j (P.yPastOf h j) - v + vecNormSq (f_step h j))) := by
        nlinarith [mul_nonneg hw_pos.le he_nn']
      linarith
    dsimp only [f_step] at haff ⊢
    linarith
  -- Sum `hstep_j` over `j ∈ {1, ..., T}` and telescope `‖F_j‖² - ‖F_{j-1}‖²` to `‖F_T‖²` (since `F_0 = 0`)!
  have hF0 : frobSq (driftMatrix p (f_step h) 0) = 0 := by
    unfold frobSq driftMatrix
    refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun i _ => ?_
    have hle0 : Finset.univ.filter (· ≤ (0 : Fin (T + 1))) = {0} := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.le_def, Fin.ext_iff, Fin.val_zero]; omega
    rw [hle0, Finset.sum_singleton]; dsimp only [f_step]; rw [hm0]; simp
  have htele_F : ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
        (frobSq (driftMatrix p (f_step h) j) - frobSq (driftMatrix p (f_step h) ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩)) =
      frobSq (driftMatrix p (f_step h) ⟨T, Nat.lt_succ_self T⟩) := by
    let gF : ℕ → ℝ := fun t => if ht : t < T + 1 then frobSq (driftMatrix p (f_step h) ⟨t, ht⟩) else 0
    have hbij : ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
          (frobSq (driftMatrix p (f_step h) j) - frobSq (driftMatrix p (f_step h) ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩)) =
        ∑ t ∈ Finset.Ico 0 T, (gF (t + 1) - gF t) := by
      refine Finset.sum_bij (fun j _ => j.val - 1)
        (fun j hj => Finset.mem_Ico.mpr ⟨Nat.zero_le _, by have := (Finset.mem_filter.mp hj).2; have := j.isLt; dsimp only [T, s] at *; omega⟩)
        (fun j₁ hj₁ j₂ hj₂ heq => Fin.ext (by
          have := (Finset.mem_filter.mp hj₁).2; have := (Finset.mem_filter.mp hj₂).2; omega))
        (fun t ht => ⟨⟨t + 1, by have := (Finset.mem_Ico.mp ht).2; dsimp only [T, s] at *; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.succ_pos t⟩, by simp⟩)
        (fun j hj => by
          have hjpos := (Finset.mem_filter.mp hj).2
          have hjlt : j.val - 1 + 1 < T + 1 := by have := j.isLt; dsimp only [T, s] at *; omega
          have hjlt2 : j.val - 1 < T + 1 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt
          dsimp only [gF]; simp only [hjlt, hjlt2, ↓reduceDIte]
          congr 1; exact congrArg (fun x => frobSq (driftMatrix p (f_step h) x)) (Fin.ext (by dsimp only; omega)))
    rw [hbij, sum_Ico_sub_telescope_avg gF (Nat.zero_le T)]
    dsimp only [gF]; simp only [Nat.lt_succ_self T, Nat.zero_lt_succ T, ↓reduceDIte]
    change frobSq (driftMatrix p (f_step h) ⟨T, Nat.lt_succ_self T⟩) - frobSq (driftMatrix p (f_step h) 0) = _
    rw [hF0, sub_zero]
  have hsum := Finset.sum_le_sum hstep_j
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, htele_F] at hsum
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  exact hsum


private lemma c_hβ0_term {r g m B : ℕ} {γ : ℝ}
    (P : FeedbackProtocol r g m B γ)
    (b : Fin m → ℝ)
    (m_step : ∀ j : Fin (g * rotStep r γ + 1), (Fin j.val → Fin m → ℝ) → Fin m → ℝ)
    (hm0 : ∀ y_past, m_step 0 y_past = b) :
    let s := rotStep r γ
    let T := g * s
    let p := rotp r g γ
    let f_step : DepPrefix P.StepOut (T + 1) → Fin (T + 1) → Fin m → ℝ :=
      fun h k i => m_step k (P.yPastOf h k) i - b i
    let A : ℝ := probExpect P.stepLaw (fun h => frobSq (driftMatrix p (f_step h) ⟨T, Nat.lt_succ_self T⟩))
    let β₀ : Fin m → ℝ := fun i => P.hVal 0 (fun j => Fin.elim0 j) i - b i
    probExpect P.stepLaw (fun h =>
      -(2 * ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
        pathGram p j 0 * vecDot (f_step h j) β₀)) ≤
      (1 / 4 : ℝ) * A + 64 * (r : ℝ) ^ 2 * vecNormSq β₀ := by
  intro s T p f_step A β₀
  have hpt_β0 : ∀ h : DepPrefix P.StepOut (T + 1),
      -(2 * ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
        pathGram p j 0 * vecDot (f_step h j) β₀) ≤
      (1 / 4 : ℝ) * frobSq (driftMatrix p (f_step h) ⟨T, Nat.lt_succ_self T⟩) +
        64 * (r : ℝ) ^ 2 * vecNormSq β₀ := by
    intro h
    have hinner_eq : ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
          pathGram p j 0 * vecDot (f_step h j) β₀ =
        ∑ q : Fin (g + 1), ∑ i : Fin m,
          driftMatrix p (f_step h) ⟨T, Nat.lt_succ_self T⟩ q i * (p 0 q * β₀ i) := by
      have hall : Finset.univ.filter (· ≤ (⟨T, Nat.lt_succ_self T⟩ : Fin (g * rotStep r γ + 1))) = Finset.univ := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.le_def]
        exact Nat.lt_succ_iff.mp k.isLt
      have hadd0 : ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
            pathGram p j 0 * vecDot (f_step h j) β₀ =
          ∑ j : Fin (T + 1), pathGram p j 0 * vecDot (f_step h j) β₀ := by
        have hsplit : (Finset.univ : Finset (Fin (T + 1))) =
            insert 0 (Finset.univ.filter fun j : Fin (T + 1) => 0 < j.val) := by
          ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff,
            Fin.ext_iff, Fin.val_zero]; exact Nat.eq_zero_or_pos j.val
        have h0 : vecDot (f_step h 0) β₀ = 0 := by
          unfold vecDot; refine Finset.sum_eq_zero fun i _ => ?_
          dsimp only [f_step]; rw [hm0]; ring
        conv_rhs => rw [hsplit, Finset.sum_insert (by simp), h0, mul_zero, zero_add]
      rw [hadd0]; unfold driftMatrix pathGram vecDot
      rw [Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun i _ => by rw [hall]]
      calc ∑ j : Fin (T + 1), (∑ q : Fin (g + 1), p j q * p 0 q) * ∑ i : Fin m, f_step h j i * β₀ i
          = ∑ j : Fin (T + 1), ∑ q : Fin (g + 1), ∑ i : Fin m, (p j q * f_step h j i) * (p 0 q * β₀ i) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun q _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ q : Fin (g + 1), ∑ i : Fin m, (∑ j : Fin (T + 1), p j q * f_step h j i) * (p 0 q * β₀ i) := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
    rw [hinner_eq]
    have hp0_norm : ∑ q : Fin (g + 1), ∑ i : Fin m, (p 0 q * β₀ i) ^ 2 = 16 * (r : ℝ) ^ 2 * vecNormSq β₀ := by
      have h1 : ∑ q : Fin (g + 1), ∑ i : Fin m, (p 0 q * β₀ i) ^ 2 = vecNormSq (p 0) * vecNormSq β₀ := by
        unfold vecNormSq; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [h1, rotp_zero_normSq]
    have hamgm : ∀ q i, -(2 * (driftMatrix p (f_step h) ⟨T, Nat.lt_succ_self T⟩ q i * (p 0 q * β₀ i))) ≤
        (1 / 4 : ℝ) * (driftMatrix p (f_step h) ⟨T, Nat.lt_succ_self T⟩ q i) ^ 2 + 4 * (p 0 q * β₀ i) ^ 2 :=
      fun q i => by nlinarith [sq_nonneg ((1 / 2 : ℝ) * driftMatrix p (f_step h) ⟨T, Nat.lt_succ_self T⟩ q i + 2 * (p 0 q * β₀ i))]
    have hsum : ∑ q : Fin (g + 1), ∑ i : Fin m, -(2 * (driftMatrix p (f_step h) ⟨T, Nat.lt_succ_self T⟩ q i * (p 0 q * β₀ i))) ≤
        ∑ q : Fin (g + 1), ∑ i : Fin m, ((1 / 4 : ℝ) * (driftMatrix p (f_step h) ⟨T, Nat.lt_succ_self T⟩ q i) ^ 2 + 4 * (p 0 q * β₀ i) ^ 2) :=
      Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun i _ => hamgm q i
    simp only [Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_add_distrib] at hsum
    rw [hp0_norm] at hsum
    have h64 : 4 * (16 * (r : ℝ) ^ 2 * vecNormSq β₀) = 64 * (r : ℝ) ^ 2 * vecNormSq β₀ := by ring
    unfold frobSq; linarith
  calc probExpect P.stepLaw (fun h => -(2 * ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
          pathGram p j 0 * vecDot (f_step h j) β₀))
      ≤ probExpect P.stepLaw (fun h => (1 / 4 : ℝ) * frobSq (driftMatrix p (f_step h) ⟨T, Nat.lt_succ_self T⟩) +
          64 * (r : ℝ) ^ 2 * vecNormSq β₀) := probExpect_mono P.stepLaw hpt_β0
    _ = (1 / 4 : ℝ) * A + 64 * (r : ℝ) ^ 2 * vecNormSq β₀ := by
        rw [probExpect_add, probExpect_smul, probExpect_const]


private lemma c_hβk_term {r g m B : ℕ} {γ : ℝ}
    (hg : 1 ≤ g) (hgr : g ≤ r) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hs_pos : 0 < (rotStep r γ : ℝ))
    (P : FeedbackProtocol r g m B γ)
    (u_star : ℝ) (hu_le : ∀ k, P.u k ≤ u_star)
    (b : Fin m → ℝ) (v W C_β : ℝ)
    (hW_nn : 0 ≤ W) (hCβ : 0 ≤ C_β)
    (hsu : (rotStep r γ : ℝ) * u_star ^ 2 ≤ 1 / (16 * (1 + C_β)))
    (m_step : ∀ j : Fin (g * rotStep r γ + 1), (Fin j.val → Fin m → ℝ) → Fin m → ℝ)
    (V_step : ∀ j : Fin (g * rotStep r γ + 1), (Fin j.val → Fin m → ℝ) → ℝ)
    (hV_ge : ∀ j : Fin (g * rotStep r γ + 1), 0 < j.val → ∀ y_past, v ≤ V_step j y_past)
    (hβ_bound : ∀ (j : Fin (g * rotStep r γ + 1)), 0 < j.val →
      let E_j : ℝ := W + probExpect P.stepLaw (fun h =>
        V_step j (P.yPastOf h j) - v + vecNormSq (fun i => m_step j (P.yPastOf h j) i - b i))
      probExpect P.stepLaw (fun h =>
        vecNormSq (fun i => P.hVal j (P.yPastOf h j) i - m_step j (P.yPastOf h j) i)) ≤
        C_β * (P.u j) ^ 4 * E_j) :
    let s := rotStep r γ
    let T := g * s
    let p := rotp r g γ
    let C_su : ℝ := 1 / (16 * (1 + C_β))
    let E : Fin (T + 1) → ℝ := fun k =>
      if k.val = 0 then W
      else W + probExpect P.stepLaw (fun h =>
        V_step k (P.yPastOf h k) - v + vecNormSq (fun i => m_step k (P.yPastOf h k) i - b i))
    let D : ℝ := (s : ℝ) * W + ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val), E j
    let f_step : DepPrefix P.StepOut (T + 1) → Fin (T + 1) → Fin m → ℝ :=
      fun h k i => m_step k (P.yPastOf h k) i - b i
    probExpect P.stepLaw (fun h =>
      -(2 * ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
        ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val ∧ k < j),
          pathGram p j k * vecDot (f_step h j)
            (fun i => P.hVal k (P.yPastOf h k) i - m_step k (P.yPastOf h k) i))) ≤
      ((1 + C_β) / 512) * γ ^ 2 * C_su * D := by
  intro s T p C_su E D f_step
  have hsched := circular_rotation_schedule r g γ hg hgr hγ0 hγ1
  have hu_star_pos : 0 < u_star := lt_of_lt_of_le (P.hu_pos 0) (hu_le 0)
  have hCsu_nn : 0 ≤ C_su := by dsimp only [C_su]; positivity
  have he_nn : ∀ (j : Fin (T + 1)), 0 < j.val → ∀ h,
      0 ≤ V_step j (P.yPastOf h j) - v + vecNormSq (fun i => m_step j (P.yPastOf h j) i - b i) := fun j hj h =>
    add_nonneg (sub_nonneg.mpr (hV_ge j hj _)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hW_le_E : ∀ k : Fin (T + 1), W ≤ E k := fun k => by
    dsimp only [E]; split_ifs with hk0
    · exact le_rfl
    · linarith [probExpect_nonneg P.stepLaw (he_nn k (Nat.pos_of_ne_zero hk0))]
  have hE_nn : ∀ k : Fin (T + 1), 0 ≤ E k := fun k => le_trans hW_nn (hW_le_E k)
  have hpair : ∀ (j k : Fin (T + 1)), 0 < j.val → 0 < k.val → k < j →
      probExpect P.stepLaw (fun h =>
        -(2 * (pathGram p j k * vecDot (f_step h j)
          (fun i => P.hVal k (P.yPastOf h k) i - m_step k (P.yPastOf h k) i)))) ≤
      if pathGram p j k = 0 then 0
      else (γ ^ 2 / 1024) * u_star ^ 2 * (E j + C_β * E k) := by
    intro j k hjpos hkpos _
    split_ifs with hK0
    · simp [hK0, probExpect_const]
    · have hK_abs : |pathGram p j k| ≤ γ ^ 2 / 1024 := by
        have hnorm_j := (hsched.2.1 j hjpos).2.2.2.1
        have hnorm_k := (hsched.2.1 k hkpos).2.2.2.1
        have hcs : |pathGram p j k| ≤ Real.sqrt (vecNormSq (p j)) * Real.sqrt (vecNormSq (p k)) := by
          unfold pathGram vecDot vecNormSq
          have hsq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (p j) (p k)
          rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
          exact Real.sqrt_le_sqrt hsq
        calc |pathGram p j k|
            ≤ Real.sqrt (vecNormSq (p j)) * Real.sqrt (vecNormSq (p k)) := hcs
          _ ≤ (γ / 32) * (γ / 32) := mul_le_mul hnorm_j hnorm_k (Real.sqrt_nonneg _) (by positivity)
          _ = γ ^ 2 / 1024 := by ring
      have hpt : ∀ h : DepPrefix P.StepOut (T + 1),
          -(2 * (pathGram p j k * vecDot (f_step h j)
            (fun i => P.hVal k (P.yPastOf h k) i - m_step k (P.yPastOf h k) i))) ≤
          (γ ^ 2 / 1024) * (u_star ^ 2 * vecNormSq (f_step h j) +
            (u_star ^ 2)⁻¹ * vecNormSq (fun i => P.hVal k (P.yPastOf h k) i - m_step k (P.yPastOf h k) i)) := by
        intro h
        have h2dot : 2 * |vecDot (f_step h j) (fun i => P.hVal k (P.yPastOf h k) i - m_step k (P.yPastOf h k) i)| ≤
            u_star ^ 2 * vecNormSq (f_step h j) +
            (u_star ^ 2)⁻¹ * vecNormSq (fun i => P.hVal k (P.yPastOf h k) i - m_step k (P.yPastOf h k) i) := by
          unfold vecDot vecNormSq
          have htri : |∑ i : Fin m, f_step h j i * (P.hVal k (P.yPastOf h k) i - m_step k (P.yPastOf h k) i)| ≤
              ∑ i : Fin m, |f_step h j i * (P.hVal k (P.yPastOf h k) i - m_step k (P.yPastOf h k) i)| :=
            Finset.abs_sum_le_sum_abs _ _
          calc 2 * |∑ i : Fin m, f_step h j i * (P.hVal k (P.yPastOf h k) i - m_step k (P.yPastOf h k) i)|
              ≤ ∑ i : Fin m, 2 * |f_step h j i * (P.hVal k (P.yPastOf h k) i - m_step k (P.yPastOf h k) i)| := by
                rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left htri (by norm_num)
            _ ≤ ∑ i : Fin m, (u_star ^ 2 * (f_step h j i) ^ 2 +
                  (u_star ^ 2)⁻¹ * (P.hVal k (P.yPastOf h k) i - m_step k (P.yPastOf h k) i) ^ 2) := by
                refine Finset.sum_le_sum fun i _ => ?_
                rw [abs_mul]
                have hsq := sq_nonneg (u_star * |f_step h j i| - u_star⁻¹ * |P.hVal k (P.yPastOf h k) i - m_step k (P.yPastOf h k) i|)
                have hcancel : u_star * u_star⁻¹ = 1 := mul_inv_cancel₀ hu_star_pos.ne'
                have hinv2 : (u_star⁻¹) ^ 2 = (u_star ^ 2)⁻¹ := inv_pow u_star 2
                have hid : (u_star * |f_step h j i| - u_star⁻¹ * |P.hVal k (P.yPastOf h k) i - m_step k (P.yPastOf h k) i|) ^ 2 =
                    u_star ^ 2 * |f_step h j i| ^ 2 + (u_star⁻¹) ^ 2 * |P.hVal k (P.yPastOf h k) i - m_step k (P.yPastOf h k) i| ^ 2 -
                    2 * (u_star * u_star⁻¹) * (|f_step h j i| * |P.hVal k (P.yPastOf h k) i - m_step k (P.yPastOf h k) i|) := by ring
                rw [hcancel, mul_one, hinv2, sq_abs, sq_abs] at hid
                linarith
            _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        have h1 : -(2 * (pathGram p j k * vecDot (f_step h j)
            (fun i => P.hVal k (P.yPastOf h k) i - m_step k (P.yPastOf h k) i))) ≤
            |pathGram p j k| * (2 * |vecDot (f_step h j)
              (fun i => P.hVal k (P.yPastOf h k) i - m_step k (P.yPastOf h k) i)|) := by
          have hle := neg_le_abs (2 * (pathGram p j k * vecDot (f_step h j)
            (fun i => P.hVal k (P.yPastOf h k) i - m_step k (P.yPastOf h k) i)))
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hle; linarith
        exact h1.trans (mul_le_mul hK_abs h2dot (by positivity) (by positivity))
      have hEj_ge : probExpect P.stepLaw (fun h => vecNormSq (f_step h j)) ≤ E j := by
        have hE_eq : E j = W + probExpect P.stepLaw (fun h =>
            V_step j (P.yPastOf h j) - v + vecNormSq (f_step h j)) := by
          dsimp only [E, f_step]; simp [hjpos.ne']
        rw [hE_eq]
        have h1 := probExpect_mono P.stepLaw fun h => show vecNormSq (f_step h j) ≤
            V_step j (P.yPastOf h j) - v + vecNormSq (f_step h j) by linarith [hV_ge j hjpos (P.yPastOf h j)]
        linarith
      have hβk_ge : (u_star ^ 2)⁻¹ * probExpect P.stepLaw (fun h =>
            vecNormSq (fun i => P.hVal k (P.yPastOf h k) i - m_step k (P.yPastOf h k) i)) ≤
          C_β * u_star ^ 2 * E k := by
        have h1 := hβ_bound k hkpos
        have hEk_eq : E k = W + probExpect P.stepLaw (fun h =>
            V_step k (P.yPastOf h k) - v + vecNormSq (fun i => m_step k (P.yPastOf h k) i - b i)) := by
          dsimp only [E]; simp [hkpos.ne']
        rw [← hEk_eq] at h1
        have hu4 : (P.u k) ^ 4 ≤ u_star ^ 4 := pow_le_pow_left₀ (P.hu_pos k).le (hu_le k) 4
        calc (u_star ^ 2)⁻¹ * probExpect P.stepLaw (fun h =>
                vecNormSq (fun i => P.hVal k (P.yPastOf h k) i - m_step k (P.yPastOf h k) i))
            ≤ (u_star ^ 2)⁻¹ * (C_β * (P.u k) ^ 4 * E k) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ ≤ (u_star ^ 2)⁻¹ * (C_β * u_star ^ 4 * E k) := by gcongr; exact hE_nn k
          _ = C_β * u_star ^ 2 * E k := by field_simp [hu_star_pos.ne']
      calc probExpect P.stepLaw (fun h => -(2 * (pathGram p j k * vecDot (f_step h j)
              (fun i => P.hVal k (P.yPastOf h k) i - m_step k (P.yPastOf h k) i))))
          ≤ probExpect P.stepLaw (fun h => (γ ^ 2 / 1024) * (u_star ^ 2 * vecNormSq (f_step h j) +
              (u_star ^ 2)⁻¹ * vecNormSq (fun i => P.hVal k (P.yPastOf h k) i - m_step k (P.yPastOf h k) i))) :=
            probExpect_mono P.stepLaw hpt
        _ = (γ ^ 2 / 1024) * (u_star ^ 2 * probExpect P.stepLaw (fun h => vecNormSq (f_step h j)) +
              (u_star ^ 2)⁻¹ * probExpect P.stepLaw (fun h =>
                vecNormSq (fun i => P.hVal k (P.yPastOf h k) i - m_step k (P.yPastOf h k) i))) := by
            rw [probExpect_smul, probExpect_add, probExpect_smul, probExpect_smul]
        _ ≤ (γ ^ 2 / 1024) * (u_star ^ 2 * E j + C_β * u_star ^ 2 * E k) := by gcongr
        _ = (γ ^ 2 / 1024) * u_star ^ 2 * (E j + C_β * E k) := by ring
  -- Pull expectation inside the double sum and count `≤ 2 s` neighbors per index!
  have hpull : probExpect P.stepLaw (fun h =>
        -(2 * ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
          ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val ∧ k < j),
            pathGram p j k * vecDot (f_step h j)
              (fun i => P.hVal k (P.yPastOf h k) i - m_step k (P.yPastOf h k) i))) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
        ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val ∧ k < j),
          probExpect P.stepLaw (fun h =>
            -(2 * (pathGram p j k * vecDot (f_step h j)
              (fun i => P.hVal k (P.yPastOf h k) i - m_step k (P.yPastOf h k) i)))) := by
    unfold probExpect
    have h1 : ∀ h, (P.stepLaw h : ℝ) * -(2 * ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
        ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val ∧ k < j),
          pathGram p j k * vecDot (f_step h j) (fun i => P.hVal k (P.yPastOf h k) i - m_step k (P.yPastOf h k) i)) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
          ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val ∧ k < j),
            (P.stepLaw h : ℝ) * -(2 * (pathGram p j k * vecDot (f_step h j)
              (fun i => P.hVal k (P.yPastOf h k) i - m_step k (P.yPastOf h k) i))) := fun h => by
      rw [mul_neg, ← mul_assoc, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    simp_rw [h1]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
  rw [hpull]
  have hsum_le : ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
        ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val ∧ k < j),
          probExpect P.stepLaw (fun h =>
            -(2 * (pathGram p j k * vecDot (f_step h j)
              (fun i => P.hVal k (P.yPastOf h k) i - m_step k (P.yPastOf h k) i)))) ≤
      (γ ^ 2 / 1024) * u_star ^ 2 *
        ((∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
            ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val ∧ k < j),
              if pathGram p j k = 0 then (0 : ℝ) else E j) +
         C_β * (∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
            ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val ∧ k < j),
              if pathGram p j k = 0 then (0 : ℝ) else E k)) := by
    have h1 := Finset.sum_le_sum (s := Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val)) fun j hj =>
      Finset.sum_le_sum (s := Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val ∧ k < j)) fun k hk =>
        hpair j k (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hk).2.1 (Finset.mem_filter.mp hk).2.2
    refine h1.trans (le_of_eq ?_)
    rw [mul_add, Finset.mul_sum, ← mul_assoc, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
  -- Bound first sum via `rotp_prev_neighbors_card_le` (`≤ 2 s * ∑ E_j`)
  have hpart1 : ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
        ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val ∧ k < j),
          (if pathGram p j k = 0 then (0 : ℝ) else E j) ≤
      (2 * (s : ℝ)) * ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val), E j := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hjpos := (Finset.mem_filter.mp hj).2
    have hsub : (Finset.univ.filter fun k : Fin (T + 1) => (0 < k.val ∧ k < j) ∧ pathGram p j k ≠ 0) ⊆
        (Finset.univ.filter fun k : Fin (T + 1) => k < j ∧ pathGram p j k ≠ 0) :=
      fun k hk => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact ⟨hk.1.2, hk.2⟩
    have hrew : ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val ∧ k < j),
          (if pathGram p j k = 0 then (0 : ℝ) else E j) =
        ((Finset.univ.filter fun k : Fin (T + 1) => (0 < k.val ∧ k < j) ∧ pathGram p j k ≠ 0).card : ℝ) * E j := by
      have hite : ∀ k, (if pathGram p j k = 0 then (0 : ℝ) else E j) =
          if pathGram p j k ≠ 0 then E j else 0 := fun k => by by_cases h : pathGram p j k = 0 <;> simp [h]
      simp_rw [hite, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      congr 1; exact congrArg (Nat.cast (R := ℝ)) (congrArg Finset.card (by ext k; simp [and_assoc]))
    rw [hrew]
    have hcard : ((Finset.univ.filter fun k : Fin (T + 1) => (0 < k.val ∧ k < j) ∧ pathGram p j k ≠ 0).card : ℝ) ≤
        2 * (s : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (rotp_prev_neighbors_card_le hg hgr hγ0 hγ1 j hjpos)
    exact mul_le_mul_of_nonneg_right hcard (hE_nn j)
  -- Bound second sum via `rotp_next_neighbors_card_le` (`≤ 2 s * ∑ E_k`)
  have hpart2 : ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
        ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val ∧ k < j),
          (if pathGram p j k = 0 then (0 : ℝ) else E k) ≤
      (2 * (s : ℝ)) * ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val), E k := by
    -- Swap `j` and `k`
    have hswap : ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
          ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val ∧ k < j),
            (if pathGram p j k = 0 then (0 : ℝ) else E k) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val),
          ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => k < j),
            (if pathGram p j k = 0 then (0 : ℝ) else E k) := by
      trans ∑ j : Fin (T + 1), ∑ k : Fin (T + 1),
          if 0 < j.val ∧ 0 < k.val ∧ k < j then (if pathGram p j k = 0 then (0 : ℝ) else E k) else 0
      · rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs with hj
        · rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun k _ => by simp [hj]
        · refine (Finset.sum_eq_zero fun k _ => by simp [hj]).symm
      · rw [Finset.sum_comm, Finset.sum_filter]; refine Finset.sum_congr rfl fun k _ => ?_
        split_ifs with hk
        · rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hkj : k < j
          · have hjpos : 0 < j.val := lt_trans hk hkj
            simp [hk, hkj, hjpos]
          · simp [hkj]
        · exact Finset.sum_eq_zero fun j _ => by simp [hk]
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have hkpos := (Finset.mem_filter.mp hk).2
    have hrew : ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => k < j),
          (if pathGram p j k = 0 then (0 : ℝ) else E k) =
        ((Finset.univ.filter fun j : Fin (T + 1) => k < j ∧ pathGram p j k ≠ 0).card : ℝ) * E k := by
      have hite : ∀ j, (if pathGram p j k = 0 then (0 : ℝ) else E k) =
          if pathGram p j k ≠ 0 then E k else 0 := fun j => by by_cases h : pathGram p j k = 0 <;> simp [h]
      simp_rw [hite, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      congr 1; exact congrArg (Nat.cast (R := ℝ)) (congrArg Finset.card (by ext j; simp))
    rw [hrew]
    have hcard : ((Finset.univ.filter fun j : Fin (T + 1) => k < j ∧ pathGram p j k ≠ 0).card : ℝ) ≤
        2 * (s : ℝ) := by
      exact_mod_cast rotp_next_neighbors_card_le hg hgr hγ0 hγ1 k hkpos
    exact mul_le_mul_of_nonneg_right hcard (hE_nn k)
  have hsumE_le_D : ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val), E j ≤ D := by
    dsimp only [D]; linarith [mul_nonneg hs_pos.le hW_nn]
  calc ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
        ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val ∧ k < j),
          probExpect P.stepLaw (fun h =>
            -(2 * (pathGram p j k * vecDot (f_step h j)
              (fun i => P.hVal k (P.yPastOf h k) i - m_step k (P.yPastOf h k) i))))
      ≤ (γ ^ 2 / 1024) * u_star ^ 2 *
          ((2 * (s : ℝ)) * ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val), E j +
           C_β * ((2 * (s : ℝ)) * ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val), E k)) :=
        hsum_le.trans (mul_le_mul_of_nonneg_left (add_le_add hpart1 (mul_le_mul_of_nonneg_left hpart2 hCβ)) (by positivity))
    _ = ((1 + C_β) / 512) * γ ^ 2 * ((s : ℝ) * u_star ^ 2) *
          ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val), E j := by ring
    _ ≤ ((1 + C_β) / 512) * γ ^ 2 * C_su * D := by
        have hc : 0 ≤ ((1 + C_β) / 512) * γ ^ 2 := by positivity
        have h1 : ((1 + C_β) / 512) * γ ^ 2 * ((s : ℝ) * u_star ^ 2) ≤ ((1 + C_β) / 512) * γ ^ 2 * C_su :=
          mul_le_mul_of_nonneg_left hsu hc
        exact mul_le_mul h1 hsumE_le_D (Finset.sum_nonneg fun j _ => hE_nn j) (mul_nonneg hc hCsu_nn)


private lemma c_part3_A_mBar {r g m B : ℕ} {γ : ℝ}
    (hg : 1 ≤ g) (hgr : g ≤ r) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (P : FeedbackProtocol r g m B γ)
    (b : Fin m → ℝ) (V_ω v W C_β : ℝ)
    (hv_le : v ≤ V_ω) (hW_nn : 0 ≤ W) (hCβ : 0 ≤ C_β)
    (m_step : ∀ j : Fin (g * rotStep r γ + 1), (Fin j.val → Fin m → ℝ) → Fin m → ℝ)
    (V_step : ∀ j : Fin (g * rotStep r γ + 1), (Fin j.val → Fin m → ℝ) → ℝ)
    (hV_ge : ∀ j : Fin (g * rotStep r γ + 1), 0 < j.val → ∀ y_past, v ≤ V_step j y_past)
    (hrow_noise :
      let s := rotStep r γ
      let T := g * s
      let p := rotp r g γ
      let E : Fin (T + 1) → ℝ := fun k =>
        if k.val = 0 then W
        else W + probExpect P.stepLaw (fun h =>
          V_step k (P.yPastOf h k) - v + vecNormSq (fun i => m_step k (P.yPastOf h k) i - b i))
      let D : ℝ := (s : ℝ) * W + ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val), E j
      let f_step : DepPrefix P.StepOut (T + 1) → Fin (T + 1) → Fin m → ℝ :=
        fun h k i => m_step k (P.yPastOf h k) i - b i
      let A : ℝ := probExpect P.stepLaw (fun h => frobSq (driftMatrix p (f_step h) ⟨T, Nat.lt_succ_self T⟩))
      2 * |∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
        ∑ k ∈ Finset.univ.filter (· < j),
          pathGram p j k * probExpect P.stepLaw (fun h =>
            vecDot (f_step h j) (fun i => P.yOf h k i - P.hVal k (P.yPastOf h k) i))| ≤
        (1 / 8192 : ℝ) * (A + γ ^ 2 * D))
    (htele :
      let s := rotStep r γ
      let T := g * s
      let p := rotp r g γ
      let C_su : ℝ := 1 / (16 * (1 + C_β))
      let E : Fin (T + 1) → ℝ := fun k =>
        if k.val = 0 then W
        else W + probExpect P.stepLaw (fun h =>
          V_step k (P.yPastOf h k) - v + vecNormSq (fun i => m_step k (P.yPastOf h k) i - b i))
      let D : ℝ := (s : ℝ) * W + ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val), E j
      let f_step : DepPrefix P.StepOut (T + 1) → Fin (T + 1) → Fin m → ℝ :=
        fun h k i => m_step k (P.yPastOf h k) i - b i
      let A : ℝ := probExpect P.stepLaw (fun h => frobSq (driftMatrix p (f_step h) ⟨T, Nat.lt_succ_self T⟩))
      let β₀ : Fin m → ℝ := fun i => P.hVal 0 (fun j => Fin.elim0 j) i - b i
      A + (27 / 32 : ℝ) * ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
          pathWeight p j * probExpect P.stepLaw (fun h =>
            V_step j (P.yPastOf h j) - v + vecNormSq (f_step h j)) ≤
        (∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
          pathWeight p j * (V_ω - v + γ * W / 8)) +
        2 * |∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
          ∑ k ∈ Finset.univ.filter (· < j),
            pathGram p j k * probExpect P.stepLaw (fun h =>
              vecDot (f_step h j) (fun i => P.yOf h k i - P.hVal k (P.yPastOf h k) i))| +
        ((1 / 4 : ℝ) * A + 64 * (r : ℝ) ^ 2 * vecNormSq β₀) +
        ((1 + C_β) / 512) * γ ^ 2 * C_su * D) :
    let s := rotStep r γ
    let T := g * s
    let E : Fin (T + 1) → ℝ := fun k =>
      if k.val = 0 then W
      else W + probExpect P.stepLaw (fun h =>
        V_step k (P.yPastOf h k) - v + vecNormSq (fun i => m_step k (P.yPastOf h k) i - b i))
    let D : ℝ := (s : ℝ) * W + ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val), E j
    let mBar : DepPrefix P.StepOut (T + 1) → Fin m → ℝ := fun h i =>
      ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
        P.piWeight j * m_step j (P.yPastOf h j) i
    let β₀ : Fin m → ℝ := fun i => P.hVal 0 (fun j => Fin.elim0 j) i - b i
    γ ^ 2 * D ≤ 37888 * (g : ℝ) * (r : ℝ) * (V_ω - v + γ * W) + 131072 * (r : ℝ) ^ 2 * vecNormSq β₀ ∧
    probExpect P.stepLaw (fun h => vecNormSq (fun i => mBar h i - b i)) ≤
      9 * ((g : ℝ) / (r : ℝ)) * (V_ω - v + γ * W) + 32 * vecNormSq β₀ := by
  intro s T E D mBar β₀
  let p := rotp r g γ
  have hr1 : 1 ≤ r := le_trans hg hgr
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨hs_pos_nat, hs_ge, hs_le⟩ := rotStep_bounds hr1 hγ0 hγ1
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs_pos_nat
  let C_su : ℝ := 1 / (16 * (1 + C_β))
  let f_step : DepPrefix P.StepOut (T + 1) → Fin (T + 1) → Fin m → ℝ :=
    fun h k i => m_step k (P.yPastOf h k) i - b i
  let A : ℝ := probExpect P.stepLaw (fun h => frobSq (driftMatrix p (f_step h) ⟨T, Nat.lt_succ_self T⟩))
  have hA_nn : 0 ≤ A := probExpect_nonneg P.stepLaw fun _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have he_nn : ∀ (j : Fin (T + 1)), 0 < j.val → ∀ h,
      0 ≤ V_step j (P.yPastOf h j) - v + vecNormSq (fun i => m_step j (P.yPastOf h j) i - b i) := fun j hj h =>
    add_nonneg (sub_nonneg.mpr (hV_ge j hj _)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hsched := circular_rotation_schedule r g γ hg hgr hγ0 hγ1
  have hL_ge : (2 * r : ℝ) ≤ rotP r g γ ⟨T, Nat.lt_succ_self T⟩ ⟨g, Nat.lt_succ_self g⟩ := hsched.2.2.2.1
  let sum_e : ℝ := ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
    probExpect P.stepLaw (fun h => V_step j (P.yPastOf h j) - v + vecNormSq (f_step h j))
  have hsum_e_nn : 0 ≤ sum_e := Finset.sum_nonneg fun j hj =>
    probExpect_nonneg P.stepLaw (he_nn j (Finset.mem_filter.mp hj).2)
  have hcard_pos : (Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val)).card = T := by
    have hsplit : (Finset.univ : Finset (Fin (T + 1))) =
        insert 0 (Finset.univ.filter fun j : Fin (T + 1) => 0 < j.val) := by
      ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff,
        Fin.ext_iff, Fin.val_zero]; exact Nat.eq_zero_or_pos j.val
    have h1 := congrArg Finset.card hsplit
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_insert_of_notMem (by simp)] at h1; omega
  have hD_eq : D = ((s : ℝ) + (T : ℝ)) * W + sum_e := by
    dsimp only [D, sum_e]
    have h1 : ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val), E j =
        (T : ℝ) * W + sum_e := by
      have hterm : ∀ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
          E j = W + probExpect P.stepLaw (fun h => V_step j (P.yPastOf h j) - v + vecNormSq (f_step h j)) :=
        fun j hj => by dsimp only [E, f_step]; simp [(Finset.mem_filter.mp hj).2.ne']
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, hcard_pos, nsmul_eq_mul]
    rw [h1]; ring
  have hLHS_lower : (27 / 32768 : ℝ) * γ * sum_e ≤
      (27 / 32 : ℝ) * ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
        pathWeight p j * probExpect P.stepLaw (fun h => V_step j (P.yPastOf h j) - v + vecNormSq (f_step h j)) := by
    dsimp only [sum_e]; rw [mul_assoc, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hjpos := (Finset.mem_filter.mp hj).2
    have hw_ge : γ / 1024 ≤ pathWeight p j := (hsched.2.1 j hjpos).2.2.2.2.1
    have hnn := probExpect_nonneg P.stepLaw (he_nn j hjpos)
    calc (27 / 32768 : ℝ) * (γ * probExpect P.stepLaw (fun h => V_step j (P.yPastOf h j) - v + vecNormSq (f_step h j)))
        = (27 / 32 : ℝ) * ((γ / 1024) * probExpect P.stepLaw (fun h => V_step j (P.yPastOf h j) - v + vecNormSq (f_step h j))) := by ring
      _ ≤ (27 / 32 : ℝ) * (pathWeight p j * probExpect P.stepLaw (fun h => V_step j (P.yPastOf h j) - v + vecNormSq (f_step h j))) := by gcongr
  have hsum_w_le : ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
        pathWeight p j * (V_ω - v + γ * W / 8) ≤
      17 * (g : ℝ) * (r : ℝ) * (V_ω - v + γ * W) := by
    have hV_nn : 0 ≤ V_ω - v + γ * W / 8 := by nlinarith [hv_le, hγ0, hW_nn]
    have hsum_w : ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val), pathWeight p j ≤
        17 * (g : ℝ) * (r : ℝ) := by
      have hw_j : ∀ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
          pathWeight p j ≤ 13 * (r : ℝ) / (s : ℝ) := by
        intro j hj
        have hjpos : 0 < j.val := (Finset.mem_filter.mp hj).2
        have hprops := hsched.2.1 j hjpos
        have hcoords := rotp_step_coords hg hgr hγ0 hγ1 j hjpos
        let q := (j.val - 1) / s
        let R := rotRadius r q
        have hq_lt : q < g := hcoords.1
        have hR_le : R ≤ 4 * (r : ℝ) := hcoords.2.2.2.2.1
        have hp_coords := hcoords.2.2.2.2.2.2.1
        let q0 : Fin (g + 1) := ⟨q, by omega⟩
        let q1 : Fin (g + 1) := ⟨q + 1, by omega⟩
        have hq01 : q0 ≠ q1 := fun hc => by have := congrArg Fin.val hc; dsimp [q0, q1] at this; omega
        have hl1_eq : vecL1 (p j) = |p j q0| + |p j q1| := by
          unfold vecL1
          rw [← Finset.sum_subset (show ({q0, q1} : Finset (Fin (g + 1))) ⊆ Finset.univ from Finset.subset_univ _)]
          · rw [Finset.sum_pair hq01]
          · intro c _ hnot
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            have hc0 : c.val ≠ q := fun hc => hnot.1 (Fin.ext hc)
            have hc1 : c.val ≠ q + 1 := fun hc => hnot.2 (Fin.ext hc)
            dsimp only [p, q, s] at hc0 hc1 ⊢; rw [hp_coords c]; simp [hc0, hc1]
        have hsq_eq : vecNormSq (p j) = (p j q0) ^ 2 + (p j q1) ^ 2 := by
          unfold vecNormSq
          rw [← Finset.sum_subset (show ({q0, q1} : Finset (Fin (g + 1))) ⊆ Finset.univ from Finset.subset_univ _)]
          · rw [Finset.sum_pair hq01]
          · intro c _ hnot
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            have hc0 : c.val ≠ q := fun hc => hnot.1 (Fin.ext hc)
            have hc1 : c.val ≠ q + 1 := fun hc => hnot.2 (Fin.ext hc)
            dsimp only [p, q, s] at hc0 hc1 ⊢; rw [hp_coords c]; simp [hc0, hc1]
        have hl1_le_norm : vecL1 (p j) ≤ (3 / 2 : ℝ) * Real.sqrt (vecNormSq (p j)) := by
          have hvn : 0 ≤ vecNormSq (p j) := Finset.sum_nonneg fun _ _ => sq_nonneg _
          have hsq : (|p j q0| + |p j q1|) ^ 2 ≤ ((3 / 2 : ℝ) * Real.sqrt (vecNormSq (p j))) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hvn, hsq_eq]
            have h1 : 0 ≤ (|p j q0| - |p j q1|) ^ 2 := sq_nonneg _
            have h2 : 0 ≤ (p j q0) ^ 2 + (p j q1) ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
            have hid : ((3 / 2 : ℝ) ^ 2) * ((p j q0) ^ 2 + (p j q1) ^ 2) - (|p j q0| + |p j q1|) ^ 2 =
                (|p j q0| - |p j q1|) ^ 2 + (1 / 4 : ℝ) * ((p j q0) ^ 2 + (p j q1) ^ 2) := by
              rw [show (p j q0) ^ 2 = |p j q0| ^ 2 from (sq_abs _).symm,
                  show (p j q1) ^ 2 = |p j q1| ^ 2 from (sq_abs _).symm]; ring
            linarith
          rw [hl1_eq]
          have hnn1 : 0 ≤ |p j q0| + |p j q1| := add_nonneg (abs_nonneg _) (abs_nonneg _)
          have hnn2 : 0 ≤ (3 / 2 : ℝ) * Real.sqrt (vecNormSq (p j)) := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
          rw [← Real.sqrt_sq hnn1, ← Real.sqrt_sq hnn2]
          exact Real.sqrt_le_sqrt hsq
        have hnorm_le : Real.sqrt (vecNormSq (p j)) ≤ 8 * (r : ℝ) / (s : ℝ) := by
          have h1 : Real.sqrt (vecNormSq (p j)) ≤ 2 * R / (s : ℝ) := hprops.2.2.1
          have h2 : 2 * R / (s : ℝ) ≤ 8 * (r : ℝ) / (s : ℝ) :=
            div_le_div_of_nonneg_right (show 2 * R ≤ 8 * (r : ℝ) by linarith) hs_pos.le
          exact h1.trans h2
        have hw_eq : pathWeight p j = vecL1 (p j) + vecNormSq (p j) / 2 := hprops.1
        have hw_sq : vecNormSq (p j) ≤ pathWeight p j / 32 := hprops.2.2.2.2.2.2.2.1
        have h12 : (3 / 2 : ℝ) * (8 * (r : ℝ) / (s : ℝ)) = 12 * ((r : ℝ) / (s : ℝ)) := by ring
        have h13 : 13 * (r : ℝ) / (s : ℝ) = 13 * ((r : ℝ) / (s : ℝ)) := by ring
        linarith [show (0 : ℝ) ≤ (r : ℝ) / (s : ℝ) by positivity]
      calc ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val), pathWeight p j
          ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val), (13 * (r : ℝ) / (s : ℝ)) :=
            Finset.sum_le_sum hw_j
        _ = (T : ℝ) * (13 * (r : ℝ) / (s : ℝ)) := by rw [Finset.sum_const, hcard_pos, nsmul_eq_mul]
        _ = 13 * (g : ℝ) * (r : ℝ) := by dsimp only [T]; push_cast; field_simp [hs_pos.ne']
        _ ≤ 17 * (g : ℝ) * (r : ℝ) := by
            have hgr_nn : 0 ≤ (g : ℝ) * (r : ℝ) := mul_nonneg (Nat.cast_nonneg g) hr_pos.le
            linarith
    rw [← Finset.sum_mul]
    calc (∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val), pathWeight p j) * (V_ω - v + γ * W / 8)
        ≤ (17 * (g : ℝ) * (r : ℝ)) * (V_ω - v + γ * W / 8) := mul_le_mul_of_nonneg_right hsum_w hV_nn
      _ ≤ 17 * (g : ℝ) * (r : ℝ) * (V_ω - v + γ * W) := by
          have hgr_nn : 0 ≤ 17 * (g : ℝ) * (r : ℝ) := by positivity
          have hγW_nn : 0 ≤ γ * W := mul_nonneg hγ0.le hW_nn
          exact mul_le_mul_of_nonneg_left (by linarith) hgr_nn
  have hCsu_cancel : ((1 + C_β) / 512) * C_su = 1 / 8192 := by
    dsimp only [C_su]; field_simp [(show (0 : ℝ) < 1 + C_β by linarith).ne']; ring
  have hγ2_sT : γ ^ 2 * ((s : ℝ) + (T : ℝ)) * W ≤ 1024 * (g : ℝ) * (r : ℝ) * (γ * W) := by
    have hsγ : (s : ℝ) * γ ≤ 512 * (r : ℝ) := by
      have := mul_le_mul_of_nonneg_right hs_le hγ0.le; rwa [mul_assoc, div_mul_cancel₀ _ hγ0.ne'] at this
    have hg1 : (1 : ℝ) + (g : ℝ) ≤ 2 * (g : ℝ) := by
      have : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
      linarith
    have hT_eq : (s : ℝ) + (T : ℝ) = (1 + (g : ℝ)) * (s : ℝ) := by dsimp only [T]; push_cast; ring
    rw [hT_eq]
    calc γ ^ 2 * ((1 + (g : ℝ)) * (s : ℝ)) * W
        = (1 + (g : ℝ)) * ((s : ℝ) * γ) * (γ * W) := by ring
      _ ≤ (2 * (g : ℝ)) * (512 * (r : ℝ)) * (γ * W) := by gcongr
      _ = 1024 * (g : ℝ) * (r : ℝ) * (γ * W) := by ring
  have hγ2_sum_e : γ ^ 2 * sum_e ≤ γ * sum_e := by
    have : γ ^ 2 ≤ γ := by nlinarith
    exact mul_le_mul_of_nonneg_right this hsum_e_nn
  -- Master absorbed inequality: `(1/2) A + (1/2048) γ sum_e ≤ 18 g r (V_ω - v + γ W) + 64 r² ‖β₀‖²`!
  have habsorb : (1 / 2 : ℝ) * A + (1 / 2048 : ℝ) * γ * sum_e ≤
      18 * (g : ℝ) * (r : ℝ) * (V_ω - v + γ * W) + 64 * (r : ℝ) ^ 2 * vecNormSq β₀ := by
    have hD_expand : (1 / 4096 : ℝ) * (γ ^ 2 * D) ≤
        (1024 / 4096 : ℝ) * (g : ℝ) * (r : ℝ) * (γ * W) + (1 / 4096 : ℝ) * (γ * sum_e) := by
      rw [hD_eq, mul_add]
      have h1 : γ ^ 2 * (((s : ℝ) + (T : ℝ)) * W) ≤ 1024 * (g : ℝ) * (r : ℝ) * (γ * W) := by
        simpa only [mul_assoc] using hγ2_sT
      linarith
    have hcoeff_eq : ((1 + C_β) / 512) * γ ^ 2 * C_su * D = (1 / 8192 : ℝ) * (γ ^ 2 * D) := by
      calc ((1 + C_β) / 512) * γ ^ 2 * C_su * D = (((1 + C_β) / 512) * C_su) * (γ ^ 2 * D) := by ring
        _ = (1 / 8192 : ℝ) * (γ ^ 2 * D) := by rw [hCsu_cancel]
    have hg_r_W : (1024 / 4096 : ℝ) * (g : ℝ) * (r : ℝ) * (γ * W) ≤
        (g : ℝ) * (r : ℝ) * (V_ω - v + γ * W) := by
      have hnn1 : 0 ≤ (g : ℝ) * (r : ℝ) := by positivity
      have hnn2 : 0 ≤ γ * W := mul_nonneg hγ0.le hW_nn
      calc (1024 / 4096 : ℝ) * (g : ℝ) * (r : ℝ) * (γ * W)
          = (g : ℝ) * (r : ℝ) * ((1024 / 4096 : ℝ) * (γ * W)) := by ring
        _ ≤ (g : ℝ) * (r : ℝ) * (V_ω - v + γ * W) := mul_le_mul_of_nonneg_left (by linarith [hv_le]) hnn1
    have h1 : (27 / 32768 : ℝ) * γ * sum_e = (27 / 32768 : ℝ) * (γ * sum_e) := by ring
    have h2 : (1 / 2048 : ℝ) * γ * sum_e = (1 / 2048 : ℝ) * (γ * sum_e) := by ring
    have h3 : 0 ≤ γ * sum_e := mul_nonneg hγ0.le hsum_e_nn
    have h4 : (1 / 8192 : ℝ) * (A + γ ^ 2 * D) = (1 / 8192 : ℝ) * A + (1 / 8192 : ℝ) * (γ ^ 2 * D) := by ring
    have h5 : 17 * (g : ℝ) * (r : ℝ) * (V_ω - v + γ * W) + (g : ℝ) * (r : ℝ) * (V_ω - v + γ * W) =
        18 * (g : ℝ) * (r : ℝ) * (V_ω - v + γ * W) := by ring
    linarith [htele, hrow_noise, hLHS_lower, hsum_w_le, hD_expand, hcoeff_eq, hg_r_W, hA_nn, h1, h2, h3, h4, h5]
  -- Extract `A` and `γ² D` bounds!
  have hA_bound : A ≤ 36 * (g : ℝ) * (r : ℝ) * (V_ω - v + γ * W) + 128 * (r : ℝ) ^ 2 * vecNormSq β₀ := by
    have hnn : 0 ≤ (1 / 2048 : ℝ) * γ * sum_e := by positivity
    have hhalf : (1 / 2 : ℝ) * A ≤ 18 * (g : ℝ) * (r : ℝ) * (V_ω - v + γ * W) + 64 * (r : ℝ) ^ 2 * vecNormSq β₀ := by
      linarith [habsorb, hnn]
    have hmul := mul_le_mul_of_nonneg_left hhalf (by norm_num : (0 : ℝ) ≤ 2)
    have hL : 2 * ((1 / 2 : ℝ) * A) = A := by ring
    have hR : 2 * (18 * (g : ℝ) * (r : ℝ) * (V_ω - v + γ * W) + 64 * (r : ℝ) ^ 2 * vecNormSq β₀) =
        36 * (g : ℝ) * (r : ℝ) * (V_ω - v + γ * W) + 128 * (r : ℝ) ^ 2 * vecNormSq β₀ := by ring
    linarith
  have hγ2D_bound : γ ^ 2 * D ≤
      37888 * (g : ℝ) * (r : ℝ) * (V_ω - v + γ * W) + 131072 * (r : ℝ) ^ 2 * vecNormSq β₀ := by
    have hγ_sum_e : γ * sum_e ≤ 36864 * (g : ℝ) * (r : ℝ) * (V_ω - v + γ * W) + 131072 * (r : ℝ) ^ 2 * vecNormSq β₀ := by
      have hpart : (1 / 2048 : ℝ) * γ * sum_e ≤ 18 * (g : ℝ) * (r : ℝ) * (V_ω - v + γ * W) + 64 * (r : ℝ) ^ 2 * vecNormSq β₀ := by
        linarith [habsorb, hA_nn]
      have hmul := mul_le_mul_of_nonneg_left hpart (by norm_num : (0 : ℝ) ≤ 2048)
      have hL : 2048 * ((1 / 2048 : ℝ) * γ * sum_e) = γ * sum_e := by ring
      have hR : 2048 * (18 * (g : ℝ) * (r : ℝ) * (V_ω - v + γ * W) + 64 * (r : ℝ) ^ 2 * vecNormSq β₀) =
          36864 * (g : ℝ) * (r : ℝ) * (V_ω - v + γ * W) + 131072 * (r : ℝ) ^ 2 * vecNormSq β₀ := by ring
      linarith
    have h1024 : 1024 * (g : ℝ) * (r : ℝ) * (γ * W) ≤ 1024 * (g : ℝ) * (r : ℝ) * (V_ω - v + γ * W) := by
      have hnn : 0 ≤ 1024 * (g : ℝ) * (r : ℝ) := by positivity
      exact mul_le_mul_of_nonneg_left (by linarith [hv_le]) hnn
    rw [hD_eq, mul_add]
    have h1 : γ ^ 2 * (((s : ℝ) + (T : ℝ)) * W) ≤ 1024 * (g : ℝ) * (r : ℝ) * (γ * W) := by
      simpa only [mul_assoc] using hγ2_sT
    have hsum : 1024 * (g : ℝ) * (r : ℝ) * (V_ω - v + γ * W) + 36864 * (g : ℝ) * (r : ℝ) * (V_ω - v + γ * W) =
        37888 * (g : ℝ) * (r : ℝ) * (V_ω - v + γ * W) := by ring
    linarith [h1, h1024, hγ2_sum_e, hγ_sum_e, hsum]
  -- Guarantee (1): `E[‖mBar - b‖²] ≤ 9 (g / r) (V_ω - v + γ W) + 32 ‖β₀‖²`!
  have hmBar_bound : probExpect P.stepLaw (fun h => vecNormSq (fun i => mBar h i - b i)) ≤
      9 * ((g : ℝ) / (r : ℝ)) * (V_ω - v + γ * W) + 32 * vecNormSq β₀ := by
    have h4r2 : 4 * (r : ℝ) ^ 2 * probExpect P.stepLaw (fun h => vecNormSq (fun i => mBar h i - b i)) ≤ A := by
      have hL2 : 4 * (r : ℝ) ^ 2 ≤ (rotP r g γ ⟨T, Nat.lt_succ_self T⟩ ⟨g, Nat.lt_succ_self g⟩) ^ 2 := by
        nlinarith [hL_ge, hr_pos]
      have hpt : ∀ h : DepPrefix P.StepOut (T + 1),
          4 * (r : ℝ) ^ 2 * vecNormSq (fun i => mBar h i - b i) ≤
            frobSq (driftMatrix p (f_step h) ⟨T, Nat.lt_succ_self T⟩) := fun h => by
        have hrow := rotp_final_row_mean_sq_le hg hgr hγ0 hγ1 b (fun k => m_step k (P.yPastOf h k))
        exact (mul_le_mul_of_nonneg_right hL2 (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans hrow
      rw [← probExpect_smul]
      exact probExpect_mono P.stepLaw hpt
    have hdiv := div_le_div_of_nonneg_right (h4r2.trans hA_bound) (show (0 : ℝ) ≤ 4 * (r : ℝ) ^ 2 by positivity)
    have hL_simp : 4 * (r : ℝ) ^ 2 * probExpect P.stepLaw (fun h => vecNormSq (fun i => mBar h i - b i)) / (4 * (r : ℝ) ^ 2) =
        probExpect P.stepLaw (fun h => vecNormSq (fun i => mBar h i - b i)) := by field_simp [hr_pos.ne']
    have hR_simp : (36 * (g : ℝ) * (r : ℝ) * (V_ω - v + γ * W) + 128 * (r : ℝ) ^ 2 * vecNormSq β₀) / (4 * (r : ℝ) ^ 2) =
        9 * ((g : ℝ) / (r : ℝ)) * (V_ω - v + γ * W) + 32 * vecNormSq β₀ := by field_simp [hr_pos.ne']; ring
    linarith
  exact ⟨hγ2D_bound, hmBar_bound⟩


private lemma c_part3_hBar {r g m B : ℕ} {γ : ℝ}
    (hg : 1 ≤ g) (hgr : g ≤ r) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (P : FeedbackProtocol r g m B γ)
    (u_star : ℝ) (hu_le : ∀ k, P.u k ≤ u_star)
    (b : Fin m → ℝ) (V_ω v W C_β : ℝ)
    (hv_le : v ≤ V_ω) (hW_nn : 0 ≤ W) (hCβ : 0 ≤ C_β)
    (hsu : (rotStep r γ : ℝ) * u_star ^ 2 ≤ 1 / (16 * (1 + C_β)))
    (m_step : ∀ j : Fin (g * rotStep r γ + 1), (Fin j.val → Fin m → ℝ) → Fin m → ℝ)
    (V_step : ∀ j : Fin (g * rotStep r γ + 1), (Fin j.val → Fin m → ℝ) → ℝ)
    (hV_ge : ∀ j : Fin (g * rotStep r γ + 1), 0 < j.val → ∀ y_past, v ≤ V_step j y_past)
    (hβ_bound : ∀ (j : Fin (g * rotStep r γ + 1)), 0 < j.val →
      let E_j : ℝ := W + probExpect P.stepLaw (fun h =>
        V_step j (P.yPastOf h j) - v + vecNormSq (fun i => m_step j (P.yPastOf h j) i - b i))
      probExpect P.stepLaw (fun h =>
        vecNormSq (fun i => P.hVal j (P.yPastOf h j) i - m_step j (P.yPastOf h j) i)) ≤
        C_β * (P.u j) ^ 4 * E_j)
    (hγ2D_bound :
      let s := rotStep r γ
      let T := g * s
      let E : Fin (T + 1) → ℝ := fun k =>
        if k.val = 0 then W
        else W + probExpect P.stepLaw (fun h =>
          V_step k (P.yPastOf h k) - v + vecNormSq (fun i => m_step k (P.yPastOf h k) i - b i))
      let D : ℝ := (s : ℝ) * W + ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val), E j
      let β₀ : Fin m → ℝ := fun i => P.hVal 0 (fun j => Fin.elim0 j) i - b i
      γ ^ 2 * D ≤ 37888 * (g : ℝ) * (r : ℝ) * (V_ω - v + γ * W) + 131072 * (r : ℝ) ^ 2 * vecNormSq β₀)
    (hmBar_bound :
      let s := rotStep r γ
      let T := g * s
      let mBar : DepPrefix P.StepOut (T + 1) → Fin m → ℝ := fun h i =>
        ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
          P.piWeight j * m_step j (P.yPastOf h j) i
      let β₀ : Fin m → ℝ := fun i => P.hVal 0 (fun j => Fin.elim0 j) i - b i
      probExpect P.stepLaw (fun h => vecNormSq (fun i => mBar h i - b i)) ≤
        9 * ((g : ℝ) / (r : ℝ)) * (V_ω - v + γ * W) + 32 * vecNormSq β₀) :
    let β₀ : Fin m → ℝ := fun i => P.hVal 0 (fun j => Fin.elim0 j) i - b i
    probExpect P.stepLaw (fun h => vecNormSq (fun i => P.hBar h i - b i)) ≤
      20 * ((g : ℝ) / (r : ℝ)) * (V_ω - v + γ * W) + 68 * vecNormSq β₀ := by
  intro β₀
  let s := rotStep r γ
  let T := g * s
  have hr1 : 1 ≤ r := le_trans hg hgr
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨hs_pos_nat, hs_ge, _⟩ := rotStep_bounds hr1 hγ0 hγ1
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs_pos_nat
  let C_su : ℝ := 1 / (16 * (1 + C_β))
  let E : Fin (T + 1) → ℝ := fun k =>
    if k.val = 0 then W
    else W + probExpect P.stepLaw (fun h =>
      V_step k (P.yPastOf h k) - v + vecNormSq (fun i => m_step k (P.yPastOf h k) i - b i))
  let D : ℝ := (s : ℝ) * W + ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val), E j
  let mBar : DepPrefix P.StepOut (T + 1) → Fin m → ℝ := fun h i =>
    ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
      P.piWeight j * m_step j (P.yPastOf h j) i
  have he_nn : ∀ (j : Fin (T + 1)), 0 < j.val → ∀ h,
      0 ≤ V_step j (P.yPastOf h j) - v + vecNormSq (fun i => m_step j (P.yPastOf h j) i - b i) := fun j hj h =>
    add_nonneg (sub_nonneg.mpr (hV_ge j hj _)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hW_le_E : ∀ k : Fin (T + 1), W ≤ E k := fun k => by
    dsimp only [E]; split_ifs with hk0
    · exact le_rfl
    · linarith [probExpect_nonneg P.stepLaw (he_nn k (Nat.pos_of_ne_zero hk0))]
  have hE_nn : ∀ k : Fin (T + 1), 0 ≤ E k := fun k => le_trans hW_nn (hW_le_E k)
  have hD_nn : 0 ≤ D := add_nonneg (mul_nonneg hs_pos.le hW_nn) (Finset.sum_nonneg fun k _ => hE_nn k)
  have hsched := circular_rotation_schedule r g γ hg hgr hγ0 hγ1
  have hpi_bounds := hsched.2.2.2.2.2.1
  have hpi_sum := hsched.2.2.2.2.2.2
  have hdiff_bound : probExpect P.stepLaw (fun h => vecNormSq (fun i => P.hBar h i - mBar h i)) ≤
      ((g : ℝ) / (r : ℝ)) * (V_ω - v + γ * W) + 2 * vecNormSq β₀ := by
    -- Jensen on `π_j`: `‖hBar - mBar‖² ≤ ∑_{j > 0} π_j ‖β_j‖²`!
    have hjensen : ∀ h : DepPrefix P.StepOut (T + 1),
        vecNormSq (fun i => P.hBar h i - mBar h i) ≤
          ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
            P.piWeight j * vecNormSq (fun i => P.hVal j (P.yPastOf h j) i - m_step j (P.yPastOf h j) i) := by
      intro h
      have hcoord : ∀ i : Fin m, (P.hBar h i - mBar h i) ^ 2 ≤
          ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
            P.piWeight j * (P.hVal j (P.yPastOf h j) i - m_step j (P.yPastOf h j) i) ^ 2 := by
        intro i
        have hsub : P.hBar h i - mBar h i = ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
            Real.sqrt (P.piWeight j) * (Real.sqrt (P.piWeight j) * (P.hVal j (P.yPastOf h j) i - m_step j (P.yPastOf h j) i)) := by
          dsimp only [FeedbackProtocol.hBar, mBar]
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hpnn : 0 ≤ P.piWeight j := (hpi_bounds j (Finset.mem_filter.mp hj).2).1
          rw [← mul_assoc, Real.mul_self_sqrt hpnn]; ring
        rw [hsub]
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val))
          (fun j => Real.sqrt (P.piWeight j))
          (fun j => Real.sqrt (P.piWeight j) * (P.hVal j (P.yPastOf h j) i - m_step j (P.yPastOf h j) i))
        have hsum1 : ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val), (Real.sqrt (P.piWeight j)) ^ 2 = 1 := by
          have h1 : ∀ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val), (Real.sqrt (P.piWeight j)) ^ 2 = P.piWeight j :=
            fun j hj => Real.sq_sqrt (hpi_bounds j (Finset.mem_filter.mp hj).2).1
          rw [Finset.sum_congr rfl h1]; exact hpi_sum
        have hsum2 : ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
            (Real.sqrt (P.piWeight j) * (P.hVal j (P.yPastOf h j) i - m_step j (P.yPastOf h j) i)) ^ 2 =
            ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
              P.piWeight j * (P.hVal j (P.yPastOf h j) i - m_step j (P.yPastOf h j) i) ^ 2 :=
          Finset.sum_congr rfl fun j hj => by
            have hpnn : 0 ≤ P.piWeight j := (hpi_bounds j (Finset.mem_filter.mp hj).2).1
            rw [mul_pow, Real.sq_sqrt hpnn]
        rw [hsum1, one_mul, hsum2] at hcs; exact hcs
      unfold vecNormSq
      calc ∑ i : Fin m, (P.hBar h i - mBar h i) ^ 2
          ≤ ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
              P.piWeight j * (P.hVal j (P.yPastOf h j) i - m_step j (P.yPastOf h j) i) ^ 2 :=
            Finset.sum_le_sum fun i _ => hcoord i
        _ = ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
              P.piWeight j * ∑ i : Fin m, (P.hVal j (P.yPastOf h j) i - m_step j (P.yPastOf h j) i) ^ 2 := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
    have hE_jen : probExpect P.stepLaw (fun h => vecNormSq (fun i => P.hBar h i - mBar h i)) ≤
        (4 * C_β * u_star ^ 4 / (s : ℝ)) * D := by
      calc probExpect P.stepLaw (fun h => vecNormSq (fun i => P.hBar h i - mBar h i))
          ≤ probExpect P.stepLaw (fun h => ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
              P.piWeight j * vecNormSq (fun i => P.hVal j (P.yPastOf h j) i - m_step j (P.yPastOf h j) i)) :=
            probExpect_mono P.stepLaw hjensen
        _ = ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
              P.piWeight j * probExpect P.stepLaw (fun h =>
                vecNormSq (fun i => P.hVal j (P.yPastOf h j) i - m_step j (P.yPastOf h j) i)) := by
            unfold probExpect; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            refine Finset.sum_congr rfl fun h _ => by ring
        _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
              (4 / (s : ℝ)) * (C_β * u_star ^ 4 * E j) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hjpos := (Finset.mem_filter.mp hj).2
            have h1 := hβ_bound j hjpos
            have hEj_eq : E j = W + probExpect P.stepLaw (fun h =>
                V_step j (P.yPastOf h j) - v + vecNormSq (fun i => m_step j (P.yPastOf h j) i - b i)) := by
              dsimp only [E]; simp [hjpos.ne']
            rw [← hEj_eq] at h1
            have hu4 : (P.u j) ^ 4 ≤ u_star ^ 4 := pow_le_pow_left₀ (P.hu_pos j).le (hu_le j) 4
            have h2 : probExpect P.stepLaw (fun h =>
                vecNormSq (fun i => P.hVal j (P.yPastOf h j) i - m_step j (P.yPastOf h j) i)) ≤
                C_β * u_star ^ 4 * E j := h1.trans (by gcongr; exact hE_nn j)
            exact mul_le_mul (hpi_bounds j hjpos).2 h2
              (probExpect_nonneg P.stepLaw fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        _ = (4 * C_β * u_star ^ 4 / (s : ℝ)) *
              ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val), E j := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        _ ≤ (4 * C_β * u_star ^ 4 / (s : ℝ)) * D := by
            gcongr; dsimp only [D]; linarith [mul_nonneg hs_pos.le hW_nn]
    have hcoef : 4 * C_β * u_star ^ 4 / (s : ℝ) ≤ (1 / 65536 : ℝ) * (γ ^ 2 / (r : ℝ) ^ 2) := by
      have hCβ_rat : C_β * C_su ^ 2 ≤ 1 / 1024 := by
        dsimp only [C_su]
        have h1 : 4 * C_β ≤ (1 + C_β) ^ 2 := by
          have hsq : 0 ≤ (1 + C_β) ^ 2 - 4 * C_β := by
            rw [show (1 + C_β) ^ 2 - 4 * C_β = (1 - C_β) ^ 2 by ring]; exact sq_nonneg _
          linarith
        have hpos : (0 : ℝ) < (1 + C_β) ^ 2 := by positivity
        calc C_β * (1 / (16 * (1 + C_β))) ^ 2
            = (4 * C_β) / (1024 * (1 + C_β) ^ 2) := by
              have h1 : (1 / (16 * (1 + C_β))) ^ 2 = 4 / (1024 * (1 + C_β) ^ 2) := by
                rw [div_pow, one_pow, mul_pow, div_eq_div_iff (by positivity) (by positivity)]
                ring
              rw [h1]; ring
          _ ≤ (1 + C_β) ^ 2 / (1024 * (1 + C_β) ^ 2) := by gcongr
          _ = 1 / 1024 := by field_simp [hpos.ne']
      have hs_inv3 : 1 / (s : ℝ) ^ 3 ≤ (γ ^ 2 / (r : ℝ) ^ 2) / 65536 := by
        have h1 : 256 * (r : ℝ) / γ ≤ (s : ℝ) := by simpa only [mul_div_assoc'] using hs_ge
        have h2 : (256 * (r : ℝ) / γ) ^ 2 ≤ (s : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        have h3 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_pos_nat
        have h4 : (65536 * (r : ℝ) ^ 2 / γ ^ 2) ≤ (s : ℝ) ^ 3 := by
          calc 65536 * (r : ℝ) ^ 2 / γ ^ 2 = (256 * (r : ℝ) / γ) ^ 2 := by ring
            _ ≤ (s : ℝ) ^ 2 := h2
            _ = (s : ℝ) ^ 2 * 1 := (mul_one _).symm
            _ ≤ (s : ℝ) ^ 2 * (s : ℝ) := mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
            _ = (s : ℝ) ^ 3 := by ring
        have hden : 0 < (s : ℝ) ^ 3 := by positivity
        rw [div_le_div_iff₀ hden (by positivity : (0 : ℝ) < 65536)]
        have hmul := mul_le_mul_of_nonneg_right h4 (show 0 ≤ γ ^ 2 / (r : ℝ) ^ 2 by positivity)
        have hsimp : (65536 * (r : ℝ) ^ 2 / γ ^ 2) * (γ ^ 2 / (r : ℝ) ^ 2) = 65536 := by
          field_simp [hγ0.ne', hr_pos.ne']
        linarith
      calc 4 * C_β * u_star ^ 4 / (s : ℝ)
          = 4 * (C_β * ((s : ℝ) * u_star ^ 2) ^ 2) * (1 / (s : ℝ) ^ 3) := by field_simp [hs_pos.ne']
        _ ≤ 4 * (C_β * C_su ^ 2) * ((γ ^ 2 / (r : ℝ) ^ 2) / 65536) := by
            have hsu2 : ((s : ℝ) * u_star ^ 2) ^ 2 ≤ C_su ^ 2 := pow_le_pow_left₀ (by positivity) hsu 2
            have h1 : C_β * ((s : ℝ) * u_star ^ 2) ^ 2 ≤ C_β * C_su ^ 2 := mul_le_mul_of_nonneg_left hsu2 hCβ
            have h2 : 4 * (C_β * ((s : ℝ) * u_star ^ 2) ^ 2) ≤ 4 * (C_β * C_su ^ 2) := by linarith
            exact mul_le_mul h2 hs_inv3 (by positivity) (by positivity)
        _ ≤ 4 * (1 / 1024) * ((γ ^ 2 / (r : ℝ) ^ 2) / 65536) := by gcongr
        _ ≤ (1 / 65536 : ℝ) * (γ ^ 2 / (r : ℝ) ^ 2) := by
            have hnn : 0 ≤ γ ^ 2 / (r : ℝ) ^ 2 := by positivity
            linarith
    calc probExpect P.stepLaw (fun h => vecNormSq (fun i => P.hBar h i - mBar h i))
        ≤ ((1 / 65536 : ℝ) * (γ ^ 2 / (r : ℝ) ^ 2)) * D := hE_jen.trans (mul_le_mul_of_nonneg_right hcoef hD_nn)
      _ = (γ ^ 2 * D) / (65536 * (r : ℝ) ^ 2) := by ring
      _ ≤ (37888 * (g : ℝ) * (r : ℝ) * (V_ω - v + γ * W) + 131072 * (r : ℝ) ^ 2 * vecNormSq β₀) /
            (65536 * (r : ℝ) ^ 2) := div_le_div_of_nonneg_right hγ2D_bound (by positivity)
      _ = (37888 / 65536 : ℝ) * ((g : ℝ) / (r : ℝ)) * (V_ω - v + γ * W) + 2 * vecNormSq β₀ := by
          field_simp [hr_pos.ne']; ring
      _ ≤ ((g : ℝ) / (r : ℝ)) * (V_ω - v + γ * W) + 2 * vecNormSq β₀ := by
          have hnn1 : 0 ≤ ((g : ℝ) / (r : ℝ)) * (V_ω - v + γ * W) :=
            mul_nonneg (by positivity) (add_nonneg (sub_nonneg.mpr hv_le) (mul_nonneg hγ0.le hW_nn))
          linarith
  have htri : probExpect P.stepLaw (fun h => vecNormSq (fun i => P.hBar h i - b i)) ≤
      2 * probExpect P.stepLaw (fun h => vecNormSq (fun i => mBar h i - b i)) +
      2 * probExpect P.stepLaw (fun h => vecNormSq (fun i => P.hBar h i - mBar h i)) := by
    rw [← probExpect_smul, ← probExpect_smul, ← probExpect_add]
    refine probExpect_mono P.stepLaw fun h => ?_
    unfold vecNormSq; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hsq : 0 ≤ 2 * (mBar h i - b i) ^ 2 + 2 * (P.hBar h i - mBar h i) ^ 2 - (P.hBar h i - b i) ^ 2 := by
      rw [show 2 * (mBar h i - b i) ^ 2 + 2 * (P.hBar h i - mBar h i) ^ 2 - (P.hBar h i - b i) ^ 2 =
        ((P.hBar h i - mBar h i) - (mBar h i - b i)) ^ 2 by ring]
      exact sq_nonneg _
    linarith
  linarith


private lemma c_part4_tail {r g m B : ℕ} {γ : ℝ}
    (hg : 1 ≤ g) (hgr : g ≤ r) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hs_pos : 0 < (rotStep r γ : ℝ)) (hB_r : 0 < (B : ℝ))
    (P : FeedbackProtocol r g m B γ)
    (u_star C_sg : ℝ) (hu_star_pos : 0 < u_star) (hCsg : 0 < C_sg)
    (hu_last : ∀ j : Fin (g * rotStep r γ + 1), 0 < j.val →
      (j.val - 1) / rotStep r γ = g - 1 → P.u j = u_star)
    (hsubg : ∀ (j : Fin (g * rotStep r γ + 1)), 0 < j.val →
      (j.val - 1) / rotStep r γ = g - 1 →
      ∀ (y_past : Fin j.val → Fin m → ℝ) (i : Fin m) (t : ℝ),
        let Q := P.shotLaw j y_past
        let μ := probExpect Q (fun y => P.shotSignSum j.val y i)
        probExpect Q (fun y => Real.exp (t * (P.shotSignSum j.val y i - μ))) ≤
          Real.exp (C_sg * t ^ 2)) :
    ∀ (i : Fin m) {θ : ℝ}, 0 ≤ θ →
      probEvent P.stepLaw (fun h => θ ≤ |P.hHat u_star h i - P.hBar h i|) ≤
        2 * Real.exp (-(B : ℝ) * (rotStep r γ : ℝ) * u_star ^ 2 * θ ^ 2 / (4 * C_sg)) := by
  let s := rotStep r γ
  let T := g * s
  intro i θ hθ
  let X_az : ∀ k : ℕ, DepPrefix P.StepOut k → P.StepOut k → ℝ := fun k h_pre out =>
    if hk : 0 < k ∧ k < T + 1 then
      let j : Fin (T + 1) := ⟨k, hk.2⟩
      let Q := P.shotLaw j (P.yPastOfPrefix (Nat.le_of_lt hk.2) h_pre)
      let μ := probExpect Q (fun y => P.shotSignSum k y i)
      (P.piWeight j / (2 * u_star * (B : ℝ))) *
        ∑ l : Fin (P.B_nat k), (P.shotSignSum k (fun q => (out l q).1) i - μ)
    else 0
  let v_az : ℕ → ℝ := fun k =>
    if hk : 0 < k ∧ k < T + 1 then
      C_sg * (P.piWeight ⟨k, hk.2⟩) ^ 2 / (4 * (B : ℝ) * u_star ^ 2)
    else 0
  -- Identify `depSum X_az (T + 1) h = P.hHat u_star h i - P.hBar h i`!
  have hsum_eq : ∀ h : DepPrefix P.StepOut (T + 1),
      depSum X_az (T + 1) h = P.hHat u_star h i - P.hBar h i := by
    intro h
    have hgen : ∀ n (hn : n ≤ T + 1) (h' : DepPrefix P.StepOut n),
        depSum X_az n h' = ∑ j : Fin (T + 1),
          if hj : 0 < j.val ∧ j.val < n then
            (P.piWeight j / (2 * u_star * (B : ℝ))) *
              ∑ l : Fin (P.B_nat j.val),
                (P.shotSignSum j.val (fun q => (depGet j.val hj.2 h' l q).1) i -
                 probExpect (P.shotLaw j (P.yPastOfPrefix (Nat.le_of_lt j.isLt)
                   (depTake j.val (Nat.le_of_lt hj.2) h'))) (fun y => P.shotSignSum j.val y i))
          else 0 := by
      intro n
      induction n with
      | zero => intro _ _; simp [depSum]
      | succ n ih =>
        intro hn h'
        change depSum X_az n h'.1 + X_az n h'.1 h'.2 = _
        rw [ih (Nat.le_of_lt hn) h'.1]
        by_cases hn0 : n = 0
        · subst hn0; dsimp only [X_az]
          have h0 : ¬ (0 < 0 ∧ 0 < T + 1) := by omega
          simp only [h0, ↓reduceDIte, add_zero]
          refine Finset.sum_congr rfl fun j _ => ?_
          have h1 : ¬ (0 < j.val ∧ j.val < 0) := by omega
          have h2 : ¬ (0 < j.val ∧ j.val < 1) := by omega
          simp only [h1, h2, ↓reduceDIte]
        · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
          have hn_lt : n < T + 1 := hn
          let jn : Fin (T + 1) := ⟨n, hn_lt⟩
          conv_lhs => arg 1; rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ jn)]
          conv_rhs => rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ jn)]
          have hjn_notlt : ¬ (jn.val < n) := by simp [jn]
          have hjn_in : 0 < jn.val ∧ jn.val < n + 1 := by simp [jn, hn_pos]
          simp only [hjn_notlt, and_false, hjn_in, and_self, ↓reduceDIte, zero_add]
          rw [add_comm]
          congr 1
          · dsimp only [X_az]; simp only [hn_pos, hn_lt, and_self, ↓reduceDIte]
            congr 1; refine Finset.sum_congr rfl fun l _ => ?_
            dsimp only [jn]
            change _ = P.shotSignSum n (fun q => (depGet n (Nat.lt_succ_self n) (h'.1, h'.2) l q).1) i -
              probExpect (P.shotLaw ⟨n, hn_lt⟩ (P.yPastOfPrefix (Nat.le_of_lt hn_lt)
                (depTake n (Nat.le_succ n) (h'.1, h'.2)))) (fun y => P.shotSignSum n y i)
            rw [depGet_succ_eq n (Nat.lt_succ_self n) h'.1 h'.2,
              depTake_succ_ne n (Nat.le_succ n) (Nat.ne_of_lt (Nat.lt_succ_self n)) h'.1 h'.2,
              depTake_self]
          · refine Finset.sum_congr rfl fun j hj => ?_
            have hjne : j.val ≠ n := fun hc => (Finset.mem_erase.mp hj).1 (Fin.ext hc)
            by_cases hlt : 0 < j.val ∧ j.val < n
            · have hlt' : 0 < j.val ∧ j.val < n + 1 := ⟨hlt.1, Nat.lt_succ_of_lt hlt.2⟩
              simp only [hlt, hlt', and_self, ↓reduceDIte]
              congr 1; refine Finset.sum_congr rfl fun l _ => ?_
              change _ = P.shotSignSum j.val (fun q => (depGet j.val hlt'.2 (h'.1, h'.2) l q).1) i -
                probExpect (P.shotLaw j (P.yPastOfPrefix (Nat.le_of_lt j.isLt)
                  (depTake j.val (Nat.le_of_lt hlt'.2) (h'.1, h'.2)))) (fun y => P.shotSignSum j.val y i)
              rw [depGet_succ_ne j.val hlt'.2 hjne h'.1 h'.2,
                depTake_succ_ne j.val (Nat.le_of_lt hlt'.2) (by omega) h'.1 h'.2]
            · have hlt' : ¬ (0 < j.val ∧ j.val < n + 1) := by omega
              simp only [hlt, hlt', ↓reduceDIte]
    rw [hgen (T + 1) le_rfl h]
    have hfilt_eq : (∑ j : Fin (T + 1),
          if hj : 0 < j.val ∧ j.val < T + 1 then
            (P.piWeight j / (2 * u_star * (B : ℝ))) *
              ∑ l : Fin (P.B_nat j.val),
                (P.shotSignSum j.val (fun q => (depGet j.val hj.2 h l q).1) i -
                 probExpect (P.shotLaw j (P.yPastOfPrefix (Nat.le_of_lt j.isLt)
                   (depTake j.val (Nat.le_of_lt hj.2) h))) (fun y => P.shotSignSum j.val y i))
          else 0) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
          (P.piWeight j / (2 * u_star * (B : ℝ))) *
            ∑ l : Fin (P.B_nat j.val),
              (P.shotSignSum j.val (fun q => (depGet j.val j.isLt h l q).1) i -
               probExpect (P.shotLaw j (P.yPastOfPrefix (Nat.le_of_lt j.isLt)
                 (depTake j.val (Nat.le_of_lt j.isLt) h))) (fun y => P.shotSignSum j.val y i)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : 0 < j.val
      · simp only [hj, j.isLt, and_self, ↓reduceDIte, ↓reduceIte]
      · simp only [hj, false_and, ↓reduceDIte, ↓reduceIte]
    rw [hfilt_eq]
    dsimp only [FeedbackProtocol.hHat, FeedbackProtocol.hBar]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjpos : 0 < j.val := (Finset.mem_filter.mp hj).2
    have hBj : P.B_nat j.val = B := by unfold FeedbackProtocol.B_nat; simp [hjpos.ne']
    rw [Finset.sum_sub_distrib, mul_sub]; congr 1
    have hy_eq : P.yPastOfPrefix (Nat.le_of_lt j.isLt) (depTake j.val (Nat.le_of_lt j.isLt) h) = P.yPastOf h j := by
      rw [P.yPastOfPrefix_take (Nat.le_of_lt j.isLt) le_rfl h]; rfl
    rw [hy_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hBj, nsmul_eq_mul]
    by_cases hpi0 : P.piWeight j = 0
    · simp [hpi0]
    · have hp_ne : rotp r g γ j ⟨g, Nat.lt_succ_self g⟩ ≠ 0 := fun h0 => hpi0 (by unfold FeedbackProtocol.piWeight; simp [h0])
      have hturn := rotp_pi_support hg hgr hγ0 hγ1 j hjpos hp_ne
      have hu_eq : P.u j = u_star := hu_last j hjpos hturn
      have hd_eq : P.d_mult j i = 1 := P.hd_mult_pos j hjpos i
      unfold FeedbackProtocol.hVal
      rw [hu_eq, hd_eq]
      field_simp [hu_star_pos.ne', hB_r.ne']
  -- Check one-step MGF bound for `X_az`!
  have hmgf : ∀ (t : ℝ) (k : ℕ) (h_pre : DepPrefix P.StepOut k),
      probExpect (P.stepKernel k h_pre) (fun out => Real.exp (t * X_az k h_pre out)) ≤
        Real.exp (v_az k * t ^ 2) := by
    intro t k h_pre
    dsimp only [X_az, v_az]
    by_cases hk : 0 < k ∧ k < T + 1
    · simp only [hk, and_self, ↓reduceDIte]
      let j : Fin (T + 1) := ⟨k, hk.2⟩
      let Q := P.shotLaw j (P.yPastOfPrefix (Nat.le_of_lt hk.2) h_pre)
      let μ := probExpect Q (fun y => P.shotSignSum k y i)
      have hBk : P.B_nat k = B := by unfold FeedbackProtocol.B_nat; simp [hk.1.ne']
      by_cases hpi0 : P.piWeight j = 0
      · dsimp only [j] at hpi0
        simp only [hpi0, zero_div, zero_mul, Real.exp_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero]
        rw [probExpect_const]
      · have hp_ne : rotp r g γ j ⟨g, Nat.lt_succ_self g⟩ ≠ 0 := fun h0 => hpi0 (by unfold FeedbackProtocol.piWeight; simp [h0])
        have hturn := rotp_pi_support hg hgr hγ0 hγ1 j hk.1 hp_ne
        let c_t : ℝ := t * (P.piWeight j / (2 * u_star * (B : ℝ)))
        have hexp_prod : (fun out : P.StepOut k => Real.exp (t * ((P.piWeight j / (2 * u_star * (B : ℝ))) *
              ∑ l : Fin (P.B_nat k), (P.shotSignSum k (fun q => (out l q).1) i - μ)))) =
            fun out => ∏ l : Fin (P.B_nat k), Real.exp (c_t * (P.shotSignSum k (fun q => (out l q).1) i - μ)) :=
          funext fun out => by rw [← mul_assoc, Finset.mul_sum, Real.exp_sum]
        rw [hexp_prod]
        unfold FeedbackProtocol.stepKernel
        have hk_lt : k < g * rotStep r γ + 1 := hk.2
        simp only [hk_lt, ↓reduceDIte]
        rw [probExpect_prodPi_prod (fun _ : Fin (P.B_nat k) => P.oneShotDist k Q)
          (fun _ s => Real.exp (c_t * (P.shotSignSum k (fun q => (s q).1) i - μ)))]
        have hone : ∀ _l : Fin (P.B_nat k),
            probExpect (P.oneShotDist k Q) (fun s => Real.exp (c_t * (P.shotSignSum k (fun q => (s q).1) i - μ))) ≤
              Real.exp (C_sg * c_t ^ 2) := fun _ => by
          rw [P.probExpect_oneShotDist_sign k Q (fun y => Real.exp (c_t * (P.shotSignSum k y i - μ)))]
          exact hsubg j hk.1 hturn (P.yPastOfPrefix (Nat.le_of_lt hk.2) h_pre) i c_t
        calc ∏ l : Fin (P.B_nat k), probExpect (P.oneShotDist k Q)
                (fun s => Real.exp (c_t * (P.shotSignSum k (fun q => (s q).1) i - μ)))
            ≤ ∏ _l : Fin (P.B_nat k), Real.exp (C_sg * c_t ^ 2) := by
              induction (Finset.univ : Finset (Fin (P.B_nat k))) using Finset.cons_induction with
              | empty => simp
              | cons a s ha ih =>
                rw [Finset.prod_cons, Finset.prod_cons]
                exact mul_le_mul (hone a) ih (Finset.prod_nonneg fun _ _ => probExpect_nonneg _ fun _ => (Real.exp_pos _).le) (Real.exp_pos _).le
          _ = Real.exp ((P.B_nat k : ℝ) * (C_sg * c_t ^ 2)) := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
          _ = Real.exp (C_sg * (P.piWeight j) ^ 2 / (4 * (B : ℝ) * u_star ^ 2) * t ^ 2) := by
              rw [hBk]; congr 1; dsimp only [c_t]; field_simp [hB_r.ne', hu_star_pos.ne']; ring
    · simp only [hk, ↓reduceDIte, mul_zero, zero_mul, Real.exp_zero, probExpect_const, le_refl]
  -- Sum of variance proxies `∑_{k < T + 1} v_az k ≤ C_sg / (B * s * u_*²)`!
  let V_az : ℝ := C_sg / ((B : ℝ) * (s : ℝ) * u_star ^ 2)
  have hV_pos : 0 < V_az := by dsimp only [V_az]; positivity
  have hsumV : ∑ k ∈ Finset.range (T + 1), v_az k ≤ V_az := by
    have hrew : ∑ k ∈ Finset.range (T + 1), v_az k =
        (C_sg / (4 * (B : ℝ) * u_star ^ 2)) *
          ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val), (P.piWeight j) ^ 2 := by
      rw [Finset.mul_sum]
      rw [← Fin.sum_univ_eq_sum_range v_az (T + 1)]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [v_az]
      by_cases hj : 0 < j.val
      · simp only [hj, j.isLt, and_self, ↓reduceDIte, ↓reduceIte]; ring
      · simp [hj]
    rw [hrew]
    calc (C_sg / (4 * (B : ℝ) * u_star ^ 2)) *
            ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val), (P.piWeight j) ^ 2
        ≤ (C_sg / (4 * (B : ℝ) * u_star ^ 2)) * (4 / (s : ℝ)) :=
          mul_le_mul_of_nonneg_left (rotp_pi_sq_sum_le hg hgr hγ0 hγ1) (by positivity)
      _ = V_az := by dsimp only [V_az]; field_simp [hB_r.ne', hs_pos.ne', hu_star_pos.ne']
  -- Apply `depAzuma_subgaussian_tail`!
  have haz := depAzuma_subgaussian_tail P.stepKernel X_az v_az (T + 1) hmgf hV_pos hsumV hθ
  have hev_le : probEvent P.stepLaw (fun h => θ ≤ |P.hHat u_star h i - P.hBar h i|) ≤
      probEvent P.stepLaw (fun h => θ ≤ |depSum X_az (T + 1) h|) :=
    probEvent_mono P.stepLaw fun h hh => by rw [hsum_eq h]; exact hh
  refine (hev_le.trans haz).trans (le_of_eq ?_)
  congr 2; dsimp only [V_az, s]; field_simp [hB_r.ne', hs_pos.ne', hu_star_pos.ne', hCsg.ne']


/-- **Proposition C.2 & Lemma D.1 (Averaged-Holevo General Readout Interface, Repair Item 16):**
    Assumes ONLY the coupled-history, public-data averaged Holevo condition
    E_ω[∑_t q_t I_Hol(χ : τ_t(y_{<j}(ω, χ)))] ≤ C_hol ξ_j² E_j along an adaptive sign
    coupling asc of P (never requiring any bound at histories outside the process, and using
    E_j rather than W). -/
theorem prop_feedback_rates_general_averaged
    {r g m B : ℕ} {γ : ℝ}
    (hg : 1 ≤ g) (hgr : g ≤ r) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (P : FeedbackProtocol r g m B γ)
    (ξ : Fin (g * rotStep r γ + 1) → ℝ) (u_star : ℝ)
    (hu_le : ∀ k, P.u k ≤ u_star)
    (hu_last : ∀ j : Fin (g * rotStep r γ + 1), 0 < j.val →
      (j.val - 1) / rotStep r γ = g - 1 → P.u j = u_star)
    (hξ_pos : ∀ k, 0 < ξ k) (hξ_le_u : ∀ k, ξ k ≤ P.u k)
    (hξ_mono : Monotone ξ)
    (hξ_step : ∀ k j, k < j → pathGram (rotp r g γ) j k ≠ 0 → ξ j ≤ 2 * ξ k)
    (b : Fin m → ℝ) (V_ω v W : ℝ)
    (hv_le : v ≤ V_ω) (hW_nn : 0 ≤ W)
    (C_noise C_β C_T C_hol C_sg Λ : ℝ)
    (hCnoise : 0 ≤ C_noise) (hCβ : 0 ≤ C_β) (hCT : 0 ≤ C_T) (hChol : 0 ≤ C_hol) (hCsg : 0 < C_sg)
    (hu_star_sq : u_star ^ 2 ≤ γ / (8192 * (1 + C_β) * (r : ℝ)))
    (hΛ_ge : feedbackGeneralLambda C_noise C_β C_T C_hol ≤ Λ)
    (hB : Λ * (rotStep r γ : ℝ) ≤ (B : ℝ))
    (m_step : ∀ j : Fin (g * rotStep r γ + 1), (Fin j.val → Fin m → ℝ) → Fin m → ℝ)
    (hm0 : ∀ y_past, m_step 0 y_past = b)
    (V_step : ∀ j : Fin (g * rotStep r γ + 1), (Fin j.val → Fin m → ℝ) → ℝ)
    (hV_ge : ∀ j : Fin (g * rotStep r γ + 1), 0 < j.val → ∀ y_past, v ≤ V_step j y_past)
    -- `eq:fresh-properties` (loss conservation `Δ_j ≤ γ(W + e_j)/8` and bias `E[‖β_j‖²] ≤ C_β u_j⁴ E_j`)
    (hΔ_bound : ∀ (j : Fin (g * rotStep r γ + 1)), 0 < j.val → ∀ (y_past : Fin j.val → Fin m → ℝ),
      let y_ext : Fin (g * rotStep r γ + 1) → Fin m → ℝ :=
        fun k i => if hk : k.val < j.val then y_past ⟨k.val, hk⟩ i else 0
      let cHat := pathPred (rotp r g γ) y_ext j
      let Δ_j := (V_step j y_past + ∑ i : Fin m, (m_step j y_past i - cHat i) ^ 2) -
        (V_ω + ∑ i : Fin m, (b i - cHat i) ^ 2)
      let e_j := V_step j y_past - v + vecNormSq (fun i => m_step j y_past i - b i)
      Δ_j ≤ γ * (W + e_j) / 8)
    (hβ_bound : ∀ (j : Fin (g * rotStep r γ + 1)), 0 < j.val →
      let E_j : ℝ := W + probExpect P.stepLaw (fun h =>
        V_step j (P.yPastOf h j) - v + vecNormSq (fun i => m_step j (P.yPastOf h j) i - b i))
      probExpect P.stepLaw (fun h =>
        vecNormSq (fun i => P.hVal j (P.yPastOf h j) i - m_step j (P.yPastOf h j) i)) ≤
        C_β * (P.u j) ^ 4 * E_j)
    -- `eq:noise-condition` for all `k ≥ 0`
    (hnoise_cond : ∀ (k : Fin (g * rotStep r γ + 1)),
      let E_k : ℝ := if k.val = 0 then W
        else W + probExpect P.stepLaw (fun h =>
          V_step k (P.yPastOf h k) - v + vecNormSq (fun i => m_step k (P.yPastOf h k) i - b i))
      ∃ d' : Fin (P.S_shot k.val) → ℝ,
        probExpect P.stepLaw (fun h =>
          let Q := P.shotLaw k (P.yPastOf h k)
          ∑ q : Fin (P.S_shot k.val), probExpect Q (fun y =>
            let μ := signFullMean Q q (fun r' => y r'.1)
            (μ - d' q) ^ 2 + μ ^ 2 / (P.N_cnt k.val (P.shotCoord k.val q) : ℝ))) ≤
          C_noise * (P.u k) ^ 2 * E_k)
    -- Offset cell mesh condition `∑_i N_{ki} / M_{ki}² ≤ u_k² W`
    (hmesh : ∀ (k : Fin (g * rotStep r γ + 1)),
      ∑ i : Fin m, (P.N_cnt k.val i : ℝ) / ((P.M_cell k.val i : ℝ) ^ 2) ≤ (P.u k) ^ 2 * W)
    -- Replay options (Option (i) or Option (ii) of `lem_feedback_noise`)
    {d_rep : Fin (g * rotStep r γ) → Type}
    [∀ j', Fintype (d_rep j')] [∀ j', DecidableEq (d_rep j')]
    (opts : ∀ j' : Fin (g * rotStep r γ),
      StepReplayOption (j'.val + 1) m (ξ ⟨j'.val + 1, by omega⟩) γ (d_rep j'))
    (hopt_mean : ∀ (j' : Fin (g * rotStep r γ)) (y_past : Fin (j'.val + 1) → Fin m → ℝ) (i : Fin m),
      (opts j').avgExpVal (r := r) (g := g) (γ := γ) ⟨j'.val + 1, by omega⟩
        (ξ ⟨j'.val + 1, by omega⟩) y_past ((opts j').driftOp i).mat =
        m_step ⟨j'.val + 1, by omega⟩ y_past i - b i)
    (hopt_sq : ∀ (j' : Fin (g * rotStep r γ)),
      let j : Fin (g * rotStep r γ + 1) := ⟨j'.val + 1, by omega⟩
      let E_j : ℝ := W + probExpect P.stepLaw (fun h =>
        V_step j (P.yPastOf h j) - v + vecNormSq (fun i => m_step j (P.yPastOf h j) i - b i))
      probExpect P.stepLaw (fun h =>
        ∑ i : Fin m, (opts j').avgExpVal (r := r) (g := g) (γ := γ) j (ξ j)
          (P.yPastOf h j) (((opts j').driftOp i).mat * ((opts j').driftOp i).mat)) ≤
        C_T * E_j)
    (asc : AdaptiveSignCoupling P.totalBits P.M_flat P.hM_flat P.muFlat P.hmuFlat)
    (hopt_hol : ∀ (j' : Fin (g * rotStep r γ)) (Stop : Type) (instFin : Fintype Stop)
      (q : @ProbDistribution Stop instFin)
      (τ : Stop → (Fin (j'.val + 1) → Fin m → ℝ) → MState (d_rep j'))
      (T_op : Fin m → HermitianMat (d_rep j') ℂ),
      opts j' = StepReplayOption.holevo Stop instFin q τ T_op →
      let j : Fin (g * rotStep r γ + 1) := ⟨j'.val + 1, by omega⟩
      let E_j : ℝ := W + probExpect P.stepLaw (fun h =>
        V_step j (P.yPastOf h j) - v + vecNormSq (fun i => m_step j (P.yPastOf h j) i - b i))
      let _ := asc.instFin
      let _ := instFin
      ∑ ω : asc.Ω_pub, (asc.pub ω : ℝ) *
        ∑ t : Stop, (q t : ℝ) * WUP.InfoGain.holevoInfo (uniformSigns P.totalBits)
          (fun sv => τ t (P.coupledYPast asc ω sv j)) ≤
        C_hol * (ξ j) ^ 2 * E_j)
    -- Uniform conditional sub-Gaussian MGF on the final turn
    (hsubg : ∀ (j : Fin (g * rotStep r γ + 1)), 0 < j.val →
      (j.val - 1) / rotStep r γ = g - 1 →
      ∀ (y_past : Fin j.val → Fin m → ℝ) (i : Fin m) (t : ℝ),
        let Q := P.shotLaw j y_past
        let μ := probExpect Q (fun y => P.shotSignSum j.val y i)
        probExpect Q (fun y => Real.exp (t * (P.shotSignSum j.val y i - μ))) ≤
          Real.exp (C_sg * t ^ 2)) :
    let s := rotStep r γ
    let T := g * s
    let mBar : DepPrefix P.StepOut (T + 1) → Fin m → ℝ := fun h i =>
      ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
        P.piWeight j * m_step j (P.yPastOf h j) i
    let β₀ : Fin m → ℝ := fun i => P.hVal 0 (fun j => Fin.elim0 j) i - b i
    probExpect P.stepLaw (fun h => vecNormSq (fun i => mBar h i - b i)) ≤
      9 * ((g : ℝ) / (r : ℝ)) * (V_ω - v + γ * W) + 32 * vecNormSq β₀ ∧
    probExpect P.stepLaw (fun h => vecNormSq (fun i => P.hBar h i - b i)) ≤
      20 * ((g : ℝ) / (r : ℝ)) * (V_ω - v + γ * W) + 68 * vecNormSq β₀ ∧
    (∀ (i : Fin m) {θ : ℝ}, 0 ≤ θ →
      probEvent P.stepLaw (fun h => θ ≤ |P.hHat u_star h i - P.hBar h i|) ≤
        2 * Real.exp (-(B : ℝ) * (s : ℝ) * u_star ^ 2 * θ ^ 2 / (4 * C_sg))) := by
  intro s T mBar β₀
  have hr1 : 1 ≤ r := le_trans hg hgr
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨hs_pos_nat, _, hs_le⟩ := rotStep_bounds hr1 hγ0 hγ1
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs_pos_nat
  have hΛ : 1 ≤ Λ := le_trans (le_max_left _ _) hΛ_ge
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le zero_lt_one hΛ
  have hB_r : (0 : ℝ) < (B : ℝ) := lt_of_lt_of_le (mul_pos hΛ_pos hs_pos) hB
  have hB_pos : 0 < B := Nat.cast_pos.mp hB_r
  have hu_star_pos : 0 < u_star := lt_of_lt_of_le (P.hu_pos 0) (hu_le 0)
  let C_z : ℝ := 3 * (C_noise + 1)
  let C_su : ℝ := 1 / (16 * (1 + C_β))
  have hCz_nn : 0 ≤ C_z := by dsimp only [C_z]; positivity
  have hsu : (s : ℝ) * u_star ^ 2 ≤ C_su := by
    calc (s : ℝ) * u_star ^ 2
        ≤ (512 * ((r : ℝ) / γ)) * (γ / (8192 * (1 + C_β) * (r : ℝ))) :=
          mul_le_mul hs_le hu_star_sq (sq_nonneg u_star) (by positivity)
      _ = 1 / (16 * (1 + C_β)) := by field_simp [hγ0.ne', hr_pos.ne', (show (0 : ℝ) < 1 + C_β by linarith).ne']; ring
  let p := rotp r g γ
  let E : Fin (T + 1) → ℝ := fun k =>
    if k.val = 0 then W
    else W + probExpect P.stepLaw (fun h =>
      V_step k (P.yPastOf h k) - v + vecNormSq (fun i => m_step k (P.yPastOf h k) i - b i))
  have hE0 : E 0 = W := rfl
  have he_nn : ∀ (j : Fin (T + 1)), 0 < j.val → ∀ h,
      0 ≤ V_step j (P.yPastOf h j) - v + vecNormSq (fun i => m_step j (P.yPastOf h j) i - b i) := fun j hj h =>
    add_nonneg (sub_nonneg.mpr (hV_ge j hj _)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hW_le_E : ∀ k : Fin (T + 1), W ≤ E k := fun k => by
    dsimp only [E]; split_ifs with hk0
    · exact le_rfl
    · linarith [probExpect_nonneg P.stepLaw (he_nn k (Nat.pos_of_ne_zero hk0))]
  have hE_nn : ∀ k : Fin (T + 1), 0 ≤ E k := fun k => le_trans hW_nn (hW_le_E k)
  let D : ℝ := (s : ℝ) * W + ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val), E j
  let f_step : DepPrefix P.StepOut (T + 1) → Fin (T + 1) → Fin m → ℝ :=
    fun h k i => m_step k (P.yPastOf h k) i - b i
  let A : ℝ := probExpect P.stepLaw (fun h => frobSq (driftMatrix p (f_step h) ⟨T, Nat.lt_succ_self T⟩))
  have hA_nn : 0 ≤ A := probExpect_nonneg P.stepLaw fun _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hD_nn : 0 ≤ D := add_nonneg (mul_nonneg hs_pos.le hW_nn) (Finset.sum_nonneg fun k _ => hE_nn k)
  -- PART 1: Row-noise bound via `c_hN_le`, `c_hC_le`, `feedback_martingale_remainder`
  have hrow_noise :
      2 * |∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
        ∑ k ∈ Finset.univ.filter (· < j),
          pathGram p j k * probExpect P.stepLaw (fun h =>
            vecDot (f_step h j) (fun i => P.yOf h k i - P.hVal k (P.yPastOf h k) i))| ≤
      (1 / 8192 : ℝ) * (A + γ ^ 2 * D) := by
    let _ := asc.instFin
    let K := P.totalBits
    let P_asc := cP_asc P asc
    let f_val : asc.Ω_pub → Fin (T + 1) → Fin m → SignVec K → ℝ :=
      fun ω k i sv => m_step k (P.yPastOf (cTrOf P asc ω sv) k) i - b i
    have hN_le := c_hN_le hs_pos hB_r P asc m_step b hm0
    have hC_le := c_hC_le hg hgr hγ0 hγ1 hs_pos hB_r P ξ u_star hu_le hξ_pos hξ_le_u hξ_mono hξ_step
      b v W C_noise C_β C_T C_hol Λ hW_nn hCnoise hCβ hCT hChol hΛ hB hsu
      m_step hm0 V_step hV_ge hβ_bound hnoise_cond hmesh opts hopt_mean hopt_sq asc hopt_hol
    have hR_le : |probExpect P_asc (fun x => ∑ q : Fin (g + 1), ∑ i : Fin m,
        driftMatrix p (fun k i' => f_val x.1 k i' x.2) ⟨T, Nat.lt_succ_self T⟩ q i *
          ∑ k : Fin (T + 1), p k q * cZVal P asc x.1 k i x.2)| ≤
        Real.sqrt (C_z / 1024) * γ * Real.sqrt (A * D / (B : ℝ)) := by
      have hrem := feedback_martingale_remainder (r := r) (g := g) (m := m) (γ := γ) (B := B)
        hg hgr hγ0 hγ1 hB_pos P_asc
        (fun x k i => f_val x.1 k i x.2) (fun x k i => cZVal P asc x.1 k i x.2)
        W E C_z hE0 hW_nn hE_nn hCz_nn (c_hz_orth hs_pos hB_r P asc)
        (fun k => by
          have h1 := c_hz_L2 hs_pos hB_r P asc W C_noise E hW_le_E hnoise_cond hmesh k
          have hrew : probExpect P_asc (fun x => ∑ i : Fin m, (cZVal P asc x.1 k i x.2) ^ 2) =
              ∑ ω : asc.Ω_pub, (asc.pub ω : ℝ) * ∑ sv : SignVec K, (uniformSigns K sv : ℝ) *
                ∑ i : Fin m, (cZVal P asc ω k i sv) ^ 2 := by
            dsimp only [P_asc, cP_asc]; rw [probExpect_bind]; rfl
          rwa [hrew])
      have hA_eq : probExpect P_asc (fun x => frobSq (driftMatrix p (fun k i => f_val x.1 k i x.2) ⟨T, Nat.lt_succ_self T⟩)) = A :=
        c_hlaw_tr P asc (fun h => frobSq (driftMatrix p (f_step h) ⟨T, Nat.lt_succ_self T⟩))
      dsimp only at hrem
      rw [show (probExpect P_asc fun x => frobSq (driftMatrix (rotp r g γ) (fun k i => f_val x.1 k i x.2) ⟨g * rotStep r γ, Nat.lt_succ_self _⟩)) = A from hA_eq] at hrem
      exact hrem
    have hB_ge_Λ : Λ ≤ (B : ℝ) := by
      have h1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_pos_nat
      nlinarith
    have hCfb_nn : 0 ≤ feedbackNoiseConst 4 C_z C_β C_su C_T C_hol := by
      unfold feedbackNoiseConst; exact Real.sqrt_nonneg _
    have hcomb := feedback_row_noise_bound hA_nn hD_nn hγ0.le hΛ hB_ge_Λ hCfb_nn hCz_nn hN_le hC_le hR_le
    have hfrac : (2 * feedbackNoiseConst 4 C_z C_β C_su C_T C_hol + Real.sqrt (C_z / 1024)) / Real.sqrt Λ ≤ 1 / 8192 := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hΛ_pos)]
      have h1 : (8192 * (2 * feedbackNoiseConst 4 C_z C_β C_su C_T C_hol + Real.sqrt (C_z / 1024))) ^ 2 ≤ Λ :=
        le_trans (le_max_right _ _) hΛ_ge
      have h2 := Real.sqrt_le_sqrt h1
      rw [Real.sqrt_sq (by positivity)] at h2
      linarith
    exact hcomb.trans (mul_le_mul_of_nonneg_right hfrac (by positivity))
  -- PART 2: Telescope via `c_hpt_sum`, `c_hβ0_term`, `c_hβk_term`
  have htele : A + (27 / 32 : ℝ) * ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
        pathWeight p j * probExpect P.stepLaw (fun h =>
          V_step j (P.yPastOf h j) - v + vecNormSq (f_step h j)) ≤
      (∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
        pathWeight p j * (V_ω - v + γ * W / 8)) +
      2 * |∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
        ∑ k ∈ Finset.univ.filter (· < j),
          pathGram p j k * probExpect P.stepLaw (fun h =>
            vecDot (f_step h j) (fun i => P.yOf h k i - P.hVal k (P.yPastOf h k) i))| +
      ((1 / 4 : ℝ) * A + 64 * (r : ℝ) ^ 2 * vecNormSq β₀) +
      ((1 + C_β) / 512) * γ ^ 2 * C_su * D := by
    have hE_pt := probExpect_mono P.stepLaw (c_hpt_sum hg hgr hγ0 hγ1 P b V_ω v W m_step hm0 V_step hV_ge hΔ_bound)
    have hβ0_term := c_hβ0_term P b m_step hm0
    have hβk_term := c_hβk_term hg hgr hγ0 hγ1 hs_pos P u_star hu_le b v W C_β hW_nn hCβ hsu m_step V_step hV_ge hβ_bound
    have hLHS_eq : probExpect P.stepLaw (fun h =>
          frobSq (driftMatrix p (f_step h) ⟨T, Nat.lt_succ_self T⟩) +
          (27 / 32 : ℝ) * ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
            pathWeight p j * (V_step j (P.yPastOf h j) - v + vecNormSq (f_step h j))) =
        A + (27 / 32 : ℝ) * ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
          pathWeight p j * probExpect P.stepLaw (fun h =>
            V_step j (P.yPastOf h j) - v + vecNormSq (f_step h j)) := by
      rw [probExpect_add, probExpect_smul]; congr 2
      unfold probExpect; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      refine Finset.sum_congr rfl fun h _ => by ring
    rw [hLHS_eq] at hE_pt
    have hRHS_split : probExpect P.stepLaw (fun h =>
          (∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
            pathWeight p j * (V_ω - v + γ * W / 8)) -
          2 * ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
            ∑ k ∈ Finset.univ.filter (· < j),
              pathGram p j k * vecDot (f_step h j) (fun i => P.yOf h k i - P.hVal k (P.yPastOf h k) i) -
          2 * ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
            pathGram p j 0 * vecDot (f_step h j) β₀ -
          2 * ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
            ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val ∧ k < j),
              pathGram p j k * vecDot (f_step h j)
                (fun i => P.hVal k (P.yPastOf h k) i - m_step k (P.yPastOf h k) i)) =
        (∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
          pathWeight p j * (V_ω - v + γ * W / 8)) -
        2 * (∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
          ∑ k ∈ Finset.univ.filter (· < j),
            pathGram p j k * probExpect P.stepLaw (fun h =>
              vecDot (f_step h j) (fun i => P.yOf h k i - P.hVal k (P.yPastOf h k) i))) +
        probExpect P.stepLaw (fun h => -(2 * ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
          pathGram p j 0 * vecDot (f_step h j) β₀)) +
        probExpect P.stepLaw (fun h => -(2 * ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
          ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val ∧ k < j),
            pathGram p j k * vecDot (f_step h j)
              (fun i => P.hVal k (P.yPastOf h k) i - m_step k (P.yPastOf h k) i))) := by
      have hrew : ∀ h : DepPrefix P.StepOut (T + 1),
          (∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
            pathWeight p j * (V_ω - v + γ * W / 8)) -
          2 * ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
            ∑ k ∈ Finset.univ.filter (· < j),
              pathGram p j k * vecDot (f_step h j) (fun i => P.yOf h k i - P.hVal k (P.yPastOf h k) i) -
          2 * ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
            pathGram p j 0 * vecDot (f_step h j) β₀ -
          2 * ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
            ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val ∧ k < j),
              pathGram p j k * vecDot (f_step h j)
                (fun i => P.hVal k (P.yPastOf h k) i - m_step k (P.yPastOf h k) i) =
          ((∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
            pathWeight p j * (V_ω - v + γ * W / 8)) -
          2 * ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
            ∑ k ∈ Finset.univ.filter (· < j),
              pathGram p j k * vecDot (f_step h j) (fun i => P.yOf h k i - P.hVal k (P.yPastOf h k) i)) +
          -(2 * ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
            pathGram p j 0 * vecDot (f_step h j) β₀) +
          -(2 * ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
            ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val ∧ k < j),
              pathGram p j k * vecDot (f_step h j)
                (fun i => P.hVal k (P.yPastOf h k) i - m_step k (P.yPastOf h k) i)) := fun _ => by ring
      simp_rw [hrew, probExpect_add, probExpect_sub, probExpect_const, probExpect_smul]
      congr 3; congr 1
      unfold probExpect; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => ?_
      refine Finset.sum_congr rfl fun h _ => by ring
    rw [hRHS_split] at hE_pt
    have hneg_abs := neg_le_abs (∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
      ∑ k ∈ Finset.univ.filter (· < j),
        pathGram p j k * probExpect P.stepLaw (fun h =>
          vecDot (f_step h j) (fun i => P.yOf h k i - P.hVal k (P.yPastOf h k) i)))
    linarith
  -- PART 3 & PART 4
  obtain ⟨hγ2D_bound, hmBar_bound⟩ := c_part3_A_mBar hg hgr hγ0 hγ1 P b V_ω v W C_β hv_le hW_nn hCβ
    m_step V_step hV_ge hrow_noise htele
  have hhBar_bound := c_part3_hBar hg hgr hγ0 hγ1 P u_star hu_le b V_ω v W C_β hv_le hW_nn hCβ hsu
    m_step V_step hV_ge hβ_bound hγ2D_bound hmBar_bound
  exact ⟨hmBar_bound, hhBar_bound, c_part4_tail hg hgr hγ0 hγ1 hs_pos hB_r P u_star C_sg hu_star_pos hCsg hu_last hsubg⟩


/-- Canonical-coupling specialization of prop_feedback_rates_general_averaged at
    buildAdaptiveSignCoupling P.totalBits P.M_flat P.hM_flat P.muFlat P.hmuFlat. -/
theorem prop_feedback_rates_general_averaged_canonical
    {r g m B : ℕ} {γ : ℝ}
    (hg : 1 ≤ g) (hgr : g ≤ r) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (P : FeedbackProtocol r g m B γ)
    (ξ : Fin (g * rotStep r γ + 1) → ℝ) (u_star : ℝ)
    (hu_le : ∀ k, P.u k ≤ u_star)
    (hu_last : ∀ j : Fin (g * rotStep r γ + 1), 0 < j.val →
      (j.val - 1) / rotStep r γ = g - 1 → P.u j = u_star)
    (hξ_pos : ∀ k, 0 < ξ k) (hξ_le_u : ∀ k, ξ k ≤ P.u k)
    (hξ_mono : Monotone ξ)
    (hξ_step : ∀ k j, k < j → pathGram (rotp r g γ) j k ≠ 0 → ξ j ≤ 2 * ξ k)
    (b : Fin m → ℝ) (V_ω v W : ℝ)
    (hv_le : v ≤ V_ω) (hW_nn : 0 ≤ W)
    (C_noise C_β C_T C_hol C_sg Λ : ℝ)
    (hCnoise : 0 ≤ C_noise) (hCβ : 0 ≤ C_β) (hCT : 0 ≤ C_T) (hChol : 0 ≤ C_hol) (hCsg : 0 < C_sg)
    (hu_star_sq : u_star ^ 2 ≤ γ / (8192 * (1 + C_β) * (r : ℝ)))
    (hΛ_ge : feedbackGeneralLambda C_noise C_β C_T C_hol ≤ Λ)
    (hB : Λ * (rotStep r γ : ℝ) ≤ (B : ℝ))
    (m_step : ∀ j : Fin (g * rotStep r γ + 1), (Fin j.val → Fin m → ℝ) → Fin m → ℝ)
    (hm0 : ∀ y_past, m_step 0 y_past = b)
    (V_step : ∀ j : Fin (g * rotStep r γ + 1), (Fin j.val → Fin m → ℝ) → ℝ)
    (hV_ge : ∀ j : Fin (g * rotStep r γ + 1), 0 < j.val → ∀ y_past, v ≤ V_step j y_past)
    -- `eq:fresh-properties` (loss conservation `Δ_j ≤ γ(W + e_j)/8` and bias `E[‖β_j‖²] ≤ C_β u_j⁴ E_j`)
    (hΔ_bound : ∀ (j : Fin (g * rotStep r γ + 1)), 0 < j.val → ∀ (y_past : Fin j.val → Fin m → ℝ),
      let y_ext : Fin (g * rotStep r γ + 1) → Fin m → ℝ :=
        fun k i => if hk : k.val < j.val then y_past ⟨k.val, hk⟩ i else 0
      let cHat := pathPred (rotp r g γ) y_ext j
      let Δ_j := (V_step j y_past + ∑ i : Fin m, (m_step j y_past i - cHat i) ^ 2) -
        (V_ω + ∑ i : Fin m, (b i - cHat i) ^ 2)
      let e_j := V_step j y_past - v + vecNormSq (fun i => m_step j y_past i - b i)
      Δ_j ≤ γ * (W + e_j) / 8)
    (hβ_bound : ∀ (j : Fin (g * rotStep r γ + 1)), 0 < j.val →
      let E_j : ℝ := W + probExpect P.stepLaw (fun h =>
        V_step j (P.yPastOf h j) - v + vecNormSq (fun i => m_step j (P.yPastOf h j) i - b i))
      probExpect P.stepLaw (fun h =>
        vecNormSq (fun i => P.hVal j (P.yPastOf h j) i - m_step j (P.yPastOf h j) i)) ≤
        C_β * (P.u j) ^ 4 * E_j)
    -- `eq:noise-condition` for all `k ≥ 0`
    (hnoise_cond : ∀ (k : Fin (g * rotStep r γ + 1)),
      let E_k : ℝ := if k.val = 0 then W
        else W + probExpect P.stepLaw (fun h =>
          V_step k (P.yPastOf h k) - v + vecNormSq (fun i => m_step k (P.yPastOf h k) i - b i))
      ∃ d' : Fin (P.S_shot k.val) → ℝ,
        probExpect P.stepLaw (fun h =>
          let Q := P.shotLaw k (P.yPastOf h k)
          ∑ q : Fin (P.S_shot k.val), probExpect Q (fun y =>
            let μ := signFullMean Q q (fun r' => y r'.1)
            (μ - d' q) ^ 2 + μ ^ 2 / (P.N_cnt k.val (P.shotCoord k.val q) : ℝ))) ≤
          C_noise * (P.u k) ^ 2 * E_k)
    -- Offset cell mesh condition `∑_i N_{ki} / M_{ki}² ≤ u_k² W`
    (hmesh : ∀ (k : Fin (g * rotStep r γ + 1)),
      ∑ i : Fin m, (P.N_cnt k.val i : ℝ) / ((P.M_cell k.val i : ℝ) ^ 2) ≤ (P.u k) ^ 2 * W)
    -- Replay options (Option (i) or Option (ii) of `lem_feedback_noise`)
    {d_rep : Fin (g * rotStep r γ) → Type}
    [∀ j', Fintype (d_rep j')] [∀ j', DecidableEq (d_rep j')]
    (opts : ∀ j' : Fin (g * rotStep r γ),
      StepReplayOption (j'.val + 1) m (ξ ⟨j'.val + 1, by omega⟩) γ (d_rep j'))
    (hopt_mean : ∀ (j' : Fin (g * rotStep r γ)) (y_past : Fin (j'.val + 1) → Fin m → ℝ) (i : Fin m),
      (opts j').avgExpVal (r := r) (g := g) (γ := γ) ⟨j'.val + 1, by omega⟩
        (ξ ⟨j'.val + 1, by omega⟩) y_past ((opts j').driftOp i).mat =
        m_step ⟨j'.val + 1, by omega⟩ y_past i - b i)
    (hopt_sq : ∀ (j' : Fin (g * rotStep r γ)),
      let j : Fin (g * rotStep r γ + 1) := ⟨j'.val + 1, by omega⟩
      let E_j : ℝ := W + probExpect P.stepLaw (fun h =>
        V_step j (P.yPastOf h j) - v + vecNormSq (fun i => m_step j (P.yPastOf h j) i - b i))
      probExpect P.stepLaw (fun h =>
        ∑ i : Fin m, (opts j').avgExpVal (r := r) (g := g) (γ := γ) j (ξ j)
          (P.yPastOf h j) (((opts j').driftOp i).mat * ((opts j').driftOp i).mat)) ≤
        C_T * E_j)
    (hopt_hol : ∀ (j' : Fin (g * rotStep r γ)) (Stop : Type) (instFin : Fintype Stop)
      (q : @ProbDistribution Stop instFin)
      (τ : Stop → (Fin (j'.val + 1) → Fin m → ℝ) → MState (d_rep j'))
      (T_op : Fin m → HermitianMat (d_rep j') ℂ),
      opts j' = StepReplayOption.holevo Stop instFin q τ T_op →
      let asc := buildAdaptiveSignCoupling P.totalBits P.M_flat P.hM_flat P.muFlat P.hmuFlat
      let j : Fin (g * rotStep r γ + 1) := ⟨j'.val + 1, by omega⟩
      let E_j : ℝ := W + probExpect P.stepLaw (fun h =>
        V_step j (P.yPastOf h j) - v + vecNormSq (fun i => m_step j (P.yPastOf h j) i - b i))
      let _ := asc.instFin
      let _ := instFin
      ∑ ω : asc.Ω_pub, (asc.pub ω : ℝ) *
        ∑ t : Stop, (q t : ℝ) * WUP.InfoGain.holevoInfo (uniformSigns P.totalBits)
          (fun sv => τ t (P.coupledYPast asc ω sv j)) ≤
        C_hol * (ξ j) ^ 2 * E_j)
    (hsubg : ∀ (j : Fin (g * rotStep r γ + 1)), 0 < j.val →
      (j.val - 1) / rotStep r γ = g - 1 →
      ∀ (y_past : Fin j.val → Fin m → ℝ) (i : Fin m) (t : ℝ),
        let Q := P.shotLaw j y_past
        let μ := probExpect Q (fun y => P.shotSignSum j.val y i)
        probExpect Q (fun y => Real.exp (t * (P.shotSignSum j.val y i - μ))) ≤
          Real.exp (C_sg * t ^ 2)) :
    let s := rotStep r γ
    let T := g * s
    let mBar : DepPrefix P.StepOut (T + 1) → Fin m → ℝ := fun h i =>
      ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
        P.piWeight j * m_step j (P.yPastOf h j) i
    let β₀ : Fin m → ℝ := fun i => P.hVal 0 (fun j => Fin.elim0 j) i - b i
    probExpect P.stepLaw (fun h => vecNormSq (fun i => mBar h i - b i)) ≤
      9 * ((g : ℝ) / (r : ℝ)) * (V_ω - v + γ * W) + 32 * vecNormSq β₀ ∧
    probExpect P.stepLaw (fun h => vecNormSq (fun i => P.hBar h i - b i)) ≤
      20 * ((g : ℝ) / (r : ℝ)) * (V_ω - v + γ * W) + 68 * vecNormSq β₀ ∧
    (∀ (i : Fin m) {θ : ℝ}, 0 ≤ θ →
      probEvent P.stepLaw (fun h => θ ≤ |P.hHat u_star h i - P.hBar h i|) ≤
        2 * Real.exp (-(B : ℝ) * (s : ℝ) * u_star ^ 2 * θ ^ 2 / (4 * C_sg))) :=
  prop_feedback_rates_general_averaged hg hgr hγ0 hγ1 P ξ u_star hu_le hu_last
    hξ_pos hξ_le_u hξ_mono hξ_step b V_ω v W hv_le hW_nn
    C_noise C_β C_T C_hol C_sg Λ hCnoise hCβ hCT hChol hCsg hu_star_sq hΛ_ge hB
    m_step hm0 V_step hV_ge hΔ_bound hβ_bound hnoise_cond hmesh opts hopt_mean hopt_sq
    (buildAdaptiveSignCoupling P.totalBits P.M_flat P.hM_flat P.muFlat P.hmuFlat) hopt_hol hsubg

/-- Recovery of the uniform-in-encoder specialization from prop_feedback_rates_general_averaged. -/
theorem prop_feedback_rates_general_from_uniform
    {r g m B : ℕ} {γ : ℝ}
    (hg : 1 ≤ g) (hgr : g ≤ r) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (P : FeedbackProtocol r g m B γ)
    (ξ : Fin (g * rotStep r γ + 1) → ℝ) (u_star : ℝ)
    (hu_le : ∀ k, P.u k ≤ u_star)
    (hu_last : ∀ j : Fin (g * rotStep r γ + 1), 0 < j.val →
      (j.val - 1) / rotStep r γ = g - 1 → P.u j = u_star)
    (hξ_pos : ∀ k, 0 < ξ k) (hξ_le_u : ∀ k, ξ k ≤ P.u k)
    (hξ_mono : Monotone ξ)
    (hξ_step : ∀ k j, k < j → pathGram (rotp r g γ) j k ≠ 0 → ξ j ≤ 2 * ξ k)
    (b : Fin m → ℝ) (V_ω v W : ℝ)
    (hv_le : v ≤ V_ω) (hW_nn : 0 ≤ W)
    (C_noise C_β C_T C_hol C_sg Λ : ℝ)
    (hCnoise : 0 ≤ C_noise) (hCβ : 0 ≤ C_β) (hCT : 0 ≤ C_T) (hChol : 0 ≤ C_hol) (hCsg : 0 < C_sg)
    (hu_star_sq : u_star ^ 2 ≤ γ / (8192 * (1 + C_β) * (r : ℝ)))
    (hΛ_ge : feedbackGeneralLambda C_noise C_β C_T C_hol ≤ Λ)
    (hB : Λ * (rotStep r γ : ℝ) ≤ (B : ℝ))
    (m_step : ∀ j : Fin (g * rotStep r γ + 1), (Fin j.val → Fin m → ℝ) → Fin m → ℝ)
    (hm0 : ∀ y_past, m_step 0 y_past = b)
    (V_step : ∀ j : Fin (g * rotStep r γ + 1), (Fin j.val → Fin m → ℝ) → ℝ)
    (hV_ge : ∀ j : Fin (g * rotStep r γ + 1), 0 < j.val → ∀ y_past, v ≤ V_step j y_past)
    -- `eq:fresh-properties` (loss conservation `Δ_j ≤ γ(W + e_j)/8` and bias `E[‖β_j‖²] ≤ C_β u_j⁴ E_j`)
    (hΔ_bound : ∀ (j : Fin (g * rotStep r γ + 1)), 0 < j.val → ∀ (y_past : Fin j.val → Fin m → ℝ),
      let y_ext : Fin (g * rotStep r γ + 1) → Fin m → ℝ :=
        fun k i => if hk : k.val < j.val then y_past ⟨k.val, hk⟩ i else 0
      let cHat := pathPred (rotp r g γ) y_ext j
      let Δ_j := (V_step j y_past + ∑ i : Fin m, (m_step j y_past i - cHat i) ^ 2) -
        (V_ω + ∑ i : Fin m, (b i - cHat i) ^ 2)
      let e_j := V_step j y_past - v + vecNormSq (fun i => m_step j y_past i - b i)
      Δ_j ≤ γ * (W + e_j) / 8)
    (hβ_bound : ∀ (j : Fin (g * rotStep r γ + 1)), 0 < j.val →
      let E_j : ℝ := W + probExpect P.stepLaw (fun h =>
        V_step j (P.yPastOf h j) - v + vecNormSq (fun i => m_step j (P.yPastOf h j) i - b i))
      probExpect P.stepLaw (fun h =>
        vecNormSq (fun i => P.hVal j (P.yPastOf h j) i - m_step j (P.yPastOf h j) i)) ≤
        C_β * (P.u j) ^ 4 * E_j)
    -- `eq:noise-condition` for all `k ≥ 0`
    (hnoise_cond : ∀ (k : Fin (g * rotStep r γ + 1)),
      let E_k : ℝ := if k.val = 0 then W
        else W + probExpect P.stepLaw (fun h =>
          V_step k (P.yPastOf h k) - v + vecNormSq (fun i => m_step k (P.yPastOf h k) i - b i))
      ∃ d' : Fin (P.S_shot k.val) → ℝ,
        probExpect P.stepLaw (fun h =>
          let Q := P.shotLaw k (P.yPastOf h k)
          ∑ q : Fin (P.S_shot k.val), probExpect Q (fun y =>
            let μ := signFullMean Q q (fun r' => y r'.1)
            (μ - d' q) ^ 2 + μ ^ 2 / (P.N_cnt k.val (P.shotCoord k.val q) : ℝ))) ≤
          C_noise * (P.u k) ^ 2 * E_k)
    -- Offset cell mesh condition `∑_i N_{ki} / M_{ki}² ≤ u_k² W`
    (hmesh : ∀ (k : Fin (g * rotStep r γ + 1)),
      ∑ i : Fin m, (P.N_cnt k.val i : ℝ) / ((P.M_cell k.val i : ℝ) ^ 2) ≤ (P.u k) ^ 2 * W)
    -- Replay options (Option (i) or Option (ii) of `lem_feedback_noise`)
    {d_rep : Fin (g * rotStep r γ) → Type}
    [∀ j', Fintype (d_rep j')] [∀ j', DecidableEq (d_rep j')]
    (opts : ∀ j' : Fin (g * rotStep r γ),
      StepReplayOption (j'.val + 1) m (ξ ⟨j'.val + 1, by omega⟩) γ (d_rep j'))
    (hopt_mean : ∀ (j' : Fin (g * rotStep r γ)) (y_past : Fin (j'.val + 1) → Fin m → ℝ) (i : Fin m),
      (opts j').avgExpVal (r := r) (g := g) (γ := γ) ⟨j'.val + 1, by omega⟩
        (ξ ⟨j'.val + 1, by omega⟩) y_past ((opts j').driftOp i).mat =
        m_step ⟨j'.val + 1, by omega⟩ y_past i - b i)
    (hopt_sq : ∀ (j' : Fin (g * rotStep r γ)),
      let j : Fin (g * rotStep r γ + 1) := ⟨j'.val + 1, by omega⟩
      let E_j : ℝ := W + probExpect P.stepLaw (fun h =>
        V_step j (P.yPastOf h j) - v + vecNormSq (fun i => m_step j (P.yPastOf h j) i - b i))
      probExpect P.stepLaw (fun h =>
        ∑ i : Fin m, (opts j').avgExpVal (r := r) (g := g) (γ := γ) j (ξ j)
          (P.yPastOf h j) (((opts j').driftOp i).mat * ((opts j').driftOp i).mat)) ≤
        C_T * E_j)
    (hopt_hol : ∀ (j' : Fin (g * rotStep r γ)) (Stop : Type) (instFin : Fintype Stop)
      (q : @ProbDistribution Stop instFin)
      (τ : Stop → (Fin (j'.val + 1) → Fin m → ℝ) → MState (d_rep j'))
      (T_op : Fin m → HermitianMat (d_rep j') ℂ),
      opts j' = StepReplayOption.holevo Stop instFin q τ T_op →
      ∀ (enc : SignVec P.totalBits → Fin (j'.val + 1) → Fin m → ℝ),
        letI := instFin
        ∑ t : Stop, (q t : ℝ) * WUP.InfoGain.holevoInfo (uniformSigns P.totalBits) (fun s => τ t (enc s)) ≤
          C_hol * (ξ ⟨j'.val + 1, by omega⟩) ^ 2 * W)
    (hsubg : ∀ (j : Fin (g * rotStep r γ + 1)), 0 < j.val →
      (j.val - 1) / rotStep r γ = g - 1 →
      ∀ (y_past : Fin j.val → Fin m → ℝ) (i : Fin m) (t : ℝ),
        let Q := P.shotLaw j y_past
        let μ := probExpect Q (fun y => P.shotSignSum j.val y i)
        probExpect Q (fun y => Real.exp (t * (P.shotSignSum j.val y i - μ))) ≤
          Real.exp (C_sg * t ^ 2)) :
    let s := rotStep r γ
    let T := g * s
    let mBar : DepPrefix P.StepOut (T + 1) → Fin m → ℝ := fun h i =>
      ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
        P.piWeight j * m_step j (P.yPastOf h j) i
    let β₀ : Fin m → ℝ := fun i => P.hVal 0 (fun j => Fin.elim0 j) i - b i
    probExpect P.stepLaw (fun h => vecNormSq (fun i => mBar h i - b i)) ≤
      9 * ((g : ℝ) / (r : ℝ)) * (V_ω - v + γ * W) + 32 * vecNormSq β₀ ∧
    probExpect P.stepLaw (fun h => vecNormSq (fun i => P.hBar h i - b i)) ≤
      20 * ((g : ℝ) / (r : ℝ)) * (V_ω - v + γ * W) + 68 * vecNormSq β₀ ∧
    (∀ (i : Fin m) {θ : ℝ}, 0 ≤ θ →
      probEvent P.stepLaw (fun h => θ ≤ |P.hHat u_star h i - P.hBar h i|) ≤
        2 * Real.exp (-(B : ℝ) * (s : ℝ) * u_star ^ 2 * θ ^ 2 / (4 * C_sg))) := by
  refine prop_feedback_rates_general_averaged_canonical hg hgr hγ0 hγ1 P ξ u_star hu_le hu_last
    hξ_pos hξ_le_u hξ_mono hξ_step b V_ω v W hv_le hW_nn
    C_noise C_β C_T C_hol C_sg Λ hCnoise hCβ hCT hChol hCsg hu_star_sq hΛ_ge hB
    m_step hm0 V_step hV_ge hΔ_bound hβ_bound hnoise_cond hmesh opts hopt_mean hopt_sq ?_ hsubg
  intro j' Stop instFin q τ T_op hopt_j
  let asc := buildAdaptiveSignCoupling P.totalBits P.M_flat P.hM_flat P.muFlat P.hmuFlat
  let _ := asc.instFin
  let _ := instFin
  let j : Fin (g * rotStep r γ + 1) := ⟨j'.val + 1, by omega⟩
  let E_j : ℝ := W + probExpect P.stepLaw (fun h =>
    V_step j (P.yPastOf h j) - v + vecNormSq (fun i => m_step j (P.yPastOf h j) i - b i))
  have hW_le : W ≤ E_j := by
    have he_nn : ∀ h, 0 ≤ V_step j (P.yPastOf h j) - v + vecNormSq (fun i => m_step j (P.yPastOf h j) i - b i) :=
      fun h => add_nonneg (sub_nonneg.mpr (hV_ge j (Nat.succ_pos _) _)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    linarith [probExpect_nonneg P.stepLaw he_nn]
  calc ∑ ω : asc.Ω_pub, (asc.pub ω : ℝ) *
        ∑ t : Stop, (q t : ℝ) * WUP.InfoGain.holevoInfo (uniformSigns P.totalBits)
          (fun sv => τ t (P.coupledYPast asc ω sv j))
      ≤ ∑ ω : asc.Ω_pub, (asc.pub ω : ℝ) * (C_hol * (ξ j) ^ 2 * E_j) :=
        Finset.sum_le_sum fun ω _ =>
          mul_le_mul_of_nonneg_left
            ((hopt_hol j' Stop instFin q τ T_op hopt_j (fun sv => P.coupledYPast asc ω sv j)).trans
              (mul_le_mul_of_nonneg_left hW_le (by positivity)))
            (prob_nonneg asc.pub ω)
    _ = (∑ ω : asc.Ω_pub, (asc.pub ω : ℝ)) * (C_hol * (ξ j) ^ 2 * E_j) := (Finset.sum_mul ..).symm
    _ = C_hol * (ξ j) ^ 2 * E_j := by
        have h1 : ∑ ω : asc.Ω_pub, (asc.pub ω : ℝ) = 1 := by exact_mod_cast asc.pub.normalized
        rw [h1, one_mul]

end FeedbackRatesGeneralAveraged

end WUP.FeedbackInfo
