import WUP.GeneralTomography.StructuralSpaceWeightTV

namespace WUP.GeneralTomography.FeedbackWords
open WUP.Foundations WUP.FeedbackInfo WUP.BlockEncoding
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

noncomputable section

def dynamicPrec (v : ℕ) (ξ : ℝ) := Nat.clog 2 ⌈(v:ℝ)^3 * (4/ξ)⌉₊

open WUP.WeakMeasurement
open scoped Matrix.Norms.L2Operator
lemma coeff_ham_error {M k : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    {wa w : Fin M → ℝ} {δ : ℝ} (hw : ∀ i, |wa i - w i| ≤ δ)
    (lama lam : ℝ) (hl : |lama-lam| ≤ δ) (b : Fin M → Fin (4*k)) (g : QubitVec M)
    (Q : Fin M → HermitianMat d ℂ) (hQ : ∀ i, ‖(Q i).mat‖ ≤ 1) :
    ‖(hashedSlotShiftedHam wa lama b g Q).mat - (hashedSlotShiftedHam w lam b g Q).mat‖ ≤
      (M:ℝ)*δ := by
  let v := fun i => wa i - w i
  let Z : Fin M → HermitianMat d ℂ := fun _ => 0
  have he : (hashedSlotShiftedHam wa lama b g Q).mat - (hashedSlotShiftedHam w lam b g Q).mat =
      (hashedSlotShiftedHam v (lama-lam) b g Q).mat - (hashedSlotShiftedHam v (lama-lam) b g Z).mat := by
    change (∑ i : Fin M, _) - (∑ i : Fin M, _) = (∑ i : Fin M, _) - (∑ i : Fin M, _)
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hz : (Z i).mat = 0 := rfl
    ext x y
    simp only [v, hz, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
      Matrix.zero_apply, smul_eq_mul, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_mul]
    split_ifs <;> ring
  rw [he]
  have hz (i) : (Z i).mat = 0 := rfl
  refine (hashedSlotShiftedHam_sub_norm_le v (lama-lam) b g Q Z
    (fun i => by rw [hz i, sub_zero]; exact hQ i)).trans ?_
  rw [mul_one]
  calc
    _ ≤ ∑ _i : Fin M, δ := by
      refine Finset.sum_le_sum fun i _ => ?_
      unfold v
      linarith only [hw i, hl]
    _ = _ := by simp

private lemma dynamic_clean_sub {W X Y : Type} [Fintype W] [DecidableEq W] [Zero W]
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (A B : Matrix X X ℂ) (χ : EuclideanSpace ℂ (X × Y)) (hχ : ‖χ‖ = 1) :
    ‖embedClean (w:=W) (Matrix.toEuclideanCLM (𝕜:=ℂ) (liftRef A) χ) -
      embedClean (w:=W) (Matrix.toEuclideanCLM (𝕜:=ℂ) (liftRef B) χ)‖ ≤ ‖A-B‖ := by
  have he (x y : EuclideanSpace ℂ (X × Y)) :
      embedClean (w:=W) x - embedClean (w:=W) y = embedClean (w:=W) (x-y) := by
    ext ⟨u,z⟩
    simp [embedClean]
    split_ifs <;> simp
  have hl : liftRef (ref:=Y) A - liftRef (ref:=Y) B = liftRef (ref:=Y) (A-B) := by
    ext ⟨i,j⟩ ⟨k,l⟩
    simp [liftRef]
    split_ifs <;> simp
  rw [he, embedClean_norm, ← sub_apply, ← map_sub, hl]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [Matrix.l2_opNorm_toEuclideanCLM, hχ, mul_one]
  exact liftRef_opNorm_le _

theorem seqReset_with_rounded_coeffs {M k L : ℕ} {W d : Type}
    [Fintype W] [DecidableEq W] [Zero W] [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ)
    (wa w : Fin M → ℝ) {δ : ℝ} (hw : ∀ i, |wa i - w i| ≤ δ) (lama lam c_glob : ℝ) (hl : |lama-lam| ≤ δ) (hk : 1 ≤ k) (p_coin : ℕ)
    (QEQ_ideal QEQ_approx : Fin M → HermitianMat d ℂ)
    (hH_ideal : ∀ (b : Fin M → Fin (4 * k)) (g : QubitVec M),
      hashedSlotHam F R lam b g = hashedSlotShiftedHam w lam b g QEQ_ideal + c_glob • 1)
    {ε_QEQ ξ_slot : ℝ}
    (hQ : ∀ i, ‖(QEQ_approx i).mat‖ ≤ 1)
    (hQEQ_err : ∀ i, ‖(QEQ_approx i).mat - (QEQ_ideal i).mat‖ ≤ ε_QEQ)
    (V_slot : (Fin M → Fin (4 * k)) → QubitVec M →
      Matrix (W × (QubitVec (4 * k) × d)) (W × (QubitVec (4 * k) × d)) ℂ)
    (hV_slot : ∀ b g, V_slot b g ∈ Matrix.unitaryGroup (W × (QubitVec (4 * k) × d)) ℂ)
    (hsim_approx : ∀ (b : Fin M → Fin (4 * k)) (g : QubitVec M)
      {ref : Type} [Fintype ref] [DecidableEq ref]
      (χ : EuclideanSpace ℂ ((QubitVec (4 * k) × d) × ref)), ‖χ‖ = 1 →
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (liftWorkRef (ref := ref) (V_slot b g)) (embedClean χ) -
        embedClean (Matrix.toEuclideanCLM (𝕜 := ℂ)
          (liftRef (ref := ref) (unitaryEvol (hashedSlotShiftedHam wa lama b g QEQ_approx) 1)) χ)‖ ≤ ξ_slot)
    (ω : MState d) :
    tvDist (seqResetMultiSlotDist (L := L) hk p_coin V_slot hV_slot ω)
           ((multiSlotPOVM F R lam hk L).measure ω) ≤
      (L : ℝ) * (ξ_slot + (M:ℝ)*δ + (∑ i : Fin M, (|w i| + |lam|) / 2) * ε_QEQ) +
        2 * (M : ℝ) * (L : ℝ) * (2 : ℝ) ^ (-(p_coin : ℝ)) := by
  refine seqResetMultiSlotDist_approx_tvDist_le F R w lam c_glob hk p_coin
    QEQ_ideal QEQ_approx hH_ideal hQEQ_err V_slot hV_slot ?_ ω
  intro b g ref _ _ χ hχ
  have hd := duhamel_unitary_bound (hashedSlotShiftedHam wa lama b g QEQ_approx)
    (hashedSlotShiftedHam w lam b g QEQ_approx) 1
  rw [abs_of_pos zero_lt_one, one_mul] at hd
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (hsim_approx b g χ hχ) ((dynamic_clean_sub _ _ χ hχ).trans
      (hd.trans (coeff_ham_error hw lama lam hl b g QEQ_approx hQ))))
lemma hashedAlphaSlot_margin {n K M q X : ℕ} {W : ℝ}
    (hM : 1 ≤ M) (hq : 2 ≤ q) (hX : 2 ^ 12 * M ^ 3 ≤ X)
    (k : Fin ((mkHashedParams n K M q X W).g * (mkHashedParams n K M q X W).s + 1))
    (yp : Fin k.val → Fin M → ℝ)
    (hyp : ∀ j i, |yp j i| ≤ (2 : ℝ) ^ (50 : ℕ) * (M : ℝ) * (q : ℝ) * (X : ℝ) ^ 3) :
    let hp := mkHashedParams n K M q X W
    let uk := hashedStepU n K M q X W k
    let Lk := hashedStepSlots n K M q X W k.val
    let lam : ℝ := 2 * uk / Real.sqrt (Lk : ℝ)
    let y_ext : Fin (hp.g * hp.s + 1) → Fin M → ℝ :=
      fun j i => if hj : j.val < k.val then yp ⟨j.val, hj⟩ i else 0
    let cHat : Fin M → ℝ := WUP.InfoGain.pathPred (WUP.InfoGain.rotp hp.r hp.g (1 / 2)) y_ext k
    let w : Fin M → ℝ := fun i => if k.val = 0 then 0 else 64 * uk ^ 2 * (cHat i - 1 / 4)
    (1 / 2 : ℝ) * ∑ i : Fin M, (|w i| + lam + 2) ≤
      (2 : ℝ) ^ (87 : ℕ) * (M : ℝ) ^ 2 * (q : ℝ) ^ 2 * (X : ℝ) ^ 4 := by
  intro hp uk Lk lam y_ext cHat w
  have hX2 : 2 ≤ X := by have : 1 ≤ M ^ 3 := Nat.one_le_pow 3 M (by omega); omega
  have hg1 : 1 ≤ hp.g := Nat.clog_pos one_lt_two (by nlinarith)
  have hgr : hp.g ≤ hp.r := by dsimp only [hp, mkHashedParams]; exact Nat.le_mul_of_pos_left _ (by positivity)
  have hr1 : 1 ≤ hp.r := le_trans hg1 hgr
  have hs_le : (hp.s : ℝ) ≤ 1024 * (hp.r : ℝ) := by
    have h1 := (WUP.InfoGain.rotStep_bounds hr1 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)).2.2
    change (hp.s : ℝ) ≤ 512 * ((hp.r : ℝ) / (1 / 2)) at h1; linarith
  have h2s_le : 2 * (hp.s : ℝ) ≤ (2 : ℝ) ^ (37 : ℕ) * (q : ℝ) * (X : ℝ) := by
    have hr_eq : (hp.r : ℝ) = 18 * (2 : ℝ) ^ (20 : ℕ) * (q : ℝ) * (hp.g : ℝ) := by
      dsimp only [hp, mkHashedParams]; push_cast; ring
    have hg_le : (hp.g : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast clog_two_sq_le_two_mul X
    calc 2 * (hp.s : ℝ) ≤ 2 * (1024 * (hp.r : ℝ)) := by linarith
      _ = 2048 * 18 * (2 : ℝ) ^ (20 : ℕ) * (q : ℝ) * (hp.g : ℝ) := by rw [hr_eq]; ring
      _ ≤ 2048 * 18 * (2 : ℝ) ^ (20 : ℕ) * (q : ℝ) * (2 * (X : ℝ)) := by gcongr
      _ = (4096 * 18 * (2 : ℝ) ^ (20 : ℕ)) * (q : ℝ) * (X : ℝ) := by ring
      _ ≤ (2 : ℝ) ^ (37 : ℕ) * (q : ℝ) * (X : ℝ) := by
          have hc : 4096 * 18 * (2 : ℝ) ^ (20 : ℕ) ≤ (2 : ℝ) ^ (37 : ℕ) := by norm_num
          gcongr
  have hu_le : uk ≤ 1 / 32 := by
    have h1 := hashedStepU_le_uStar (n := n) (K := K) (W := W) hM hq hX k.val
    have hnat : hashedStepU_nat n K M q X W k.val = uk := by
      unfold hashedStepU_nat; simp only [k.isLt, ↓reduceDIte]; rfl
    rw [hnat] at h1; exact h1.1.trans h1.2
  have hu_nn : 0 ≤ uk := by
    unfold uk hashedStepU; split_ifs <;> unfold hashedUStar <;> positivity
  have hlam_le : lam ≤ 1 := by
    dsimp only [lam]
    have hLk1 : (1 : ℝ) ≤ Real.sqrt (Lk : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hashedStepSlots_pos n K M q X W k.val)
    calc 2 * uk / Real.sqrt (Lk : ℝ) ≤ 2 * uk := div_le_self (by positivity) hLk1
      _ ≤ 1 := by linarith
  have hw_le : ∀ i : Fin M, |w i| + lam + 2 ≤ (2 : ℝ) ^ (88 : ℕ) * (M : ℝ) * (q : ℝ) ^ 2 * (X : ℝ) ^ 4 := by
    intro i
    dsimp only [w]
    by_cases hk0 : k.val = 0
    · simp only [hk0, ↓reduceIte, abs_zero, zero_add]
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
      have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
      have h1 : (1 : ℝ) ≤ (M : ℝ) * (q : ℝ) ^ 2 * (X : ℝ) ^ 4 := by
        have hq2 : (1 : ℝ) ≤ (q : ℝ) ^ 2 := one_le_pow₀ hq1
        have hX4 : (1 : ℝ) ≤ (X : ℝ) ^ 4 := one_le_pow₀ hX1
        nlinarith [mul_le_mul hq2 hX4 zero_le_one (by positivity)]
      calc lam + 2 ≤ 3 := by linarith
        _ ≤ (2 : ℝ) ^ (88 : ℕ) * ((M : ℝ) * (q : ℝ) ^ 2 * (X : ℝ) ^ 4) := by
            have : (3 : ℝ) ≤ (2 : ℝ) ^ (88 : ℕ) := by norm_num
            nlinarith
        _ = _ := by ring
    · simp only [hk0, ↓reduceIte]
      have hsched := WUP.InfoGain.circular_rotation_schedule hp.r hp.g (1 / 2) hg1 hgr (by norm_num) (by norm_num)
      have hl1 : ∑ j ∈ Finset.univ.filter (· < k), |WUP.InfoGain.pathCoeff (WUP.InfoGain.rotp hp.r hp.g (1 / 2)) k j| ≤
          2 * (hp.s : ℝ) := (hsched.2.1 k (Nat.pos_of_ne_zero hk0)).2.2.2.2.2.2.2.2
      have hcHat_le : |cHat i| ≤ (2 : ℝ) ^ (87 : ℕ) * (M : ℝ) * (q : ℝ) ^ 2 * (X : ℝ) ^ 4 := by
        unfold cHat WUP.InfoGain.pathPred
        calc |∑ j ∈ Finset.univ.filter (· < k), _|
            ≤ ∑ j ∈ Finset.univ.filter (· < k),
                |WUP.InfoGain.pathCoeff (WUP.InfoGain.rotp hp.r hp.g (1 / 2)) k j| * |y_ext j i| := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun j _ => abs_mul _ _)
          _ ≤ ∑ j ∈ Finset.univ.filter (· < k),
                |WUP.InfoGain.pathCoeff (WUP.InfoGain.rotp hp.r hp.g (1 / 2)) k j| *
                  ((2 : ℝ) ^ (50 : ℕ) * (M : ℝ) * (q : ℝ) * (X : ℝ) ^ 3) := by
              refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              have hlt : j.val < k.val := (Finset.mem_filter.mp hj).2
              dsimp only [y_ext]; simp only [hlt, ↓reduceDIte]; exact hyp ⟨j.val, hlt⟩ i
          _ = (∑ j ∈ Finset.univ.filter (· < k),
                |WUP.InfoGain.pathCoeff (WUP.InfoGain.rotp hp.r hp.g (1 / 2)) k j|) *
              ((2 : ℝ) ^ (50 : ℕ) * (M : ℝ) * (q : ℝ) * (X : ℝ) ^ 3) := (Finset.sum_mul _ _ _).symm
          _ ≤ (2 * (hp.s : ℝ)) * ((2 : ℝ) ^ (50 : ℕ) * (M : ℝ) * (q : ℝ) * (X : ℝ) ^ 3) :=
              mul_le_mul_of_nonneg_right hl1 (by positivity)
          _ ≤ ((2 : ℝ) ^ (37 : ℕ) * (q : ℝ) * (X : ℝ)) * ((2 : ℝ) ^ (50 : ℕ) * (M : ℝ) * (q : ℝ) * (X : ℝ) ^ 3) :=
              mul_le_mul_of_nonneg_right h2s_le (by positivity)
          _ = (2 : ℝ) ^ (87 : ℕ) * (M : ℝ) * (q : ℝ) ^ 2 * (X : ℝ) ^ 4 := by ring
      have h64u2 : 64 * uk ^ 2 ≤ 1 := by nlinarith
      have hwi : |64 * uk ^ 2 * (cHat i - 1 / 4)| ≤ |cHat i| + 1 / 4 := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        have htri : |cHat i - 1 / 4| ≤ |cHat i| + 1 / 4 := by
          have := abs_sub (cHat i) (1 / 4); rwa [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at this
        have hnn : 0 ≤ |cHat i - 1 / 4| := abs_nonneg _
        nlinarith
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
      have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
      have h1 : (1 : ℝ) ≤ (M : ℝ) * (q : ℝ) ^ 2 * (X : ℝ) ^ 4 := by
        have hq2 : (1 : ℝ) ≤ (q : ℝ) ^ 2 := one_le_pow₀ hq1
        have hX4 : (1 : ℝ) ≤ (X : ℝ) ^ 4 := one_le_pow₀ hX1
        nlinarith [mul_le_mul hq2 hX4 zero_le_one (by positivity)]
      have hpow87 : (2 : ℝ) ^ (87 : ℕ) * (M : ℝ) * (q : ℝ) ^ 2 * (X : ℝ) ^ 4 + 4 ≤
          (2 : ℝ) ^ (88 : ℕ) * (M : ℝ) * (q : ℝ) ^ 2 * (X : ℝ) ^ 4 := by
        have : (4 : ℝ) ≤ (2 : ℝ) ^ (87 : ℕ) := by norm_num
        nlinarith
      linarith
  calc (1 / 2 : ℝ) * ∑ i : Fin M, (|w i| + lam + 2)
      ≤ (1 / 2 : ℝ) * ∑ _i : Fin M, ((2 : ℝ) ^ (88 : ℕ) * (M : ℝ) * (q : ℝ) ^ 2 * (X : ℝ) ^ 4) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hw_le i) (by norm_num)
    _ = (1 / 2 : ℝ) * ((M : ℝ) * ((2 : ℝ) ^ (88 : ℕ) * (M : ℝ) * (q : ℝ) ^ 2 * (X : ℝ) ^ 4)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = (2 : ℝ) ^ (87 : ℕ) * (M : ℝ) ^ 2 * (q : ℝ) ^ 2 * (X : ℝ) ^ 4 := by ring

private lemma slotAdd {R a b : ℝ} {i j : ℕ} (hR : 2 ≤ R) (ha : a ≤ R^i) (hb : b ≤ R^j) :
    a + b ≤ R^(max i j + 1) := by
  have h1 : 1 ≤ R := by linarith
  rw [pow_succ]
  have hx := ha.trans (pow_le_pow_right₀ h1 (le_max_left i j))
  have hy := hb.trans (pow_le_pow_right₀ h1 (le_max_right i j))
  nlinarith [show 0 ≤ R ^ max i j by positivity]

private lemma slotMul {R a b : ℝ} {i j : ℕ} (hR : 2 ≤ R) (hb0 : 0 ≤ b)
    (ha : a ≤ R^i) (hb : b ≤ R^j) : a * b ≤ R^(i+j) := by
  rw [pow_add]
  exact mul_le_mul ha hb hb0 (by positivity)

private lemma slotBase {R a : ℝ} (ha : a ≤ R) : a ≤ R^(1:ℕ) := by simpa

private lemma slotFinish {R a : ℝ} {i j : ℕ} (hR : 2 ≤ R) (ha : a ≤ R^i) (hij : i ≤ j) :
    a ≤ R^j := ha.trans (pow_le_pow_right₀ (by linarith) hij)

local macro "costpoly" h:ident hb:ident : tactic =>
  `(tactic| (apply slotFinish $h
             · repeat' first
               | assumption
               | apply slotBase; assumption
               | apply slotMul $h; positivity
               | apply slotAdd $h
               | apply slotBase; linarith only [$hb]
             · omega))

theorem dynamic_size {M q X : ℕ} {ξ R : ℝ} (hξ : 0 < ξ)
    (hR : 1024 ≤ R) (hMR : (M:ℝ) ≤ R) (hqR : (q:ℝ) ≤ R) (hXR : (X:ℝ) ≤ R) (hξR : 2/ξ ≤ R) :
    let v := cap M q X
    let p := dynamicPrec v ξ
    (v:ℝ) ≤ R^200 ∧ (p:ℝ) ≤ R^603 ∧ (frac v p:ℝ) ≤ R^10000 ∧
    ((work v p + v*v*3*(width v+(frac v p+guard v)+1):ℕ):ℝ) ≤ R^10000 := by
  intro v p
  have h1 : 1 ≤ R := by linarith
  have h2 : 2 ≤ R := by linarith
  have hR0 : 0 < R := by linarith
  have hv : (v:ℝ) ≤ R^200 := by
    have hc : (2:ℝ)^185 * (q:ℝ)^2 * (X:ℝ)^3 ≤ R^190 := by
      calc
        _ ≤ R^185 * R^2 * R^3 := by gcongr
        _ = _ := by rw [← pow_add, ← pow_add]
    have hd : (2:ℝ)^56 * M ≤ R^190 := by
      calc
        _ ≤ R^56 * R^1 := by rw [pow_one]; gcongr
        _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ h1 (by norm_num)
    have he : (2:ℝ)^51 * M * q * (X:ℝ)^4 ≤ R^190 := by
      calc
        _ ≤ R^51 * R^1 * R^1 * R^4 := by rw [pow_one]; gcongr
        _ ≤ _ := by rw [← pow_add, ← pow_add, ← pow_add]; exact pow_le_pow_right₀ h1 (by norm_num)
    unfold v cap
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]
    costpoly h2 hR
  have hv3 : (v:ℝ)^3 ≤ R^600 := by
    rw [show (600:ℕ) = 200*3 by decide, pow_mul]
    gcongr
  have hp : (p:ℝ) ≤ R^603 := by
    have hclog (n : ℕ) : Nat.clog 2 n ≤ n := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
    refine (Nat.cast_le.mpr (hclog _)).trans ?_
    refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ (v:ℝ)^3 * (4/ξ))).le.trans ?_
    have hh : 4/ξ ≤ R^2 := by
      rw [show 4/ξ = 2*(2/ξ) by ring, sq]
      gcongr
    costpoly h2 hR
  have hw : (width v:ℝ) ≤ R^601 := by
    refine (Nat.cast_le.mpr (width_le v)).trans ?_
    push_cast
    costpoly h2 hR
  refine ⟨hv,hp,?_,?_⟩
  · unfold frac
    push_cast
    costpoly h2 hR
  refine (Nat.cast_le.mpr (work_bound v p (by unfold v cap; omega))).trans ?_
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_add, Nat.cast_pow, Nat.cast_one,
    Nat.cast_ofNat]
  have h6 : (1000000:ℝ) ≤ R^2 := by nlinarith
  have hz : (v:ℝ)^3 + p + 1 ≤ R^605 := by costpoly h2 hR
  calc
    _ ≤ R^2 * (R^605)^5 := by gcongr
    _ ≤ _ := by rw [← pow_mul, ← pow_add]; exact pow_le_pow_right₀ h1 (by norm_num)

theorem dynamic_bounds_of_online {n K M q X : ℕ} {ξ R : ℝ}
    (hM : 1 ≤ M) (hq : 2 ≤ q) (hX : 2^12*M^3 ≤ X) (jt : Fin X)
    (R' D' : Fin M → HermitianMat (Fin K → QubitVec n) ℂ) (hD : ∀ i, R' i ^ 2 ≤ D' i)
    (k : Fin ((mkHashedParams n K M q X ((M:ℝ)/((jt.val+1:ℕ):ℝ))).g *
      (mkHashedParams n K M q X ((M:ℝ)/((jt.val+1:ℕ):ℝ))).s + 1))
    (hξ : 0 < ξ) (_hξ1 : ξ < 1) (hR : 1024 ≤ R)
    (hMR : (M:ℝ) ≤ R) (hqR : (q:ℝ) ≤ R) (hXR : (X:ℝ) ≤ R) (hξR : 2/ξ ≤ R) :
    let W : ℝ := (M:ℝ) / ((jt.val+1:ℕ):ℝ)
    let S := hashedFeedbackSpec (W:=W) hM hq hX R' D' hD
    let v := cap M q X
    let prec := dynamicPrec v ξ
    let L := hashedStepSlots n K M q X W k.val
    let lam := 2 * S.u k / Real.sqrt (L:ℝ)
    ∀ a : Layout k.val M (BitWord (width v+(frac v prec+guard v)+1)),
    ∀ l : ℕ, l = ⌈lam * 2^frac v prec⌉₊ →
    (∀ h : DepPrefix S.StepOut k.val,
    let y := online k.val M v prec (fun j => S.B_nat j.val) (fun j => S.N_cnt j.val)
      a (tape S v h)
    y.steps ≤ work v prec ∧
    ∀ i, |(intWordToInt (y.val i):ℝ) / 2^frac v prec -
      weight S k (S.yPastOfPrefix k.isLt.le h) i| ≤ 1/2^prec) →
    ∀ h : DepPrefix S.StepOut k.val,
    let y := online k.val M v prec (fun j => S.B_nat j.val) (fun j => S.N_cnt j.val)
      a (tape S v h)
    let wa := fun i => (intWordToInt (y.val i):ℝ) / 2^frac v prec
    let lama := (l:ℝ)/2^frac v prec
    (y.steps:ℝ) ≤ R^10000 ∧
    (∀ i, |wa i - weight S k (S.yPastOfPrefix k.isLt.le h) i| ≤ 1 / 2^prec) ∧
    0 < l ∧ |lama - lam| ≤ 1/2^prec ∧
    (L:ℝ)*(M:ℝ)*(1/2^prec) ≤ (ξ/4)/(hashedBTotal n K M q X W:ℝ) ∧
    (1/2:ℝ) * ∑ i, (|wa i| + |lama|) ≤ 2^87 * (M:ℝ)^2 * (q:ℝ)^2 * (X:ℝ)^4 := by

  intro W S v prec L lam a l hlEq ha h y wa lama

  subst l
  let l := ⌈lam * 2^frac v prec⌉₊
  have hsize := (dynamic_size hξ hR hMR hqR hXR hξR).2.2.2
  have hw : ∀ i, |wa i - weight S k (S.yPastOfPrefix k.isLt.le h) i| ≤ 1 / 2^prec :=
    (ha h).2
  have hu := S.hu_pos k
  have hLpos : 0 < L := hashedStepSlots_pos n K M q X W k.val
  have hlam : 0 < lam := by unfold lam; positivity
  have hl : 0 < l := Nat.ceil_pos.mpr (by positivity)
  have hla : 0 < lama := by unfold lama; positivity
  have hd : |lama - lam| ≤ 1 / 2^prec := by
    have he : lam ≤ lama :=
      (le_div_iff₀ (by positivity : 0 < (2:ℝ)^frac v prec)).mpr (Nat.le_ceil _)
    rw [abs_of_nonneg (sub_nonneg.mpr he)]
    calc
      lama - lam ≤ 1 / (2:ℝ)^frac v prec := by
        rw [sub_le_iff_le_add]
        unfold lama
        apply (div_le_iff₀ (by positivity : 0 < (2:ℝ)^frac v prec)).mpr
        rw [add_mul, div_mul_cancel₀ _ (by positivity : (2:ℝ)^frac v prec ≠ 0)]
        exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ lam * 2^frac v prec)).le.trans_eq (by ring)
      _ ≤ _ := by
        apply one_div_le_one_div_of_le (by positivity)
        exact pow_le_pow_right₀ one_le_two (by unfold frac; omega)
  have hT := hashedTotalShots_bounds (n:=n) (K:=K) (W:=W) hM hq hX
  let T := hashedBTotal n K M q X W
  have hT0 : 0 < (T:ℝ) := by exact_mod_cast (show 1 ≤ T from hT.1)
  have hW0 : 0 ≤ W := by unfold W; positivity
  have hWM : W ≤ (M:ℝ) := div_le_self (Nat.cast_nonneg M) (by exact_mod_cast Nat.succ_pos _)
  refine ⟨?_, hw, hl, hd, ?_, ?_⟩
  · exact (Nat.cast_le.mpr (((ha h).1).trans (Nat.le_add_right _ _))).trans hsize
  · have hTcap : (T:ℝ) ≤ v := by
      have h1 : T ≤ 2^185*q^2*X^3 := by exact_mod_cast hT.2.2
      exact Nat.cast_le.mpr (h1.trans (by unfold v cap; omega))
    have hLcap : (L:ℝ) ≤ v := by
      have h1 : L ≤ 2^56*M := by exact_mod_cast hashedStepSlots_le (n:=n) (K:=K) hM hq hX hW0 hWM k.val
      exact Nat.cast_le.mpr (h1.trans (by unfold v cap; omega))
    have hMcap : (M:ℝ) ≤ v := Nat.cast_le.mpr (by unfold v cap; omega)
    have hpow : (v:ℝ)^3 * (4/ξ) ≤ 2^prec := by
      refine (Nat.le_ceil _).trans ?_
      exact_mod_cast (show ⌈(v:ℝ)^3 * (4/ξ)⌉₊ ≤ 2^prec from Nat.le_pow_clog (by norm_num) _)
    have hh : (L:ℝ)*M*T*(4/ξ) ≤ 2^prec := by
      refine le_trans ?_ hpow
      rw [pow_succ, sq]
      gcongr
    change _ ≤ ξ / 4 / (T:ℝ)
    field_simp at hh ⊢
    linarith only [hh]
  · let yp := S.yPastOfPrefix k.isLt.le h
    have hyp (j : Fin k.val) (i : Fin M) :
        |yp j i| ≤ (2:ℝ)^50 * M * q * (X:ℝ)^3 :=
      hashedStepReadout_abs_le hM hq hX hW0 hWM R' D' hD ⟨j.val,j.isLt.trans k.isLt⟩
        (depGet j.val j.isLt h) i
    have hα := hashedAlphaSlot_margin (n:=n) (K:=K) (W:=W) hM hq hX k yp hyp
    change (1/2:ℝ) * ∑ i, (|weight S k yp i| + lam + 2) ≤ _ at hα
    refine le_trans ?_ hα
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine Finset.sum_le_sum fun i _ => ?_
    rw [abs_of_pos hla]
    have he : 1 / (2:ℝ)^prec ≤ 1 := div_le_self zero_le_one (one_le_pow₀ one_le_two)
    have hu' : |wa i - weight S k yp i| ≤ 1 := (hw i).trans he
    have hwi := abs_sub_abs_le_abs_sub (wa i) (weight S k yp i)
    linarith only [hu', hwi, (abs_le.mp (hd.trans he)).2]

theorem dynamic_bounds {n K M q X : ℕ} {ξ R : ℝ}
    (hM : 1 ≤ M) (hq : 2 ≤ q) (hX : 2^12*M^3 ≤ X) (jt : Fin X)
    (R' D' : Fin M → HermitianMat (Fin K → QubitVec n) ℂ) (hD : ∀ i, R' i ^ 2 ≤ D' i)
    (k : Fin ((mkHashedParams n K M q X ((M:ℝ)/((jt.val+1:ℕ):ℝ))).g *
      (mkHashedParams n K M q X ((M:ℝ)/((jt.val+1:ℕ):ℝ))).s + 1))
    (hξ : 0 < ξ) (hξ1 : ξ < 1) (hR : 1024 ≤ R)
    (hMR : (M:ℝ) ≤ R) (hqR : (q:ℝ) ≤ R) (hXR : (X:ℝ) ≤ R) (hξR : 2/ξ ≤ R) :
    let W : ℝ := (M:ℝ) / ((jt.val+1:ℕ):ℝ)
    let S := hashedFeedbackSpec (W:=W) hM hq hX R' D' hD
    let v := cap M q X
    let prec := dynamicPrec v ξ
    let L := hashedStepSlots n K M q X W k.val
    let lam := 2 * S.u k / Real.sqrt (L:ℝ)
    ∃ a : Layout k.val M (BitWord (width v+(frac v prec+guard v)+1)),
    ∀ h : DepPrefix S.StepOut k.val,
    let y := online k.val M v prec (fun j => S.B_nat j.val) (fun j => S.N_cnt j.val)
      a (tape S v h)
    let wa := fun i => (intWordToInt (y.val i):ℝ) / 2^frac v prec
    let l := ⌈lam * 2^frac v prec⌉₊
    let lama := (l:ℝ)/2^frac v prec
    (y.steps:ℝ) ≤ R^10000 ∧
    (∀ i, |wa i - weight S k (S.yPastOfPrefix k.isLt.le h) i| ≤ 1 / 2^prec) ∧
    0 < l ∧ |lama - lam| ≤ 1/2^prec ∧
    (L:ℝ)*(M:ℝ)*(1/2^prec) ≤ (ξ/4)/(hashedBTotal n K M q X W:ℝ) ∧
    (1/2:ℝ) * ∑ i, (|wa i| + |lama|) ≤ 2^87 * (M:ℝ)^2 * (q:ℝ)^2 * (X:ℝ)^4 := by

  intro W S v prec L lam
  obtain ⟨a,ha⟩ := hashed_online hM hq hX jt R' D' hD k prec
  exact ⟨a, dynamic_bounds_of_online hM hq hX jt R' D' hD k hξ hξ1 hR hMR hqR hXR hξR
    a _ rfl ha⟩

end
end WUP.GeneralTomography.FeedbackWords
