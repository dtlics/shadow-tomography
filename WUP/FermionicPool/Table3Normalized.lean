import WUP.FermionicPool.Table3Argmax

/-! Uniform finite-precision reconstruction from estimates supplied in units of λ_H. -/
namespace WUP.FermionicPool
open WUP.Foundations BigOperators
noncomputable section
set_option maxHeartbeats 1600000

variable {n : ℕ} {isOcc : Fin n → Bool}

private lemma cardCandidates_le (n : ℕ) (isOcc : Fin n → Bool) :
    Fintype.card (ExcitationCandidate n isOcc) ≤ n*n + (n*n)*(n*n) := by
  classical
  rw [Fintype.card_congr ExcitationCandidate.equivSubtype, Fintype.card_sum]
  have h (α : Type) [Fintype α] (p : α → Prop) [Fintype (Subtype p)] :
      Fintype.card (Subtype p) ≤ Fintype.card α :=
    Fintype.card_le_of_injective _ Subtype.val_injective
  refine Nat.add_le_add ((h _ _).trans ?_) ((h _ _).trans ?_) <;>
    simp only [Fintype.card_prod, Fintype.card_fin, le_refl]

def normBits (L : ℝ) := Nat.clog 2 ⌈8*L⌉₊
def normWidth (C : ℕ) (L : ℝ) := normBits L + 8 + 42*C

private lemma normBits_spec {a ε : ℝ} (_ha : 0 < a) (hε : 0 < ε) :
    a * (2 : ℝ) ^ (-(normBits (a/ε) : ℝ)) ≤ ε / 8 := by
  have hpow : 8 * (a/ε) ≤ (2 : ℝ) ^ normBits (a/ε) := by
    refine (Nat.le_ceil _).trans ?_
    have h : ⌈8*(a/ε)⌉₊ ≤ 2 ^ normBits (a/ε) :=
      (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp le_rfl
    exact_mod_cast h
  rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, ← div_eq_mul_inv]
  rw [← mul_div_assoc, div_le_iff₀ hε] at hpow
  rw [div_le_iff₀ (by positivity)]
  linarith

def normInput (H : FermionicObjective n) (ε : ℝ)
    (w : Finset (Fin (2*n)) → ℝ) (T : Finset (Fin (2*n))) : ℤ :=
  fpQuantInt (normBits (H.lambdaH/ε))
    (if |w T / H.lambdaH| ≤ 5 then w T / H.lambdaH else 0)

lemma normInput_fits (H : FermionicObjective n) (ε : ℝ) (C : ℕ)
    (w : Finset (Fin (2*n)) → ℝ) (T : Finset (Fin (2*n))) :
    32 * (normInput H ε w T).natAbs < 2 ^ normWidth C (H.lambdaH/ε) := by
  let P := normBits (H.lambdaH/ε)
  let x := if |w T / H.lambdaH| ≤ 5 then w T / H.lambdaH else 0
  have hx : |x| ≤ 5 := by unfold x; split <;> first | assumption | norm_num
  have hz : ((fpQuantInt P x).natAbs : ℝ) ≤ 6 * (2 : ℝ)^P := by
    have habs : ((fpQuantInt P x).natAbs : ℝ) = |(fpQuantInt P x : ℝ)| := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
    rw [habs, abs_le]
    have hp := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := P)
    have ha := mul_le_mul_of_nonneg_right (abs_le.mp hx).1 (by positivity : (0:ℝ) ≤ 2^P)
    have hb := mul_le_mul_of_nonneg_right (abs_le.mp hx).2 (by positivity : (0:ℝ) ≤ 2^P)
    unfold fpQuantInt
    constructor <;> linarith [Int.floor_le (x * (2:ℝ)^P), Int.lt_floor_add_one (x * (2:ℝ)^P)]
  have hnat : (normInput H ε w T).natAbs ≤ 6 * 2^P := by
    change (fpQuantInt P x).natAbs ≤ _
    exact_mod_cast hz
  refine lt_of_lt_of_le (b := 2^(P+8)) ?_ (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  rw [pow_add]
  norm_num
  have hp : 0 < 2^P := by positivity
  omega

private lemma normInput_correct (H : FermionicObjective n) (hlam : 0 < H.lambdaH)
    {ε : ℝ} (hε : 0 < ε) (hL : 1 ≤ H.lambdaH / ε)
    (w : Finset (Fin (2*n)) → ℝ) (ρ : MState (QubitVec n))
    (T : Finset (Fin (2*n))) (hT : T.card = 2 ∨ T.card = 4)
    (hw : |w T - gradVal H.mat ρ (majoranaWordHerm n T)| ≤ ε / 8) :
    |H.lambdaH * ((normInput H ε w T : ℝ) / 2 ^ normBits (H.lambdaH/ε)) -
      gradVal H.mat ρ (majoranaWordHerm n T)| ≤ ε / 4 := by
  have hg : |gradVal H.mat ρ (majoranaWordHerm n T)| ≤ 4 * H.lambdaH := by
    rw [H.gradVal_eq_sum_commonIndex]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
      (g := fun _ => H.lambdaH) ?_).trans ?_)
    · intro i _
      have hs := H.componentZ_anticomm_sum_sq_le_one ρ i {T} (by simp)
      simp only [Finset.sum_singleton] at hs
      have hz : |H.componentZ ρ i T| ≤ 1 := by nlinarith [sq_abs (H.componentZ ρ i T)]
      rw [abs_mul, abs_of_nonneg (H.commonWeight_nonneg i)]
      exact (mul_le_of_le_one_right (H.commonWeight_nonneg i) hz).trans (H.commonWeight_le_lambdaH i)
    · simp only [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show T.card ≤ 4 by omega)) hlam.le
  have hclip : |w T / H.lambdaH| ≤ 5 := by
    rw [abs_div, abs_of_pos hlam, div_le_iff₀ hlam]
    linarith [(le_div_iff₀ hε).mp hL, abs_sub_abs_le_abs_sub (w T)
      (gradVal H.mat ρ (majoranaWordHerm n T))]
  unfold normInput
  rw [ite_eq_left hclip]
  have hq := (mul_le_mul_of_nonneg_left
    (fpQuantInt_err_le (normBits (H.lambdaH/ε)) (w T / H.lambdaH)) hlam.le).trans
      (normBits_spec hlam hε)
  have hmul (x : ℝ) : H.lambdaH * |x| = |H.lambdaH * x| := by rw [abs_mul, abs_of_pos hlam]
  rw [hmul, mul_sub, mul_div_cancel₀ _ hlam.ne'] at hq
  exact (abs_sub_le _ (w T) _).trans ((add_le_add hq hw).trans (by linarith))

/-- Polynomial envelope for the full signed reconstruction and maximum scan. -/
def normalizedArgmaxWork (n L : ℝ) : ℝ :=
  let C := n*n + (n*n)*(n*n)
  let W := 8*L + 1 + 8 + 42*C
  let M := 1 + 42*C + W
  C*(128*W^2 + 672*W + 42*M) + ((25*C+16)*W + (C+1)*M)

theorem normalizedArgmaxWork_mono {n n' L L' : ℝ} (hn : 0 ≤ n) (hL : 0 ≤ L)
    (hn' : n ≤ n') (hL' : L ≤ L') :
    normalizedArgmaxWork n L ≤ normalizedArgmaxWork n' L' := by
  have := hn.trans hn'
  have := hL.trans hL'
  unfold normalizedArgmaxWork
  dsimp only
  gcongr

theorem normalizedArgmaxWork_nonneg {n L : ℝ} (hn : 0 ≤ n) (hL : 0 ≤ L) :
    0 ≤ normalizedArgmaxWork n L := by
  unfold normalizedArgmaxWork
  dsimp only
  positivity

lemma normCost_le (n : ℕ) (isOcc : Fin n → Bool) {L : ℝ} (hL : 1 ≤ L) :
    let C := Fintype.card (ExcitationCandidate n isOcc)
    (signedArgmaxCost C (normWidth C L) : ℝ) ≤ normalizedArgmaxWork n L := by
  intro C
  let N : ℝ := n
  let D := N*N+(N*N)*(N*N)
  have hD : (C : ℝ) ≤ D := by unfold D N C; exact_mod_cast cardCandidates_le n isOcc
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hD0 : 0 ≤ D := by unfold D; positivity
  have hL0 : 0 ≤ L := by linarith
  have hclog (a : ℕ) : Nat.clog 2 a ≤ a :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr Nat.lt_two_pow_self.le
  have hp : (normBits L : ℝ) ≤ 8*L+1 :=
    (Nat.cast_le.mpr (hclog _)).trans (Nat.ceil_lt_add_one (by positivity : 0 ≤ 8*L)).le
  let W := normWidth C L
  have hw : (sramWordWidth W : ℝ) ≤ 8*L+1+8+42*D := by
    rw [sramWordWidth, max_eq_right (show 1 ≤ W by unfold W normWidth; omega)]
    unfold W normWidth
    push_cast
    gcongr
  have hm : (sramMemOpCost (42*C) W : ℝ) ≤ 1+42*D+(8*L+1+8+42*D) := by
    rw [sramMemOpCost, Nat.cast_add]
    refine add_le_add ?_ hw
    have hu : sramAddrWidth (42*C) ≤ 1+42*C :=
      max_le (by omega) ((hclog _).trans (by omega))
    refine (Nat.cast_le.mpr hu).trans ?_
    push_cast
    gcongr
  unfold signedArgmaxCost normalizedArgmaxWork
  dsimp only
  push_cast
  gcongr

/-- One coin-free program for all transcripts. The output pair is decoded from
the signed cells and the winning index in register zero of its terminal state. -/
def IsNormalizedArgmax (H : FermionicObjective n) (ε : ℝ) (b : ℕ)
    (g : (Finset (Fin (2*n)) → ℝ) →
      (ExcitationCandidate n isOcc → ℝ) × ExcitationCandidate n isOcc) : Prop :=
  let C := Fintype.card (ExcitationCandidate n isOcc)
  let W := normWidth C (H.lambdaH/ε)
  ∃ (e : Fin C ≃ ExcitationCandidate n isOcc) (p : SRamProg 15 (42*C) W),
    let P := realizedDetRAM n 1 p
    sramMaxCoins p = 0 ∧ isPureCliffordStatic P ∧
    (∀ st, AllExecutedCircuitsPureClifford P st) ∧
    P.worstCopies = 0 ∧ P.worstPeakQubits = 0 ∧ P.worstGates = 0 ∧ P.worstBitOps ≤ b ∧
    ∀ w, let init := signedArgmaxFPInit W e (normInput H ε w)
         let st := sramFinalState p (fun _ => false) init
         P.toCosted init = .halt st (sramBitOps p (fun _ => false) init) 0 ∧
         ∃ h : (st.regs 0).val < C,
           g w = ((fun c => H.lambdaH * ((signedArgmaxOut st (e.symm c) : ℝ) /
             (4 * 2^normBits (H.lambdaH/ε)))), e ⟨_,h⟩)

theorem normalizedArgmax_exists {n : ℕ} (_hn : 2 ≤ n) {isOcc : Fin n → Bool}
    (hne : (Finset.univ : Finset (ExcitationCandidate n isOcc)).Nonempty)
    (H : FermionicObjective n) (hlam : 0 < H.lambdaH) {ε : ℝ}
    (hε : 0 < ε) (hL : 1 ≤ H.lambdaH / ε) :
    ∃ (b : ℕ) (g : (Finset (Fin (2*n)) → ℝ) →
        (ExcitationCandidate n isOcc → ℝ) × ExcitationCandidate n isOcc),
      (b : ℝ) ≤ normalizedArgmaxWork n (H.lambdaH / ε) ∧ IsNormalizedArgmax H ε b g ∧
      ∀ (w : Finset (Fin (2*n)) → ℝ) (ρ : MState (QubitVec n)),
        (∀ T, (T.card = 2 ∨ T.card = 4) →
          |w T - gradVal H.mat ρ (majoranaWordHerm n T)| ≤ ε / 8) →
        (∀ c, |(g w).1 c - c.grad H ρ| ≤ ε / 2) ∧
        (∀ c : ExcitationCandidate n isOcc, |c.grad H ρ| ≤ |(g w).2.grad H ρ| + ε) := by
  classical
  let C := Fintype.card (ExcitationCandidate n isOcc)
  let e : Fin C ≃ ExcitationCandidate n isOcc := (Fintype.equivFin _).symm
  let P := normBits (H.lambdaH/ε)
  let W := normWidth C (H.lambdaH/ε)
  have hC : 1 ≤ C := Fintype.card_pos_iff.mpr ⟨hne.choose⟩
  have hW : 42*C < 2^W := lt_of_le_of_lt (show 42*C ≤ W by unfold W normWidth; omega) Nat.lt_two_pow_self
  obtain ⟨p, hp, hcost, hrun⟩ := realizedSignedGradAndArgmax_fp_uniform hC hW e
  let init := fun w => signedArgmaxFPInit W e (normInput H ε w)
  let st := fun w => sramFinalState p (fun _ => false) (init w)
  have hs (w : Finset (Fin (2*n)) → ℝ) :=
    hrun (normInput H ε w) (fun T _ => normInput_fits H ε C w T) (fun _ => false)
  let best := fun w => (⟨((st w).regs 0).val, (hs w).2.choose⟩ : Fin C)
  let score := fun w c => H.lambdaH * ((signedArgmaxOut (st w) (e.symm c) : ℝ) / (4 * 2^P))
  let g := fun w => (score w, e (best w))
  refine ⟨signedArgmaxCost C W, g, normCost_le n isOcc hL, ?_, ?_⟩
  · obtain ⟨ha,hb,hc,hd,he,hf,hg⟩ := realizedDetRAM_spec n 1 p hp
    exact ⟨e,p,hp,ha,hb,hc,hd,he,hf.le.trans hcost,
      fun w => ⟨hg (init w), (hs w).2.choose, rfl⟩⟩
  intro w ρ hw
  let q := fun T => H.lambdaH * ((normInput H ε w T : ℝ) / 2^P)
  have hq := fun T hT => normInput_correct H hlam hε hL w ρ T hT (hw T hT)
  have herr (c : ExcitationCandidate n isOcc) : |score w c - c.grad H ρ| ≤ ε / 2 := by
    have heq : score w c = signedExcGradOfWords q c := by
      have hh := (hs w).1 (e.symm c)
      rw [e.apply_symm_apply] at hh
      unfold score signedExcGradOfWords q
      change H.lambdaH * ((signedArgmaxOut (sramFinalState p (fun _ => false)
        (signedArgmaxFPInit W e (normInput H ε w))) (e.symm c) : ℝ) / (4 * 2^P)) = _
      rw [hh]
      push_cast
      rw [Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [excWordCoeffInt_eq]
      field_simp
    rw [heq]
    exact (signedExcGradOfWords_err_le H ρ q (τ := ε/4) (by positivity) hq c).trans (by linarith)
  refine ⟨herr, fun c => ?_⟩
  have hm : |score w c| ≤ |score w (e (best w))| := by
    have hcast (z : ℤ) : |(z : ℝ)| = (z.natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
    simp only [score, e.symm_apply_apply, abs_mul, abs_div, hcast]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply div_le_div_of_nonneg_right _ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    exact Nat.cast_le.mpr ((hs w).2.choose_spec (e.symm c))
  change |c.grad H ρ| ≤ |(e (best w)).grad H ρ| + ε
  have hc := herr c
  rw [abs_sub_comm] at hc
  linarith only [hc, hm, herr (e (best w)), abs_sub_abs_le_abs_sub (c.grad H ρ) (score w c),
    abs_sub_abs_le_abs_sub (score w (e (best w))) ((e (best w)).grad H ρ)]

end
end WUP.FermionicPool
