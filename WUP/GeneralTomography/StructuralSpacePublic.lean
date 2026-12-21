import WUP.GeneralTomography.StructuralSpaceSurd
import WUP.GeneralTomography.StructuralPathCoeff
import WUP.GeneralTomography.StructuralSpaceDynamic

namespace WUP.GeneralTomography.FeedbackWords
open WUP.Foundations WUP.PauliTomography WUP.InfoGain WUP.FeedbackInfo WUP.BlockEncoding
set_option maxHeartbeats 2200000



def publicLayout {M : ℕ} (r g s k v prec : ℕ) (B : ℕ → ℕ)
    (N C : ℕ → Fin M → ℕ) : Layout k M (BitWord (width v+(frac v prec+guard v)+1)) :=
  fun j i l =>
    let p := frac v prec
    let x := publicRow p r (publicExp g s k) (publicExp g s j.val) k (B j.val) (N j.val i)
      (C j.val i) (publicPath r g s k j.val) l
    intToWord (width v+(p+guard v)+1) (x.floorAt (p+guard v))

private lemma hashU_public {n K M q X : ℕ} {W : ℝ}
    (k : Fin ((mkHashedParams n K M q X W).g * (mkHashedParams n K M q X W).s + 1)) :
    let hp := mkHashedParams n K M q X W
    publicU hp.r (publicExp hp.g hp.s k.val) = hashedStepU n K M q X W k := by
  intro hp
  unfold publicU publicExp hashedStepU hashedUStar
  dsimp only
  split <;> rfl

theorem hashed_online_public
    {n K m q X : ℕ}
    (hm : 1 ≤ m) (hq : 2 ≤ q) (hX : 2^12*m^3 ≤ X) (jt : Fin X)
    (R D : Fin m → HermitianMat (Fin K → QubitVec n) ℂ) (hD : ∀ i, R i ^ 2 ≤ D i) :
    let W : ℝ := (m:ℝ) / ((jt.val+1:ℕ):ℝ)
    let hp := mkHashedParams n K m q X W
    let S := hashedFeedbackSpec (W:=W) hm hq hX R D hD
    let v := cap m q X
    ∀ (k : Fin (hp.g*hp.s+1)) (prec : ℕ),
    let a := publicLayout hp.r hp.g hp.s k.val v prec S.B_nat S.N_cnt S.M_cell
    publicLam hp.r (publicExp hp.g hp.s k.val) (hashedStepSlots n K m q X W k.val) (frac v prec) =
      ⌈(2*S.u k/Real.sqrt (hashedStepSlots n K m q X W k.val))*2^frac v prec⌉₊ ∧
    ∀ h : DepPrefix S.StepOut k.val,
    let y := online k.val m v prec (fun j => S.B_nat j.val) (fun j => S.N_cnt j.val)
      a (tape S v h)
    y.steps ≤ work v prec ∧
      ∀ i, |(intWordToInt (y.val i):ℝ) / 2^frac v prec -
        weight S k (S.yPastOfPrefix k.isLt.le h) i| ≤ 1 / 2^prec := by
  intro W hp U V k prec a
  have hv := hashed_fits hm hq hX jt R D hD
  have hX2 : 2 ≤ X := by have : 1 ≤ m^3 := Nat.one_le_pow 3 m hm; omega
  have hg : 1 ≤ hp.g := Nat.clog_pos one_lt_two (by nlinarith)
  have hgr : hp.g ≤ hp.r := by
    dsimp only [hp, mkHashedParams]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have hu (j : Fin (hp.g*hp.s+1)) : U.u j ≤ 1 := by
    have hj := hashedStepU_le_uStar (n:=n) (K:=K) (W:=W) hm hq hX j.val
    have he : hashedStepU_nat n K m q X W j.val = U.u j := by
      unfold hashedStepU_nat
      rw [dite_eq_left j.isLt]
      rfl
    exact he ▸ hj.1.trans (hj.2.trans (by norm_num))
  have hi (j : Fin (hp.g*hp.s+1)) : (U.u j)⁻¹ ≤ V := by
    refine (hashedStepU_inv_le (n:=n) (K:=K) (W:=W) hm hq hX j).trans ?_
    have hq1 : 1 ≤ q := by omega
    have hq2 : q ≤ q^2 := by simpa using Nat.pow_le_pow_right hq1 (by decide : 1 ≤ 2)
    have h1 : 2^22*q*X^3 ≤ 2^185*q^2*X^3 := by gcongr; norm_num
    have h2 : 2^22*q*X^3 ≤ V := h1.trans (by unfold V cap; omega)
    exact_mod_cast h2


  have hr := hg.trans hgr
  have he (j : Fin (hp.g*hp.s+1)) :
      publicU hp.r (publicExp hp.g hp.s j.val) = U.u j := hashU_public (W:=W) (n:=n) (K:=K) (M:=m) (q:=q) (X:=X) j
  constructor
  · rw [publicLam_spec _ _ _ _ hr (hashedStepSlots_pos ..) (by rw [he]; exact hu k), he]
  have ha : a = static (width V) (frac V prec) (guard V) (branchCoeffs U k) := by
    funext j i l
    let t : Fin (hp.g*hp.s+1) := ⟨j.val,j.isLt.trans k.isLt⟩
    have hk : 1 ≤ k.val := Nat.zero_lt_of_lt j.isLt
    let p := frac V prec
    let x := publicRow p hp.r (publicExp hp.g hp.s k.val) (publicExp hp.g hp.s t.val) k.val
      (U.B_nat j.val) (U.N_cnt j.val i) (U.M_cell j.val i) (publicPath hp.r hp.g hp.s k.val t.val) l
    have hn : 0 < x.n := Nat.mul_pos (Nat.mul_pos (by norm_num) hr) (U.hN_cnt _ _)
    have hx : x.real = branchCoeffs U k j i l * 2^p := by
      unfold x
      rw [publicRow_spec _ _ _ _ _ _ _ _ _ _ hr (hv.batches t).1 (U.hN_cnt _ _)
        (U.hM_cell _ _) hk, he k, he t]
      have hs : (publicPath hp.r hp.g hp.s k.val t.val).toReal = pathCoeff (rotp hp.r hp.g (1/2)) k t := publicPath_spec hg hgr k t hk
      rw [hs]
      rfl
    have hb : |x.real| < 2^(p+guard V) := by
      rw [hx, abs_mul, abs_of_pos (by positivity : 0 < (2:ℝ)^p), pow_add, mul_comm ((2:ℝ)^p)]
      exact mul_lt_mul_of_pos_right (coeff_bound U hv hg hgr (by norm_num) (by norm_num) hu hi k j i l) (by positivity)
    exact congrArg (intToWord _) ((x.floorAt_spec hn _ hb).trans (congrArg Int.floor hx))
  rw [ha]
  exact fun h => online_spec U hv hg hgr (by norm_num) (by norm_num) hu hi k prec h




theorem dynamic_bounds_public
 {n K M q X : ℕ} {ξ R : ℝ}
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
    let hp := mkHashedParams n K M q X W
    let a := publicLayout hp.r hp.g hp.s k.val v prec S.B_nat S.N_cnt S.M_cell
    let l := publicLam hp.r (publicExp hp.g hp.s k.val) L (frac v prec)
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
  intro W S v prec L lam hp a l
  have h := hashed_online_public hM hq hX jt R' D' hD k prec
  exact dynamic_bounds_of_online hM hq hX jt R' D' hD k hξ hξ1 hR hMR hqR hXR hξR a l h.1 h.2

end WUP.GeneralTomography.FeedbackWords

