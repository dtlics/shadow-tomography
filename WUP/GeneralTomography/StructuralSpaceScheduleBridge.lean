import WUP.GeneralTomography.StructuralSpaceSchedule
import WUP.GeneralTomography.StructuralSpacePublic

namespace WUP.GeneralTomography.PublicSchedule
open WUP.Foundations WUP.FeedbackInfo FeedbackWords WUP.WeakMeasurement

set_option maxHeartbeats 2800000

/-- The stage receives its level count as a natural input. The actual per-shot
precision budget in the feedback plan is half the level budget. -/
def stageDen (M kq J j : ℕ) : ℕ :=
  40 * M^2 * J * peelingStages M kq (J - 1 - j)

lemma stageDen_spec (M kq : ℕ) {ε : ℝ} (j : Fin (peelingLevels ε)) :
    stageTVBudget M kq ε j / 2 = 1 / (stageDen M kq (peelingLevels ε) j.val : ℝ) := by
  rw [stageTVBudget, stageDen, div_div]
  push_cast
  ring

def precision (v den : ℕ) := Nat.clog 2 (v^3 * (4*den))

lemma precision_spec (v den : ℕ) :
    dynamicPrec v (1 / (den : ℝ)) = precision v den := by
  have h : (v:ℝ)^3 * (4 / (1 / (den:ℝ))) = ((v^3 * (4*den) : ℕ):ℝ) := by
    push_cast
    simp [div_eq_mul_inv]
  rw [dynamicPrec, h, Nat.ceil_natCast]
  rfl

def layout (n K M q X t k v p : ℕ) :=
  publicLayout (M:=M) (r q X) (g X) (s q X) k v p (b q X)
    (fun j _ => slots n K M q X t j) (fun j _ => cells n K M q X t j)

def lamWord (n K M q X t k v p : ℕ) :=
  publicLam (r q X) (publicExp (g X) (s q X) k) (slots n K M q X t k) (frac v p)

theorem generated {n K M q X : ℕ} (hM : 1 ≤ M) (hq : 2 ≤ q)
    (hX : 2^12*M^3 ≤ X) (jt : Fin X)
    (R D : Fin M → HermitianMat (Fin K → QubitVec n) ℂ) (hD : ∀ i, R i ^ 2 ≤ D i)
    (k v p : ℕ) :
    let W := (M:ℝ)/((jt.val+1:ℕ):ℝ)
    let hp := mkHashedParams n K M q X W
    let S := hashedFeedbackSpec (W:=W) hM hq hX R D hD
    publicLayout hp.r hp.g hp.s k v p S.B_nat S.N_cnt S.M_cell =
      layout n K M q X jt.val k v p ∧
    publicLam hp.r (publicExp hp.g hp.s k) (hashedStepSlots n K M q X W k) (frac v p) =
      lamWord n K M q X jt.val k v p := by
  intro W hp S
  obtain ⟨hg,hr,hs,_,he⟩ := schedule_eq hM hq hX jt R D hD
  have hb : S.B_nat = b q X := funext fun j => (he j).1
  have hn : S.N_cnt = fun j _ => slots n K M q X jt.val j :=
    funext fun j => funext fun i => ((he j).2.2.2 i).1
  have hc : S.M_cell = fun j _ => cells n K M q X jt.val j :=
    funext fun j => funext fun i => ((he j).2.2.2 i).2
  have hL : hashedStepSlots n K M q X W k = slots n K M q X jt.val k :=
    ((he k).2.2.2 ⟨0,hM⟩).1
  change hp.g = g X at hg
  change hp.r = r q X at hr
  change hp.s = s q X at hs
  constructor
  · rw [hb,hn,hc]
    rw [hg,hr,hs,layout]
  · rw [hL]
    rw [hg,hr,hs,lamWord]

theorem dynamic_bounds_generated
 {n K M q X : ℕ} {ξ R : ℝ}
    (hM : 1 ≤ M) (hq : 2 ≤ q) (hX : 2^12*M^3 ≤ X) (jt : Fin X)
    (R' D' : Fin M → HermitianMat (Fin K → QubitVec n) ℂ) (hD : ∀ i, R' i ^ 2 ≤ D' i)
    (k : Fin ((mkHashedParams n K M q X ((M:ℝ)/((jt.val+1:ℕ):ℝ))).g *
      (mkHashedParams n K M q X ((M:ℝ)/((jt.val+1:ℕ):ℝ))).s + 1))
    (den : ℕ) (hden : ξ = 1/(den:ℝ))
    (hξ : 0 < ξ) (hξ1 : ξ < 1) (hR : 1024 ≤ R)
    (hMR : (M:ℝ) ≤ R) (hqR : (q:ℝ) ≤ R) (hXR : (X:ℝ) ≤ R) (hξR : 2/ξ ≤ R) :
    let W : ℝ := (M:ℝ) / ((jt.val+1:ℕ):ℝ)
    let S := hashedFeedbackSpec (W:=W) hM hq hX R' D' hD
    let v := cap M q X
    let prec := precision v den
    let L := hashedStepSlots n K M q X W k.val
    let lam := 2 * S.u k / Real.sqrt (L:ℝ)
    let a := layout n K M q X jt.val k.val v prec
    let l := lamWord n K M q X jt.val k.val v prec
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

  have hh := dynamic_bounds_public hM hq hX jt R' D' hD k hξ hξ1 hR hMR hqR hXR hξR
  have hp : dynamicPrec (cap M q X) ξ = precision (cap M q X) den := by
    rw [hden,precision_spec]
  have hgen := generated hM hq hX jt R' D' hD k.val (cap M q X) (precision (cap M q X) den)
  dsimp only at hh hgen ⊢
  rw [hp,hgen.1,hgen.2] at hh
  exact hh

end WUP.GeneralTomography.PublicSchedule
