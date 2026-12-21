import WUP.GeneralTomography.StructuralFreshCell
import WUP.GeneralTomography.StructuralFreshH5Bind
import WUP.GeneralTomography.CompiledSpace

/-! Independent dyadic offset draws for the single-probe fresh feedback engine. -/
noncomputable section
open scoped NNReal
namespace WUP.GeneralTomography
open WUP.Foundations WUP.WeakMeasurement WUP.FeedbackInfo

private lemma cellCoinLaw {n B q : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    (e : BitWord (q + 1) ≃ α) (μ : ProbDistribution α)
    (hμ : ∀ x, (μ x : ℝ) = 1 / (2 : ℝ) ^ (q + 1)) (ρ : MState (QubitVec n)) :
    (FreshTree.coin (n := n) (B := B) q (fun t => .halt (e t))).law ρ = μ := by
  have hexp : ∀ g : α → ℝ,
      probExpect ((FreshTree.coin (n := n) (B := B) q (fun t => .halt (e t))).law ρ) g =
        probExpect μ g := by
    intro g
    rw [FreshTree.law, probExpect_map, probExpect_bind]
    unfold probExpect
    rw [← Equiv.sum_comp e (fun x => (μ x : ℝ) * g x)]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hμ]
    have hu : (ramUnifBitWordDist (q + 1) t : ℝ) = 1 / (2 : ℝ) ^ (q + 1) := rfl
    rw [hu]
    congr 1
    dsimp only
    rw [Finset.sum_eq_single (e t)]
    · simp [FreshTree.law, ProbDistribution.constant]
    · intro y _ hy; simp [FreshTree.law, ProbDistribution.constant, Ne.symm hy]
    · simp
  ext x
  simpa [probExpect] using hexp (fun y => if y = x then 1 else 0)

/-- Attach the exact independent offset cells to a measured probe word.
Only the depth increases, by at most the number of fresh fair bits used. -/
def cellTree {n K B M : ℕ} (hM : 1 ≤ M)
    (tests : Fin M → QuantumTest (Fin K → QubitVec n)) (X η : ℝ) :
    let fp := freshParams X η 1 true
    let S := freshFeedbackSpec tests X η 1
    (j : Fin (fp.g * WUP.InfoGain.rotStep fp.r 1 + 1)) →
    FreshTree n B (QubitVec (M * 1)) → FreshTree n B (S.ShotVal j.val) := by
  intro fp S j t
  let L := S.S_shot j.val
  let b := fp.kX + 1 + freshStepExp X η 1 true j.val
  have hL : L = M := by
    change (∑ _ : Fin M, if j.val = 0 then (1 : ℕ) else 1) = M
    simp
  have hb : 0 < b := by unfold b; omega
  let q := L * b - 1
  have hq : q + 1 = L * b := by
    have : 0 < L * b := Nat.mul_pos (by omega) hb
    unfold q
    omega
  let e : BitWord (q + 1) ≃ S.CellType j.val := freshCellTape L b q hq
  let draw : FreshTree n B (S.CellType j.val) := .coin q fun tape => .halt (e tape)
  let dec : S.RawOut j.val × S.CellType j.val → S.ShotVal j.val :=
    fun p i => (S.decode j.val p.1 i, p.2 i)
  let raw : FreshTree n B (S.RawOut j.val) := t
  exact (raw.bind fun a => draw.map (Prod.mk a)).map dec

theorem cellTree_spec {n K B M : ℕ} (hM : 1 ≤ M)
    (tests : Fin M → QuantumTest (Fin K → QubitVec n)) (X η : ℝ) (G Q Dbit ξ : ℝ) :
    let fp := freshParams X η 1 true
    let S := freshFeedbackSpec tests X η 1
    ∀ (j : Fin (fp.g * WUP.InfoGain.rotStep fp.r 1 + 1)) (yp : Fin j.val → Fin M → ℝ),
      ∀ t : FreshTree n B (QubitVec (M * 1)), t.BoundsR K G Q Dbit →
        (∀ ρ, tvDist (t.law ρ) ((S.shotPOVM j yp).measure (ρ ⊗ᴹ^ K)) ≤ ξ) →
      let t := cellTree hM tests X η j t
      t.BoundsR K G Q (Dbit + (M : ℝ) * (fp.kX + 1 + fp.aStar + fp.g)) ∧
        ∀ ρ, tvDist (t.law ρ) ((S.oneShotProto j yp).protocolLaw (ρ ⊗ᴹ^ K)) ≤ ξ := by
  intro fp S j yp t ht htv
  let L := S.S_shot j.val
  let b := fp.kX + 1 + freshStepExp X η 1 true j.val
  have hL : L = M := by
    change (∑ _ : Fin M, if j.val = 0 then (1 : ℕ) else 1) = M
    simp
  have hb : 0 < b := by unfold b; omega
  let q := L * b - 1
  have hq : q + 1 = L * b := by
    have : 0 < L * b := Nat.mul_pos (by omega) hb
    unfold q
    omega
  let e : BitWord (q + 1) ≃ S.CellType j.val := freshCellTape L b q hq
  let draw : FreshTree n B (S.CellType j.val) := .coin q fun tape => .halt (e tape)
  have hd : draw.BoundsR 0 0 Q (M * ((fp.kX : ℝ) + 1 + fp.aStar + fp.g)) := by
    refine ⟨?_, le_rfl, le_rfl, ht.width, by positivity⟩
    unfold draw
    rw [FreshTree.Bounds]
    refine ⟨Nat.le_floor ?_, fun _ => trivial⟩
    rw [hq, hL]
    have hstep : freshStepExp X η 1 true j.val ≤ fp.aStar + fp.g := by
      unfold freshStepExp
      change (if j.val = 0 then fp.aStar + fp.g else fp.aStar + (fp.g - 1 - (j.val - 1) / fp.s)) ≤ _
      split
      · exact le_rfl
      · exact Nat.add_le_add_left ((Nat.sub_le _ _).trans (Nat.sub_le _ _)) _
    have hbound : b ≤ fp.kX + 1 + fp.aStar + fp.g := by unfold b; omega
    exact_mod_cast Nat.mul_le_mul_left M hbound
  have hdraw : ∀ ρ, draw.law ρ = S.cellDist j.val := by
    intro ρ
    apply cellCoinLaw e
    intro c
    change (∏ _ : Fin L, 1 / (((2 ^ b : ℕ) : ℝ))) = _
    rw [hq, Nat.mul_comm L b, pow_mul]
    simp [Finset.prod_const]
  let dec : S.RawOut j.val × S.CellType j.val → S.ShotVal j.val :=
    fun p i => (S.decode j.val p.1 i, p.2 i)
  let raw : FreshTree n B (S.RawOut j.val) := t
  have hrawB : raw.BoundsR K G Q Dbit := ht
  let both := raw.bind fun a => draw.map (Prod.mk a)
  change (both.map dec).BoundsR _ _ _ _ ∧ ∀ ρ, tvDist ((both.map dec).law ρ) _ ≤ _
  constructor
  · apply FreshTree.BoundsR.map
    simpa only [add_zero] using hrawB.bind (f := fun a => draw.map (Prod.mk a)) (fun a => hd.map (Prod.mk a))
  · intro ρ
    have hboth : both.law ρ = probBind (raw.law ρ) (fun _ => S.cellDist j.val) := by
      unfold both
      rw [FreshTree.law_bind_pair raw (fun _ => draw), hdraw]
    have hprod : (prodClassicalPOVM (S.shotPOVM j yp) (S.cellDist j.val)).measure (ρ ⊗ᴹ^ K) =
        probBind ((S.shotPOVM j yp).measure (ρ ⊗ᴹ^ K)) (fun _ => S.cellDist j.val) := by
      ext p
      exact prodClassicalPOVM_measure _ _ _ p
    rw [FreshTree.law_map, hboth, oneShotProto_protocolLaw_eq_probMap, hprod]
    exact (tvDist_probMap_le dec _ _).trans ((tvDist_probBind_left _ _ _).trans (htv ρ))

end WUP.GeneralTomography
