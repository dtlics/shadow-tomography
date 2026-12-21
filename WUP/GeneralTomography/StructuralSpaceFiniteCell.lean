import WUP.GeneralTomography.StructuralSpaceCell
noncomputable section
open WUP.Foundations WUP.WeakMeasurement WUP.BlockEncoding
open scoped NNReal
namespace WUP.GeneralTomography
open ResetFreshTree
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 512

private theorem drawFiniteCellTree {n B p : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    (f : BitWord (p+1) → α) (Q : ℝ) (hq : 0 ≤ Q) :
    ∃ T : ResetFreshTree n B α, T.BoundsR 0 0 Q ((p+1 : ℕ) : ℝ) ∧
      ∀ ρ, T.law ρ = probMap f (ramUnifBitWordDist _) := by
  refine ⟨.coin p (fun x => .halt (f x)), ⟨?_, le_rfl, le_rfl, hq, by positivity⟩, ?_⟩
  · exact ⟨Nat.le_floor le_rfl, fun _ => trivial⟩
  intro ρ
  have he : ∀ g : α → ℝ,
      probExpect ((ResetFreshTree.coin (n := n) (B := B) p (fun x => .halt (f x))).law ρ) g =
        probExpect (probMap f (ramUnifBitWordDist _)) g := by
    intro g
    rw [law, probExpect_map, probExpect_bind, probExpect_map]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [law]
    apply congrArg (fun x : ℝ => ((ramUnifBitWordDist (p+1) y : ℝ) * x))
    unfold probExpect
    rw [Finset.sum_eq_single (f y)]
    · simp [ProbDistribution.constant]
    · intro x _ hx
      simp [ProbDistribution.constant, Ne.symm hx]
    · simp
  ext a
  simpa [probExpect] using he (fun x => if x = a then 1 else 0)

def finiteCellLaw {r g M B : ℕ} {γ : ℝ} {d : Type} [Fintype d] [DecidableEq d]
    (S : StateIndepFeedbackSpec d r g M B γ) (k : ℕ)
    (Λ : POVM (S.RawOut k) d) (p : ℕ) (ω : MState d) : ProbDistribution (S.ShotVal k) :=
  probMap (fun x : S.RawOut k × S.CellType k => fun q' => (S.decode k x.1 q', x.2 q'))
    ((prodClassicalPOVM Λ (probProdPi (fun q' : Fin (S.S_shot k) =>
      roundUnifFinDist (S.M_shot k q') (S.hM_shot k q') p))).measure ω)

/-- Attach independent rounded cell samples to a realized CountSketch measurement.
The single extra fair bit permits the coin constructor even for a zero-length grid. -/
lemma structuralFiniteCellShot {n M k_q X K B : ℕ} [NeZero M]
    (hM : 1 ≤ M) (hkq : 1 ≤ k_q) (hX : 2 ^ 12 * M ^ 3 ≤ X)
    (j_t : Fin X) (ξ_stage : ℝ) (hξ : 0 < ξ_stage) (hξ1 : ξ_stage < 1)
    (R' D' : Fin M → HermitianMat (Fin K → QubitVec n) ℂ)
    (hD_ge : ∀ i, R' i ^ 2 ≤ D' i)
    (step_k : Fin ((mkHashedParams n K M (2 ^ k_q) X ((M : ℝ) / ((j_t.val + 1 : ℕ) : ℝ))).g *
      (mkHashedParams n K M (2 ^ k_q) X ((M : ℝ) / ((j_t.val + 1 : ℕ) : ℝ))).s + 1))
    (yp : Fin step_k.val → Fin M → ℝ)

    {G Q D : ℝ} :
    let q : ℕ := 2 ^ k_q
    let W : ℝ := (M : ℝ) / ((j_t.val + 1 : ℕ) : ℝ)
    let _hp := mkHashedParams n K M q X W
    let S := hashedFeedbackSpec (W := W) hM
      (by have : 2 ^ 1 ≤ 2 ^ k_q := Nat.pow_le_pow_right (by norm_num) hkq; omega) hX R' D' hD_ge
    let B_total : ℕ := hashedBTotal n K M q X W

    ∀ (Λ : POVM (S.RawOut step_k.val) (Fin K → QubitVec n))
      (T : ResetFreshTree n B (S.RawOut step_k.val)), T.BoundsR K G Q D →
      (∀ ρ, T.law ρ = Λ.measure (ρ ⊗ᴹ^ K)) →
      (∀ ω, tvDist (Λ.measure ω) ((S.shotPOVM step_k yp).measure ω) ≤ (ξ_stage/2) / B_total) →
      ∃ U : ResetFreshTree n B (S.ShotVal step_k.val),
        U.BoundsR K G Q (D + ((M * hashedStepSlots n K M q X W step_k.val *
          hashedPCell n K M q X W ξ_stage + 1 : ℕ) : ℝ)) ∧
        (∀ ρ, U.law ρ = finiteCellLaw S step_k.val Λ (hashedPCell n K M q X W ξ_stage) (ρ ⊗ᴹ^ K)) ∧
        ∀ ρ, tvDist (U.law ρ) ((S.oneShotProto step_k yp).protocolLaw (ρ ⊗ᴹ^ K)) ≤ ξ_stage / B_total := by
  intro q W _hp S B_total Λ T ht hl htv
  have hq2 : 2 ≤ q := by have : 2 ^ 1 ≤ 2 ^ k_q := Nat.pow_le_pow_right (by norm_num) hkq; dsimp only [q]; omega
  let p_cell : ℕ := hashedPCell n K M q X W ξ_stage
  let Lk := hashedStepSlots n K M q X W step_k.val
  have hparams := hashedSimParams_bounds (n := n) (K := K) (W := W) hM hkq hX hξ hξ1
  let cell_comp : ProbDistribution (S.CellType step_k.val) :=
    probProdPi (fun q' : Fin (S.S_shot step_k.val) =>
      roundUnifFinDist (S.M_shot step_k.val q') (S.hM_shot step_k.val q') p_cell)
  let _ : Nonempty (S.RawOut step_k.val × S.CellType step_k.val) :=
    ⟨(Classical.arbitrary _, Classical.arbitrary _)⟩

  obtain ⟨f,hf⟩ := cellBits (S.M_shot step_k.val) (S.hM_shot step_k.val) p_cell
  obtain ⟨U,hu,hlU⟩ := drawFiniteCellTree (n := n) (B := B) f Q ht.width
  let V := T.bind fun a => U.map (Prod.mk a)
  let decode := fun p : S.RawOut step_k.val × S.CellType step_k.val =>
    fun q' => (S.decode step_k.val p.1 q', p.2 q')
  refine ⟨V.map decode, ?_, ?_⟩
  · have hs : S.S_shot step_k.val = M*Lk := by
      change (∑ _ : Fin M, Lk) = M*Lk
      simp
    have hv := (ht.bind (f := fun a => U.map (Prod.mk a)) fun a => hu.map (Prod.mk a)).map decode
    rw [add_zero, add_zero] at hv
    apply hv.mono le_rfl le_rfl le_rfl
    rw [hs]
  have hex : ∀ ρ, (V.map decode).law ρ =
      finiteCellLaw S step_k.val Λ p_cell (ρ ⊗ᴹ^ K) := by
    intro ρ
    unfold V finiteCellLaw
    rw [law_map, law_bind_pair T (fun _ => U), hl]
    apply congrArg (probMap decode)
    ext ⟨a,b⟩
    rw [probBind_apply, hlU, hf, prodClassicalPOVM_measure]
  refine ⟨hex, ?_⟩
  intro ρ
  let ω := ρ ⊗ᴹ^ K
  have hv : V.law ρ = (prodClassicalPOVM Λ cell_comp).measure ω := by
    unfold V
    rw [law_bind_pair T (fun _ => U), hl]
    ext ⟨a,b⟩
    rw [probBind_apply, hlU, hf, prodClassicalPOVM_measure]
  rw [law_map, hv, oneShotProto_protocolLaw_eq_probMap S step_k yp ω]
  refine (tvDist_pushforward_le _ _ _).trans ?_
  refine (tvDist_prodClassicalPOVM_le _ _ _ _ ω).trans ?_
  have hcell_id : S.cellDist step_k.val =
      probProdPi (fun q' : Fin (S.S_shot step_k.val) =>
        unifFinDist (S.M_shot step_k.val q') (S.hM_shot step_k.val q')) := by
    ext c; rw [probProdPi_apply]; rfl
  have hC_tv : tvDist cell_comp (S.cellDist step_k.val) ≤
      (M : ℝ) * (Lk : ℝ) * ((2 : ℝ) ^ (51 : ℕ) * (M : ℝ) * (q : ℝ) * (X : ℝ) ^ 4) * (2 : ℝ) ^ (-(p_cell : ℝ)) := by
    rw [hcell_id]
    refine (tvDist_probProdPi_fin_le _ _).trans ?_
    have hterm : ∀ q' : Fin (S.S_shot step_k.val),
        tvDist (roundUnifFinDist (S.M_shot step_k.val q') (S.hM_shot step_k.val q') p_cell)
          (unifFinDist (S.M_shot step_k.val q') (S.hM_shot step_k.val q')) ≤
        ((2 : ℝ) ^ (51 : ℕ) * (M : ℝ) * (q : ℝ) * (X : ℝ) ^ 4) * (2 : ℝ) ^ (-(p_cell : ℝ)) := fun q' => by
      refine (roundUnifFinDist_tvDist_le _ _ _).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have hM_le := hashedMCell_le (n := n) (K := K) hM hq2 hX j_t step_k
      dsimp only at hM_le
      change ((max 1 ⌈Real.sqrt ((M : ℝ) * (hashedStepSlots n K M q X W step_k.val : ℝ) /
        ((hashedStepU_nat n K M q X W step_k.val) ^ 2 * W))⌉₊ : ℕ) : ℝ) ≤ _
      rw [Nat.cast_max, Nat.cast_one]
      exact hM_le
    refine (Finset.sum_le_sum fun q' _ => hterm q').trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hSshot : (S.S_shot step_k.val : ℝ) = (M : ℝ) * (Lk : ℝ) := by
      change ((∑ _i : Fin M, Lk : ℕ) : ℝ) = (M : ℝ) * (Lk : ℝ)
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [hSshot]; ring
  have hW0 : 0 ≤ W := by dsimp only [W]; positivity
  have hWM : W ≤ (M : ℝ) := div_le_self (Nat.cast_nonneg M) (by exact_mod_cast (show 1 ≤ j_t.val + 1 by omega))
  have hLk_le : (Lk : ℝ) ≤ (2 : ℝ) ^ (56 : ℕ) * (M : ℝ) :=
    hashedStepSlots_le (n := n) (K := K) (W := W) hM hq2 hX hW0 hWM step_k.val
  have hBt_pos : (0 : ℝ) < (B_total : ℝ) := by
    exact_mod_cast (hashedTotalShots_bounds (n := n) (K := K) (W := W) hM hq2 hX).1
  have hM_posR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have h3 : (M : ℝ) * (Lk : ℝ) * ((2 : ℝ) ^ (51 : ℕ) * (M : ℝ) * (q : ℝ) * (X : ℝ) ^ 4) *
        (2 : ℝ) ^ (-(p_cell : ℝ)) ≤ ξ_stage / (3 * (B_total : ℝ)) := by
    have hX_posR : (0 : ℝ) < (X : ℝ) := by have : 1 ≤ M ^ 3 := Nat.one_le_pow 3 M (by omega); exact_mod_cast (show 0 < X by omega)
    have hq_posR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
    calc (M : ℝ) * (Lk : ℝ) * ((2 : ℝ) ^ (51 : ℕ) * (M : ℝ) * (q : ℝ) * (X : ℝ) ^ 4) * (2 : ℝ) ^ (-(p_cell : ℝ))
        ≤ (M : ℝ) * ((2 : ℝ) ^ (56 : ℕ) * (M : ℝ)) * ((2 : ℝ) ^ (51 : ℕ) * (M : ℝ) * (q : ℝ) * (X : ℝ) ^ 4) *
            (ξ_stage / (3 * (B_total : ℝ) * (M : ℝ) * ((2 : ℝ) ^ (56 : ℕ) * (M : ℝ)) *
              ((2 : ℝ) ^ (51 : ℕ) * (M : ℝ) * (q : ℝ) * (X : ℝ) ^ 4))) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLk_le (by positivity)) (by positivity))
            hparams.2.2.2.2.2.2.2.2 (by positivity) (by positivity)
      _ = ξ_stage / (3 * (B_total : ℝ)) := by
          have h56 : (2 : ℝ) ^ (56 : ℕ) ≠ 0 := by positivity
          have h51 : (2 : ℝ) ^ (51 : ℕ) ≠ 0 := by positivity
          generalize (2 : ℝ) ^ (56 : ℕ) = c56 at h56 ⊢
          generalize (2 : ℝ) ^ (51 : ℕ) = c51 at h51 ⊢
          field_simp [hBt_pos.ne', hM_posR.ne', hX_posR.ne', hq_posR.ne', h56, h51]

  refine (add_le_add (htv ω) (hC_tv.trans h3)).trans ?_
  have hpos : 0 < ξ_stage / (B_total : ℝ) := div_pos hξ hBt_pos
  rw [show ξ_stage / (3 * (B_total : ℝ)) = (ξ_stage / B_total) / 3 by ring,
    show ξ_stage / 2 / (B_total : ℝ) = (ξ_stage / B_total) / 2 by ring]
  linarith

end WUP.GeneralTomography



