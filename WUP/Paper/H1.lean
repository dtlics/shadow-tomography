import WUP.GeneralTomography.IndexedCoherentEffect
import WUP.GeneralTomography.CompiledFresh

/-!
# H.1 with a supplied circuit for coherent selection

Use `lem_h1_coherent_indexed_effect` for the coupling and the two exact
indexed blocks. Use `lem_h1_selector_cost` for the gate and qubit estimates
of the same word for arbitrary polynomial degrees. For a Boolean predicate
set b_acc = c_acc = 0 and use its values 0 and 1 on the dyadic readings.

The selector acts on a label and the routed input. Its local gates may be
arbitrary, provided that it realizes the indicated unitary on clean scratch.
The circuit family is written on each routed layout to make wire placements
explicit. Supply the gate list for each placement at q_M = ⌈log₂ M⌉.
On clean flag and address scratch, it must preserve the address, apply
the requested unitary to its routed wires, and act as the identity on
unused labels. Other address widths can use an empty list. The reference
circuits specify semantics only.

Here S is the selector budget per label rounded up, independent of the
size of the reference circuits. A selector using Ξ gates touches at most
2Ξ auxiliary wires. Take S = 1 + 2Ξ / M with natural division. The full
budget M*S lies between 2Ξ and M+2Ξ. The workspace estimate uses the
actual number a of active auxiliary wires.

The proofs specialize the routing, phase sampling and effect construction
in CompiledEffectsPeeling, CompiledPeelingRealized, IndexedCoherentEffect
and FullStatementChecks to this interface.
-/

noncomputable section
namespace WUP.GeneralTomography.Supplied
open BigOperators Matrix WUP.Foundations WUP.BlockEncoding
open scoped Matrix.Norms.L2Operator

set_option maxHeartbeats 6000000
set_option maxRecDepth 6000

theorem selectorBudget {M : ℕ} (hM : 1 ≤ M) (Ξ : ℕ) :
    2 * Ξ ≤ M * (1 + 2 * Ξ / M) ∧ M * (1 + 2 * Ξ / M) ≤ M + 2 * Ξ := by
  have h := Nat.mod_add_div (2 * Ξ) M
  have hlt := Nat.mod_lt (2 * Ξ) hM
  rw [Nat.mul_add, Nat.mul_one]
  omega

structure Selector (M a n S : ℕ) where
  size : ℕ
  ref : Fin M → LocalGateCircuitDesc a n size
  gates : ∀ (q_M J q_b q_D : ℕ), M ≤ 2 ^ q_M → Fin J →
    List (LocalGate (idxLocalTotal q_M J q_b q_D a n))
  budget : ∀ q_M J q_b q_D h g, q_M = Nat.clog 2 M → (gates q_M J q_b q_D h g).length ≤ M * S
  selects : ∀ q_M J q_b q_D h g, q_M = Nat.clog 2 M → ∀ (x y : QubitVec (idxLocalTotal q_M J q_b q_D a n)),
    (∀ r : Fin q_M, x (idxSelAncEmb q_M J q_b q_D a n r) = 0) →
    x (idxSelFlag q_M J q_b q_D a n) = 0 →
    ((gates q_M J q_b q_D h g).map evalLocalGate).prod y x =
      if hlt : qubitVecToNat (fun r => x (idxAddrEmb q_M J q_b q_D a n r)) < M then
        liftSubsetMat (idxObsEmb (q_M := q_M) (q_b := q_b) (q_D := q_D) (a := a) (n := n) g)
          (evalLocalCircuitFlat (ref ⟨qubitVecToNat (fun r => x (idxAddrEmb q_M J q_b q_D a n r)), hlt⟩)) y x
      else if y = x then 1 else 0

private lemma ite_pos'' {α : Type} {p : Prop} [Decidable p] (h : p) (a b : α) :
    (if p then a else b) = a := by
  split_ifs; rfl

private lemma ite_neg'' {α : Type} {p : Prop} [Decidable p] (h : ¬p) (a b : α) :
    (if p then a else b) = b := by
  split_ifs; rfl

private lemma qbit_cases'' (b : Qubit) : b = 0 ∨ b = 1 := by
  fin_cases b <;> simp

/-- Conjugating `ctrlEmbeddedMat ctrl emb M` by a unitary `liftSubsetMat emb P` acting only inside `emb`. -/
private lemma liftSubsetMat_conj_ctrlEmbeddedMat {d N : ℕ}
    (ctrl : Fin N) (emb : Fin d ↪ Fin N) (hctrl : ∀ r, ctrl ≠ emb r)
    {P : Matrix (QubitVec d) (QubitVec d) ℂ} (hP : P ∈ Matrix.unitaryGroup (QubitVec d) ℂ)
    (M : Matrix (QubitVec d) (QubitVec d) ℂ) :
    (liftSubsetMat emb P)ᴴ * ctrlEmbeddedMat ctrl emb M * liftSubsetMat emb P =
      ctrlEmbeddedMat ctrl emb (Pᴴ * M * P) := by
  have hP_comm : ∀ (y x : QubitVec N), y ctrl ≠ x ctrl → liftSubsetMat emb P y x = 0 := fun y x hne => by
    simp only [liftSubsetMat]
    rw [ite_neg'' (fun h => hne (h ctrl (fun ⟨r, hr⟩ => hctrl r hr.symm)))]
  have hP_adj_comm : ∀ (y x : QubitVec N), y ctrl ≠ x ctrl → (liftSubsetMat emb P)ᴴ y x = 0 := fun y x hne => by
    rw [Matrix.conjTranspose_apply, hP_comm x y (Ne.symm hne), star_zero]
  have hPu : (liftSubsetMat emb P)ᴴ * liftSubsetMat emb P = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (liftSubsetMat_mem_unitary emb hP)
  ext y x
  rw [Matrix.mul_apply]
  by_cases h1 : y ctrl = 1 ∧ x ctrl = 1
  · simp only [ctrlEmbeddedMat, h1, and_self, ↓reduceIte]
    rw [← liftSubsetMat_mul, ← liftSubsetMat_mul, ← liftSubsetMat_conjTranspose, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : z ctrl = 1
    · congr 1
      simp only [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases hw : w ctrl = 1
      · simp [ctrlEmbeddedMat, hw, hz]
      · rw [hP_adj_comm y w (by rw [h1.1]; exact Ne.symm hw), zero_mul, zero_mul]
    · rw [hP_comm z x (by rw [h1.2]; exact hz), mul_zero, mul_zero]
  · simp only [ctrlEmbeddedMat, h1, ↓reduceIte]
    by_cases hx1 : x ctrl = 1
    · have hy0 : y ctrl ≠ 1 := fun hy1 => h1 ⟨hy1, hx1⟩
      have hne : y ≠ x := fun h => hy0 (h ▸ hx1)
      rw [ite_neg'' hne]
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases hz : z ctrl = 1
      · rw [Matrix.mul_apply, Finset.sum_eq_zero (fun w _ => ?_), zero_mul]
        by_cases hw : w ctrl = 1
        · rw [hP_adj_comm y w (by rw [hw]; exact hy0), zero_mul]
        · have hne_wz : w ≠ z := fun h => hw (h ▸ hz)
          simp [ctrlEmbeddedMat, hw, hne_wz]
      · rw [hP_comm z x (by rw [hx1]; exact hz), mul_zero]
    · have heq_id : ∑ z : QubitVec N,
          ((liftSubsetMat emb P)ᴴ * ctrlEmbeddedMat ctrl emb M) y z * liftSubsetMat emb P z x =
          ((liftSubsetMat emb P)ᴴ * liftSubsetMat emb P) y x := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun z _ => ?_
        by_cases hz : z ctrl = 1
        · rw [hP_comm z x (fun h => hx1 (h ▸ hz)), mul_zero, mul_zero]
        · congr 1
          rw [Matrix.mul_apply, Finset.sum_eq_single z]
          · simp [ctrlEmbeddedMat, hz]
          · intro w _ hwz; simp [ctrlEmbeddedMat, hz, hwz]
          · simp
      rw [heq_id, hPu, Matrix.one_apply]


private lemma compileSelector {d N : ℕ} (fsk : FiniteSynthSpec) (p_g : ℕ)
    (hp_g : 1 ≤ p_g) (ctrl : Fin N) (emb : Fin d ↪ Fin N) (hctrl : ∀ r, ctrl ≠ emb r) :
  ∀ (gs : List (LocalGate d)),
      (gs.flatMap (compiledCtrlLocalGateWord fsk p_g ctrl emb hctrl)).length ≤
        gs.length * ctrlLocalGateCount fsk p_g ∧
      (gs.map (compiledCtrlLocalGateSteps fsk p_g)).sum ≤ gs.length * ctrlLocalBitOps fsk p_g ∧
      ∃ φ : ℝ,
        ‖Complex.exp (Complex.I * (φ : ℂ)) •
            evalCliffordTWord (gs.flatMap (compiledCtrlLocalGateWord fsk p_g ctrl emb hctrl)) -
          ctrlEmbeddedMat ctrl emb (gs.map evalLocalGate).prod‖ ≤
          (gs.length : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ)) := by
    intro gs; induction gs with
    | nil =>
        refine ⟨by simp, by simp, 0, by simp [evalCliffordTWord, ctrlEmbeddedMat_one]⟩
    | cons g rest ih =>
        obtain ⟨hl_r, hs_r, φ_r, herr_r⟩ := ih
        obtain ⟨hl_g, hs_g, φ_g, herr_g⟩ :=
          evalCliffordTWord_compiledCtrlLocalGate fsk p_g hp_g ctrl emb hctrl g
        have hU_rest : (rest.map evalLocalGate).prod ∈ Matrix.unitaryGroup (QubitVec d) ℂ := by
          clear hl_r hs_r φ_r herr_r hl_g hs_g φ_g herr_g
          induction rest with
          | nil => exact one_mem _
          | cons g' rest' ih' => exact mul_mem (evalLocalGate_mem_unitary g') ih'
        refine ⟨?_, ?_, φ_g + φ_r, ?_⟩
        · simp only [List.flatMap_cons, List.length_append, List.length_cons]
          calc _ ≤ ctrlLocalGateCount fsk p_g + rest.length * ctrlLocalGateCount fsk p_g := Nat.add_le_add hl_g hl_r
            _ = (rest.length + 1) * ctrlLocalGateCount fsk p_g := by ring
        · simp only [List.map_cons, List.sum_cons, List.length_cons]
          calc _ ≤ ctrlLocalBitOps fsk p_g + rest.length * ctrlLocalBitOps fsk p_g := Nat.add_le_add hs_g hs_r
            _ = (rest.length + 1) * ctrlLocalBitOps fsk p_g := by ring
        · simp only [List.flatMap_cons, List.map_cons, List.prod_cons, List.length_cons]
          rw [ctrlEmbeddedMat_mul ctrl emb hctrl]
          calc _ ≤ (2 : ℝ) ^ (-(p_g : ℝ)) + (rest.length : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ)) :=
                (phase_word_mul_sub_le _ _ φ_g φ_r (ctrlEmbeddedMat_mem_unitary ctrl emb hctrl hU_rest)).trans
                  (add_le_add herr_g herr_r)
            _ = ((rest.length + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ)) := by push_cast; ring

def idxCommonClockGroupEncWord {M a n S N J q_b q_D : ℕ}
    (fsk : FiniteSynthSpec) (p_g : ℕ) (q_M : ℕ) (hqM : M ≤ 2 ^ q_M)
    (ctrl : Fin N) (emb : Fin (idxLocalTotal q_M J q_b q_D a n) ↪ Fin N)
    (hctrl : ∀ r, ctrl ≠ emb r) (g : Fin J)
    (C : Selector M a n S) : List (CliffordTGate N) :=
  let embCC := (idxCCEmb q_M J q_b q_D a n).trans emb
  let w_prep := embedCliffordTWord embCC (ccPrepWord (a := a + q_M + 1) g)
  let w_pad := ccCtrlPadWord (J := J) (q_b := q_b) (q_D := q_D) (a := a + q_M + 1) (n := n)
    ctrl embCC (fun r => hctrl (idxCCEmb q_M J q_b q_D a n r))
  let w_sel := (C.gates q_M J q_b q_D hqM g).flatMap (compiledCtrlLocalGateWord fsk p_g ctrl emb hctrl)
  adjointCliffordTWord w_prep ++ (w_pad ++ w_sel) ++ w_prep

def idxCommonClockGroupEncTarget {M a n S J q_b q_D : ℕ}
    (q_M : ℕ) (hqM : M ≤ 2 ^ q_M) (g : Fin J) (C : Selector M a n S) :
    Matrix (QubitVec (idxLocalTotal q_M J q_b q_D a n))
      (QubitVec (idxLocalTotal q_M J q_b q_D a n)) ℂ :=
  let P := liftSubsetMat (idxCCEmb q_M J q_b q_D a n) (evalCliffordTWord (ccPrepWord (a := a + q_M + 1) g))
  let Pad := liftSubsetMat (idxCCEmb q_M J q_b q_D a n) (evalCliffordTWord (ccLocalPadWord J q_b q_D (a + q_M + 1) n))
  let Sel := ((C.gates q_M J q_b q_D hqM g).map evalLocalGate).prod
  Pᴴ * (Pad * Sel) * P

private lemma evalCliffordTWord_ccPrep_preserves_shAnc {J q_b q_D a_ext n : ℕ} (g : Fin J)
    (dv : QubitVec (ccDataWidth J q_b q_D n)) (z : QubitVec (ccLocalTotal J q_b q_D a_ext n))
    (hne : evalCliffordTWord (ccPrepWord (a := a_ext) g) z
      (splitAddEquiv (ccAncWidth q_b q_D a_ext) (ccDataWidth J q_b q_D n) (0, dv)) ≠ 0) :
    ∀ r : Fin a_ext, z (ccShAncEmb J q_b q_D a_ext n r) = 0 := by
  set x0 := splitAddEquiv (ccAncWidth q_b q_D a_ext) (ccDataWidth J q_b q_D n) (0, dv)
  obtain ⟨π_rt, hrt_eval, hrt_out, _⟩ := evalCliffordTWord_route q_b n
    (ccURegEmb J q_b q_D a_ext n) (ccGroupSlots g)
    (fun k s q h => by
      have hv := congrArg Fin.val h; simp only [ccGroupSlots, offsetEmb_apply, ccAncWidth] at hv
      have := k.isLt; omega)
    (ccGroupSlots_inj g)
  obtain ⟨π_lt, hlt_eval, hlt_clean⟩ := evalCliffordTWord_ltCmp q_D
    (ccVRegEmb J q_b q_D a_ext n) (ccJRegEmb J q_b q_D a_ext n)
    (ccEnCC J q_b q_D a_ext n) (ccBorEmb J q_b q_D a_ext n)
    (ccS1 J q_b q_D a_ext n) (ccS2 J q_b q_D a_ext n)
    (ccBorEmb J q_b q_D a_ext n).injective
    (offsetEmb_disj _ _ (Or.inl (by omega)))
    (offsetEmb_disj _ _ (Or.inr (by unfold ccAncWidth; omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (offsetEmb_ne_wire _ _ (Or.inl (by unfold ccAncWidth; omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (offsetEmb_ne_wire _ _ (Or.inl (by unfold ccAncWidth; omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (offsetEmb_ne_wire _ _ (Or.inl (by unfold ccAncWidth; omega)))
    (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
    (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
  have hprep_eq : evalCliffordTWord (ccPrepWord (a := a_ext) g) =
      permMat π_rt * permMat π_lt *
        (evalCliffordTWord (hadamardLayerWord (ccVRegEmb J q_b q_D a_ext n)) *
         evalCliffordTWord (hadamardLayerWord (ccURegEmb J q_b q_D a_ext n))) := by
    simp only [ccPrepWord, evalCliffordTWord_append, hrt_eval, hlt_eval, Matrix.mul_assoc]
  rw [hprep_eq, permMat_mul, Matrix.mul_apply] at hne
  have hex : ∃ w : QubitVec (ccLocalTotal J q_b q_D a_ext n),
      permMat (π_lt.trans π_rt) z w ≠ 0 ∧
      (evalCliffordTWord (hadamardLayerWord (ccVRegEmb J q_b q_D a_ext n)) *
       evalCliffordTWord (hadamardLayerWord (ccURegEmb J q_b q_D a_ext n))) w x0 ≠ 0 := by
    by_contra hall; push Not at hall
    apply hne; refine Finset.sum_eq_zero fun w _ => ?_
    by_cases h1 : permMat (π_lt.trans π_rt) z w = 0
    · rw [h1, zero_mul]
    · rw [hall w h1, mul_zero]
  obtain ⟨w, hzw, hwx⟩ := hex
  have hz_eq : z = π_rt (π_lt w) := by
    simp only [permMat] at hzw
    by_contra hne_z; exact hzw (ite_neg'' hne_z _ _)
  rw [Matrix.mul_apply] at hwx
  have hex2 : ∃ w1 : QubitVec (ccLocalTotal J q_b q_D a_ext n),
      evalCliffordTWord (hadamardLayerWord (ccVRegEmb J q_b q_D a_ext n)) w w1 ≠ 0 ∧
      evalCliffordTWord (hadamardLayerWord (ccURegEmb J q_b q_D a_ext n)) w1 x0 ≠ 0 := by
    by_contra hall; push Not at hall
    apply hwx; refine Finset.sum_eq_zero fun w1 _ => ?_
    by_cases h1 : evalCliffordTWord (hadamardLayerWord (ccVRegEmb J q_b q_D a_ext n)) w w1 = 0
    · rw [h1, zero_mul]
    · rw [hall w1 h1, mul_zero]
  obtain ⟨w1, hw_v, hw1_u⟩ := hex2
  rw [evalCliffordTWord_hadamardLayer _ (ccVRegEmb J q_b q_D a_ext n).injective] at hw_v
  rw [evalCliffordTWord_hadamardLayer _ (ccURegEmb J q_b q_D a_ext n).injective] at hw1_u
  have hout_v : ∀ u, u ∉ Set.range (ccVRegEmb J q_b q_D a_ext n) → w u = w1 u := by
    by_contra hn; exact hw_v (ite_neg'' hn _ _)
  have hout_u : ∀ u, u ∉ Set.range (ccURegEmb J q_b q_D a_ext n) → w1 u = x0 u := by
    by_contra hn; exact hw1_u (ite_neg'' hn _ _)
  have hx0_anc : ∀ u : Fin (ccLocalTotal J q_b q_D a_ext n), u.val < ccAncWidth q_b q_D a_ext → x0 u = 0 := fun u hu => by
    simp [x0, splitAddEquiv, hu]
  have hw_anc_eq : ∀ u : Fin (ccLocalTotal J q_b q_D a_ext n),
      u ∉ Set.range (ccVRegEmb J q_b q_D a_ext n) →
      u ∉ Set.range (ccURegEmb J q_b q_D a_ext n) →
      u.val < ccAncWidth q_b q_D a_ext → w u = 0 := fun u hv hu ha => by
    rw [hout_v u hv, hout_u u hu, hx0_anc u ha]
  have hlt_w : π_lt w = Function.update w (ccEnCC J q_b q_D a_ext n)
      (if qubitVecToNat (fun r => w (ccVRegEmb J q_b q_D a_ext n r)) <
          qubitVecToNat (fun r => w (ccJRegEmb J q_b q_D a_ext n r))
        then 1 - w (ccEnCC J q_b q_D a_ext n) else w (ccEnCC J q_b q_D a_ext n)) := by
    apply hlt_clean w
    · intro k; exact hw_anc_eq _
        (fun ⟨r, hr⟩ => offsetEmb_disj _ _ (Or.inl (by omega)) r k hr)
        (fun ⟨r, hr⟩ => offsetEmb_disj _ _ (Or.inl (by omega)) r k hr)
        (by rw [offsetEmb_apply]; unfold ccAncWidth; have := k.isLt; omega)
    · exact hw_anc_eq _
        (fun ⟨r, hr⟩ => offsetEmb_ne_wire _ _ (Or.inr (by omega)) r hr.symm)
        (fun ⟨r, hr⟩ => offsetEmb_ne_wire _ _ (Or.inr (by omega)) r hr.symm)
        (by change a_ext + q_b + q_D + (q_D + 1) < ccAncWidth q_b q_D a_ext; unfold ccAncWidth; omega)
    · exact hw_anc_eq _
        (fun ⟨r, hr⟩ => offsetEmb_ne_wire _ _ (Or.inr (by omega)) r hr.symm)
        (fun ⟨r, hr⟩ => offsetEmb_ne_wire _ _ (Or.inr (by omega)) r hr.symm)
        (by change a_ext + q_b + q_D + (q_D + 1) + 1 < ccAncWidth q_b q_D a_ext; unfold ccAncWidth; omega)
  intro r
  rw [hz_eq, hrt_out _ _ (fun s q h => by
      have hv := congrArg Fin.val h; simp only [ccGroupSlots, offsetEmb_apply, ccAncWidth] at hv
      have := r.isLt; omega),
    hlt_w, Function.update_of_ne (offsetEmb_ne_wire _ _ (Or.inr (by omega)) r).symm]
  exact hw_anc_eq _
    (fun ⟨s, hs⟩ => offsetEmb_disj _ _ (Or.inr (by omega)) s r hs)
    (fun ⟨s, hs⟩ => offsetEmb_disj _ _ (Or.inr (by omega)) s r hs)
    (by rw [offsetEmb_apply]; unfold ccAncWidth; have := r.isLt; omega)

theorem evalCliffordTWord_idxCommonClockGroupEnc {M a n S N J q_b q_D : ℕ}
    (fsk : FiniteSynthSpec) (p_g : ℕ) (hp_g : 1 ≤ p_g) (q_M : ℕ) (hqM : M ≤ 2 ^ q_M)
    (hwidth : q_M = Nat.clog 2 M)
    (ctrl : Fin N) (emb : Fin (idxLocalTotal q_M J q_b q_D a n) ↪ Fin N)
    (hctrl : ∀ r, ctrl ≠ emb r) (g : Fin J)
    (C : Selector M a n S)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO : ∀ i, zeroBlock (evalLocalCircuit (C.ref i)) = (O i).mat) :
    let w_idx := idxCommonClockGroupEncWord fsk p_g q_M hqM ctrl emb hctrl g C
    let U_idx := idxCommonClockGroupEncTarget (J := J) (q_b := q_b) (q_D := q_D) q_M hqM g C
    w_idx.length ≤ M * (S * ctrlLocalGateCount fsk p_g + 108 * q_M + 12) +
        34 * (2 ^ q_b - 1) * n + 98 * q_D + 2 * q_b + 29 ∧
    U_idx ∈ Matrix.unitaryGroup (QubitVec (idxLocalTotal q_M J q_b q_D a n)) ℂ ∧
    (∃ φ : ℝ,
      ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w_idx -
        ctrlEmbeddedMat ctrl emb U_idx‖ ≤ (M : ℝ) * (S : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ))) ∧
    zeroBlock (fun p q : QubitVec (idxAncWidth q_M q_b q_D a) × QubitVec (idxDataWidth q_M J q_b q_D n) =>
      U_idx (splitAddEquiv (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n) p)
        (splitAddEquiv (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n) q)) =
      (idxCommonClockGroupHerm g O).mat := by
  intro w_idx U_idx
  set embCC := (idxCCEmb q_M J q_b q_D a n).trans emb
  set P_cc := evalCliffordTWord (ccPrepWord (J := J) (q_b := q_b) (q_D := q_D) (a := a + q_M + 1) (n := n) g)
  set Pad_cc := evalCliffordTWord (ccLocalPadWord J q_b q_D (a + q_M + 1) n)
  set P := liftSubsetMat (idxCCEmb q_M J q_b q_D a n) P_cc
  set Pad := liftSubsetMat (idxCCEmb q_M J q_b q_D a n) Pad_cc
  let gates := C.gates q_M J q_b q_D hqM g
  set Sel := (gates.map evalLocalGate).prod
  have hlen_sel := C.budget q_M J q_b q_D hqM g hwidth
  obtain ⟨hl, _, φ₀, hφ₀⟩ := compileSelector fsk p_g hp_g ctrl emb hctrl gates
  have hu_sel : Sel ∈ Matrix.unitaryGroup (QubitVec (idxLocalTotal q_M J q_b q_D a n)) ℂ := by
    suffices ∀ L : List (LocalGate (idxLocalTotal q_M J q_b q_D a n)),
        (L.map evalLocalGate).prod ∈ Matrix.unitaryGroup (QubitVec (idxLocalTotal q_M J q_b q_D a n)) ℂ from this gates
    intro L
    induction L with
    | nil => exact one_mem _
    | cons gate rest ih => exact mul_mem (evalLocalGate_mem_unitary gate) ih
  have hP_u : P ∈ Matrix.unitaryGroup (QubitVec (idxLocalTotal q_M J q_b q_D a n)) ℂ :=
    liftSubsetMat_mem_unitary _ (evalCliffordTWord_mem_unitary _)
  have hPH_u : Pᴴ ∈ Matrix.unitaryGroup (QubitVec (idxLocalTotal q_M J q_b q_D a n)) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
    exact (Matrix.mem_unitaryGroup_iff').mp hP_u
  have hPad_u : Pad ∈ Matrix.unitaryGroup (QubitVec (idxLocalTotal q_M J q_b q_D a n)) ℂ :=
    liftSubsetMat_mem_unitary _ (evalCliffordTWord_mem_unitary _)
  have hU_idx_u : U_idx ∈ Matrix.unitaryGroup (QubitVec (idxLocalTotal q_M J q_b q_D a n)) ℂ :=
    Submonoid.mul_mem _ (Submonoid.mul_mem _ hPH_u (Submonoid.mul_mem _ hPad_u hu_sel)) hP_u
  -- Length bound
  have hprep_len := ccPrepWord_length (J := J) (q_b := q_b) (q_D := q_D) (a := a + q_M + 1) (n := n) g
  have hpad_len := ccCtrlPadWord_length (J := J) (q_b := q_b) (q_D := q_D) (a := a + q_M + 1) (n := n)
      ctrl embCC (fun r => hctrl (idxCCEmb q_M J q_b q_D a n r))
  have hlen : w_idx.length ≤ M * (S * ctrlLocalGateCount fsk p_g + 108 * q_M + 12) +
      34 * (2 ^ q_b - 1) * n + 98 * q_D + 2 * q_b + 29 := by
    simp only [w_idx, idxCommonClockGroupEncWord, List.length_append, adjointCliffordTWord_length,
      embedCliffordTWord_length]
    have h1 : ((C.gates q_M J q_b q_D hqM g).flatMap (compiledCtrlLocalGateWord fsk p_g ctrl emb hctrl)).length ≤
        M * (S * ctrlLocalGateCount fsk p_g + 108 * q_M + 12) := by
      refine hl.trans ((Nat.mul_le_mul_right _ hlen_sel).trans ?_)
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (by omega)
    change (ccPrepWord (a := a + q_M + 1) g).length +
      ((ccCtrlPadWord ctrl embCC (fun r => hctrl (idxCCEmb q_M J q_b q_D a n r))).length + _) +
      (ccPrepWord (a := a + q_M + 1) g).length ≤ _
    rw [hpad_len, hprep_len]
    have h17 : 2 * (17 * (2 ^ q_b - 1) * n) = 34 * (2 ^ q_b - 1) * n := by ring
    omega
  -- Operator-norm error bound
  have herr : ∃ φ : ℝ,
      ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w_idx -
        ctrlEmbeddedMat ctrl emb U_idx‖ ≤ (M : ℝ) * (S : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ)) := by
    let φ := φ₀
    have hφ : ‖Complex.exp (Complex.I * (φ : ℂ)) •
        evalCliffordTWord (gates.flatMap (compiledCtrlLocalGateWord fsk p_g ctrl emb hctrl)) -
        ctrlEmbeddedMat ctrl emb Sel‖ ≤ (M : ℝ) * (S : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ)) := by
      exact hφ₀.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hlen_sel) (by positivity))
    refine ⟨φ, ?_⟩
    have hpad_cc_eval : evalCliffordTWord (ccCtrlPadWord (J := J) (q_b := q_b) (q_D := q_D)
        (a := a + q_M + 1) (n := n) ctrl embCC (fun r => hctrl (idxCCEmb q_M J q_b q_D a n r))) =
        ctrlEmbeddedMat ctrl embCC Pad_cc := by
      have henc_ne : ccEnCC J q_b q_D (a + q_M + 1) n ≠ ccPad J q_b q_D (a + q_M + 1) n := by
        intro h; have := congrArg Fin.val h; dsimp only at this; omega
      have hpad_local : Pad_cc =
          permMat (Equiv.mk
            (fun x : QubitVec (ccLocalTotal J q_b q_D (a + q_M + 1) n) =>
              Function.update x (ccPad J q_b q_D (a + q_M + 1) n)
                (if x (ccEnCC J q_b q_D (a + q_M + 1) n) = 0 then
                  1 - x (ccPad J q_b q_D (a + q_M + 1) n) else x (ccPad J q_b q_D (a + q_M + 1) n)))
            (fun x : QubitVec (ccLocalTotal J q_b q_D (a + q_M + 1) n) =>
              Function.update x (ccPad J q_b q_D (a + q_M + 1) n)
                (if x (ccEnCC J q_b q_D (a + q_M + 1) n) = 0 then
                  1 - x (ccPad J q_b q_D (a + q_M + 1) n) else x (ccPad J q_b q_D (a + q_M + 1) n)))
            (fun x => by
              funext u; dsimp only
              by_cases hu : u = ccPad J q_b q_D (a + q_M + 1) n
              · subst hu; simp only [Function.update_self, Function.update_of_ne henc_ne]
                by_cases he : x (ccEnCC J q_b q_D (a + q_M + 1) n) = 0
                · rw [ite_pos'' he, ite_pos'' he]; rcases qbit_cases'' (x (ccPad J q_b q_D (a + q_M + 1) n)) with h | h <;> simp [h]
                · rw [ite_neg'' he, ite_neg'' he]
              · rw [Function.update_of_ne hu, Function.update_of_ne hu])
            (fun x => by
              funext u; dsimp only
              by_cases hu : u = ccPad J q_b q_D (a + q_M + 1) n
              · subst hu; simp only [Function.update_self, Function.update_of_ne henc_ne]
                by_cases he : x (ccEnCC J q_b q_D (a + q_M + 1) n) = 0
                · rw [ite_pos'' he, ite_pos'' he]; rcases qbit_cases'' (x (ccPad J q_b q_D (a + q_M + 1) n)) with h | h <;> simp [h]
                · rw [ite_neg'' he, ite_neg'' he]
              · rw [Function.update_of_ne hu, Function.update_of_ne hu])) := by
        simp only [Pad_cc, ccLocalPadWord, evalCliffordTWord_append, evalCliffordTWord_pauliX,
          evalCliffordTWord, evalCliffordTGate, Matrix.mul_one]
        rw [cnotQubitGate_eq_permMat _ _ henc_ne, permMat_mul, permMat_mul]
        congr 1; ext x u
        dsimp only [Equiv.trans_apply, Equiv.coe_fn_mk, flipBitEquiv, cnotEquiv]
        by_cases hu : u = ccPad J q_b q_D (a + q_M + 1) n
        · subst hu; simp only [Function.update_of_ne henc_ne.symm, Function.update_self, ↓reduceIte]
          rcases qbit_cases'' (x (ccEnCC J q_b q_D (a + q_M + 1) n)) with he | he <;>
            rcases qbit_cases'' (x (ccPad J q_b q_D (a + q_M + 1) n)) with hp | hp <;> simp [he, hp]
        · by_cases he : u = ccEnCC J q_b q_D (a + q_M + 1) n
          · subst he; simp only [Function.update_self, Function.update_of_ne henc_ne, henc_ne, ↓reduceIte]
            rcases qbit_cases'' (x (ccEnCC J q_b q_D (a + q_M + 1) n)) with h | h <;> simp [h]
          · simp only [Function.update_of_ne he, Function.update_of_ne hu, hu, ↓reduceIte]
      have hctrl_cc : ∀ r, ctrl ≠ embCC r := fun r => hctrl (idxCCEmb q_M J q_b q_D a n r)
      have hpad_ctrl : evalCliffordTWord (ccCtrlPadWord (J := J) (q_b := q_b) (q_D := q_D)
          (a := a + q_M + 1) (n := n) ctrl embCC hctrl_cc) =
          permMat (Equiv.mk
            (fun x : QubitVec N =>
              Function.update x (embCC (ccPad J q_b q_D (a + q_M + 1) n))
                (if x ctrl = 1 ∧ x (embCC (ccEnCC J q_b q_D (a + q_M + 1) n)) = 0 then
                  1 - x (embCC (ccPad J q_b q_D (a + q_M + 1) n)) else x (embCC (ccPad J q_b q_D (a + q_M + 1) n))))
            (fun x : QubitVec N =>
              Function.update x (embCC (ccPad J q_b q_D (a + q_M + 1) n))
                (if x ctrl = 1 ∧ x (embCC (ccEnCC J q_b q_D (a + q_M + 1) n)) = 0 then
                  1 - x (embCC (ccPad J q_b q_D (a + q_M + 1) n)) else x (embCC (ccPad J q_b q_D (a + q_M + 1) n))))
            (fun x => by
              funext u; dsimp only
              by_cases hu : u = embCC (ccPad J q_b q_D (a + q_M + 1) n)
              · subst hu
                simp only [Function.update_self, Function.update_of_ne (hctrl_cc _),
                  Function.update_of_ne (embCC.injective.ne henc_ne)]
                by_cases hc : x ctrl = 1 ∧ x (embCC (ccEnCC J q_b q_D (a + q_M + 1) n)) = 0
                · rw [ite_pos'' hc, ite_pos'' hc]; rcases qbit_cases'' (x (embCC (ccPad J q_b q_D (a + q_M + 1) n))) with h | h <;> simp [h]
                · rw [ite_neg'' hc, ite_neg'' hc]
              · rw [Function.update_of_ne hu, Function.update_of_ne hu])
            (fun x => by
              funext u; dsimp only
              by_cases hu : u = embCC (ccPad J q_b q_D (a + q_M + 1) n)
              · subst hu
                simp only [Function.update_self, Function.update_of_ne (hctrl_cc _),
                  Function.update_of_ne (embCC.injective.ne henc_ne)]
                by_cases hc : x ctrl = 1 ∧ x (embCC (ccEnCC J q_b q_D (a + q_M + 1) n)) = 0
                · rw [ite_pos'' hc, ite_pos'' hc]; rcases qbit_cases'' (x (embCC (ccPad J q_b q_D (a + q_M + 1) n))) with h | h <;> simp [h]
                · rw [ite_neg'' hc, ite_neg'' hc]
              · rw [Function.update_of_ne hu, Function.update_of_ne hu])) := by
        simp only [ccCtrlPadWord, evalCliffordTWord_append, evalCliffordTWord_pauliX,
          evalCliffordTWord_toffoli, permMat_mul]
        congr 1; ext x u
        dsimp only [Equiv.trans_apply, Equiv.coe_fn_mk, flipBitEquiv, toffoliEquiv]
        by_cases hu : u = embCC (ccPad J q_b q_D (a + q_M + 1) n)
        · subst hu
          simp only [Function.update_of_ne (embCC.injective.ne henc_ne.symm), Function.update_self,
            Function.update_of_ne (hctrl_cc _), ↓reduceIte]
          rcases qbit_cases'' (x ctrl) with hc | hc <;>
            rcases qbit_cases'' (x (embCC (ccEnCC J q_b q_D (a + q_M + 1) n))) with he | he <;>
            rcases qbit_cases'' (x (embCC (ccPad J q_b q_D (a + q_M + 1) n))) with hp | hp <;> simp [hc, he, hp]
        · by_cases he : u = embCC (ccEnCC J q_b q_D (a + q_M + 1) n)
          · subst he
            simp only [Function.update_self, Function.update_of_ne (embCC.injective.ne henc_ne),
              embCC.injective.ne henc_ne, ↓reduceIte]
            rcases qbit_cases'' (x (embCC (ccEnCC J q_b q_D (a + q_M + 1) n))) with h | h <;> simp [h]
          · simp only [Function.update_of_ne he, Function.update_of_ne hu, hu, ↓reduceIte]
      rw [hpad_ctrl, hpad_local]; ext y x
      simp only [permMat, ctrlEmbeddedMat, liftSubsetMat, Equiv.coe_fn_mk]
      by_cases h1 : y ctrl = 1 ∧ x ctrl = 1
      · rw [ite_pos'' h1]
        have hiff : (y = Function.update x (embCC (ccPad J q_b q_D (a + q_M + 1) n))
            (if x ctrl = 1 ∧ x (embCC (ccEnCC J q_b q_D (a + q_M + 1) n)) = 0 then
              1 - x (embCC (ccPad J q_b q_D (a + q_M + 1) n)) else x (embCC (ccPad J q_b q_D (a + q_M + 1) n)))) ↔
            ((∀ j, j ∉ Set.range embCC → y j = x j) ∧
             (fun i => y (embCC i)) = Function.update (fun i => x (embCC i)) (ccPad J q_b q_D (a + q_M + 1) n)
               (if x (embCC (ccEnCC J q_b q_D (a + q_M + 1) n)) = 0 then
                 1 - x (embCC (ccPad J q_b q_D (a + q_M + 1) n)) else x (embCC (ccPad J q_b q_D (a + q_M + 1) n)))) := by
          constructor
          · intro hy; subst hy
            refine ⟨fun j hj => Function.update_of_ne (fun h => hj ⟨ccPad J q_b q_D (a + q_M + 1) n, h.symm⟩) _ _,
              funext fun i => ?_⟩
            by_cases hi : i = ccPad J q_b q_D (a + q_M + 1) n
            · subst hi; simp [h1.2]
            · rw [Function.update_of_ne (embCC.injective.ne hi), Function.update_of_ne hi]
          · rintro ⟨ho, hin⟩; funext u
            by_cases hu : u ∈ Set.range embCC
            · obtain ⟨i, rfl⟩ := hu; have hi := congrFun hin i
              by_cases hip : i = ccPad J q_b q_D (a + q_M + 1) n
              · subst hip; simpa [h1.2] using hi
              · rw [Function.update_of_ne (embCC.injective.ne hip)]; simpa [hip] using hi
            · rw [Function.update_of_ne (fun h => hu ⟨ccPad J q_b q_D (a + q_M + 1) n, h.symm⟩)]; exact ho u hu
        by_cases hy : y = Function.update x (embCC (ccPad J q_b q_D (a + q_M + 1) n))
            (if x ctrl = 1 ∧ x (embCC (ccEnCC J q_b q_D (a + q_M + 1) n)) = 0 then
              1 - x (embCC (ccPad J q_b q_D (a + q_M + 1) n)) else x (embCC (ccPad J q_b q_D (a + q_M + 1) n)))
        · have h2 := hiff.mp hy; rw [ite_pos'' hy, ite_pos'' h2.1, ite_pos'' h2.2]
        · rw [ite_neg'' hy]
          by_cases ho : ∀ j, j ∉ Set.range embCC → y j = x j
          · rw [ite_pos'' ho, ite_neg'' (fun hin => hy (hiff.mpr ⟨ho, hin⟩))]
          · rw [ite_neg'' ho]
      · rw [ite_neg'' h1]
        by_cases hx1 : x ctrl = 1
        · have hy0 : y ctrl ≠ 1 := fun hy1 => h1 ⟨hy1, hx1⟩
          have hne1 : y ≠ x := fun h => hy0 (h ▸ hx1)
          have hne2 : y ≠ Function.update x (embCC (ccPad J q_b q_D (a + q_M + 1) n))
              (if x ctrl = 1 ∧ x (embCC (ccEnCC J q_b q_D (a + q_M + 1) n)) = 0 then
                1 - x (embCC (ccPad J q_b q_D (a + q_M + 1) n)) else x (embCC (ccPad J q_b q_D (a + q_M + 1) n))) := by
            intro h; apply hy0
            have := congrFun h ctrl; rw [Function.update_of_ne (hctrl_cc _), hx1] at this; exact this
          rw [ite_neg'' hne2, ite_neg'' hne1]
        · simp only [hx1, false_and, ↓reduceIte, Function.update_eq_self]
    have hpad_eval : evalCliffordTWord (ccCtrlPadWord (J := J) (q_b := q_b) (q_D := q_D)
        (a := a + q_M + 1) (n := n) ctrl embCC (fun r => hctrl (idxCCEmb q_M J q_b q_D a n r))) =
        ctrlEmbeddedMat ctrl emb Pad := by
      rw [hpad_cc_eval]
      -- `ctrlEmbeddedMat ctrl (idxCCEmb.trans emb) Pad_cc = ctrlEmbeddedMat ctrl emb (liftSubsetMat idxCCEmb Pad_cc)`
      ext y x
      simp only [ctrlEmbeddedMat, Pad, liftSubsetMat]
      by_cases h1 : y ctrl = 1 ∧ x ctrl = 1
      · rw [ite_pos'' h1, ite_pos'' h1]
        have hiff : (∀ j, j ∉ Set.range embCC → y j = x j) ↔
            ((∀ j, j ∉ Set.range emb → y j = x j) ∧
             (∀ i, i ∉ Set.range (idxCCEmb q_M J q_b q_D a n) → y (emb i) = x (emb i))) := by
          constructor
          · intro h
            refine ⟨fun j hj => h j (fun ⟨r, hr⟩ => hj ⟨idxCCEmb q_M J q_b q_D a n r, hr⟩),
              fun i hi => h (emb i) (fun ⟨r, hr⟩ => hi ⟨r, emb.injective hr⟩)⟩
          · rintro ⟨ho, hi⟩ j hj
            by_cases hje : j ∈ Set.range emb
            · obtain ⟨i, rfl⟩ := hje
              exact hi i (fun ⟨r, hr⟩ => hj ⟨r, congrArg emb hr⟩)
            · exact ho j hje
        by_cases hc : ∀ j, j ∉ Set.range embCC → y j = x j
        · have hp := hiff.mp hc
          rw [ite_pos'' hc, ite_pos'' hp.1, ite_pos'' hp.2]; rfl
        · rw [ite_neg'' hc]
          by_cases ho : ∀ j, j ∉ Set.range emb → y j = x j
          · rw [ite_pos'' ho, ite_neg'' (fun hi => hc (hiff.mpr ⟨ho, hi⟩))]
          · rw [ite_neg'' ho]
      · rw [ite_neg'' h1, ite_neg'' h1]
    have hprep_eval : evalCliffordTWord (embedCliffordTWord embCC (ccPrepWord (a := a + q_M + 1) g)) =
        liftSubsetMat emb P := by
      rw [evalCliffordTWord_embed]
      -- `liftSubsetMat (idxCCEmb.trans emb) P_cc = liftSubsetMat emb (liftSubsetMat idxCCEmb P_cc)`
      ext y x
      simp only [liftSubsetMat, P, embCC]
      have hiff : (∀ j, j ∉ Set.range ((idxCCEmb q_M J q_b q_D a n).trans emb) → y j = x j) ↔
          ((∀ j, j ∉ Set.range emb → y j = x j) ∧
           (∀ i, i ∉ Set.range (idxCCEmb q_M J q_b q_D a n) → y (emb i) = x (emb i))) := by
        constructor
        · intro h
          refine ⟨fun j hj => h j (fun ⟨r, hr⟩ => hj ⟨idxCCEmb q_M J q_b q_D a n r, hr⟩),
            fun i hi => h (emb i) (fun ⟨r, hr⟩ => hi ⟨r, emb.injective hr⟩)⟩
        · rintro ⟨ho, hi⟩ j hj
          by_cases hje : j ∈ Set.range emb
          · obtain ⟨i, rfl⟩ := hje
            exact hi i (fun ⟨r, hr⟩ => hj ⟨r, congrArg emb hr⟩)
          · exact ho j hje
      by_cases hc : ∀ j, j ∉ Set.range ((idxCCEmb q_M J q_b q_D a n).trans emb) → y j = x j
      · have hp := hiff.mp hc; rw [ite_pos'' hc, ite_pos'' hp.1, ite_pos'' hp.2]; rfl
      · rw [ite_neg'' hc]
        by_cases ho : ∀ j, j ∉ Set.range emb → y j = x j
        · rw [ite_pos'' ho, ite_neg'' (fun hi => hc (hiff.mpr ⟨ho, hi⟩))]
        · rw [ite_neg'' ho]
    set w_sel := (C.gates q_M J q_b q_D hqM g).flatMap (compiledCtrlLocalGateWord fsk p_g ctrl emb hctrl)
    have hmid_err : ‖Complex.exp (Complex.I * (φ : ℂ)) •
        evalCliffordTWord (ccCtrlPadWord ctrl embCC (fun r => hctrl (idxCCEmb q_M J q_b q_D a n r)) ++ w_sel) -
        ctrlEmbeddedMat ctrl emb (Pad * Sel)‖ ≤ (M : ℝ) * (S : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ)) := by
      rw [evalCliffordTWord_append, hpad_eval, ctrlEmbeddedMat_mul ctrl emb hctrl]
      have hrew : Complex.exp (Complex.I * (φ : ℂ)) •
            (ctrlEmbeddedMat ctrl emb Pad * evalCliffordTWord w_sel) -
          ctrlEmbeddedMat ctrl emb Pad * ctrlEmbeddedMat ctrl emb Sel =
          ctrlEmbeddedMat ctrl emb Pad *
            (Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w_sel - ctrlEmbeddedMat ctrl emb Sel) := by
        rw [Matrix.mul_sub, Matrix.mul_smul]
      rw [hrew]
      have hPadC := ctrlEmbeddedMat_mem_unitary ctrl emb hctrl hPad_u
      calc ‖ctrlEmbeddedMat ctrl emb Pad * (Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w_sel - ctrlEmbeddedMat ctrl emb Sel)‖
          ≤ ‖ctrlEmbeddedMat ctrl emb Pad‖ * ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w_sel - ctrlEmbeddedMat ctrl emb Sel‖ :=
            Matrix.l2_opNorm_mul _ _
        _ ≤ 1 * ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w_sel - ctrlEmbeddedMat ctrl emb Sel‖ :=
            mul_le_mul_of_nonneg_right (unitary_l2_opNorm_le_one hPadC) (norm_nonneg _)
        _ ≤ (M : ℝ) * (S : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ)) := by linarith [hφ]
    have hU_rew : ctrlEmbeddedMat ctrl emb U_idx =
        (liftSubsetMat emb P)ᴴ * ctrlEmbeddedMat ctrl emb (Pad * Sel) * liftSubsetMat emb P :=
      (liftSubsetMat_conj_ctrlEmbeddedMat ctrl emb hctrl hP_u (Pad * Sel)).symm
    rw [hU_rew]
    dsimp only [w_idx, idxCommonClockGroupEncWord]
    rw [evalCliffordTWord_append, evalCliffordTWord_append, evalCliffordTWord_adjoint, hprep_eval]
    have hrew : Complex.exp (Complex.I * (φ : ℂ)) •
          ((liftSubsetMat emb P)ᴴ *
            evalCliffordTWord (ccCtrlPadWord ctrl embCC (fun r => hctrl (idxCCEmb q_M J q_b q_D a n r)) ++ w_sel) *
            liftSubsetMat emb P) -
        (liftSubsetMat emb P)ᴴ * ctrlEmbeddedMat ctrl emb (Pad * Sel) * liftSubsetMat emb P =
        (liftSubsetMat emb P)ᴴ *
          (Complex.exp (Complex.I * (φ : ℂ)) •
            evalCliffordTWord (ccCtrlPadWord ctrl embCC (fun r => hctrl (idxCCEmb q_M J q_b q_D a n r)) ++ w_sel) -
           ctrlEmbeddedMat ctrl emb (Pad * Sel)) *
          liftSubsetMat emb P := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [hrew]
    have hLP_u := liftSubsetMat_mem_unitary emb hP_u
    have hLPH_u : (liftSubsetMat emb P)ᴴ ∈ Matrix.unitaryGroup (QubitVec N) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
      exact (Matrix.mem_unitaryGroup_iff').mp hLP_u
    calc ‖(liftSubsetMat emb P)ᴴ * _ * liftSubsetMat emb P‖
        ≤ ‖(liftSubsetMat emb P)ᴴ * _‖ * ‖liftSubsetMat emb P‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖(liftSubsetMat emb P)ᴴ‖ * ‖_‖) * 1 :=
          mul_le_mul (Matrix.l2_opNorm_mul _ _) (unitary_l2_opNorm_le_one hLP_u) (norm_nonneg _) (by positivity)
      _ ≤ (1 * ‖_‖) * 1 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (unitary_l2_opNorm_le_one hLPH_u) (norm_nonneg _)) zero_le_one
      _ ≤ (M : ℝ) * (S : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ)) := by linarith [hmid_err]
  -- Exact zero block via reduction to `evalCliffordTWord_commonClockGroupEncOf`!
  have hzb : zeroBlock (fun p q : QubitVec (idxAncWidth q_M q_b q_D a) × QubitVec (idxDataWidth q_M J q_b q_D n) =>
      U_idx (splitAddEquiv (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n) p)
        (splitAddEquiv (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n) q)) =
      (idxCommonClockGroupHerm g O).mat := by
    -- Helper: `liftSubsetMat idxCCEmb A` in `idxSplitAddrEquiv` coordinates is block-diagonal in `a_vec`!
    have hlift_cc : ∀ (A : Matrix (QubitVec (ccLocalTotal J q_b q_D (a + q_M + 1) n))
          (QubitVec (ccLocalTotal J q_b q_D (a + q_M + 1) n)) ℂ)
        (a1 a2 : QubitVec q_M) (z1 z2 : QubitVec (ccLocalTotal J q_b q_D (a + q_M + 1) n)),
        liftSubsetMat (idxCCEmb q_M J q_b q_D a n) A
          (idxSplitAddrEquiv q_M J q_b q_D a n (a1, z1))
          (idxSplitAddrEquiv q_M J q_b q_D a n (a2, z2)) =
        if a1 = a2 then A z1 z2 else 0 := by
      intro A a1 a2 z1 z2
      have hleft1 := (idxSplitAddrEquiv q_M J q_b q_D a n).left_inv (a1, z1)
      have hleft2 := (idxSplitAddrEquiv q_M J q_b q_D a n).left_inv (a2, z2)
      have hz1 : (fun r => idxSplitAddrEquiv q_M J q_b q_D a n (a1, z1) (idxCCEmb q_M J q_b q_D a n r)) = z1 :=
        congrArg Prod.snd hleft1
      have hz2 : (fun r => idxSplitAddrEquiv q_M J q_b q_D a n (a2, z2) (idxCCEmb q_M J q_b q_D a n r)) = z2 :=
        congrArg Prod.snd hleft2
      have ha1 : (fun r => idxSplitAddrEquiv q_M J q_b q_D a n (a1, z1) (idxAddrEmb q_M J q_b q_D a n r)) = a1 :=
        congrArg Prod.fst hleft1
      have ha2 : (fun r => idxSplitAddrEquiv q_M J q_b q_D a n (a2, z2) (idxAddrEmb q_M J q_b q_D a n r)) = a2 :=
        congrArg Prod.fst hleft2
      have hout_iff : (∀ u, u ∉ Set.range (idxCCEmb q_M J q_b q_D a n) →
            idxSplitAddrEquiv q_M J q_b q_D a n (a1, z1) u =
            idxSplitAddrEquiv q_M J q_b q_D a n (a2, z2) u) ↔ a1 = a2 := by
        constructor
        · intro h; rw [← ha1, ← ha2]; funext r
          apply h (idxAddrEmb q_M J q_b q_D a n r); rintro ⟨s, hs⟩
          have hv := congrArg Fin.val hs
          rw [idxCCEmb_val, offsetEmb_apply] at hv
          split_ifs at hv <;> have := r.isLt <;> omega
        · rintro rfl u hu
          by_cases h1 : u.val < idxAncWidth q_M q_b q_D a
          · exfalso
            refine hu ⟨⟨u.val, by unfold ccLocalTotal idxAncWidth at *; omega⟩, Fin.ext ?_⟩
            rw [idxCCEmb_val]; dsimp only; rw [ite_pos'' h1]
          · by_cases h2 : u.val < idxAncWidth q_M q_b q_D a + q_M
            · simp [idxSplitAddrEquiv, h1, h2]
            · exfalso
              have hnot : ¬ (u.val - q_M < idxAncWidth q_M q_b q_D a) := by omega
              refine hu ⟨⟨u.val - q_M, by have := u.isLt; unfold idxLocalTotal idxDataWidth ccLocalTotal idxAncWidth at *; omega⟩,
                Fin.ext ?_⟩
              rw [idxCCEmb_val]; dsimp only; rw [ite_neg'' hnot]; omega
      simp only [liftSubsetMat, hz1, hz2]
      by_cases ha : a1 = a2
      · rw [ite_pos'' (hout_iff.mpr ha), ite_pos'' ha]
      · rw [ite_neg'' (mt hout_iff.mp ha), ite_neg'' ha]
    have hsplit_eq : ∀ (a_v : QubitVec q_M) (dv : QubitVec (ccDataWidth J q_b q_D n)),
        splitAddEquiv (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n)
          (0, splitAddEquiv q_M (ccDataWidth J q_b q_D n) (a_v, dv)) =
        idxSplitAddrEquiv q_M J q_b q_D a n
          (a_v, splitAddEquiv (ccAncWidth q_b q_D (a + q_M + 1)) (ccDataWidth J q_b q_D n) (0, dv)) := by
      intro a_v dv; funext u
      simp only [splitAddEquiv, idxSplitAddrEquiv, Equiv.coe_fn_mk]
      by_cases h1 : u.val < idxAncWidth q_M q_b q_D a
      · simp [h1]
      · by_cases h2 : u.val < idxAncWidth q_M q_b q_D a + q_M
        · have hsub : u.val - idxAncWidth q_M q_b q_D a < q_M := by omega
          simp [h1, h2, hsub]
        · have hsub : ¬ u.val - idxAncWidth q_M q_b q_D a < q_M := by omega
          have hcc : ¬ u.val - q_M < ccAncWidth q_b q_D (a + q_M + 1) := by unfold idxAncWidth at *; omega
          simp only [h1, h2, hsub, hcc, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp only; unfold idxAncWidth; omega
    have hsel_act := C.selects q_M J q_b q_D hqM g hwidth
    -- Embedding of `Fin (a + n)` into `Fin ((a + q_M + 1) + n)` (maps `< a` to `r`, `≥ a` to `r + q_M + 1`).
    let obsInShEmb : Fin (a + n) ↪ Fin ((a + q_M + 1) + n) :=
      { toFun := fun r => if h : r.val < a then ⟨r.val, by omega⟩ else ⟨r.val + q_M + 1, by have := r.isLt; omega⟩
        inj' := fun r₁ r₂ h => by
          have hv := congrArg Fin.val h; dsimp only at hv
          by_cases h1 : r₁.val < a <;> by_cases h2 : r₂.val < a
          · simp only [h1, h2, ↓reduceDIte] at hv; exact Fin.ext hv
          · simp only [h1, h2, ↓reduceDIte] at hv; exfalso; omega
          · simp only [h1, h2, ↓reduceDIte] at hv; exfalso; omega
          · simp only [h1, h2, ↓reduceDIte] at hv; exact Fin.ext (by omega) }
    have hobs_comp : obsInShEmb.trans ((ccShSlot0Emb (J := J) (q_b := q_b) (q_D := q_D) (a := a + q_M + 1) (n := n) g).trans
        (idxCCEmb q_M J q_b q_D a n)) = idxObsEmb g := by
      ext r
      rw [Function.Embedding.trans_apply, Function.Embedding.trans_apply, idxObsEmb_val]
      by_cases hr : r.val < a
      · have h1 : r.val < a + q_M + 1 := by omega
        have h2 : r.val < idxAncWidth q_M q_b q_D a := by unfold idxAncWidth ccAncWidth; omega
        have hobs_r : obsInShEmb r = ⟨r.val, by omega⟩ := by
          apply Fin.ext; change Fin.val (if h : r.val < a then _ else _) = r.val; simp only [hr, ↓reduceDIte]
        have hcc_r : (ccShSlot0Emb (J := J) (q_b := q_b) (q_D := q_D) (a := a + q_M + 1) (n := n) g (obsInShEmb r)).val = r.val := by
          rw [hobs_r]
          change Fin.val (if h : r.val < a + q_M + 1 then ccShAncEmb J q_b q_D (a + q_M + 1) n ⟨r.val, h⟩ else _) = r.val
          simp only [h1, ↓reduceDIte, offsetEmb_apply, zero_add]
        rw [idxCCEmb_val, hcc_r, ite_pos'' h2]
        simp only [hr, ↓reduceDIte]
      · have hobs_r : obsInShEmb r = ⟨r.val + q_M + 1, by have := r.isLt; omega⟩ := by
          apply Fin.ext; change Fin.val (if h : r.val < a then _ else _) = r.val + q_M + 1; simp only [hr, ↓reduceDIte]
        have h1 : ¬ r.val + q_M + 1 < a + q_M + 1 := by omega
        have hcc_r : ccShSlot0Emb (J := J) (q_b := q_b) (q_D := q_D) (a := a + q_M + 1) (n := n) g (obsInShEmb r) =
            ccGroupSlots (a := a + q_M + 1) g 0 ⟨r.val - a, by have := r.isLt; omega⟩ := by
          rw [hobs_r]
          change (if h : r.val + q_M + 1 < a + q_M + 1 then _ else
            ccGroupSlots (a := a + q_M + 1) g 0 ⟨r.val + q_M + 1 - (a + q_M + 1), by have := r.isLt; omega⟩) = _
          simp only [h1, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp only; omega
        rw [hcc_r]
        simp only [hr, ↓reduceDIte]
    -- Compute `zeroBlock` entrywise at `(u, v)`
    ext u v
    set p_u := (splitAddEquiv q_M (ccDataWidth J q_b q_D n)).symm u
    set p_v := (splitAddEquiv q_M (ccDataWidth J q_b q_D n)).symm v
    have hu_eq : u = splitAddEquiv q_M (ccDataWidth J q_b q_D n) (p_u.1, p_u.2) :=
      ((splitAddEquiv q_M (ccDataWidth J q_b q_D n)).apply_symm_apply u).symm
    have hv_eq : v = splitAddEquiv q_M (ccDataWidth J q_b q_D n) (p_v.1, p_v.2) :=
      ((splitAddEquiv q_M (ccDataWidth J q_b q_D n)).apply_symm_apply v).symm
    change U_idx (splitAddEquiv _ _ (0, u)) (splitAddEquiv _ _ (0, v)) =
      if p_u.1 = p_v.1 then (commonClockGroupHerm g (padObs O (qubitVecToNat p_u.1))).mat p_u.2 p_v.2 else 0
    rw [hu_eq, hv_eq, hsplit_eq, hsplit_eq]
    set y0 := splitAddEquiv (ccAncWidth q_b q_D (a + q_M + 1)) (ccDataWidth J q_b q_D n) (0, p_u.2)
    set x0 := splitAddEquiv (ccAncWidth q_b q_D (a + q_M + 1)) (ccDataWidth J q_b q_D n) (0, p_v.2)
    -- Expand `U_idx = Pᴴ * (Pad * Sel) * P` using `idxSplitAddrEquiv`!
    dsimp only [U_idx, idxCommonClockGroupEncTarget]
    change (Pᴴ * (Pad * Sel) * P) (idxSplitAddrEquiv q_M J q_b q_D a n (p_u.1, y0))
      (idxSplitAddrEquiv q_M J q_b q_D a n (p_v.1, x0)) = _
    rw [Matrix.mul_apply, ← Equiv.sum_comp (idxSplitAddrEquiv q_M J q_b q_D a n), Fintype.sum_prod_type]
    have hP_entry : ∀ a2 z2,
        P (idxSplitAddrEquiv q_M J q_b q_D a n (a2, z2)) (idxSplitAddrEquiv q_M J q_b q_D a n (p_v.1, x0)) =
        if a2 = p_v.1 then P_cc z2 x0 else 0 := fun a2 z2 => hlift_cc P_cc a2 p_v.1 z2 x0
    simp_rw [hP_entry]
    rw [Finset.sum_eq_single p_v.1]
    swap
    · intro a2 _ ha2; refine Finset.sum_eq_zero fun z2 _ => by simp [ha2]
    swap
    · simp
    simp only [↓reduceIte]
    -- Expand `(Pᴴ * (Pad * Sel)) (p_u.1, y0) (p_v.1, z2)`!
    have hstep_z2 : ∀ z2 : QubitVec (ccLocalTotal J q_b q_D (a + q_M + 1) n),
        (Pᴴ * (Pad * Sel)) (idxSplitAddrEquiv q_M J q_b q_D a n (p_u.1, y0))
          (idxSplitAddrEquiv q_M J q_b q_D a n (p_v.1, z2)) * P_cc z2 x0 =
        if p_u.1 = p_v.1 then
          let U_eff : Matrix (QubitVec ((a + q_M + 1) + n)) (QubitVec ((a + q_M + 1) + n)) ℂ :=
            if h : qubitVecToNat p_v.1 < M then
              liftSubsetMat obsInShEmb (evalLocalCircuitFlat (C.ref ⟨qubitVecToNat p_v.1, h⟩))
            else 1
          (P_ccᴴ * (Pad_cc * liftSubsetMat (ccShSlot0Emb (q_b := q_b) (q_D := q_D) (a := a + q_M + 1) (n := n) g) U_eff)) y0 z2 * P_cc z2 x0
        else 0 := by
      intro z2
      by_cases hPz2 : P_cc z2 x0 = 0
      · rw [hPz2, mul_zero]; split_ifs <;> simp
      · have hsh0 := evalCliffordTWord_ccPrep_preserves_shAnc g p_v.2 z2 hPz2
        have hz2_selAnc : ∀ r : Fin q_M, idxSplitAddrEquiv q_M J q_b q_D a n (p_v.1, z2)
            (idxSelAncEmb q_M J q_b q_D a n r) = 0 := fun r => by
          have h1 : (idxSelAncEmb q_M J q_b q_D a n r).val < idxAncWidth q_M q_b q_D a := by
            rw [offsetEmb_apply]; unfold idxAncWidth ccAncWidth; have := r.isLt; omega
          simp only [idxSplitAddrEquiv, Equiv.coe_fn_mk, h1, ↓reduceDIte]
          have hfin : (⟨(idxSelAncEmb q_M J q_b q_D a n r).val, by unfold ccLocalTotal idxAncWidth at *; omega⟩ :
              Fin (ccLocalTotal J q_b q_D (a + q_M + 1) n)) =
              ccShAncEmb J q_b q_D (a + q_M + 1) n ⟨a + r.val, by have := r.isLt; omega⟩ :=
            Fin.ext (by simp [offsetEmb_apply])
          rw [hfin]; exact hsh0 ⟨a + r.val, by have := r.isLt; omega⟩
        have hz2_selFlag : idxSplitAddrEquiv q_M J q_b q_D a n (p_v.1, z2)
            (idxSelFlag q_M J q_b q_D a n) = 0 := by
          have h1 : (idxSelFlag q_M J q_b q_D a n).val < idxAncWidth q_M q_b q_D a := by
            change a + q_M < idxAncWidth q_M q_b q_D a; unfold idxAncWidth ccAncWidth; omega
          simp only [idxSplitAddrEquiv, Equiv.coe_fn_mk, h1, ↓reduceDIte]
          have hfin : (⟨(idxSelFlag q_M J q_b q_D a n).val, by unfold ccLocalTotal idxAncWidth at *; omega⟩ :
              Fin (ccLocalTotal J q_b q_D (a + q_M + 1) n)) =
              ccShAncEmb J q_b q_D (a + q_M + 1) n ⟨a + q_M, by omega⟩ :=
            Fin.ext (by simp [offsetEmb_apply])
          rw [hfin]; exact hsh0 ⟨a + q_M, by omega⟩
        have hz2_addr : (fun r => idxSplitAddrEquiv q_M J q_b q_D a n (p_v.1, z2)
            (idxAddrEmb q_M J q_b q_D a n r)) = p_v.1 :=
          congrArg Prod.fst ((idxSplitAddrEquiv q_M J q_b q_D a n).left_inv (p_v.1, z2))
        -- Expand `Pᴴ * (Pad * Sel)` using `idxSplitAddrEquiv`!
        rw [Matrix.mul_apply, ← Equiv.sum_comp (idxSplitAddrEquiv q_M J q_b q_D a n), Fintype.sum_prod_type]
        have hPH_entry : ∀ a1 z1,
            Pᴴ (idxSplitAddrEquiv q_M J q_b q_D a n (p_u.1, y0))
              (idxSplitAddrEquiv q_M J q_b q_D a n (a1, z1)) =
            if a1 = p_u.1 then P_ccᴴ y0 z1 else 0 := fun a1 z1 => by
          change star (liftSubsetMat (idxCCEmb q_M J q_b q_D a n) P_cc
            (idxSplitAddrEquiv q_M J q_b q_D a n (a1, z1))
            (idxSplitAddrEquiv q_M J q_b q_D a n (p_u.1, y0))) = _
          rw [hlift_cc P_cc a1 p_u.1 z1 y0]
          split_ifs <;> simp [Matrix.conjTranspose_apply]
        simp_rw [hPH_entry]
        rw [Finset.sum_eq_single p_u.1]
        swap
        · intro a1 _ ha1; refine Finset.sum_eq_zero fun z1 _ => by simp [ha1]
        swap
        · simp
        simp only [↓reduceIte]
        -- Expand `(Pad * Sel) (p_u.1, z1) (p_v.1, z2)`!
        have hPadSel : ∀ z1 : QubitVec (ccLocalTotal J q_b q_D (a + q_M + 1) n),
            (Pad * Sel) (idxSplitAddrEquiv q_M J q_b q_D a n (p_u.1, z1))
              (idxSplitAddrEquiv q_M J q_b q_D a n (p_v.1, z2)) =
            if p_u.1 = p_v.1 then
              let U_eff : Matrix (QubitVec ((a + q_M + 1) + n)) (QubitVec ((a + q_M + 1) + n)) ℂ :=
                if h : qubitVecToNat p_v.1 < M then
                  liftSubsetMat obsInShEmb (evalLocalCircuitFlat (C.ref ⟨qubitVecToNat p_v.1, h⟩))
                else 1
              (Pad_cc * liftSubsetMat (ccShSlot0Emb (q_b := q_b) (q_D := q_D) (a := a + q_M + 1) (n := n) g) U_eff) z1 z2
            else 0 := by
          intro z1
          rw [Matrix.mul_apply, ← Equiv.sum_comp (idxSplitAddrEquiv q_M J q_b q_D a n), Fintype.sum_prod_type]
          have hPad_e : ∀ a' z',
              Pad (idxSplitAddrEquiv q_M J q_b q_D a n (p_u.1, z1))
                (idxSplitAddrEquiv q_M J q_b q_D a n (a', z')) =
              if p_u.1 = a' then Pad_cc z1 z' else 0 := fun a' z' => hlift_cc Pad_cc p_u.1 a' z1 z'
          simp_rw [hPad_e]
          rw [Finset.sum_eq_single p_u.1]
          swap
          · intro a' _ ha'; refine Finset.sum_eq_zero fun z' _ => by simp [Ne.symm ha']
          swap
          · simp
          simp only [↓reduceIte]
          have hSel_e : ∀ z' : QubitVec (ccLocalTotal J q_b q_D (a + q_M + 1) n),
              Sel (idxSplitAddrEquiv q_M J q_b q_D a n (p_u.1, z'))
                (idxSplitAddrEquiv q_M J q_b q_D a n (p_v.1, z2)) =
              if p_u.1 = p_v.1 then
                let U_eff : Matrix (QubitVec ((a + q_M + 1) + n)) (QubitVec ((a + q_M + 1) + n)) ℂ :=
                  if h : qubitVecToNat p_v.1 < M then
                    liftSubsetMat obsInShEmb (evalLocalCircuitFlat (C.ref ⟨qubitVecToNat p_v.1, h⟩))
                  else 1
                liftSubsetMat (ccShSlot0Emb (q_b := q_b) (q_D := q_D) (a := a + q_M + 1) (n := n) g) U_eff z' z2
              else 0 := by
            intro z'
            dsimp only [Sel, gates]
            rw [hsel_act _ _ hz2_selAnc hz2_selFlag, hz2_addr]
            by_cases hlt : qubitVecToNat p_v.1 < M
            · simp only [hlt, ↓reduceDIte]
              have hcomp_lift : liftSubsetMat (idxObsEmb g) (evalLocalCircuitFlat (C.ref ⟨qubitVecToNat p_v.1, hlt⟩)) =
                  liftSubsetMat (idxCCEmb q_M J q_b q_D a n)
                    (liftSubsetMat (ccShSlot0Emb (q_b := q_b) (q_D := q_D) (a := a + q_M + 1) (n := n) g)
                      (liftSubsetMat obsInShEmb (evalLocalCircuitFlat (C.ref ⟨qubitVecToNat p_v.1, hlt⟩)))) := by
                have h1 : ∀ {d1 d2 d3 : ℕ} (f : Fin d1 ↪ Fin d2) (h : Fin d2 ↪ Fin d3)
                    (A : Matrix (QubitVec d1) (QubitVec d1) ℂ),
                    liftSubsetMat (f.trans h) A = liftSubsetMat h (liftSubsetMat f A) := by
                  intro d1 d2 d3 f h A; ext y x; simp only [liftSubsetMat]
                  have hiff : (∀ j, j ∉ Set.range (f.trans h) → y j = x j) ↔
                      ((∀ j, j ∉ Set.range h → y j = x j) ∧ ∀ i, i ∉ Set.range f → y (h i) = x (h i)) := by
                    constructor
                    · intro hh; refine ⟨fun j hj => hh j (fun ⟨r, hr⟩ => hj ⟨f r, hr⟩),
                        fun i hi => hh (h i) (fun ⟨r, hr⟩ => hi ⟨r, h.injective hr⟩)⟩
                    · rintro ⟨ho, hi⟩ j hj
                      by_cases hje : j ∈ Set.range h
                      · obtain ⟨i, rfl⟩ := hje; exact hi i (fun ⟨r, hr⟩ => hj ⟨r, congrArg h hr⟩)
                      · exact ho j hje
                  by_cases hc : ∀ j, j ∉ Set.range (f.trans h) → y j = x j
                  · have hp := hiff.mp hc; rw [ite_pos'' hc, ite_pos'' hp.1, ite_pos'' hp.2]; rfl
                  · rw [ite_neg'' hc]
                    by_cases ho : ∀ j, j ∉ Set.range h → y j = x j
                    · rw [ite_pos'' ho, ite_neg'' (fun hi => hc (hiff.mpr ⟨ho, hi⟩))]
                    · rw [ite_neg'' ho]
                rw [← hobs_comp, h1, h1]
              rw [hcomp_lift, hlift_cc]
            · simp only [hlt, ↓reduceDIte]
              have h1eq : (if idxSplitAddrEquiv q_M J q_b q_D a n (p_u.1, z') =
                    idxSplitAddrEquiv q_M J q_b q_D a n (p_v.1, z2) then (1 : ℂ) else 0) =
                  if p_u.1 = p_v.1 then (if z' = z2 then 1 else 0) else 0 := by
                by_cases hau : p_u.1 = p_v.1
                · rw [ite_pos'' hau]
                  by_cases hz : z' = z2
                  · rw [ite_pos'' hz, ite_pos'' (by rw [hau, hz])]
                  · rw [ite_neg'' hz, ite_neg'' (fun h => by
                      have hp := (idxSplitAddrEquiv q_M J q_b q_D a n).injective h
                      exact hz (congrArg Prod.snd hp))]
                · rw [ite_neg'' hau, ite_neg'' (fun h => by
                    have hp := (idxSplitAddrEquiv q_M J q_b q_D a n).injective h
                    exact hau (Prod.mk.inj hp).1)]
              rw [h1eq]
              by_cases hau : p_u.1 = p_v.1
              · rw [ite_pos'' hau, ite_pos'' hau]; simp only [liftSubsetMat_one, Matrix.one_apply]
              · rw [ite_neg'' hau, ite_neg'' hau]
          simp_rw [hSel_e]
          by_cases hau : p_u.1 = p_v.1
          · rw [ite_pos'' hau]; simp only [hau, ↓reduceIte]; rfl
          · rw [ite_neg'' hau]; simp only [hau, ↓reduceIte, mul_zero, Finset.sum_const_zero]
        simp_rw [hPadSel]
        by_cases hau : p_u.1 = p_v.1
        · rw [ite_pos'' hau]; simp only [hau, ↓reduceIte]; rfl
        · rw [ite_neg'' hau]; simp only [hau, ↓reduceIte, mul_zero, Finset.sum_const_zero, zero_mul]
    simp_rw [hstep_z2]
    by_cases hau : p_u.1 = p_v.1
    · simp only [hau, ↓reduceIte]
      set U_eff : Matrix (QubitVec ((a + q_M + 1) + n)) (QubitVec ((a + q_M + 1) + n)) ℂ :=
        if h : qubitVecToNat p_v.1 < M then
          liftSubsetMat obsInShEmb (evalLocalCircuitFlat (C.ref ⟨qubitVecToNat p_v.1, h⟩))
        else 1
      have hU_eff_u : U_eff ∈ Matrix.unitaryGroup (QubitVec ((a + q_M + 1) + n)) ℂ := by
        dsimp only [U_eff]; split_ifs with h
        · exact liftSubsetMat_mem_unitary _ (evalLocalCircuitFlat_mem_unitary _)
        · exact one_mem _
      have hU_eff_zb : zeroBlock (fun p q : QubitVec (a + q_M + 1) × QubitVec n =>
          U_eff (splitAddEquiv (a + q_M + 1) n p) (splitAddEquiv (a + q_M + 1) n q)) =
          (padObs O (qubitVecToNat p_v.1)).mat := by
        ext x1 x2
        dsimp only [U_eff, padObs, zeroBlock]
        by_cases h : qubitVecToNat p_v.1 < M
        · simp only [h, ↓reduceDIte]
          rw [← hO ⟨qubitVecToNat p_v.1, h⟩]
          change liftSubsetMat obsInShEmb (evalLocalCircuitFlat (C.ref ⟨qubitVecToNat p_v.1, h⟩))
              (splitAddEquiv (a + q_M + 1) n (0, x1)) (splitAddEquiv (a + q_M + 1) n (0, x2)) =
            evalLocalCircuitFlat (C.ref ⟨qubitVecToNat p_v.1, h⟩)
              (splitAddEquiv a n (0, x1)) (splitAddEquiv a n (0, x2))
          simp only [liftSubsetMat]
          have hout : ∀ j : Fin ((a + q_M + 1) + n), j ∉ Set.range obsInShEmb →
              splitAddEquiv (a + q_M + 1) n (0, x1) j = splitAddEquiv (a + q_M + 1) n (0, x2) j := by
            intro j hj
            have hlt : j.val < a + q_M + 1 := by
              by_contra hge
              have hna : ¬ (j.val - (q_M + 1) < a) := by omega
              apply hj
              refine ⟨⟨j.val - (q_M + 1), by have := j.isLt; omega⟩, Fin.ext ?_⟩
              change (if h : j.val - (q_M + 1) < a then _ else
                (⟨j.val - (q_M + 1) + q_M + 1, by have := j.isLt; omega⟩ : Fin (a + q_M + 1 + n))).val = j.val
              simp only [hna, ↓reduceDIte]; omega
            simp only [splitAddEquiv, Equiv.coe_fn_mk, hlt, ↓reduceDIte]
          rw [ite_pos'' hout]
          have hin : ∀ x : QubitVec n, (fun r : Fin (a + n) =>
              splitAddEquiv (a + q_M + 1) n (0, x) (obsInShEmb r)) = splitAddEquiv a n (0, x) := by
            intro x; funext r
            by_cases hr : r.val < a
            · have h1 : r.val < a + q_M + 1 := by omega
              have hobs_r : obsInShEmb r = ⟨r.val, by have := r.isLt; omega⟩ := by
                apply Fin.ext; change Fin.val (if h : r.val < a then _ else _) = r.val; simp only [hr, ↓reduceDIte]
              rw [hobs_r]
              simp only [splitAddEquiv, Equiv.coe_fn_mk, hr, h1, ↓reduceDIte]; rfl
            · have h1 : ¬ (r.val + q_M + 1 < a + q_M + 1) := by omega
              have hobs_r : obsInShEmb r = ⟨r.val + q_M + 1, by have := r.isLt; omega⟩ := by
                apply Fin.ext; change Fin.val (if h : r.val < a then _ else _) = r.val + q_M + 1; simp only [hr, ↓reduceDIte]
              rw [hobs_r]
              simp only [splitAddEquiv, Equiv.coe_fn_mk, hr, h1, ↓reduceDIte]
              congr 1; apply Fin.ext; dsimp only; omega
          rw [hin x1, hin x2]
        · simp only [h, ↓reduceDIte]
          change (1 : Matrix _ _ ℂ) (splitAddEquiv (a + q_M + 1) n (0, x1))
            (splitAddEquiv (a + q_M + 1) n (0, x2)) = (1 : Matrix (QubitVec n) (QubitVec n) ℂ) x1 x2
          simp only [Matrix.one_apply]
          by_cases hx : x1 = x2
          · rw [ite_pos'' hx, ite_pos'' (by rw [hx])]
          · rw [ite_neg'' hx, ite_neg'' (fun h => hx (congrArg Prod.snd ((splitAddEquiv _ _).injective h)))]
      -- Invoke Part 4 of `evalCliffordTWord_commonClockGroupEncOf`!
      set N_d := ccLocalTotal J q_b q_D (a + q_M + 1) n + 1
      let ctrl_d : Fin N_d := ⟨ccLocalTotal J q_b q_D (a + q_M + 1) n, by omega⟩
      let emb_d : Fin (ccLocalTotal J q_b q_D (a + q_M + 1) n) ↪ Fin N_d :=
        offsetEmb N_d 0 (ccLocalTotal J q_b q_D (a + q_M + 1) n) (by omega)
      have hctrl_d : ∀ r, ctrl_d ≠ emb_d r := offsetEmb_ne_wire _ _ (Or.inr (by omega))
      have hctrl_sh : ∀ r, ctrl_d ≠
          ((ccShSlot0Emb (J := J) (q_b := q_b) (q_D := q_D) (a := a + q_M + 1) (n := n) g).trans emb_d) r :=
        fun r => hctrl_d (ccShSlot0Emb (J := J) (q_b := q_b) (q_D := q_D) (a := a + q_M + 1) (n := n) g r)
      have hnorm_dummy : ‖(1 : Matrix (QubitVec N_d) (QubitVec N_d) ℂ) -
          ctrlEmbeddedMat ctrl_d
            ((ccShSlot0Emb (J := J) (q_b := q_b) (q_D := q_D) (a := a + q_M + 1) (n := n) g).trans emb_d)
            U_eff‖ ≤ 2 := by
        refine (norm_sub_le _ _).trans ?_
        have h1 : ‖(1 : Matrix (QubitVec N_d) (QubitVec N_d) ℂ)‖ ≤ 1 :=
          unitary_l2_opNorm_le_one (one_mem _)
        have h2 : ‖ctrlEmbeddedMat ctrl_d
            ((ccShSlot0Emb (J := J) (q_b := q_b) (q_D := q_D) (a := a + q_M + 1) (n := n) g).trans emb_d)
            U_eff‖ ≤ 1 :=
          unitary_l2_opNorm_le_one (ctrlEmbeddedMat_mem_unitary ctrl_d _ hctrl_sh hU_eff_u)
        linarith
      have hcc_zb := (evalCliffordTWord_commonClockGroupEncOf (N := N_d)
        (J := J) (q_b := q_b) (q_D := q_D) (a := a + q_M + 1) (n := n)
        ctrl_d emb_d hctrl_d g [] U_eff hU_eff_u
        (padObs O (qubitVecToNat p_v.1)) hU_eff_zb 0 (by simp) 2
        ⟨0, by
          simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul, evalCliffordTWord]
          exact hnorm_dummy⟩).2.2.2
      have hent := congrFun₂ hcc_zb p_u.2 p_v.2
      simpa [zeroBlock, commonClockGroupEncTarget, Matrix.mul_apply, y0, x0, P_cc, Pad_cc] using hent
    · simp only [hau, ↓reduceIte, Finset.sum_const_zero]
  exact ⟨hlen, hU_idx_u, herr, hzb⟩

private lemma ite_pos3 {α : Type} {p : Prop} [Decidable p] (h : p) (a b : α) :
    (if p then a else b) = a := by
  split_ifs; rfl

private lemma ite_neg3 {α : Type} {p : Prop} [Decidable p] (h : ¬p) (a b : α) :
    (if p then a else b) = b := by
  split_ifs; rfl

private lemma qbit_cases3 (b : Qubit) : b = 0 ∨ b = 1 := by
  fin_cases b <;> simp

private lemma h1IdxSplitEquiv_outside_jReg (q_M J q_b m_tay q_D a n : ℕ)
    (av av' : QubitVec (h1IdxAnc q_M m_tay q_b q_D a + q_M))
    (j j' : Fin (2 ^ q_D)) (xs xs' : Fin (J * 2 ^ q_b) → QubitVec n) :
    (∀ u : Fin (h1IdxTotal q_M J q_b m_tay q_D a n), u ∉ Set.range (h1IdxJRegEmb q_M J q_b m_tay q_D a n) →
      h1IdxSplitEquiv q_M J q_b m_tay q_D a n ((av, j), xs) u =
        h1IdxSplitEquiv q_M J q_b m_tay q_D a n ((av', j'), xs') u) ↔ av = av' ∧ xs = xs' := by
  constructor
  · intro ho; constructor
    · funext r
      by_cases hr : r.val < h1IdxAnc q_M m_tay q_b q_D a
      · have hnot : h7FullWireEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n)
            (.inl ⟨r.val, hr⟩) ∉ Set.range (h1IdxJRegEmb q_M J q_b m_tay q_D a n) :=
          fun ⟨k, hk⟩ => Sum.inr_ne_inl ((h7FullWireEquiv _ _ _).injective hk)
        have h1 := ho _ hnot
        simpa [h1IdxSplitEquiv, h7FullVecEquiv, splitAddEquiv, hr] using h1
      · have hlt : r.val - h1IdxAnc q_M m_tay q_b q_D a < q_M := by have := r.isLt; omega
        have hnot : h7FullWireEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n)
            (.inr (idxDataAddrEmb q_M J q_b q_D n ⟨r.val - h1IdxAnc q_M m_tay q_b q_D a, hlt⟩)) ∉
            Set.range (h1IdxJRegEmb q_M J q_b m_tay q_D a n) := fun ⟨k, hk⟩ => by
          have h1 := Sum.inr.inj ((h7FullWireEquiv _ _ _).injective hk)
          exact offsetEmb_disj _ _ (Or.inr (by omega)) k ⟨r.val - h1IdxAnc q_M m_tay q_b q_D a, hlt⟩ h1
        have h1 := ho _ hnot
        simp only [h1IdxSplitEquiv, Equiv.trans_apply, Equiv.coe_fn_mk, h7FullVecEquiv,
          Equiv.symm_apply_apply, splitAddEquiv, Equiv.coe_fn_symm_mk, offsetEmb_apply,
          zero_add, hlt, ↓reduceDIte] at h1
        have hr_eq : (⟨h1IdxAnc q_M m_tay q_b q_D a + (r.val - h1IdxAnc q_M m_tay q_b q_D a), by omega⟩ :
            Fin (h1IdxAnc q_M m_tay q_b q_D a + q_M)) = r := by
          apply Fin.ext; dsimp only; omega
        rw [hr_eq] at h1; exact h1
    · funext c q
      have hnot : h7FullWireEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n)
          (.inr (idxDataCopyEmb q_M J q_b q_D n c q)) ∉
          Set.range (h1IdxJRegEmb q_M J q_b m_tay q_D a n) := fun ⟨k, hk⟩ => by
        have h1 := Sum.inr.inj ((h7FullWireEquiv _ _ _).injective hk)
        exact offsetEmb_disj _ _ (Or.inl (by omega)) k q h1
      have h1 := ho _ hnot
      simp only [h1IdxSplitEquiv, Equiv.trans_apply, Equiv.coe_fn_mk, h7FullVecEquiv,
        Equiv.symm_apply_apply, splitAddEquiv] at h1
      have hge : ¬ (idxDataCopyEmb q_M J q_b q_D n c q).val < q_M := by rw [offsetEmb_apply]; omega
      simp only [hge, ↓reduceDIte] at h1
      have hfin : (⟨(idxDataCopyEmb q_M J q_b q_D n c q).val - q_M, by
          have := (idxDataCopyEmb q_M J q_b q_D n c q).isLt; unfold idxDataWidth at this; omega⟩ :
          Fin (ccDataWidth J q_b q_D n)) = ccDataCopyEmb J q_b q_D n c q := by
        apply Fin.ext; dsimp only; rw [offsetEmb_apply, offsetEmb_apply]; omega
      rw [hfin, ccDataEquiv_copy, ccDataEquiv_copy] at h1; exact h1
  · rintro ⟨rfl, rfl⟩ u hu
    simp only [h1IdxSplitEquiv, Equiv.trans_apply, Equiv.coe_fn_mk, h7FullVecEquiv]
    cases hs : (h7FullWireEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n)).symm u with
    | inl r => rfl
    | inr d =>
        simp only [splitAddEquiv, Equiv.coe_fn_mk]
        by_cases hd : d.val < q_M
        · simp [hd]
        · simp only [hd, ↓reduceDIte]
          have hnotj : ¬ (d.val - q_M < q_D) := fun hlt => by
            apply hu
            refine ⟨⟨d.val - q_M, hlt⟩, ?_⟩
            have hu_eq : u = h7FullWireEquiv m_tay (idxAncWidth q_M q_b q_D a)
                (idxDataWidth q_M J q_b q_D n) (.inr d) := by
              rw [← hs, Equiv.apply_symm_apply]
            rw [hu_eq]
            change h7FullWireEquiv _ _ _ (.inr (idxDataJEmb q_M J q_b q_D n ⟨d.val - q_M, hlt⟩)) =
              h7FullWireEquiv _ _ _ (.inr d)
            congr 2; apply Fin.ext; dsimp only [idxDataJEmb]; rw [offsetEmb_apply]; dsimp only; omega
          simp [ccDataEquiv, hnotj]

def compiledIndexedPhaseSamplerWord {M J q_b m_tay q_D a n S : ℕ}
    (fsk : FiniteSynthSpec) (p_g q_M : ℕ) (hqM : M ≤ 2 ^ q_M) (m_win c_win r_g : ℕ)
    (C : Selector M a n S) :
    List (CliffordTGate (h1IdxTotal q_M J q_b m_tay q_D a n)) :=
  embedCliffordTWord (h1IdxJRegEmb q_M J q_b m_tay q_D a n) (compiledInvQFTWord fsk p_g q_D) ++
  (List.finRange J).reverse.flatMap (fun g =>
    compiledCleanSimWord fsk p_g (-((2 ^ q_D : ℕ) : ℝ) / (J : ℝ)) r_g
      (idxCommonClockGroupEncWord fsk p_g q_M hqM
        (h6En (h7QLen m_tay) m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n))
        (h6ShDataEmb (h7QLen m_tay) m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n))
        (offsetEmb_ne_wire _ _ (Or.inr (by unfold idxLocalTotal; omega))) g C)) ++
  binaryTreePrepWord fsk p_g
    (h1IdxJRegEmb q_M J q_b m_tay q_D a n)
    (h1IdxPrepAncEmb q_M J q_b m_tay q_D a n)
    (h1IdxPrepFlag q_M J q_b m_tay q_D a n)
    (h1IdxJRegEmb q_M J q_b m_tay q_D a n).injective
    (h1IdxPrepAncEmb q_M J q_b m_tay q_D a n).injective
    (h1IdxJReg_disj_prepAnc q_M J q_b m_tay q_D a n)
    (h1IdxPrepFlag_ne_jReg q_M J q_b m_tay q_D a n)
    (h1IdxPrepFlag_ne_prepAnc q_M J q_b m_tay q_D a n)
    (fejerWindowAmpVec m_win c_win q_D)

def compiledIndexedPhaseSamplerAtWord {M J q_b m_tay q_D a n S : ℕ}
    (fsk : FiniteSynthSpec) (p_g q_M : ℕ) (hqM : M ≤ 2 ^ q_M) (m_win c_win r_g : ℕ)
    (C : Selector M a n S) (i : Fin M) :
    List (CliffordTGate (h1IdxTotal q_M J q_b m_tay q_D a n)) :=
  let w_addr := xorPatternWord (h1IdxAddrEmb q_M J q_b m_tay q_D a n) (natToQubitVec q_M i.val)
  w_addr ++ compiledIndexedPhaseSamplerWord (J := J) (q_b := q_b) (m_tay := m_tay) (q_D := q_D)
    fsk p_g q_M hqM m_win c_win r_g C ++ w_addr

private lemma list_finRange_reverse_flatMap_eval' {N : ℕ} :
    ∀ (t : ℕ) (w : Fin t → List (CliffordTGate N)) (φ : Fin t → ℝ),
      Complex.exp (Complex.I * ((∑ i : Fin t, φ i : ℝ) : ℂ)) •
          evalCliffordTWord ((List.finRange t).reverse.flatMap w) =
        matFinProd t (fun i => Complex.exp (Complex.I * (φ i : ℂ)) • evalCliffordTWord (w i))
  | 0, _, _ => by simp [matFinProd, evalCliffordTWord]
  | t + 1, w, φ => by
      rw [List.finRange_succ_last, List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.flatMap_cons, evalCliffordTWord_append, ← List.map_reverse, List.flatMap_map,
        Fin.sum_univ_castSucc, add_comm, Complex.ofReal_add, mul_add, Complex.exp_add,
        ← smul_smul, ← Matrix.mul_smul, ← Matrix.smul_mul]
      change (Complex.exp (Complex.I * (φ (Fin.last t) : ℂ)) • evalCliffordTWord (w (Fin.last t))) *
        (Complex.exp (Complex.I * ((∑ i : Fin t, φ i.castSucc : ℝ) : ℂ)) •
          evalCliffordTWord ((List.finRange t).reverse.flatMap (fun i => w i.castSucc))) = _
      rw [list_finRange_reverse_flatMap_eval' t (fun i => w i.castSucc) (fun i => φ i.castSucc)]
      rfl

private lemma clm_mulVec_norm_le'' {α : Type} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (v : EuclideanSpace ℂ α) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A v‖ ≤ ‖A‖ * ‖v‖ := by
  change ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A v‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ * ‖v‖
  exact (Matrix.toEuclideanCLM (𝕜 := ℂ) A).le_opNorm v

private lemma three_stage_unitary_vec_err'' {α : Type} [Fintype α] [DecidableEq α]
    (U3 U2 U1 : Matrix α α ℂ)
    (hU3 : U3 ∈ Matrix.unitaryGroup α ℂ) (hU2 : U2 ∈ Matrix.unitaryGroup α ℂ)
    (v0 v1 v2 v3 : EuclideanSpace ℂ α) (ε1 ε2 ε3 : ℝ)
    (h1 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U1 v0 - v1‖ ≤ ε1)
    (h2 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U2 v1 - v2‖ ≤ ε2)
    (h3 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U3 v2 - v3‖ ≤ ε3) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (U3 * U2 * U1) v0 - v3‖ ≤ ε1 + ε2 + ε3 := by
  have hmul : Matrix.toEuclideanCLM (𝕜 := ℂ) (U3 * U2 * U1) v0 =
      Matrix.toEuclideanCLM (𝕜 := ℂ) U3 (Matrix.toEuclideanCLM (𝕜 := ℂ) U2
        (Matrix.toEuclideanCLM (𝕜 := ℂ) U1 v0)) := by
    ext i; simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_mulVec]
  have hdecomp : Matrix.toEuclideanCLM (𝕜 := ℂ) (U3 * U2 * U1) v0 - v3 =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (U3 * U2) (Matrix.toEuclideanCLM (𝕜 := ℂ) U1 v0 - v1) +
      Matrix.toEuclideanCLM (𝕜 := ℂ) U3 (Matrix.toEuclideanCLM (𝕜 := ℂ) U2 v1 - v2) +
      (Matrix.toEuclideanCLM (𝕜 := ℂ) U3 v2 - v3) := by
    have hU32_mul : ∀ w : EuclideanSpace ℂ α,
        Matrix.toEuclideanCLM (𝕜 := ℂ) (U3 * U2) w =
        Matrix.toEuclideanCLM (𝕜 := ℂ) U3 (Matrix.toEuclideanCLM (𝕜 := ℂ) U2 w) := fun w => by
      ext i; simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_mulVec]
    rw [hmul, map_sub, map_sub, hU32_mul, hU32_mul]
    abel
  rw [hdecomp]
  have hU32 := Submonoid.mul_mem _ hU3 hU2
  have ht1 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (U3 * U2) (Matrix.toEuclideanCLM (𝕜 := ℂ) U1 v0 - v1)‖ ≤ ε1 :=
    (clm_mulVec_norm_le'' _ _).trans <|
      (mul_le_mul_of_nonneg_right (unitary_l2_opNorm_le_one hU32) (norm_nonneg _)).trans (by linarith)
  have ht2 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U3 (Matrix.toEuclideanCLM (𝕜 := ℂ) U2 v1 - v2)‖ ≤ ε2 :=
    (clm_mulVec_norm_le'' _ _).trans <|
      (mul_le_mul_of_nonneg_right (unitary_l2_opNorm_le_one hU3) (norm_nonneg _)).trans (by linarith)
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ht1 ht2)) h3)

private lemma lem_compiled_indexed_stage3_eq {M J q_b m_tay q_D a n : ℕ}
    (q_M : ℕ) (hqM : M ≤ 2 ^ q_M) (m_win c_win : ℕ)
    (hJ_pos : 0 < J) (hm_win_pos : 0 < m_win) (hc_win_pos : 0 < c_win)
    (hD_win : c_win * m_win ≤ 2 ^ q_D)
    (O : Fin M → HermitianMat (QubitVec n) ℂ) (i : Fin M)
    (hqft1 : ∀ y j, (qftBitMat q_D)ᴴ y j = (qftMat (2 ^ q_D))ᴴ (qubitVecEquivFin q_D y) (qubitVecEquivFin q_D j))
    (ψ : EuclideanSpace ℂ (Fin (J * 2 ^ q_b) → QubitVec n)) :
    let K : ℕ := J * 2 ^ q_b
    let a_i : QubitVec q_M := natToQubitVec q_M i.val
    let av_i : QubitVec (h1IdxAnc q_M m_tay q_b q_D a + q_M) :=
      splitAddEquiv (h1IdxAnc q_M m_tay q_b q_D a) q_M (0, a_i)
    let eS := h1IdxSplitEquiv q_M J q_b m_tay q_D a n
    let eA := splitAddEquiv q_M (ccDataWidth J q_b q_D n)
    let eD := ccDataEquiv J q_b q_D n
    let U_groups : Matrix (QubitVec (idxDataWidth q_M J q_b q_D n)) (QubitVec (idxDataWidth q_M J q_b q_D n)) ℂ :=
      matFinProd J (fun g : Fin J => unitaryEvol (idxCommonClockGroupHerm (q_M := q_M) (J := J) (q_b := q_b)
        (q_D := q_D) g O) (-((2 ^ q_D : ℕ) : ℝ) / (J : ℝ)))
    let ψ_data : EuclideanSpace ℂ (QubitVec (idxDataWidth q_M J q_b q_D n)) :=
      WithLp.toLp 2 (fun dv =>
        let pa := eA.symm dv
        let pd := eD.symm pa.2
        if pa.1 = a_i then (fejerWindowAmpVec m_win c_win q_D ((qubitVecEquivFin q_D).symm pd.1) : ℂ) * ψ.ofLp pd.2
        else 0)
    let v2 : EuclideanSpace ℂ ((QubitVec (h1IdxAnc q_M m_tay q_b q_D a + q_M) × Fin (2 ^ q_D)) × (Fin K → QubitVec n)) :=
      WithLp.toLp 2 (fun p =>
        let sp := (splitAddEquiv (h1IdxAnc q_M m_tay q_b q_D a) q_M).symm p.1.1
        if sp.1 = 0 then
          (Matrix.toEuclideanCLM (𝕜 := ℂ) U_groups ψ_data).ofLp (eA (sp.2, eD (p.1.2, p.2)))
        else 0)
    let V_id_i := idealPhaseUnitary (K := K) (O i) m_win c_win (2 ^ q_D) (Nat.pow_pos Nat.zero_lt_two)
    let v3 : EuclideanSpace ℂ ((QubitVec (h1IdxAnc q_M m_tay q_b q_D a + q_M) × Fin (2 ^ q_D)) × (Fin K → QubitVec n)) :=
      WithLp.toLp 2 (fun p =>
        if p.1.1 = av_i then
          (Matrix.toEuclideanCLM (𝕜 := ℂ) V_id_i
            (WithLp.toLp 2 (fun q : (Unit × Fin (2 ^ q_D)) × (Fin K → QubitVec n) =>
              if q.1 = ((), 0) then ψ.ofLp q.2 else 0))).ofLp (((), p.1.2), p.2)
        else 0)
    let U_qft := liftSubsetMat (h1IdxJRegEmb q_M J q_b m_tay q_D a n) (qftBitMat q_D)ᴴ
    Matrix.toEuclideanCLM (𝕜 := ℂ) (reindexMat eS U_qft) v2 = v3 := by
  intro K a_i av_i eS eA eD U_groups ψ_data v2 V_id_i v3 U_qft
  have hD_pos : 0 < 2 ^ q_D := Nat.pow_pos Nat.zero_lt_two
  ext ⟨⟨av, y⟩, xs⟩
  rw [Matrix.ofLp_toEuclideanCLM]
  simp only [Matrix.mulVec, dotProduct, reindexMat, Fintype.sum_prod_type]
  dsimp only [v2, v3]
  have hUqft_e : ∀ (av' : QubitVec (h1IdxAnc q_M m_tay q_b q_D a + q_M)) (j' : Fin (2 ^ q_D))
      (xs' : Fin K → QubitVec n),
      U_qft (eS ((av, y), xs)) (eS ((av', j'), xs')) =
      if av = av' ∧ xs = xs' then (qftMat (2 ^ q_D))ᴴ y j' else 0 := fun av' j' xs' => by
    dsimp only [U_qft, liftSubsetMat]
    by_cases hc : av = av' ∧ xs = xs'
    · rw [ite_pos3 ((h1IdxSplitEquiv_outside_jReg q_M J q_b m_tay q_D a n av av' y j' xs xs').mpr hc),
        ite_pos3 hc, hqft1]
      have hy : (fun r => eS ((av, y), xs) (h1IdxJRegEmb q_M J q_b m_tay q_D a n r)) = (qubitVecEquivFin q_D).symm y :=
        funext fun r => h1IdxSplitEquiv_jReg q_M J q_b m_tay q_D a n av y xs r
      have hj' : (fun r => eS ((av', j'), xs') (h1IdxJRegEmb q_M J q_b m_tay q_D a n r)) = (qubitVecEquivFin q_D).symm j' :=
        funext fun r => h1IdxSplitEquiv_jReg q_M J q_b m_tay q_D a n av' j' xs' r
      rw [hy, hj', Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    · rw [ite_neg3 (mt (h1IdxSplitEquiv_outside_jReg q_M J q_b m_tay q_D a n av av' y j' xs xs').mp hc), ite_neg3 hc]
  simp_rw [hUqft_e]
  rw [Finset.sum_eq_single av]
  swap
  · intro av' _ hav'; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hav']
  swap
  · simp
  set sp := (splitAddEquiv (h1IdxAnc q_M m_tay q_b q_D a) q_M).symm av
  have ha_nat : qubitVecToNat a_i = i.val := by
    dsimp only [a_i]; rw [qubitVecToNat_natToQubitVec, Nat.mod_eq_of_lt (lt_of_lt_of_le i.isLt hqM)]
  have hpad : padObs O (qubitVecToNat a_i) = O i := by
    simp only [padObs, ha_nat, i.isLt, ↓reduceDIte]
  have hUg_eval : ∀ j' : Fin (2 ^ q_D),
      (Matrix.toEuclideanCLM (𝕜 := ℂ) U_groups ψ_data).ofLp (eA (sp.2, eD (j', xs))) =
      if sp.2 = a_i then
        ∑ xs' : Fin K → QubitVec n,
          unitaryEvol (copyAvgHerm K (O i)) (-(j'.val : ℝ)) xs xs' *
            ((fejerWindowAmpVec m_win c_win q_D ((qubitVecEquivFin q_D).symm j') : ℂ) * ψ.ofLp xs')
      else 0 := fun j' => by
    simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
    rw [← Equiv.sum_comp eA, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a_i]
    swap
    · intro ax _ hax; rw [← Equiv.sum_comp eD, Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
        simp only [ψ_data, Equiv.symm_apply_apply, hax, ↓reduceIte, mul_zero]
    swap
    · simp
    rw [← Equiv.sum_comp eD, Fintype.sum_prod_type]
    have hUg_blk : ∀ (j'' : Fin (2 ^ q_D)) (xs' : Fin K → QubitVec n),
        U_groups (eA (sp.2, eD (j', xs))) (eA (a_i, eD (j'', xs'))) =
        if sp.2 = a_i then
          if j' = j'' then unitaryEvol (copyAvgHerm K (O i)) (-(j'.val : ℝ)) xs xs' else 0
        else 0 := fun j'' xs' => by
      dsimp only [U_groups]
      rw [matFinProd_unitaryEvol_idxCommonClock hJ_pos O]
      simp only [reindexMat, Matrix.of_apply, eA, Equiv.symm_apply_apply]
      by_cases ha : sp.2 = a_i
      · rw [ite_pos3 ha, ite_pos3 ha, ha, hpad, matFinProd_unitaryEvol_commonClockGroupHerm hJ_pos (O i)]
        simp only [reindexMat, Matrix.of_apply, eD, Equiv.symm_apply_apply]
        rfl
      · rw [ite_neg3 ha, ite_neg3 ha]
    simp_rw [hUg_blk]
    by_cases ha : sp.2 = a_i
    · rw [ite_pos3 ha, Finset.sum_eq_single j']
      · refine Finset.sum_congr rfl fun xs' _ => by simp [ha, ψ_data]
      · intro j'' _ hj''; refine Finset.sum_eq_zero fun _ _ => by simp [ha, Ne.symm hj'']
      · simp
    · rw [ite_neg3 ha]
      refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [ha]
  by_cases hav : av = av_i
  · rw [ite_pos3 hav]
    have hsp : sp = (0, a_i) := by simp [sp, hav, av_i]
    have hsp1 : sp.1 = 0 := by rw [hsp]
    have hsp2 : sp.2 = a_i := by rw [hsp]
    have hlhs : (∑ j' : Fin (2 ^ q_D), ∑ xs' : Fin K → QubitVec n,
        (if av = av ∧ xs = xs' then (qftMat (2 ^ q_D))ᴴ y j' else 0) *
          if sp.1 = 0 then (Matrix.toEuclideanCLM (𝕜 := ℂ) U_groups ψ_data).ofLp (eA (sp.2, eD (j', xs'))) else 0) =
        ∑ xs' : Fin K → QubitVec n,
          (∑ j' : Fin (2 ^ q_D), (qftMat (2 ^ q_D))ᴴ y j' *
            unitaryEvol (copyAvgHerm K (O i)) (-(j'.val : ℝ)) xs xs' *
            (fejerWindowAmpVec m_win c_win q_D ((qubitVecEquivFin q_D).symm j') : ℂ)) * ψ.ofLp xs' := by
      have hs1 : ∀ j' : Fin (2 ^ q_D),
          (∑ xs' : Fin K → QubitVec n,
            (if av = av ∧ xs = xs' then (qftMat (2 ^ q_D))ᴴ y j' else 0) *
              if sp.1 = 0 then (Matrix.toEuclideanCLM (𝕜 := ℂ) U_groups ψ_data).ofLp (eA (sp.2, eD (j', xs'))) else 0) =
          ∑ xs' : Fin K → QubitVec n, (qftMat (2 ^ q_D))ᴴ y j' *
            unitaryEvol (copyAvgHerm K (O i)) (-(j'.val : ℝ)) xs xs' *
            (fejerWindowAmpVec m_win c_win q_D ((qubitVecEquivFin q_D).symm j') : ℂ) * ψ.ofLp xs' := fun j' => by
        rw [Finset.sum_eq_single xs]
        · rw [ite_pos3 ⟨rfl, rfl⟩, ite_pos3 hsp1, hUg_eval j', ite_pos3 hsp2, Finset.mul_sum]
          refine Finset.sum_congr rfl fun xs' _ => by ring
        · intro xs' _ hxs'; simp [Ne.symm hxs']
        · simp
      refine (Finset.sum_congr rfl fun j' _ => hs1 j').trans ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun xs' _ => (Finset.sum_mul _ _ _).symm
    rw [hlhs]
    simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single ()]
    · rw [Finset.sum_eq_single (0 : Fin (2 ^ q_D))]
      · refine Finset.sum_congr rfl fun xs' _ => ?_
        simp only [↓reduceIte]; congr 1
        dsimp only [V_id_i, idealPhaseUnitary]
        rw [Matrix.mul_assoc]
        simp only [Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single ()]
        · refine Finset.sum_congr rfl fun j'' _ => ?_
          rw [Finset.sum_eq_single xs]
          · simp only [↓reduceIte]
            rw [Finset.sum_eq_single ()]
            · rw [Finset.sum_eq_single j'']
              · simp only [↓reduceIte]
                rw [Finset.sum_eq_single xs']
                · simp only [↓reduceIte]
                  set Z : ℝ := ∑ k ∈ Finset.range (2 ^ q_D), (fejerConvCoeff m_win c_win k) ^ 2
                  have hZ_pos : 0 < Z := lt_of_lt_of_le (by positivity) (fejerConvCoeff_sq_sum_ge hm_win_pos hc_win_pos hD_win)
                  let eFin : Fin (2 ^ q_D) ≃ Fin ((2 ^ q_D - 1) + 1) := finCongr (Nat.sub_add_cancel hD_pos).symm
                  let v : Fin ((2 ^ q_D - 1) + 1) → ℝ := fun k => fejerConvCoeff m_win c_win (eFin.symm k).val / Real.sqrt Z
                  have hv_norm : ∑ k : Fin ((2 ^ q_D - 1) + 1), (v k) ^ 2 = 1 := by
                    rw [Equiv.sum_comp eFin.symm (fun k : Fin (2 ^ q_D) => (fejerConvCoeff m_win c_win k.val / Real.sqrt Z) ^ 2)]
                    simp_rw [div_pow, Real.sq_sqrt hZ_pos.le]
                    rw [← Finset.sum_div, Fin.sum_univ_eq_sum_range (fun k => (fejerConvCoeff m_win c_win k) ^ 2) (2 ^ q_D)]
                    exact div_self hZ_pos.ne'
                  have hcol := householderPrep_col0 v hv_norm (eFin j'')
                  have he0 : eFin 0 = 0 := Fin.ext rfl
                  change (qftMat (2 ^ q_D))ᴴ y j'' *
                    unitaryEvol (copyAvgHerm K (O i)) (-(j''.val : ℝ)) xs xs' *
                    (fejerWindowAmpVec m_win c_win q_D ((qubitVecEquivFin q_D).symm j'') : ℂ) =
                    (qftMat (2 ^ q_D))ᴴ y j'' *
                      (unitaryEvol (copyAvgHerm K (O i)) (-(j''.val : ℝ)) xs xs' *
                        householderPrep v (eFin j'') (eFin 0))
                  rw [he0, hcol]
                  have hnat : qubitVecToNat ((qubitVecEquivFin q_D).symm j'') = j''.val :=
                    congrArg Fin.val ((qubitVecEquivFin q_D).apply_symm_apply j'')
                  simp only [v, Equiv.symm_apply_apply, fejerWindowAmpVec, hnat]; ring
                · intro z _ hz; simp [hz]
                · simp
              · intro j3 _ hj3; refine Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hj3]
              · simp
            · intro u _ hu; cases u; exact (hu rfl).elim
            · simp
          · intro z _ hz; simp [Ne.symm hz]
          · simp
        · intro u _ hu; cases u; exact (hu rfl).elim
        · simp
      · intro j' _ hj'; refine Finset.sum_eq_zero fun _ _ => by simp [Prod.ext_iff, hj']
      · simp
    · intro u _ hu; cases u; exact (hu rfl).elim
    · simp
  · rw [ite_neg3 hav]
    have hne_sp : sp.1 ≠ 0 ∨ sp.2 ≠ a_i := by
      by_contra hall; push Not at hall
      apply hav
      have h1 := (splitAddEquiv (h1IdxAnc q_M m_tay q_b q_D a) q_M).apply_symm_apply av
      change splitAddEquiv _ _ sp = av at h1
      rw [← h1]; dsimp only [av_i]; congr 1; exact Prod.ext hall.1 hall.2
    refine Finset.sum_eq_zero fun j' _ => Finset.sum_eq_zero fun xs' _ => ?_
    rcases hne_sp with h1 | h2
    · rw [ite_neg3 h1, mul_zero]
    · by_cases hxs : xs = xs'
      · subst hxs; by_cases hsp1 : sp.1 = 0
        · rw [ite_pos3 hsp1, hUg_eval j', ite_neg3 h2, mul_zero]
        · rw [ite_neg3 hsp1, mul_zero]
      · simp [hxs]

private lemma lem_compiled_indexed_vec_err {M J q_b m_tay q_D a n S : ℕ}
    (fsk : FiniteSynthSpec) (p_g q_M : ℕ) (hqM : M ≤ 2 ^ q_M) (m_win c_win r_g : ℕ)
    (hJ_pos : 0 < J) (hm_win_pos : 0 < m_win) (hc_win_pos : 0 < c_win)
    (hD_win : c_win * m_win ≤ 2 ^ q_D)
    (C : Selector M a n S) (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (i : Fin M) (φ_prep φ_groups φ_qft η_g : ℝ)
    (hfejer_norm : ∑ v : QubitVec q_D, (fejerWindowAmpVec m_win c_win q_D v) ^ 2 = 1)
    (hU_prep_entry : ∀ x₀ y : QubitVec (h1IdxTotal q_M J q_b m_tay q_D a n),
      (∀ r, x₀ (h1IdxJRegEmb q_M J q_b m_tay q_D a n r) = 0) →
      (∀ r, x₀ (h1IdxPrepAncEmb q_M J q_b m_tay q_D a n r) = 0) →
      x₀ (h1IdxPrepFlag q_M J q_b m_tay q_D a n) = 0 →
      binaryTreePrepTarget fsk p_g
        (h1IdxJRegEmb q_M J q_b m_tay q_D a n) (h1IdxPrepAncEmb q_M J q_b m_tay q_D a n)
        (h1IdxPrepFlag q_M J q_b m_tay q_D a n)
        (h1IdxJRegEmb q_M J q_b m_tay q_D a n).injective
        (h1IdxPrepAncEmb q_M J q_b m_tay q_D a n).injective
        (h1IdxJReg_disj_prepAnc q_M J q_b m_tay q_D a n)
        (h1IdxPrepFlag_ne_jReg q_M J q_b m_tay q_D a n)
        (h1IdxPrepFlag_ne_prepAnc q_M J q_b m_tay q_D a n)
        (fejerWindowAmpVec m_win c_win q_D) y x₀ =
      if (∀ u, u ∉ Set.range (h1IdxJRegEmb q_M J q_b m_tay q_D a n) → y u = x₀ u) then
        (fejerWindowAmpVec m_win c_win q_D (fun r => y (h1IdxJRegEmb q_M J q_b m_tay q_D a n r)) : ℂ) else 0)
    (hφ_prep : ‖Complex.exp (Complex.I * (φ_prep : ℂ)) •
        evalCliffordTWord (binaryTreePrepWord fsk p_g
          (h1IdxJRegEmb q_M J q_b m_tay q_D a n) (h1IdxPrepAncEmb q_M J q_b m_tay q_D a n)
          (h1IdxPrepFlag q_M J q_b m_tay q_D a n)
          (h1IdxJRegEmb q_M J q_b m_tay q_D a n).injective
          (h1IdxPrepAncEmb q_M J q_b m_tay q_D a n).injective
          (h1IdxJReg_disj_prepAnc q_M J q_b m_tay q_D a n)
          (h1IdxPrepFlag_ne_jReg q_M J q_b m_tay q_D a n)
          (h1IdxPrepFlag_ne_prepAnc q_M J q_b m_tay q_D a n)
          (fejerWindowAmpVec m_win c_win q_D)) -
        binaryTreePrepTarget fsk p_g
          (h1IdxJRegEmb q_M J q_b m_tay q_D a n) (h1IdxPrepAncEmb q_M J q_b m_tay q_D a n)
          (h1IdxPrepFlag q_M J q_b m_tay q_D a n)
          (h1IdxJRegEmb q_M J q_b m_tay q_D a n).injective
          (h1IdxPrepAncEmb q_M J q_b m_tay q_D a n).injective
          (h1IdxJReg_disj_prepAnc q_M J q_b m_tay q_D a n)
          (h1IdxPrepFlag_ne_jReg q_M J q_b m_tay q_D a n)
          (h1IdxPrepFlag_ne_prepAnc q_M J q_b m_tay q_D a n)
          (fejerWindowAmpVec m_win c_win q_D)‖ ≤ (2 : ℝ) ^ q_D * (2 : ℝ) ^ (-(p_g : ℝ)))
    (hqft1 : ∀ y j, (qftBitMat q_D)ᴴ y j = (qftMat (2 ^ q_D))ᴴ (qubitVecEquivFin q_D y) (qubitVecEquivFin q_D j))
    (hφ_qft : ‖Complex.exp (Complex.I * (φ_qft : ℂ)) •
        evalCliffordTWord (embedCliffordTWord (h1IdxJRegEmb q_M J q_b m_tay q_D a n) (compiledInvQFTWord fsk p_g q_D)) -
        liftSubsetMat (h1IdxJRegEmb q_M J q_b m_tay q_D a n) (qftBitMat q_D)ᴴ‖ ≤ ((q_D ^ 2 : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ)))
    (hgroups_vec :
      let w_sim : Fin J → List (CliffordTGate (h1IdxTotal q_M J q_b m_tay q_D a n)) := fun g =>
        compiledCleanSimWord (m := m_tay) (a := idxAncWidth q_M q_b q_D a) (d := idxDataWidth q_M J q_b q_D n)
          fsk p_g (-((2 ^ q_D : ℕ) : ℝ) / (J : ℝ)) r_g
          (idxCommonClockGroupEncWord (J := J) (q_b := q_b) (q_D := q_D) fsk p_g q_M hqM
            (h6En (h7QLen m_tay) m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n))
            (h6ShDataEmb (h7QLen m_tay) m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n))
            (offsetEmb_ne_wire _ _ (Or.inr (by unfold idxLocalTotal; omega))) g C)
      let w_groups := (List.finRange J).reverse.flatMap w_sim
      let U_groups := matFinProd J (fun g : Fin J => unitaryEvol (idxCommonClockGroupHerm (q_M := q_M) (J := J) (q_b := q_b)
        (q_D := q_D) g O) (-((2 ^ q_D : ℕ) : ℝ) / (J : ℝ)))
      let e7 := h7FullVecEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n)
      ∀ φ : EuclideanSpace ℂ (QubitVec (idxDataWidth q_M J q_b q_D n)), ‖φ‖ = 1 →
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (reindexMat e7 (Complex.exp (Complex.I * (φ_groups : ℂ)) •
            evalCliffordTWord w_groups))
          (WithLp.toLp 2 (fun p : QubitVec (h1IdxAnc q_M m_tay q_b q_D a) × QubitVec (idxDataWidth q_M J q_b q_D n) =>
            if p.1 = 0 then φ.ofLp p.2 else 0)) -
          WithLp.toLp 2 (fun p : QubitVec (h1IdxAnc q_M m_tay q_b q_D a) × QubitVec (idxDataWidth q_M J q_b q_D n) =>
            if p.1 = 0 then (Matrix.toEuclideanCLM (𝕜 := ℂ) U_groups φ).ofLp p.2 else 0)‖ ≤ (J : ℝ) * η_g)
    (ψ : EuclideanSpace ℂ (Fin (J * 2 ^ q_b) → QubitVec n)) (hψ : ‖ψ‖ = 1) :
    let K : ℕ := J * 2 ^ q_b
    let eS := h1IdxSplitEquiv q_M J q_b m_tay q_D a n
    let w_at_i := compiledIndexedPhaseSamplerAtWord (J := J) (q_b := q_b) (m_tay := m_tay) (q_D := q_D)
      fsk p_g q_M hqM m_win c_win r_g C i
    let V_real_i := reindexMat eS (evalCliffordTWord w_at_i)
    let V_id_i := idealPhaseUnitary (K := K) (O i) m_win c_win (2 ^ q_D) (Nat.pow_pos Nat.zero_lt_two)
    let c_tot : ℂ := Complex.exp (Complex.I * ((φ_qft + φ_groups + φ_prep : ℝ) : ℂ))
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (c_tot • V_real_i)
        (WithLp.toLp 2 (fun p : (QubitVec (h1IdxAnc q_M m_tay q_b q_D a + q_M) × Fin (2 ^ q_D)) ×
            (Fin K → QubitVec n) => if p.1 = (0, 0) then ψ.ofLp p.2 else 0)) -
      WithLp.toLp 2 (fun p : (QubitVec (h1IdxAnc q_M m_tay q_b q_D a + q_M) × Fin (2 ^ q_D)) ×
          (Fin K → QubitVec n) =>
        if p.1.1 = 0 then
          (Matrix.toEuclideanCLM (𝕜 := ℂ) V_id_i
            (WithLp.toLp 2 (fun q : (Unit × Fin (2 ^ q_D)) × (Fin K → QubitVec n) =>
              if q.1 = ((), 0) then ψ.ofLp q.2 else 0))).ofLp (((), p.1.2), p.2)
        else 0)‖ ≤
      ((2 ^ q_D : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ)) + (J : ℝ) * η_g +
      ((q_D ^ 2 : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ)) := by
  intro K eS w_at_i V_real_i V_id_i c_tot
  let a_i : QubitVec q_M := natToQubitVec q_M i.val
  let e7 := h7FullVecEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n)
  let eA := splitAddEquiv q_M (ccDataWidth J q_b q_D n)
  let eD := ccDataEquiv J q_b q_D n
  let w_sim : Fin J → List (CliffordTGate (h1IdxTotal q_M J q_b m_tay q_D a n)) := fun g =>
    compiledCleanSimWord (m := m_tay) (a := idxAncWidth q_M q_b q_D a) (d := idxDataWidth q_M J q_b q_D n)
      fsk p_g (-((2 ^ q_D : ℕ) : ℝ) / (J : ℝ)) r_g
      (idxCommonClockGroupEncWord (J := J) (q_b := q_b) (q_D := q_D) fsk p_g q_M hqM
        (h6En (h7QLen m_tay) m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n))
        (h6ShDataEmb (h7QLen m_tay) m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n))
        (offsetEmb_ne_wire _ _ (Or.inr (by unfold idxLocalTotal; omega))) g C)
  let w_groups := (List.finRange J).reverse.flatMap w_sim
  let U_groups : Matrix (QubitVec (idxDataWidth q_M J q_b q_D n)) (QubitVec (idxDataWidth q_M J q_b q_D n)) ℂ :=
    matFinProd J (fun g : Fin J => unitaryEvol (idxCommonClockGroupHerm (q_M := q_M) (J := J) (q_b := q_b)
      (q_D := q_D) g O) (-((2 ^ q_D : ℕ) : ℝ) / (J : ℝ)))
  let π_x := xorPatternEquiv (h1IdxAddrEmb q_M J q_b m_tay q_D a n) a_i
  have hw_x : evalCliffordTWord (xorPatternWord (h1IdxAddrEmb q_M J q_b m_tay q_D a n) a_i) = permMat π_x :=
    evalCliffordTWord_xorPattern (h1IdxAddrEmb q_M J q_b m_tay q_D a n)
      (h1IdxAddrEmb q_M J q_b m_tay q_D a n).injective a_i
  have hπ_inv : ∀ x, π_x (π_x x) = x := fun x => by
    funext u
    by_cases hu : u ∈ Set.range (h1IdxAddrEmb q_M J q_b m_tay q_D a n)
    · obtain ⟨r, rfl⟩ := hu
      dsimp only [π_x]
      rw [xorPatternEquiv_apply_reg _ (h1IdxAddrEmb q_M J q_b m_tay q_D a n).injective,
        xorPatternEquiv_apply_reg _ (h1IdxAddrEmb q_M J q_b m_tay q_D a n).injective]
      rcases qbit_cases3 (x (h1IdxAddrEmb q_M J q_b m_tay q_D a n r)) with hx | hx <;>
        rcases qbit_cases3 (a_i r) with ha | ha <;> simp [hx, ha]
    · dsimp only [π_x]
      rw [xorPatternEquiv_apply_out _ _ _ hu, xorPatternEquiv_apply_out _ _ _ hu]
  let av_i : QubitVec (h1IdxAnc q_M m_tay q_b q_D a + q_M) :=
    splitAddEquiv (h1IdxAnc q_M m_tay q_b q_D a) q_M (0, a_i)
  have hπ_eS : ∀ (j : Fin (2 ^ q_D)) (xs : Fin K → QubitVec n),
      π_x (eS ((0, j), xs)) = eS ((av_i, j), xs) := fun j xs => by
    funext u
    by_cases hu : u ∈ Set.range (h1IdxAddrEmb q_M J q_b m_tay q_D a n)
    · obtain ⟨r, rfl⟩ := hu
      dsimp only [π_x]
      rw [xorPatternEquiv_apply_reg _ (h1IdxAddrEmb q_M J q_b m_tay q_D a n).injective]
      have h0 : eS ((0, j), xs) (h1IdxAddrEmb q_M J q_b m_tay q_D a n r) = 0 := by
        change (h7FullVecEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n)
          (((splitAddEquiv (h1IdxAnc q_M m_tay q_b q_D a) q_M).symm 0).1,
            splitAddEquiv q_M (ccDataWidth J q_b q_D n)
              (((splitAddEquiv (h1IdxAnc q_M m_tay q_b q_D a) q_M).symm 0).2, ccDataEquiv J q_b q_D n (j, xs))))
          (h7FullWireEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n)
            (.inr (idxDataAddrEmb q_M J q_b q_D n r))) = 0
        simp only [h7FullVecEquiv, Equiv.coe_fn_mk, Equiv.symm_apply_apply, splitAddEquiv]
        have hlt : (idxDataAddrEmb q_M J q_b q_D n r).val < q_M := by rw [offsetEmb_apply]; omega
        simp only [hlt, ↓reduceDIte]
        rfl
      have hai : eS ((av_i, j), xs) (h1IdxAddrEmb q_M J q_b m_tay q_D a n r) = a_i r := by
        change (h7FullVecEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n)
          (((splitAddEquiv (h1IdxAnc q_M m_tay q_b q_D a) q_M).symm av_i).1,
            splitAddEquiv q_M (ccDataWidth J q_b q_D n)
              (((splitAddEquiv (h1IdxAnc q_M m_tay q_b q_D a) q_M).symm av_i).2, ccDataEquiv J q_b q_D n (j, xs))))
          (h7FullWireEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n)
            (.inr (idxDataAddrEmb q_M J q_b q_D n r))) = a_i r
        dsimp only [av_i]
        rw [Equiv.symm_apply_apply]
        simp only [h7FullVecEquiv, Equiv.coe_fn_mk, Equiv.symm_apply_apply, splitAddEquiv]
        have hlt : (idxDataAddrEmb q_M J q_b q_D n r).val < q_M := by rw [offsetEmb_apply]; omega
        simp only [hlt, ↓reduceDIte]
        congr 1; exact Fin.ext (by rw [offsetEmb_apply]; omega)
      rw [h0, hai]; rcases qbit_cases3 (a_i r) with ha | ha <;> simp [ha]
    · dsimp only [π_x]
      rw [xorPatternEquiv_apply_out _ _ _ hu]
      change (h7FullVecEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n)
          (((splitAddEquiv (h1IdxAnc q_M m_tay q_b q_D a) q_M).symm 0).1,
            splitAddEquiv q_M (ccDataWidth J q_b q_D n)
              (((splitAddEquiv (h1IdxAnc q_M m_tay q_b q_D a) q_M).symm 0).2, ccDataEquiv J q_b q_D n (j, xs)))) u =
        (h7FullVecEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n)
          (((splitAddEquiv (h1IdxAnc q_M m_tay q_b q_D a) q_M).symm av_i).1,
            splitAddEquiv q_M (ccDataWidth J q_b q_D n)
              (((splitAddEquiv (h1IdxAnc q_M m_tay q_b q_D a) q_M).symm av_i).2, ccDataEquiv J q_b q_D n (j, xs)))) u
      dsimp only [av_i]
      rw [Equiv.symm_apply_apply]
      simp only [h7FullVecEquiv, Equiv.coe_fn_mk]
      cases hs : (h7FullWireEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n)).symm u with
      | inl r => rfl
      | inr d =>
          simp only [splitAddEquiv, Equiv.coe_fn_mk]
          have hge : ¬ d.val < q_M := fun hlt => by
            apply hu; refine ⟨⟨d.val, hlt⟩, ?_⟩
            have hu_eq : u = h7FullWireEquiv m_tay (idxAncWidth q_M q_b q_D a)
                (idxDataWidth q_M J q_b q_D n) (.inr d) := by rw [← hs, Equiv.apply_symm_apply]
            rw [hu_eq]
            change h7FullWireEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n)
                (.inr (idxDataAddrEmb q_M J q_b q_D n ⟨d.val, hlt⟩)) = _
            congr 2; exact Fin.ext (by rw [offsetEmb_apply]; dsimp only; omega)
          simp only [hge, ↓reduceDIte]
  have hπ_eS_inv : ∀ (j : Fin (2 ^ q_D)) (xs : Fin K → QubitVec n),
      π_x (eS ((av_i, j), xs)) = eS ((0, j), xs) := fun j xs => by
    rw [← hπ_eS j xs, hπ_inv]
  let P_x := reindexMat eS (permMat π_x)
  have hPx_u : P_x ∈ Matrix.unitaryGroup _ ℂ :=
    reindexMat_mem_unitary eS (by rw [← hw_x]; exact evalCliffordTWord_mem_unitary _)
  let M_prp := reindexMat eS (Complex.exp (Complex.I * (φ_prep : ℂ)) •
    evalCliffordTWord (binaryTreePrepWord fsk p_g
      (h1IdxJRegEmb q_M J q_b m_tay q_D a n) (h1IdxPrepAncEmb q_M J q_b m_tay q_D a n)
      (h1IdxPrepFlag q_M J q_b m_tay q_D a n)
      (h1IdxJRegEmb q_M J q_b m_tay q_D a n).injective
      (h1IdxPrepAncEmb q_M J q_b m_tay q_D a n).injective
      (h1IdxJReg_disj_prepAnc q_M J q_b m_tay q_D a n)
      (h1IdxPrepFlag_ne_jReg q_M J q_b m_tay q_D a n)
      (h1IdxPrepFlag_ne_prepAnc q_M J q_b m_tay q_D a n)
      (fejerWindowAmpVec m_win c_win q_D)))
  let M_grp := reindexMat eS (Complex.exp (Complex.I * (φ_groups : ℂ)) • evalCliffordTWord w_groups)
  let M_qft := reindexMat eS (Complex.exp (Complex.I * (φ_qft : ℂ)) •
    evalCliffordTWord (embedCliffordTWord (h1IdxJRegEmb q_M J q_b m_tay q_D a n) (compiledInvQFTWord fsk p_g q_D)))
  have hphase_u : ∀ (φ : ℝ) (w : List (CliffordTGate (h1IdxTotal q_M J q_b m_tay q_D a n))),
      reindexMat eS (Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w) ∈ Matrix.unitaryGroup _ ℂ := by
    intro φ w; refine reindexMat_mem_unitary eS ?_
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have h1 : star (Complex.exp (Complex.I * (φ : ℂ))) * Complex.exp (Complex.I * (φ : ℂ)) = 1 := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        mul_comm Complex.I (φ : ℂ), Complex.norm_exp_ofReal_mul_I]; norm_num
    rw [h1, one_smul]; exact (Matrix.mem_unitaryGroup_iff').mp (evalCliffordTWord_mem_unitary w)
  have hMgrp_u : M_grp ∈ Matrix.unitaryGroup _ ℂ := hphase_u φ_groups w_groups
  have hMqft_u : M_qft ∈ Matrix.unitaryGroup _ ℂ := hphase_u φ_qft _
  have hV_fac : c_tot • V_real_i = P_x * (M_qft * M_grp * M_prp) * P_x := by
    dsimp only [V_real_i, w_at_i, compiledIndexedPhaseSamplerAtWord, compiledIndexedPhaseSamplerWord,
      P_x, M_qft, M_grp, M_prp, c_tot, w_groups, w_sim]
    rw [← reindexMat_smul, evalCliffordTWord_append, evalCliffordTWord_append,
      evalCliffordTWord_append, evalCliffordTWord_append, hw_x]
    simp only [← reindexMat_mul]
    congr 1
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
    congr 1
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  let v_in0 : EuclideanSpace ℂ ((QubitVec (h1IdxAnc q_M m_tay q_b q_D a + q_M) × Fin (2 ^ q_D)) × (Fin K → QubitVec n)) :=
    WithLp.toLp 2 (fun p => if p.1 = (0, 0) then ψ.ofLp p.2 else 0)
  let v0 : EuclideanSpace ℂ ((QubitVec (h1IdxAnc q_M m_tay q_b q_D a + q_M) × Fin (2 ^ q_D)) × (Fin K → QubitVec n)) :=
    WithLp.toLp 2 (fun p => if p.1 = (av_i, 0) then ψ.ofLp p.2 else 0)
  let v1 : EuclideanSpace ℂ ((QubitVec (h1IdxAnc q_M m_tay q_b q_D a + q_M) × Fin (2 ^ q_D)) × (Fin K → QubitVec n)) :=
    WithLp.toLp 2 (fun p =>
      if p.1.1 = av_i then (fejerWindowAmpVec m_win c_win q_D ((qubitVecEquivFin q_D).symm p.1.2) : ℂ) * ψ.ofLp p.2
      else 0)
  let ψ_data : EuclideanSpace ℂ (QubitVec (idxDataWidth q_M J q_b q_D n)) :=
    WithLp.toLp 2 (fun dv =>
      let pa := eA.symm dv
      let pd := eD.symm pa.2
      if pa.1 = a_i then (fejerWindowAmpVec m_win c_win q_D ((qubitVecEquivFin q_D).symm pd.1) : ℂ) * ψ.ofLp pd.2
      else 0)
  let v2 : EuclideanSpace ℂ ((QubitVec (h1IdxAnc q_M m_tay q_b q_D a + q_M) × Fin (2 ^ q_D)) × (Fin K → QubitVec n)) :=
    WithLp.toLp 2 (fun p =>
      let sp := (splitAddEquiv (h1IdxAnc q_M m_tay q_b q_D a) q_M).symm p.1.1
      if sp.1 = 0 then
        (Matrix.toEuclideanCLM (𝕜 := ℂ) U_groups ψ_data).ofLp (eA (sp.2, eD (p.1.2, p.2)))
      else 0)
  let v3 : EuclideanSpace ℂ ((QubitVec (h1IdxAnc q_M m_tay q_b q_D a + q_M) × Fin (2 ^ q_D)) × (Fin K → QubitVec n)) :=
    WithLp.toLp 2 (fun p =>
      if p.1.1 = av_i then
        (Matrix.toEuclideanCLM (𝕜 := ℂ) V_id_i
          (WithLp.toLp 2 (fun q : (Unit × Fin (2 ^ q_D)) × (Fin K → QubitVec n) =>
            if q.1 = ((), 0) then ψ.ofLp q.2 else 0))).ofLp (((), p.1.2), p.2)
      else 0)
  let v_out0 : EuclideanSpace ℂ ((QubitVec (h1IdxAnc q_M m_tay q_b q_D a + q_M) × Fin (2 ^ q_D)) × (Fin K → QubitVec n)) :=
    WithLp.toLp 2 (fun p =>
      if p.1.1 = 0 then
        (Matrix.toEuclideanCLM (𝕜 := ℂ) V_id_i
          (WithLp.toLp 2 (fun q : (Unit × Fin (2 ^ q_D)) × (Fin K → QubitVec n) =>
            if q.1 = ((), 0) then ψ.ofLp q.2 else 0))).ofLp (((), p.1.2), p.2)
      else 0)
  have hPx_v0 : Matrix.toEuclideanCLM (𝕜 := ℂ) P_x v_in0 = v0 := by
    ext ⟨⟨av, j⟩, xs⟩
    simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, P_x, reindexMat, permMat,
      v_in0, v0, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (0 : QubitVec (h1IdxAnc q_M m_tay q_b q_D a + q_M))]
    · rw [Finset.sum_eq_single (0 : Fin (2 ^ q_D))]
      · rw [Finset.sum_eq_single xs]
        · simp only [↓reduceIte, hπ_eS 0 xs]
          have hiff : eS ((av, j), xs) = eS ((av_i, 0), xs) ↔ (av, j) = (av_i, 0) :=
            ⟨fun h => congrArg Prod.fst (eS.injective h), fun h => by rw [h]⟩
          by_cases h : (av, j) = (av_i, 0)
          · rw [ite_pos3 (hiff.mpr h), ite_pos3 h, one_mul]
          · rw [ite_neg3 (mt hiff.mp h), ite_neg3 h, zero_mul]
        · intro xs' _ hxs'
          rw [ite_pos3 rfl, hπ_eS 0 xs']
          have hne : eS ((av, j), xs) ≠ eS ((av_i, 0), xs') := fun h =>
            hxs' (congrArg Prod.snd (eS.injective h)).symm
          rw [ite_neg3 hne, zero_mul]
        · simp
      · intro j' _ hj'; refine Finset.sum_eq_zero fun _ _ => by simp [Prod.ext_iff, hj']
      · simp
    · intro av' _ hav'; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Prod.ext_iff, hav']
    · simp
  have hPx_v3 : Matrix.toEuclideanCLM (𝕜 := ℂ) P_x v3 = v_out0 := by
    ext ⟨⟨av, j⟩, xs⟩
    simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, P_x, reindexMat, permMat,
      v3, v_out0, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single av_i]
    · rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single xs]
        · simp only [↓reduceIte, hπ_eS_inv j xs]
          have hiff : eS ((av, j), xs) = eS ((0, j), xs) ↔ av = 0 :=
            ⟨fun h => congrArg (fun p => p.1.1) (eS.injective h), fun h => by rw [h]⟩
          by_cases h : av = 0
          · rw [ite_pos3 (hiff.mpr h), ite_pos3 h, one_mul]
          · rw [ite_neg3 (mt hiff.mp h), ite_neg3 h, zero_mul]
        · intro xs' _ hxs'
          rw [ite_pos3 rfl, hπ_eS_inv j xs']
          have hne : eS ((av, j), xs) ≠ eS ((0, j), xs') := fun h =>
            hxs' (congrArg Prod.snd (eS.injective h)).symm
          rw [ite_neg3 hne, zero_mul]
        · simp
      · intro j' _ hj'
        refine Finset.sum_eq_zero fun xs' _ => ?_
        rw [ite_pos3 rfl, hπ_eS_inv j' xs']
        have hne : eS ((av, j), xs) ≠ eS ((0, j'), xs') := fun h =>
          hj' (congrArg (fun p => p.1.2) (eS.injective h)).symm
        rw [ite_neg3 hne, zero_mul]
      · simp
    · intro av' _ hav'; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hav']
    · simp
  have hv0_norm : ‖v0‖ = 1 := by
    have hsq : ‖v0‖ ^ 2 = ‖ψ‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, v0]
      rw [Finset.sum_eq_single av_i]
      · rw [Finset.sum_eq_single (0 : Fin (2 ^ q_D))]
        · refine Finset.sum_congr rfl fun xs _ => by simp
        · intro j' _ hj'; refine Finset.sum_eq_zero fun _ _ => by simp [Prod.ext_iff, hj']
        · simp
      · intro av' _ hav'; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Prod.ext_iff, hav']
      · simp
    rw [← Real.sqrt_sq (norm_nonneg v0), hsq, hψ, one_pow, Real.sqrt_one]
  have hψ_data_norm : ‖ψ_data‖ = 1 := by
    have hsq : ‖ψ_data‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp eA, Fintype.sum_prod_type]
      have hstep : ∀ a' : QubitVec q_M,
          (∑ dv' : QubitVec (ccDataWidth J q_b q_D n), ‖ψ_data.ofLp (eA (a', dv'))‖ ^ 2) =
          if a' = a_i then 1 else 0 := by
        intro a'
        rw [← Equiv.sum_comp eD, Fintype.sum_prod_type]
        by_cases ha : a' = a_i
        · rw [ite_pos3 ha]
          have hinner : ∀ j' : Fin (2 ^ q_D),
              (∑ xs' : Fin K → QubitVec n, ‖ψ_data.ofLp (eA (a', eD (j', xs')))‖ ^ 2) =
              (fejerWindowAmpVec m_win c_win q_D ((qubitVecEquivFin q_D).symm j')) ^ 2 := by
            intro j'
            have h1 : ∀ xs', ‖ψ_data.ofLp (eA (a', eD (j', xs')))‖ ^ 2 =
                (fejerWindowAmpVec m_win c_win q_D ((qubitVecEquivFin q_D).symm j')) ^ 2 * ‖ψ.ofLp xs'‖ ^ 2 := by
              intro xs'
              simp only [ψ_data, Equiv.symm_apply_apply, ha, ↓reduceIte, norm_mul, Complex.norm_real,
                Real.norm_eq_abs, mul_pow, sq_abs]
            simp_rw [h1, ← Finset.mul_sum]
            have hψsq : ∑ xs' : Fin K → QubitVec n, ‖ψ.ofLp xs'‖ ^ 2 = 1 := by
              rw [← EuclideanSpace.norm_sq_eq, hψ, one_pow]
            rw [hψsq, mul_one]
          refine (Finset.sum_congr rfl fun j' _ => hinner j').trans ?_
          rw [Equiv.sum_comp (qubitVecEquivFin q_D).symm (fun v => (fejerWindowAmpVec m_win c_win q_D v) ^ 2)]
          exact hfejer_norm
        · rw [ite_neg3 ha]
          refine Finset.sum_eq_zero fun j' _ => Finset.sum_eq_zero fun xs' _ => ?_
          dsimp only [ψ_data]
          simp only [Equiv.symm_apply_apply]
          rw [ite_neg3 ha, norm_zero, zero_pow two_ne_zero]
      simp only [hstep, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [← Real.sqrt_sq (norm_nonneg ψ_data), hsq, Real.sqrt_one]
  have hv2_norm : ‖v2‖ ≤ 1 := by
    have hUg_u : U_groups ∈ Matrix.unitaryGroup _ ℂ := by
      dsimp only [U_groups]
      have hind_u : ∀ (t : ℕ) (F : Fin t → Matrix (QubitVec (idxDataWidth q_M J q_b q_D n))
          (QubitVec (idxDataWidth q_M J q_b q_D n)) ℂ),
          (∀ k, F k ∈ Matrix.unitaryGroup _ ℂ) → matFinProd t F ∈ Matrix.unitaryGroup _ ℂ := by
        intro t; induction t with
        | zero => intro _ _; exact one_mem _
        | succ k ih => intro F hF; exact mul_mem (hF (Fin.last k)) (ih _ fun j => hF j.castSucc)
      exact hind_u J _ (fun g => unitaryEvol_unitary _ _)
    have hsq : ‖v2‖ ^ 2 = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U_groups ψ_data‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_prod_type]
      rw [← Equiv.sum_comp (splitAddEquiv (h1IdxAnc q_M m_tay q_b q_D a) q_M), Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (0 : QubitVec (h1IdxAnc q_M m_tay q_b q_D a))]
      · rw [← Equiv.sum_comp eA, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [← Equiv.sum_comp eD, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun xs' _ => by simp [v2]
      · intro av7 _ hav7
        refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
          simp [v2, hav7]
      · simp
    have hUle : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U_groups ψ_data‖ ≤ 1 :=
      (clm_mulVec_norm_le'' U_groups ψ_data).trans <|
        (mul_le_mul_of_nonneg_right (unitary_l2_opNorm_le_one hUg_u) (norm_nonneg _)).trans
          (by rw [hψ_data_norm, mul_one])
    rw [← Real.sqrt_sq (norm_nonneg v2), hsq, Real.sqrt_sq (norm_nonneg _)]
    exact hUle
  have hstage1 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M_prp v0 - v1‖ ≤
      ((2 ^ q_D : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ)) := by
    let U_prep := binaryTreePrepTarget fsk p_g
      (h1IdxJRegEmb q_M J q_b m_tay q_D a n) (h1IdxPrepAncEmb q_M J q_b m_tay q_D a n)
      (h1IdxPrepFlag q_M J q_b m_tay q_D a n)
      (h1IdxJRegEmb q_M J q_b m_tay q_D a n).injective
      (h1IdxPrepAncEmb q_M J q_b m_tay q_D a n).injective
      (h1IdxJReg_disj_prepAnc q_M J q_b m_tay q_D a n)
      (h1IdxPrepFlag_ne_jReg q_M J q_b m_tay q_D a n)
      (h1IdxPrepFlag_ne_prepAnc q_M J q_b m_tay q_D a n)
      (fejerWindowAmpVec m_win c_win q_D)
    have hUprep_v0 : Matrix.toEuclideanCLM (𝕜 := ℂ) (reindexMat eS U_prep) v0 = v1 := by
      ext ⟨⟨av, j⟩, xs⟩
      simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, reindexMat, v0, v1, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single av_i]
      · rw [Finset.sum_eq_single (0 : Fin (2 ^ q_D))]
        · have hclean_in : ∀ xs',
              (∀ r, eS ((av_i, 0), xs') (h1IdxJRegEmb q_M J q_b m_tay q_D a n r) = 0) ∧
              (∀ r, eS ((av_i, 0), xs') (h1IdxPrepAncEmb q_M J q_b m_tay q_D a n r) = 0) ∧
              eS ((av_i, 0), xs') (h1IdxPrepFlag q_M J q_b m_tay q_D a n) = 0 := fun xs' => by
            refine ⟨fun r => ?_, fun r => ?_, ?_⟩
            · rw [h1IdxSplitEquiv_jReg]
              have h0 : ∀ w (r : Fin w), natToQubitVec w 0 r = 0 := by
                intro w; induction w with
                | zero => intro r; exact Fin.elim0 r
                | succ w ih => intro r; cases r using Fin.cases with
                  | zero => simp [natToQubitVec]
                  | succ r' => simpa [natToQubitVec] using ih r'
              exact h0 q_D r
            · change (h7FullVecEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n)
                (((splitAddEquiv (h1IdxAnc q_M m_tay q_b q_D a) q_M).symm av_i).1,
                  splitAddEquiv q_M (ccDataWidth J q_b q_D n)
                    (((splitAddEquiv (h1IdxAnc q_M m_tay q_b q_D a) q_M).symm av_i).2,
                      ccDataEquiv J q_b q_D n (0, xs'))))
                (h7FullWireEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n)
                  (.inl ⟨r.val, _⟩)) = 0
              dsimp only [av_i]; rw [Equiv.symm_apply_apply]
              simp only [h7FullVecEquiv, Equiv.coe_fn_mk, Equiv.symm_apply_apply]; rfl
            · change (h7FullVecEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n)
                (((splitAddEquiv (h1IdxAnc q_M m_tay q_b q_D a) q_M).symm av_i).1,
                  splitAddEquiv q_M (ccDataWidth J q_b q_D n)
                    (((splitAddEquiv (h1IdxAnc q_M m_tay q_b q_D a) q_M).symm av_i).2,
                      ccDataEquiv J q_b q_D n (0, xs'))))
                (h7FullWireEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n)
                  (.inl ⟨q_D, _⟩)) = 0
              dsimp only [av_i]; rw [Equiv.symm_apply_apply]
              simp only [h7FullVecEquiv, Equiv.coe_fn_mk, Equiv.symm_apply_apply]; rfl
          rw [Finset.sum_eq_single xs]
          · simp only [↓reduceIte]
            have hc := hclean_in xs
            dsimp only [U_prep]
            rw [hU_prep_entry _ _ hc.1 hc.2.1 hc.2.2]
            by_cases hav : av = av_i
            · rw [ite_pos3 ((h1IdxSplitEquiv_outside_jReg q_M J q_b m_tay q_D a n av av_i j 0 xs xs).mpr ⟨hav, rfl⟩),
                ite_pos3 hav]
              congr 3; funext r; exact h1IdxSplitEquiv_jReg q_M J q_b m_tay q_D a n av j xs r
            · rw [ite_neg3 (fun h => hav ((h1IdxSplitEquiv_outside_jReg q_M J q_b m_tay q_D a n av av_i j 0 xs xs).mp h).1),
                ite_neg3 hav, zero_mul]
          · intro xs' _ hxs'
            have hc := hclean_in xs'
            dsimp only [U_prep]
            rw [ite_pos3 rfl, hU_prep_entry _ _ hc.1 hc.2.1 hc.2.2,
              ite_neg3 (fun h => hxs' ((h1IdxSplitEquiv_outside_jReg q_M J q_b m_tay q_D a n av av_i j 0 xs xs').mp h).2.symm),
              zero_mul]
          · simp
        · intro j' _ hj'; refine Finset.sum_eq_zero fun _ _ => by simp [Prod.ext_iff, hj']
        · simp
      · intro av' _ hav'; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Prod.ext_iff, hav']
      · simp
    rw [← hUprep_v0, show Matrix.toEuclideanCLM (𝕜 := ℂ) M_prp v0 - Matrix.toEuclideanCLM (𝕜 := ℂ) (reindexMat eS U_prep) v0 =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (M_prp - reindexMat eS U_prep) v0 from by ext u; simp [Matrix.ofLp_toEuclideanCLM]]
    calc ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (M_prp - reindexMat eS U_prep) v0‖
        ≤ ‖M_prp - reindexMat eS U_prep‖ * ‖v0‖ := clm_mulVec_norm_le'' _ _
      _ = ‖reindexMat eS (Complex.exp (Complex.I * (φ_prep : ℂ)) • evalCliffordTWord _ - U_prep)‖ := by
            rw [hv0_norm, mul_one, reindexMat_sub]
      _ ≤ ‖Complex.exp (Complex.I * (φ_prep : ℂ)) • evalCliffordTWord _ - U_prep‖ := reindexMat_l2_opNorm_le _ _
      _ ≤ ((2 ^ q_D : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ)) := by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hφ_prep
  have hstage2 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M_grp v1 - v2‖ ≤ (J : ℝ) * η_g := by
    have hnorm_eq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M_grp v1 - v2‖ =
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (reindexMat e7 (Complex.exp (Complex.I * (φ_groups : ℂ)) • evalCliffordTWord w_groups))
            (WithLp.toLp 2 (fun p : QubitVec (h1IdxAnc q_M m_tay q_b q_D a) × QubitVec (idxDataWidth q_M J q_b q_D n) =>
              if p.1 = 0 then ψ_data.ofLp p.2 else 0)) -
          WithLp.toLp 2 (fun p : QubitVec (h1IdxAnc q_M m_tay q_b q_D a) × QubitVec (idxDataWidth q_M J q_b q_D n) =>
            if p.1 = 0 then (Matrix.toEuclideanCLM (𝕜 := ℂ) U_groups ψ_data).ofLp p.2 else 0)‖ := by
      set uL := Matrix.toEuclideanCLM (𝕜 := ℂ) M_grp v1 - v2
      set uR := Matrix.toEuclideanCLM (𝕜 := ℂ)
          (reindexMat e7 (Complex.exp (Complex.I * (φ_groups : ℂ)) • evalCliffordTWord w_groups))
          (WithLp.toLp 2 (fun p => if p.1 = 0 then ψ_data.ofLp p.2 else 0)) -
        WithLp.toLp 2 (fun p => if p.1 = 0 then (Matrix.toEuclideanCLM (𝕜 := ℂ) U_groups ψ_data).ofLp p.2 else 0)
      suffices hsq : ‖uL‖ ^ 2 = ‖uR‖ ^ 2 by
        rw [← Real.sqrt_sq (norm_nonneg uL), hsq, Real.sqrt_sq (norm_nonneg uR)]
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_prod_type,
        Fintype.sum_prod_type, ← Equiv.sum_comp (splitAddEquiv (h1IdxAnc q_M m_tay q_b q_D a) q_M), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun av7 _ => ?_
      rw [← Equiv.sum_comp eA, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [← Equiv.sum_comp eD, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun xs' _ => ?_
      congr 2
      have heS_e7 : ∀ (x7 : QubitVec (h1IdxAnc q_M m_tay q_b q_D a)) (ax : QubitVec q_M)
          (jx : Fin (2 ^ q_D)) (xsx : Fin K → QubitVec n),
          eS ((splitAddEquiv (h1IdxAnc q_M m_tay q_b q_D a) q_M (x7, ax), jx), xsx) =
            e7 (x7, eA (ax, eD (jx, xsx))) := fun _ _ _ _ => by simp [eS, e7, eA, eD, h1IdxSplitEquiv]
      have hv2_eq : v2.ofLp ((splitAddEquiv (h1IdxAnc q_M m_tay q_b q_D a) q_M (av7, a'), j'), xs') =
          if av7 = 0 then (Matrix.toEuclideanCLM (𝕜 := ℂ) U_groups ψ_data).ofLp (eA (a', eD (j', xs'))) else 0 := by
        simp only [v2, Equiv.symm_apply_apply]
      have hmv_eq : (Matrix.toEuclideanCLM (𝕜 := ℂ) M_grp v1).ofLp
            ((splitAddEquiv (h1IdxAnc q_M m_tay q_b q_D a) q_M (av7, a'), j'), xs') =
          (Matrix.toEuclideanCLM (𝕜 := ℂ) (reindexMat e7 (Complex.exp (Complex.I * (φ_groups : ℂ)) • evalCliffordTWord w_groups))
            (WithLp.toLp 2 (fun p => if p.1 = 0 then ψ_data.ofLp p.2 else 0))).ofLp (av7, eA (a', eD (j', xs'))) := by
        simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, M_grp, reindexMat, v1, heS_e7,
          Fintype.sum_prod_type]
        rw [← Equiv.sum_comp (splitAddEquiv (h1IdxAnc q_M m_tay q_b q_D a) q_M), Fintype.sum_prod_type]
        rw [Finset.sum_eq_single (0 : QubitVec (h1IdxAnc q_M m_tay q_b q_D a)),
            Finset.sum_eq_single (0 : QubitVec (h1IdxAnc q_M m_tay q_b q_D a))]
        · rw [← Equiv.sum_comp eA, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun ax _ => ?_
          rw [← Equiv.sum_comp eD, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun jx _ => Finset.sum_congr rfl fun xsx _ => ?_
          simp only [heS_e7, Equiv.symm_apply_apply, ↓reduceIte, ψ_data]
          have hiff : splitAddEquiv (h1IdxAnc q_M m_tay q_b q_D a) q_M (0, ax) = av_i ↔ ax = a_i :=
            ⟨fun h => congrArg Prod.snd ((splitAddEquiv _ _).injective h), fun h => by rw [h]⟩
          by_cases ha : ax = a_i
          · rw [ite_pos3 (hiff.mpr ha), ite_pos3 ha]
          · rw [ite_neg3 (mt hiff.mp ha), ite_neg3 ha]
        · intro x7 _ hx7; refine Finset.sum_eq_zero fun _ _ => by simp [hx7]
        · simp
        · intro x7 _ hx7; refine Finset.sum_eq_zero fun ax _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
            have hne : splitAddEquiv (h1IdxAnc q_M m_tay q_b q_D a) q_M (x7, ax) ≠ av_i := fun h =>
              hx7 (congrArg Prod.fst ((splitAddEquiv _ _).injective h))
            simp [hne]
        · simp
      simp only [uL, uR, PiLp.sub_apply, hmv_eq, hv2_eq]
    rw [hnorm_eq]; exact hgroups_vec ψ_data hψ_data_norm
  have hstage3 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M_qft v2 - v3‖ ≤
      ((q_D ^ 2 : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ)) := by
    let U_qft := liftSubsetMat (h1IdxJRegEmb q_M J q_b m_tay q_D a n) (qftBitMat q_D)ᴴ
    have hUqft_v2 : Matrix.toEuclideanCLM (𝕜 := ℂ) (reindexMat eS U_qft) v2 = v3 :=
      lem_compiled_indexed_stage3_eq q_M hqM m_win c_win hJ_pos hm_win_pos hc_win_pos hD_win O i hqft1 ψ
    rw [← hUqft_v2, show Matrix.toEuclideanCLM (𝕜 := ℂ) M_qft v2 - Matrix.toEuclideanCLM (𝕜 := ℂ) (reindexMat eS U_qft) v2 =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (M_qft - reindexMat eS U_qft) v2 from by ext u; simp [Matrix.ofLp_toEuclideanCLM]]
    calc ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (M_qft - reindexMat eS U_qft) v2‖
        ≤ ‖M_qft - reindexMat eS U_qft‖ * ‖v2‖ := clm_mulVec_norm_le'' _ _
      _ ≤ ‖M_qft - reindexMat eS U_qft‖ * 1 := mul_le_mul_of_nonneg_left hv2_norm (norm_nonneg _)
      _ = ‖reindexMat eS (Complex.exp (Complex.I * (φ_qft : ℂ)) • evalCliffordTWord _ - U_qft)‖ := by
            rw [mul_one, reindexMat_sub]
      _ ≤ ‖Complex.exp (Complex.I * (φ_qft : ℂ)) • evalCliffordTWord _ - U_qft‖ := reindexMat_l2_opNorm_le _ _
      _ ≤ ((q_D ^ 2 : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ)) := hφ_qft
  have h3 := three_stage_unitary_vec_err'' M_qft M_grp M_prp hMqft_u hMgrp_u v0 v1 v2 v3 _ _ _
    hstage1 hstage2 hstage3
  rw [hV_fac]
  have hmul_eq : Matrix.toEuclideanCLM (𝕜 := ℂ) (P_x * (M_qft * M_grp * M_prp) * P_x) v_in0 - v_out0 =
      Matrix.toEuclideanCLM (𝕜 := ℂ) P_x
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (M_qft * M_grp * M_prp) v0 - v3) := by
    have hcomp : ∀ (A B : Matrix ((QubitVec (h1IdxAnc q_M m_tay q_b q_D a + q_M) × Fin (2 ^ q_D)) × (Fin K → QubitVec n))
        ((QubitVec (h1IdxAnc q_M m_tay q_b q_D a + q_M) × Fin (2 ^ q_D)) × (Fin K → QubitVec n)) ℂ)
        (w : EuclideanSpace ℂ ((QubitVec (h1IdxAnc q_M m_tay q_b q_D a + q_M) × Fin (2 ^ q_D)) × (Fin K → QubitVec n))),
        Matrix.toEuclideanCLM (𝕜 := ℂ) (A * B) w =
        Matrix.toEuclideanCLM (𝕜 := ℂ) A (Matrix.toEuclideanCLM (𝕜 := ℂ) B w) := fun A B w => by
      ext u; simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_mulVec]
    rw [← hPx_v3, ← hPx_v0, map_sub, hcomp, hcomp]
  rw [hmul_eq]
  exact (clm_mulVec_norm_le'' _ _).trans <|
    (mul_le_mul_of_nonneg_right (unitary_l2_opNorm_le_one hPx_u) (norm_nonneg _)).trans
      (by rw [one_mul]; exact h3)

theorem lem_compiled_indexed_projective_phase {M a n S : ℕ} (fsk : FiniteSynthSpec)
    (kExp xExp : ℕ) (hxExp : 1 ≤ xExp)
    (C : Selector M a n S)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO_norm : ∀ i, ‖(O i).mat‖ ≤ 1)
    (hO_zb : ∀ i, zeroBlock (evalLocalCircuit (C.ref i)) = (O i).mat) :
    let q_M : ℕ := Nat.clog 2 M
    let hqM : M ≤ 2 ^ q_M := Nat.le_pow_clog (by norm_num) M
    let q_J : ℕ := kExp / 2
    let q_b : ℕ := kExp - kExp / 2
    let J : ℕ := 2 ^ q_J
    let K : ℕ := J * 2 ^ q_b
    let X : ℕ := 2 ^ xExp
    let c_win : ℕ := 1 + xExp
    let m_win : ℕ := 2 ^ Nat.clog 2 ⌈64 * Real.sqrt (K : ℝ)⌉₊
    let q_D : ℕ := Nat.clog 2 (c_win * m_win)
    let D : ℕ := 2 ^ q_D
    let s_dyad : ℕ := Nat.clog 2 ⌈4 * Real.sqrt (K : ℝ)⌉₊
    let r_g : ℕ := max 1 ⌈2 * ((D : ℝ) / (J : ℝ))⌉₊
    let m_tay : ℕ := ⌈2 * Real.logb 2 (16 * (J : ℝ) * (r_g : ℝ) * (X : ℝ))⌉₊
    let p_g : ℕ := max 1 ⌈Real.logb 2 (4 * (X : ℝ) *
      (((q_D ^ 2 + D : ℕ) : ℝ) +
        3 * (J : ℝ) * (r_g : ℝ) * ((m_tay : ℝ) * ((M : ℝ) * (S : ℝ)) + 4 * ((m_tay : ℝ) + 2))))⌉₊
    let w_idx := compiledIndexedPhaseSamplerWord (J := J) (q_b := q_b) (m_tay := m_tay) (q_D := q_D)
      fsk p_g q_M hqM m_win c_win r_g C
    let w_at := fun i : Fin M => compiledIndexedPhaseSamplerAtWord (J := J) (q_b := q_b) (m_tay := m_tay) (q_D := q_D)
      fsk p_g q_M hqM m_win c_win r_g C i
    let V_real := fun i : Fin M =>
      reindexMat (h1IdxSplitEquiv q_M J q_b m_tay q_D a n) (evalCliffordTWord (w_at i))
    let V_id := fun i : Fin M =>
      idealPhaseUnitary (K := K) (O i) m_win c_win (2 ^ q_D) (Nat.pow_pos Nat.zero_lt_two)
    K = 2 ^ kExp ∧
    w_idx.length ≤
      (q_D ^ 2 * fsk.gateCount 2 p_g + 3 * q_D) +
      J * (r_g * (3 * (m_tay * ((M * (S * ctrlLocalGateCount fsk p_g + 108 * q_M + 12) +
          34 * (2 ^ q_b - 1) * n + 98 * q_D + 2 * q_b + 29) +
          120 * h7QLen m_tay + 108 * idxAncWidth q_M q_b q_D a + 31 * counterBits m_tay + 28) +
        2 * (2 ^ h7QLen m_tay * (fsk.gateCount 2 p_g + 108 * h7QLen m_tay + 12)) +
        54 * h7QLen m_tay + 8) + 2 * (108 * h7CoreAncCount m_tay (idxAncWidth q_M q_b q_D a) + 16))) +
      D * (fsk.gateCount 2 p_g + 108 * q_D + 12) ∧
    (∀ i : Fin M, (w_at i).length ≤ w_idx.length + 12 * q_M) ∧
    h1IdxAnc q_M m_tay q_b q_D a + q_M =
      8 * Nat.clog 2 (m_tay + 2) + 4 * counterBits m_tay + 4 * a + 5 * q_M + 4 * q_b + 8 * q_D + 39 ∧
    ∀ (i : Fin M) (ρ : MState (QubitVec n)),
      tvDist ((samplerPOVM (V_real i) (reindexMat_mem_unitary _ (evalCliffordTWord_mem_unitary _))).measure (ρ ⊗ᴹ^ K))
        ((samplerPOVM (V_id i) (idealPhaseUnitary_unitary (O i) (Nat.pow_pos Nat.zero_lt_two) (by omega)
          (Nat.le_pow_clog (by norm_num) _))).measure (ρ ⊗ᴹ^ K)) ≤ 1 / (2 * (X : ℝ)) ∧
      ∃ ν : ProbDistribution (Fin (2 ^ q_D) × (Fin K → QubitVec n)),
        probMap Prod.fst ν =
          (samplerPOVM (V_real i) (reindexMat_mem_unitary _ (evalCliffordTWord_mem_unitary _))).measure (ρ ⊗ᴹ^ K) ∧
        probMap Prod.snd ν = probProdPi (fun _ => spectralLaw (O i) ρ) ∧
        probEvent ν (fun p => 1 / (2 * Real.sqrt (K : ℝ)) <
            |dyadicPhase s_dyad (2 ^ q_D) p.1 - copyAvgEig K (O i) p.2|) ≤ 1 / (X : ℝ) := by
  intro q_M hqM q_J q_b J K X c_win m_win q_D D s_dyad r_g m_tay p_g w_idx w_at V_real V_id
  have hD_pos : 0 < D := Nat.pow_pos Nat.zero_lt_two
  have hK_eq : K = 2 ^ kExp := by
    dsimp only [K, J, q_J, q_b]
    rw [← pow_add, Nat.add_sub_cancel' (Nat.div_le_self kExp 2)]
  have hJ_pos : 0 < J := Nat.pow_pos Nat.zero_lt_two
  have hK_ge1 : 1 ≤ K := by rw [hK_eq]; exact Nat.one_le_pow _ _ (by norm_num)
  have hm_win_pos : 0 < m_win := Nat.pow_pos Nat.zero_lt_two
  have hc_win_pos : 0 < c_win := by dsimp only [c_win]; omega
  have hD_win : c_win * m_win ≤ D := Nat.le_pow_clog (by norm_num) _
  have hr_g1 : 1 ≤ r_g := le_max_left 1 _
  have hp_g1 : 1 ≤ p_g := le_max_left 1 _
  have hJ_posR : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr hJ_pos
  have hr_posR : (0 : ℝ) < (r_g : ℝ) := Nat.cast_pos.mpr (by omega)
  have hX_posR : (0 : ℝ) < (X : ℝ) := by dsimp only [X]; positivity
  have hx_step : |(-((2 ^ q_D : ℕ) : ℝ) / (J : ℝ)) / (r_g : ℝ)| ≤ 1 / 2 := by
    have hceil : 2 * ((D : ℝ) / (J : ℝ)) ≤ (⌈2 * ((D : ℝ) / (J : ℝ))⌉₊ : ℝ) := Nat.le_ceil _
    have hrmax : (⌈2 * ((D : ℝ) / (J : ℝ))⌉₊ : ℝ) ≤ (r_g : ℝ) := by exact_mod_cast le_max_right 1 _
    rw [abs_div, neg_div, abs_neg, abs_of_pos (by positivity : 0 < ((2 ^ q_D : ℕ) : ℝ) / (J : ℝ)),
      abs_of_pos hr_posR, div_le_iff₀ hr_posR]
    dsimp only [D] at hceil; linarith
  -- Per-group common-clock encoding & H.7 clean simulation
  let G_cc : ℕ := M * (S * ctrlLocalGateCount fsk p_g + 108 * q_M + 12) +
    34 * (2 ^ q_b - 1) * n + 98 * q_D + 2 * q_b + 29
  let δ_cc : ℝ := (M : ℝ) * (S : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ))
  let η_g : ℝ := 3 * (r_g : ℝ) * ((m_tay : ℝ) * δ_cc + 2 * ((2 : ℝ) ^ h7QLen m_tay * (2 : ℝ) ^ (-(p_g : ℝ)))) +
    (r_g : ℝ) * Real.sqrt (16 * (2 : ℝ) ^ (-(m_tay : ℤ)))
  let w_sim : Fin J → List (CliffordTGate (h1IdxTotal q_M J q_b m_tay q_D a n)) := fun g =>
    compiledCleanSimWord fsk p_g (-((2 ^ q_D : ℕ) : ℝ) / (J : ℝ)) r_g
      (idxCommonClockGroupEncWord fsk p_g q_M hqM
        (h6En (h7QLen m_tay) m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n))
        (h6ShDataEmb (h7QLen m_tay) m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n))
        (offsetEmb_ne_wire _ _ (Or.inr (by unfold idxLocalTotal; omega))) g C)
  have hsim_len : ∀ g : Fin J,
      (w_sim g).length ≤ r_g * (3 * (m_tay * (G_cc + 120 * h7QLen m_tay + 108 * idxAncWidth q_M q_b q_D a +
          31 * counterBits m_tay + 28) +
        2 * (2 ^ h7QLen m_tay * (fsk.gateCount 2 p_g + 108 * h7QLen m_tay + 12)) +
        54 * h7QLen m_tay + 8) + 2 * (108 * h7CoreAncCount m_tay (idxAncWidth q_M q_b q_D a) + 16)) := fun g => by
    have hcc := evalCliffordTWord_idxCommonClockGroupEnc (J := J) (q_b := q_b) (q_D := q_D)
      fsk p_g hp_g1 q_M hqM rfl
      (h6En (h7QLen m_tay) m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n))
      (h6ShDataEmb (h7QLen m_tay) m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n))
      (offsetEmb_ne_wire _ _ (Or.inr (by unfold idxLocalTotal; omega))) g C O hO_zb
    exact (evalCliffordTWord_compiledCleanSim fsk p_g hp_g1
      (-((2 ^ q_D : ℕ) : ℝ) / (J : ℝ)) r_g hr_g1 hx_step _ _ hcc.2.1 _ hcc.2.2.2 G_cc hcc.1 δ_cc (by positivity) hcc.2.2.1).1
  have hsim_each : ∀ g : Fin J, ∃ φ_g : ℝ,
      ∀ (φ : EuclideanSpace ℂ (QubitVec (idxDataWidth q_M J q_b q_D n))), ‖φ‖ = 1 →
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
            (reindexMat (h7FullVecEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n))
              (Complex.exp (Complex.I * (φ_g : ℂ)) • evalCliffordTWord (w_sim g)))
            (WithLp.toLp 2 (fun p : QubitVec (h1IdxAnc q_M m_tay q_b q_D a) × QubitVec (idxDataWidth q_M J q_b q_D n) =>
              if p.1 = 0 then φ.ofLp p.2 else 0)) -
          WithLp.toLp 2 (fun p : QubitVec (h1IdxAnc q_M m_tay q_b q_D a) × QubitVec (idxDataWidth q_M J q_b q_D n) =>
            if p.1 = 0 then
              (Matrix.toEuclideanCLM (𝕜 := ℂ)
                (unitaryEvol (idxCommonClockGroupHerm g O) (-((2 ^ q_D : ℕ) : ℝ) / (J : ℝ))) φ).ofLp p.2
            else 0)‖ ≤ η_g := by
    intro g
    have hcc := evalCliffordTWord_idxCommonClockGroupEnc (J := J) (q_b := q_b) (q_D := q_D)
      fsk p_g hp_g1 q_M hqM rfl
      (h6En (h7QLen m_tay) m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n))
      (h6ShDataEmb (h7QLen m_tay) m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n))
      (offsetEmb_ne_wire _ _ (Or.inr (by unfold idxLocalTotal; omega))) g C O hO_zb
    obtain ⟨φ_g, hφ_g⟩ := (evalCliffordTWord_compiledCleanSim fsk p_g hp_g1
      (-((2 ^ q_D : ℕ) : ℝ) / (J : ℝ)) r_g hr_g1 hx_step _ _ hcc.2.1 _ hcc.2.2.2 G_cc hcc.1 δ_cc (by positivity) hcc.2.2.1).2.2
    refine ⟨φ_g, fun φ hφ => ?_⟩
    let φU : EuclideanSpace ℂ (QubitVec (idxDataWidth q_M J q_b q_D n) × Unit) :=
      WithLp.toLp 2 (fun p => φ.ofLp p.1)
    have hφU_norm : ‖φU‖ = 1 := by
      have hsq : ‖φU‖ ^ 2 = ‖φ‖ ^ 2 := by simp [EuclideanSpace.norm_sq_eq, φU, Fintype.sum_prod_type]
      rw [hφ] at hsq; nlinarith [norm_nonneg φU]
    have hspec := hφ_g Unit φU hφU_norm
    let vL : EuclideanSpace ℂ (QubitVec (h1IdxAnc q_M m_tay q_b q_D a) × QubitVec (idxDataWidth q_M J q_b q_D n)) :=
      Matrix.toEuclideanCLM (𝕜 := ℂ)
          (reindexMat (h7FullVecEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n))
            (Complex.exp (Complex.I * (φ_g : ℂ)) • evalCliffordTWord (w_sim g)))
          (WithLp.toLp 2 (fun p => if p.1 = 0 then φ.ofLp p.2 else 0)) -
        WithLp.toLp 2 (fun p =>
          if p.1 = 0 then
            (Matrix.toEuclideanCLM (𝕜 := ℂ)
              (unitaryEvol (idxCommonClockGroupHerm g O) (-((2 ^ q_D : ℕ) : ℝ) / (J : ℝ))) φ).ofLp p.2
          else 0)
    let vR : EuclideanSpace ℂ (QubitVec (h1IdxAnc q_M m_tay q_b q_D a) × (QubitVec (idxDataWidth q_M J q_b q_D n) × Unit)) :=
      Matrix.toEuclideanCLM (𝕜 := ℂ)
          (liftWorkRef (ref := Unit) (reindexMat (h7FullVecEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n))
            (Complex.exp (Complex.I * (φ_g : ℂ)) • evalCliffordTWord (w_sim g))))
          (embedClean φU) -
        embedClean (Matrix.toEuclideanCLM (𝕜 := ℂ)
          (liftRef (ref := Unit) (unitaryEvol (idxCommonClockGroupHerm g O) (-((2 ^ q_D : ℕ) : ℝ) / (J : ℝ)))) φU)
    have hnorm_eq : ‖vL‖ = ‖vR‖ := by
      have hsq : ‖vL‖ ^ 2 = ‖vR‖ ^ 2 := by
        simp only [vL, vR, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.univ_unique,
          Finset.sum_singleton, PiLp.sub_apply, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
          liftWorkRef, liftRef, embedClean, Matrix.of_apply, φU]
        refine Finset.sum_congr rfl fun av _ => Finset.sum_congr rfl fun dv _ => ?_
        congr 2
      nlinarith [norm_nonneg vL, norm_nonneg vR]
    change ‖vL‖ ≤ η_g
    rw [hnorm_eq]; exact hspec
  choose φ_g hφ_g using hsim_each
  let φ_groups : ℝ := ∑ g : Fin J, φ_g g
  let w_groups := (List.finRange J).reverse.flatMap w_sim
  let U_groups := matFinProd J (fun g =>
    unitaryEvol (idxCommonClockGroupHerm (q_M := q_M) (q_b := q_b) (q_D := q_D) g O)
      (-((2 ^ q_D : ℕ) : ℝ) / (J : ℝ)))
  -- Gate length of `w_idx`
  have hw_idx_len : w_idx.length ≤
      (q_D ^ 2 * fsk.gateCount 2 p_g + 3 * q_D) +
      J * (r_g * (3 * (m_tay * (G_cc + 120 * h7QLen m_tay + 108 * idxAncWidth q_M q_b q_D a +
          31 * counterBits m_tay + 28) +
        2 * (2 ^ h7QLen m_tay * (fsk.gateCount 2 p_g + 108 * h7QLen m_tay + 12)) +
        54 * h7QLen m_tay + 8) + 2 * (108 * h7CoreAncCount m_tay (idxAncWidth q_M q_b q_D a) + 16))) +
      D * (fsk.gateCount 2 p_g + 108 * q_D + 12) := by
    have hqft_len := compiledInvQFTWord_length_le fsk p_g hp_g1 q_D
    have hprep_len := binaryTreePrepWord_length_le fsk p_g hp_g1
      (h1IdxJRegEmb q_M J q_b m_tay q_D a n) (h1IdxPrepAncEmb q_M J q_b m_tay q_D a n)
      (h1IdxPrepFlag q_M J q_b m_tay q_D a n)
      (h1IdxJRegEmb q_M J q_b m_tay q_D a n).injective
      (h1IdxPrepAncEmb q_M J q_b m_tay q_D a n).injective
      (h1IdxJReg_disj_prepAnc q_M J q_b m_tay q_D a n)
      (h1IdxPrepFlag_ne_jReg q_M J q_b m_tay q_D a n)
      (h1IdxPrepFlag_ne_prepAnc q_M J q_b m_tay q_D a n)
      (fejerWindowAmpVec m_win c_win q_D)
    have hfl : ∀ L : List (Fin J),
        (L.flatMap w_sim).length ≤
          L.length * (r_g * (3 * (m_tay * (G_cc + 120 * h7QLen m_tay + 108 * idxAncWidth q_M q_b q_D a +
              31 * counterBits m_tay + 28) +
            2 * (2 ^ h7QLen m_tay * (fsk.gateCount 2 p_g + 108 * h7QLen m_tay + 12)) +
            54 * h7QLen m_tay + 8) + 2 * (108 * h7CoreAncCount m_tay (idxAncWidth q_M q_b q_D a) + 16))) := by
      intro L; induction L with
      | nil => simp
      | cons g rest ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_cons]
          have h1 := hsim_len g
          calc (w_sim g).length + (rest.flatMap w_sim).length
              ≤ _ + _ := Nat.add_le_add h1 ih
            _ = _ := by ring
    have hgroups_len := hfl (List.finRange J).reverse
    rw [List.length_reverse, List.length_finRange] at hgroups_len
    simp only [w_idx, compiledIndexedPhaseSamplerWord, List.length_append, embedCliffordTWord_length]
    change (compiledInvQFTWord fsk p_g q_D).length + ((List.finRange J).reverse.flatMap w_sim).length + _ ≤
      (q_D ^ 2 * fsk.gateCount 2 p_g + 3 * q_D) + _ + 2 ^ q_D * (fsk.gateCount 2 p_g + 108 * q_D + 12)
    omega
  -- Length of `w_at i`
  have hw_at_len : ∀ i : Fin M, (w_at i).length ≤ w_idx.length + 12 * q_M := fun i => by
    simp only [w_at, compiledIndexedPhaseSamplerAtWord, List.length_append]
    have hxl := xorPatternWord_length_le (h1IdxAddrEmb q_M J q_b m_tay q_D a n) (natToQubitVec q_M i.val)
    change (xorPatternWord (h1IdxAddrEmb q_M J q_b m_tay q_D a n) (natToQubitVec q_M i.val)).length +
        w_idx.length +
        (xorPatternWord (h1IdxAddrEmb q_M J q_b m_tay q_D a n) (natToQubitVec q_M i.val)).length ≤
      w_idx.length + 12 * q_M
    omega
  -- Truncation & synthesis error bounds `≤ 1 / (4 * X)` each
  have htrunc : (J : ℝ) * ((r_g : ℝ) * Real.sqrt (16 * (2 : ℝ) ^ (-(m_tay : ℤ)))) ≤ 1 / (4 * (X : ℝ)) := by
    have h16 : 16 * (2 : ℝ) ^ (-(m_tay : ℤ)) ≤ (1 / (4 * (J : ℝ) * (r_g : ℝ) * (X : ℝ))) ^ 2 := by
      have hm_ge : 2 * Real.logb 2 (16 * (J : ℝ) * (r_g : ℝ) * (X : ℝ)) ≤ (m_tay : ℝ) := Nat.le_ceil _
      have hpos : 0 < 16 * (J : ℝ) * (r_g : ℝ) * (X : ℝ) := by positivity
      have hpow_le : (16 * (J : ℝ) * (r_g : ℝ) * (X : ℝ)) ^ 2 ≤ (2 : ℝ) ^ (m_tay : ℝ) := by
        have hbase : (16 * (J : ℝ) * (r_g : ℝ) * (X : ℝ)) ^ 2 =
            (2 : ℝ) ^ (2 * Real.logb 2 (16 * (J : ℝ) * (r_g : ℝ) * (X : ℝ))) := by
          rw [mul_comm (2 : ℝ), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            Real.rpow_logb (by norm_num) (by norm_num) hpos, Real.rpow_two]
        rw [hbase]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hm_ge
      rw [Real.rpow_natCast] at hpow_le
      rw [_root_.zpow_neg, zpow_natCast, mul_inv_le_iff₀ (by positivity)]
      have hsq : (1 / (4 * (J : ℝ) * (r_g : ℝ) * (X : ℝ))) ^ 2 *
          (16 * (J : ℝ) * (r_g : ℝ) * (X : ℝ)) ^ 2 = 16 := by
        field_simp [hJ_posR.ne', hr_posR.ne', hX_posR.ne']; ring
      calc (16 : ℝ) = (1 / (4 * (J : ℝ) * (r_g : ℝ) * (X : ℝ))) ^ 2 *
            (16 * (J : ℝ) * (r_g : ℝ) * (X : ℝ)) ^ 2 := hsq.symm
        _ ≤ (1 / (4 * (J : ℝ) * (r_g : ℝ) * (X : ℝ))) ^ 2 * (2 : ℝ) ^ m_tay :=
            mul_le_mul_of_nonneg_left hpow_le (sq_nonneg _)
    have hsqrt : Real.sqrt (16 * (2 : ℝ) ^ (-(m_tay : ℤ))) ≤ 1 / (4 * (J : ℝ) * (r_g : ℝ) * (X : ℝ)) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 / (4 * (J : ℝ) * (r_g : ℝ) * (X : ℝ)))]
      exact Real.sqrt_le_sqrt h16
    calc (J : ℝ) * ((r_g : ℝ) * Real.sqrt (16 * (2 : ℝ) ^ (-(m_tay : ℤ))))
        ≤ (J : ℝ) * ((r_g : ℝ) * (1 / (4 * (J : ℝ) * (r_g : ℝ) * (X : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt hr_posR.le) hJ_posR.le
      _ = 1 / (4 * (X : ℝ)) := by field_simp [hJ_posR.ne', hr_posR.ne', hX_posR.ne']
  have hsynth :
      (((q_D ^ 2 + 2 ^ q_D : ℕ) : ℝ)) * (2 : ℝ) ^ (-(p_g : ℝ)) +
      (J : ℝ) * (3 * (r_g : ℝ) * ((m_tay : ℝ) * δ_cc +
        2 * ((2 : ℝ) ^ h7QLen m_tay * (2 : ℝ) ^ (-(p_g : ℝ))))) ≤ 1 / (4 * (X : ℝ)) := by
    have h2q' : (2 : ℝ) ^ h7QLen m_tay ≤ 2 * ((m_tay : ℝ) + 2) := by
      exact_mod_cast h7QLen_pow_le m_tay
    have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ (-(p_g : ℝ)) := by positivity
    set B : ℝ := ((q_D ^ 2 + D : ℕ) : ℝ) +
      3 * (J : ℝ) * (r_g : ℝ) * ((m_tay : ℝ) * ((M : ℝ) * (S : ℝ)) + 4 * ((m_tay : ℝ) + 2))
    have hB_pos : 0 < B := by
      have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_pos
      dsimp only [B]; push_cast; positivity
    have hpg_ge : Real.logb 2 (4 * (X : ℝ) * B) ≤ (p_g : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
    have hpow_pg : 4 * (X : ℝ) * B ≤ (2 : ℝ) ^ (p_g : ℝ) := by
      calc 4 * (X : ℝ) * B = (2 : ℝ) ^ (Real.logb 2 (4 * (X : ℝ) * B)) :=
            (Real.rpow_logb (by norm_num) (by norm_num) (by positivity)).symm
        _ ≤ (2 : ℝ) ^ (p_g : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hpg_ge
    have h2neg : (2 : ℝ) ^ (-(p_g : ℝ)) ≤ 1 / (4 * (X : ℝ) * B) := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), one_div]
      exact inv_anti₀ (by positivity) hpow_pg
    have hfac :
        (((q_D ^ 2 + 2 ^ q_D : ℕ) : ℝ)) * (2 : ℝ) ^ (-(p_g : ℝ)) +
        (J : ℝ) * (3 * (r_g : ℝ) * ((m_tay : ℝ) * δ_cc +
          2 * ((2 : ℝ) ^ h7QLen m_tay * (2 : ℝ) ^ (-(p_g : ℝ))))) ≤
        B * (2 : ℝ) ^ (-(p_g : ℝ)) := by
      have hmid : (m_tay : ℝ) * δ_cc + 2 * ((2 : ℝ) ^ h7QLen m_tay * (2 : ℝ) ^ (-(p_g : ℝ))) ≤
          ((m_tay : ℝ) * ((M : ℝ) * (S : ℝ)) + 4 * ((m_tay : ℝ) + 2)) * (2 : ℝ) ^ (-(p_g : ℝ)) := by
        dsimp only [δ_cc]; nlinarith [h2q', h2p_pos]
      have h1 : (J : ℝ) * (3 * (r_g : ℝ) * ((m_tay : ℝ) * δ_cc +
            2 * ((2 : ℝ) ^ h7QLen m_tay * (2 : ℝ) ^ (-(p_g : ℝ))))) ≤
          (J : ℝ) * (3 * (r_g : ℝ) * (((m_tay : ℝ) * ((M : ℝ) * (S : ℝ)) + 4 * ((m_tay : ℝ) + 2)) *
            (2 : ℝ) ^ (-(p_g : ℝ)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmid (by positivity)) hJ_posR.le
      have hrew : (((q_D ^ 2 + 2 ^ q_D : ℕ) : ℝ)) * (2 : ℝ) ^ (-(p_g : ℝ)) +
          (J : ℝ) * (3 * (r_g : ℝ) * (((m_tay : ℝ) * ((M : ℝ) * (S : ℝ)) + 4 * ((m_tay : ℝ) + 2)) *
            (2 : ℝ) ^ (-(p_g : ℝ)))) = B * (2 : ℝ) ^ (-(p_g : ℝ)) := by
        dsimp only [B, D]; ring
      linarith
    calc _ ≤ B * (2 : ℝ) ^ (-(p_g : ℝ)) := hfac
      _ ≤ B * (1 / (4 * (X : ℝ) * B)) := mul_le_mul_of_nonneg_left h2neg hB_pos.le
      _ = 1 / (4 * (X : ℝ)) := by field_simp [hB_pos.ne', hX_posR.ne']
  -- Telescope across the `J` groups via `clean_prod_vec_error`!
  have hgroups_vec : ∀ (φ : EuclideanSpace ℂ (QubitVec (idxDataWidth q_M J q_b q_D n))), ‖φ‖ = 1 →
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
          (reindexMat (h7FullVecEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n))
            (Complex.exp (Complex.I * (φ_groups : ℂ)) • evalCliffordTWord w_groups))
          (WithLp.toLp 2 (fun p : QubitVec (h1IdxAnc q_M m_tay q_b q_D a) × QubitVec (idxDataWidth q_M J q_b q_D n) =>
            if p.1 = 0 then φ.ofLp p.2 else 0)) -
        WithLp.toLp 2 (fun p : QubitVec (h1IdxAnc q_M m_tay q_b q_D a) × QubitVec (idxDataWidth q_M J q_b q_D n) =>
          if p.1 = 0 then (Matrix.toEuclideanCLM (𝕜 := ℂ) U_groups φ).ofLp p.2 else 0)‖ ≤ (J : ℝ) * η_g := by
    intro φ hφ
    let Vg : Fin J → Matrix (QubitVec (h1IdxAnc q_M m_tay q_b q_D a) × QubitVec (idxDataWidth q_M J q_b q_D n))
        (QubitVec (h1IdxAnc q_M m_tay q_b q_D a) × QubitVec (idxDataWidth q_M J q_b q_D n)) ℂ :=
      fun g => reindexMat (h7FullVecEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n))
        (Complex.exp (Complex.I * (φ_g g : ℂ)) • evalCliffordTWord (w_sim g))
    have hVg_u : ∀ g, Vg g ∈ Matrix.unitaryGroup _ ℂ := fun g => by
      refine reindexMat_mem_unitary _ ?_
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have h1 : star (Complex.exp (Complex.I * (φ_g g : ℂ))) * Complex.exp (Complex.I * (φ_g g : ℂ)) = 1 := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          mul_comm Complex.I (φ_g g : ℂ), Complex.norm_exp_ofReal_mul_I]; norm_num
      rw [h1, one_smul]; exact (Matrix.mem_unitaryGroup_iff').mp (evalCliffordTWord_mem_unitary _)
    have hprod_eq : reindexMat (h7FullVecEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n))
        (Complex.exp (Complex.I * (φ_groups : ℂ)) • evalCliffordTWord w_groups) = matFinProd J Vg := by
      rw [show Complex.exp (Complex.I * (φ_groups : ℂ)) • evalCliffordTWord w_groups =
        matFinProd J (fun g => Complex.exp (Complex.I * (φ_g g : ℂ)) • evalCliffordTWord (w_sim g)) from
        list_finRange_reverse_flatMap_eval' J w_sim φ_g]
      have hrm : ∀ (t : ℕ) (F : Fin t → Matrix (QubitVec (h1IdxTotal q_M J q_b m_tay q_D a n))
          (QubitVec (h1IdxTotal q_M J q_b m_tay q_D a n)) ℂ),
          reindexMat (h7FullVecEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n)) (matFinProd t F) =
            matFinProd t (fun i => reindexMat (h7FullVecEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n)) (F i)) := by
        intro t; induction t with
        | zero => intro _; ext p q; simp [matFinProd, reindexMat, Matrix.one_apply, (h7FullVecEquiv _ _ _).injective.eq_iff]
        | succ k ih => intro F; simp only [matFinProd]; rw [reindexMat_mul, ih (fun i => F i.castSucc)]
      exact hrm J _
    rw [hprod_eq]
    exact clean_prod_vec_error Vg hVg_u
      (fun g => unitaryEvol (idxCommonClockGroupHerm g O) (-((2 ^ q_D : ℕ) : ℝ) / (J : ℝ)))
      (fun g => unitaryEvol_unitary _ _) (by dsimp only [η_g]; positivity) hφ_g φ hφ
  -- Stage 1 (Fejér prep) and Stage 3 (InvQFT) specs
  have hfejer_nn := fejerWindowAmpVec_nonneg m_win c_win q_D
  have hfejer_norm := fejerWindowAmpVec_sq_sum hm_win_pos hc_win_pos hD_win
  have hprep_spec := evalCliffordTWord_binaryTreePrep fsk p_g hp_g1
    (h1IdxJRegEmb q_M J q_b m_tay q_D a n) (h1IdxPrepAncEmb q_M J q_b m_tay q_D a n)
    (h1IdxPrepFlag q_M J q_b m_tay q_D a n)
    (h1IdxJRegEmb q_M J q_b m_tay q_D a n).injective
    (h1IdxPrepAncEmb q_M J q_b m_tay q_D a n).injective
    (h1IdxJReg_disj_prepAnc q_M J q_b m_tay q_D a n)
    (h1IdxPrepFlag_ne_jReg q_M J q_b m_tay q_D a n)
    (h1IdxPrepFlag_ne_prepAnc q_M J q_b m_tay q_D a n)
    (fejerWindowAmpVec m_win c_win q_D) hfejer_nn hfejer_norm
  obtain ⟨_, ⟨φ_prep, hφ_prep⟩, hU_prep_entry⟩ := hprep_spec
  have hqft_spec := evalCliffordTWord_compiledInvQFT fsk p_g hp_g1 q_D
  obtain ⟨φ_qft, hφ_qft_raw⟩ := hqft_spec.2
  have hφ_qft : ‖Complex.exp (Complex.I * (φ_qft : ℂ)) •
      evalCliffordTWord (embedCliffordTWord (h1IdxJRegEmb q_M J q_b m_tay q_D a n) (compiledInvQFTWord fsk p_g q_D)) -
      liftSubsetMat (h1IdxJRegEmb q_M J q_b m_tay q_D a n) (qftBitMat q_D)ᴴ‖ ≤
      ((q_D ^ 2 : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ)) := by
    rw [evalCliffordTWord_embed, liftSubsetMat_smul, liftSubsetMat_sub]
    exact (liftSubsetMat_l2_opNorm_le _ _).trans hφ_qft_raw
  -- TV bound + coupling for EVERY `i : Fin M` and EVERY `ρ`!
  have htv_all : ∀ (i : Fin M) (ρ : MState (QubitVec n)),
      tvDist ((samplerPOVM (V_real i) (reindexMat_mem_unitary _ (evalCliffordTWord_mem_unitary _))).measure (ρ ⊗ᴹ^ K))
        ((samplerPOVM (V_id i) (idealPhaseUnitary_unitary (O i) (Nat.pow_pos Nat.zero_lt_two) (by omega)
          (Nat.le_pow_clog (by norm_num) _))).measure (ρ ⊗ᴹ^ K)) ≤ 1 / (2 * (X : ℝ)) := by
    intro i ρ
    set eS := h1IdxSplitEquiv q_M J q_b m_tay q_D a n
    set φ_tot : ℝ := φ_qft + φ_groups + φ_prep
    set c_tot : ℂ := Complex.exp (Complex.I * (φ_tot : ℂ))
    have hV_real := reindexMat_mem_unitary eS (evalCliffordTWord_mem_unitary (w_at i))
    have hV_id : V_id i ∈ Matrix.unitaryGroup ((Unit × Fin (2 ^ q_D)) × (Fin K → QubitVec n)) ℂ :=
      idealPhaseUnitary_unitary (K := K) (O i) hm_win_pos hc_win_pos hD_win
    have hcV_real : c_tot • V_real i ∈ Matrix.unitaryGroup _ ℂ := by
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have h1 : star c_tot * c_tot = 1 := by
        dsimp only [c_tot]; rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          mul_comm Complex.I (φ_tot : ℂ), Complex.norm_exp_ofReal_mul_I]; norm_num
      rw [h1, one_smul]; exact (Matrix.mem_unitaryGroup_iff').mp hV_real
    set ε_tot : ℝ := ((2 ^ q_D : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ)) + (J : ℝ) * η_g +
      ((q_D ^ 2 : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ))
    have hε_le : ε_tot ≤ 1 / (2 * (X : ℝ)) := by
      have hrew : ε_tot = (((q_D ^ 2 + 2 ^ q_D : ℕ) : ℝ)) * (2 : ℝ) ^ (-(p_g : ℝ)) +
          (J : ℝ) * (3 * (r_g : ℝ) * ((m_tay : ℝ) * δ_cc +
            2 * ((2 : ℝ) ^ h7QLen m_tay * (2 : ℝ) ^ (-(p_g : ℝ))))) +
          (J : ℝ) * ((r_g : ℝ) * Real.sqrt (16 * (2 : ℝ) ^ (-(m_tay : ℤ)))) := by
        dsimp only [ε_tot, η_g]; push_cast; ring
      have h2 : 1 / (4 * (X : ℝ)) + 1 / (4 * (X : ℝ)) = 1 / (2 * (X : ℝ)) := by ring
      linarith only [hrew, htrunc, hsynth, h2]
    have hvec_err : ∀ ψ : EuclideanSpace ℂ (Fin K → QubitVec n), ‖ψ‖ = 1 →
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (c_tot • V_real i)
            (WithLp.toLp 2 (fun p : (QubitVec (h1IdxAnc q_M m_tay q_b q_D a + q_M) × Fin (2 ^ q_D)) ×
                (Fin K → QubitVec n) => if p.1 = (0, 0) then ψ.ofLp p.2 else 0)) -
          WithLp.toLp 2 (fun p : (QubitVec (h1IdxAnc q_M m_tay q_b q_D a + q_M) × Fin (2 ^ q_D)) ×
              (Fin K → QubitVec n) =>
            if p.1.1 = 0 then
              (Matrix.toEuclideanCLM (𝕜 := ℂ) (V_id i)
                (WithLp.toLp 2 (fun q : (Unit × Fin (2 ^ q_D)) × (Fin K → QubitVec n) =>
                  if q.1 = ((), 0) then ψ.ofLp q.2 else 0))).ofLp (((), p.1.2), p.2)
            else 0)‖ ≤ ε_tot := fun ψ hψ =>
      lem_compiled_indexed_vec_err fsk p_g q_M hqM m_win c_win r_g hJ_pos hm_win_pos hc_win_pos hD_win
        C O i φ_prep φ_groups φ_qft η_g hfejer_norm hU_prep_entry hφ_prep hqft_spec.1 hφ_qft hgroups_vec ψ hψ
    have hsame : (samplerPOVM (V_real i) hV_real).measure (ρ ⊗ᴹ^ K) =
        (samplerPOVM (c_tot • V_real i) hcV_real).measure (ρ ⊗ᴹ^ K) := by
      rw [samplerPOVM_smul_phase (V_real i) hV_real φ_tot]
    rw [hsame]
    exact (samplerPOVM_tvDist_le_vec_err hcV_real hV_id (by dsimp only [ε_tot]; positivity) hvec_err (ρ ⊗ᴹ^ K)).trans hε_le
  refine ⟨hK_eq, hw_idx_len, hw_at_len, by rw [h1IdxAnc_formula]; ring, fun i ρ => ⟨htv_all i ρ, ?_⟩⟩
  have hm_ge : 64 * Real.sqrt (K : ℝ) ≤ (m_win : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_pow_clog (by norm_num) _)
  have hs_ge : 4 * Real.sqrt (K : ℝ) ≤ (2 : ℝ) ^ s_dyad :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_pow_clog (by norm_num) _)
  exact (lem_projective_phase_ideal hK_ge1 hxExp hm_ge hD_win hs_ge (O i) (hO_norm i) ρ).2
    ((samplerPOVM (V_real i) (reindexMat_mem_unitary _ (evalCliffordTWord_mem_unitary _))).measure (ρ ⊗ᴹ^ K))
    (htv_all i ρ)
private lemma paperLog_le_two_mul {B : ℝ} (hB : 2 ≤ B) :
    paperLog B ≤ 2 * B := by
  unfold paperLog
  refine max_le (by linarith) ?_
  rw [Real.logb]
  have hlogB : Real.log B ≤ B - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_pos : (0 : ℝ) < Real.log 2 := by linarith
  rw [div_le_iff₀ hlog2_pos]
  nlinarith

private lemma pow_clog2_le_two_mul (m : ℕ) (hm : 1 ≤ m) :
    2 ^ Nat.clog 2 m ≤ 2 * m := by
  by_cases hm1 : m = 1
  · subst hm1; norm_num
  · have h2 : 2 ≤ m := by omega
    have hc_pos : 0 < Nat.clog 2 m := by
      by_contra h0
      have hc0 : Nat.clog 2 m = 0 := by omega
      have hle := Nat.le_pow_clog (by norm_num : 1 < 2) m
      rw [hc0, pow_zero] at hle; omega
    have hlt := Nat.pow_pred_clog_lt_self (by norm_num : 1 < 2) (by omega : 1 < m)
    rw [Nat.pred_eq_sub_one] at hlt
    have hpow : 2 ^ Nat.clog 2 m = 2 * 2 ^ (Nat.clog 2 m - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hc_pos, pow_succ']
    omega

private lemma clog2_le_paperLog {m k : ℕ} {B : ℝ} (_hB : 2 ≤ B) (hm : (m : ℝ) ≤ B ^ k) :
    (Nat.clog 2 m : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * paperLog B := by
  have hLB : 1 ≤ paperLog B := paperLog_ge_one B
  by_cases hm1 : m ≤ 1
  · have hc0 : Nat.clog 2 m = 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm1 with rfl | rfl <;> norm_num
    rw [hc0]; push_cast; positivity
  · have h2 : 2 ≤ m := by omega
    have hc_pos : 0 < Nat.clog 2 m := by
      by_contra h0
      have hc0 : Nat.clog 2 m = 0 := by omega
      have hle := Nat.le_pow_clog (by norm_num : 1 < 2) m
      rw [hc0, pow_zero] at hle; omega
    have hlt : ((2 ^ (Nat.clog 2 m - 1) : ℕ) : ℝ) < (m : ℝ) := by
      have hnat := Nat.pow_pred_clog_lt_self (by norm_num : 1 < 2) (by omega : 1 < m)
      rw [Nat.pred_eq_sub_one] at hnat
      exact_mod_cast hnat
    have hle_pow : (2 : ℝ) ^ (Nat.clog 2 m - 1) ≤ B ^ k := by
      simpa using hlt.le.trans hm
    have hlog := Real.logb_le_logb_of_le (b := 2) one_lt_two (by positivity) hle_pow
    rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one, Real.logb_pow] at hlog
    have hsub : ((Nat.clog 2 m - 1 : ℕ) : ℝ) = (Nat.clog 2 m : ℝ) - 1 := by
      rw [Nat.cast_sub hc_pos, Nat.cast_one]
    rw [hsub] at hlog
    have hlb : Real.logb 2 B ≤ paperLog B := logb_two_le_paperLog B
    have hk_le : (k : ℝ) * Real.logb 2 B ≤ (k : ℝ) * paperLog B :=
      mul_le_mul_of_nonneg_left hlb (Nat.cast_nonneg k)
    push_cast; linarith

private lemma exp_le_paperLog_of_pow_le {e k : ℕ} {B : ℝ} (_hB : 2 ≤ B)
    (he : ((2 ^ e : ℕ) : ℝ) ≤ B ^ k) :
    (e : ℝ) ≤ (k : ℝ) * paperLog B := by
  have he' : (2 : ℝ) ^ e ≤ B ^ k := by simpa using he
  have hlog := Real.logb_le_logb_of_le (b := 2) one_lt_two (by positivity) he'
  rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one, Real.logb_pow] at hlog
  exact hlog.trans (mul_le_mul_of_nonneg_left (logb_two_le_paperLog B) (Nat.cast_nonneg k))

private lemma h7QLen_le_add_two (m : ℕ) : h7QLen m ≤ m + 2 := by
  unfold h7QLen
  by_contra hgt
  have h3 : 2 ^ (m + 2) ≤ 2 ^ (Nat.clog 2 (m + 2) - 1) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 := Nat.pow_pred_clog_lt_self (by norm_num : 1 < 2) (by omega : 1 < m + 2)
  rw [Nat.pred_eq_sub_one] at h4
  have h5 := Nat.lt_two_pow_self (n := m + 2)
  omega

private lemma counterBits_le_add_two (m : ℕ) : counterBits m ≤ m + 2 := by
  unfold counterBits
  by_cases hm0 : m = 0
  · subst hm0; norm_num
  · by_contra hgt
    have h3 : 2 ^ (m + 1) ≤ 2 ^ (Nat.clog 2 (m + 1) - 1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have h4 := Nat.pow_pred_clog_lt_self (by norm_num : 1 < 2) (by omega : 1 < m + 1)
    rw [Nat.pred_eq_sub_one] at h4
    have h5 := Nat.lt_two_pow_self (n := m + 1)
    omega

private lemma sum_fin_rev_eq_range' (J : ℕ) (f : ℕ → ℝ) :
    (∑ j : Fin J, f (J - 1 - j.val)) = ∑ l ∈ Finset.range J, f l := by
  refine Finset.sum_bij (fun (j : Fin J) _ => J - 1 - j.val) ?_ ?_ ?_ ?_
  · intro j _; rw [Finset.mem_range]; omega
  · intro j₁ _ j₂ _ h; ext; omega
  · intro l hl; rw [Finset.mem_range] at hl
    exact ⟨⟨J - 1 - l, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
  · intro _ _; rfl

theorem lem_compiled_indexed_projective_phase_asymptotic {M a n S : ℕ} {ε : ℝ}
    (fsk : FiniteSynthSpec) (kExp xExp : ℕ) (hM : 1 ≤ M) (haS : a ≤ M * S) (hS : 1 ≤ S)
    (hk1 : 1 ≤ kExp) (hx1 : 1 ≤ xExp) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (hK_poly : ((2 ^ kExp : ℕ) : ℝ) ≤ ((M : ℝ) / ε) ^ (29 : ℕ))
    (hX_poly : ((2 ^ xExp : ℕ) : ℝ) ≤ ((M : ℝ) / ε) ^ (29 : ℕ))
    (C : Selector M a n S)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO_norm : ∀ i, ‖(O i).mat‖ ≤ 1)
    (hO_zb : ∀ i, zeroBlock (evalLocalCircuit (C.ref i)) = (O i).mat) :
    let q_M : ℕ := Nat.clog 2 M
    let hqM : M ≤ 2 ^ q_M := Nat.le_pow_clog (by norm_num) M
    let q_J : ℕ := kExp / 2
    let q_b : ℕ := kExp - kExp / 2
    let J : ℕ := 2 ^ q_J
    let K : ℕ := J * 2 ^ q_b
    let X : ℕ := 2 ^ xExp
    let c_win : ℕ := 1 + xExp
    let m_win : ℕ := 2 ^ Nat.clog 2 ⌈64 * Real.sqrt (K : ℝ)⌉₊
    let q_D : ℕ := Nat.clog 2 (c_win * m_win)
    let D : ℕ := 2 ^ q_D
    let r_g : ℕ := max 1 ⌈2 * ((D : ℝ) / (J : ℝ))⌉₊
    let m_tay : ℕ := ⌈2 * Real.logb 2 (16 * (J : ℝ) * (r_g : ℝ) * (X : ℝ))⌉₊
    let p_g : ℕ := max 1 ⌈Real.logb 2 (4 * (X : ℝ) *
      (((q_D ^ 2 + D : ℕ) : ℝ) +
        3 * (J : ℝ) * (r_g : ℝ) * ((m_tay : ℝ) * ((M : ℝ) * (S : ℝ)) + 4 * ((m_tay : ℝ) + 2))))⌉₊
    let w_idx := compiledIndexedPhaseSamplerWord (J := J) (q_b := q_b) (m_tay := m_tay) (q_D := q_D)
      fsk p_g q_M hqM m_win c_win r_g C
    let L_gate : ℝ := paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε))
    (w_idx.length : ℝ) ≤
      (2 : ℝ) ^ (42 : ℕ) * max 1 fsk.constC * (1520 : ℝ) ^ fsk.polyDeg *
        ((K : ℝ) * (n : ℝ) + Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) *
        L_gate ^ (fsk.polyDeg + 3) ∧
    ((h1IdxAnc q_M m_tay q_b q_D a + q_M : ℕ) : ℝ) ≤
      75 * ((a : ℝ) + 450 * paperLog ((M : ℝ) / ε)) := by
  intro q_M hqM q_J q_b J K X c_win m_win q_D D r_g m_tay p_g w_idx L_gate
  have hmain := lem_compiled_indexed_projective_phase fsk kExp xExp hx1 C O hO_norm hO_zb
  have hK_eq : K = 2 ^ kExp := hmain.1
  have hw_len_nat : w_idx.length ≤
      (q_D ^ 2 * fsk.gateCount 2 p_g + 3 * q_D) +
      J * (r_g * (3 * (m_tay * ((M * (S * ctrlLocalGateCount fsk p_g + 108 * q_M + 12) +
            34 * (2 ^ q_b - 1) * n + 98 * q_D + 2 * q_b + 29) +
          120 * h7QLen m_tay + 108 * idxAncWidth q_M q_b q_D a + 31 * counterBits m_tay + 28) +
        2 * (2 ^ h7QLen m_tay * (fsk.gateCount 2 p_g + 108 * h7QLen m_tay + 12)) +
        54 * h7QLen m_tay + 8) + 2 * (108 * h7CoreAncCount m_tay (idxAncWidth q_M q_b q_D a) + 16))) +
      D * (fsk.gateCount 2 p_g + 108 * q_D + 12) := hmain.2.1
  have hanc_eq : h1IdxAnc q_M m_tay q_b q_D a + q_M =
      8 * h7QLen m_tay + 4 * counterBits m_tay + 4 * a + 5 * q_M + 4 * q_b + 8 * q_D + 39 :=
    hmain.2.2.2.1
  clear hmain
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
  have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n + 1 by omega)
  have hK_ge1 : 1 ≤ K := by rw [hK_eq]; exact Nat.one_le_pow _ _ (by norm_num)
  have hJ_pos : 0 < J := Nat.pow_pos Nat.zero_lt_two
  have hJ_posR : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr hJ_pos
  have hsqrtK_ge1 : (1 : ℝ) ≤ Real.sqrt (K : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hK_ge1)
  -- Key relation between `J = 2^(kExp/2)`, `2^q_b`, and `√K`
  have hJ_le_sqrtK : (J : ℝ) ≤ Real.sqrt (K : ℝ) := by
    have hsq : J * J ≤ K := by
      dsimp only [J, K, q_J, q_b]
      rw [← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hsqR : (J : ℝ) ^ 2 ≤ (K : ℝ) := by rw [sq]; exact_mod_cast hsq
    calc (J : ℝ) = Real.sqrt ((J : ℝ) ^ 2) := (Real.sqrt_sq hJ_posR.le).symm
      _ ≤ Real.sqrt (K : ℝ) := Real.sqrt_le_sqrt hsqR
  have hsqrtK_le_twoJ : Real.sqrt (K : ℝ) ≤ 2 * (J : ℝ) := by
    have hsq : K ≤ 4 * (J * J) := by
      dsimp only [J, K, q_J, q_b]
      have h4 : 4 = 2 ^ 2 := by norm_num
      rw [h4, ← pow_add, ← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hsqR : (K : ℝ) ≤ (2 * (J : ℝ)) ^ 2 := by
      have : (4 : ℝ) * ((J : ℝ) * (J : ℝ)) = (2 * (J : ℝ)) ^ 2 := by ring
      rw [← this]; exact_mod_cast hsq
    exact (Real.sqrt_le_sqrt hsqR).trans (by rw [Real.sqrt_sq (by positivity)])
  have hsqrtK_div_J : Real.sqrt (K : ℝ) / (J : ℝ) ≤ 2 :=
    (div_le_iff₀ hJ_posR).mpr hsqrtK_le_twoJ
  -- Bound parameters uniformly for any base `B ≥ 2` dominating `M / ε`!
  have hparams_of_base : ∀ (B : ℝ), 2 ≤ B → (M : ℝ) / ε ≤ B →
      let L : ℝ := paperLog B
      (q_M : ℝ) ≤ 2 * L ∧ (q_b : ℝ) ≤ 29 * L ∧ (c_win : ℝ) ≤ 30 * L ∧
      (m_win : ℝ) ≤ 130 * Real.sqrt (K : ℝ) ∧
      (D : ℝ) ≤ 7800 * L * Real.sqrt (K : ℝ) ∧ (D : ℝ) ≤ B ^ (45 : ℕ) ∧
      (q_D : ℝ) ≤ 45 * L ∧ (r_g : ℝ) ≤ 31201 * L ∧ (r_g : ℝ) ≤ B ^ (17 : ℕ) ∧
      (m_tay : ℝ) ≤ 159 * L ∧ (h7QLen m_tay : ℝ) ≤ 161 * L ∧
      (counterBits m_tay : ℝ) ≤ 161 * L ∧
      ((2 ^ h7QLen m_tay : ℕ) : ℝ) ≤ 322 * L := by
    intro B hB hMepsB L
    have hL1 : 1 ≤ L := paperLog_ge_one B
    have hL2B : L ≤ 2 * B := paperLog_le_two_mul hB
    have hM_le_B : (M : ℝ) ≤ B := by
      have h1 : (M : ℝ) ≤ (M : ℝ) / ε := (le_div_iff₀ hε0).mpr (mul_le_of_le_one_right (Nat.cast_nonneg M) hε1)
      exact h1.trans hMepsB
    have hK_le_B29 : (K : ℝ) ≤ B ^ (29 : ℕ) := by
      rw [hK_eq]
      exact hK_poly.trans (pow_le_pow_left₀ (by positivity) hMepsB 29)
    have hX_le_B29 : (X : ℝ) ≤ B ^ (29 : ℕ) := by
      dsimp only [X]
      exact hX_poly.trans (pow_le_pow_left₀ (by positivity) hMepsB 29)
    have hsqrtK_le_B29 : Real.sqrt (K : ℝ) ≤ B ^ (29 : ℕ) := by
      have h1 : Real.sqrt (K : ℝ) ≤ (K : ℝ) := by
        have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge1
        have hsq : (K : ℝ) ≤ (K : ℝ) ^ 2 := by rw [sq]; exact le_mul_of_one_le_right (by positivity) hK1
        exact (Real.sqrt_le_sqrt hsq).trans (by rw [Real.sqrt_sq (by positivity)])
      exact h1.trans hK_le_B29
    have hqM_le : (q_M : ℝ) ≤ 2 * L := by
      simpa using clog2_le_paperLog (k := 1) hB (by simpa using hM_le_B)
    have hk_le : (kExp : ℝ) ≤ 29 * L := exp_le_paperLog_of_pow_le hB
      (hK_poly.trans (pow_le_pow_left₀ (by positivity) hMepsB 29))
    have hqb_le : (q_b : ℝ) ≤ 29 * L :=
      (Nat.cast_le.mpr (Nat.sub_le kExp (kExp / 2))).trans hk_le
    have hx_le : (xExp : ℝ) ≤ 29 * L := exp_le_paperLog_of_pow_le hB
      (hX_poly.trans (pow_le_pow_left₀ (by positivity) hMepsB 29))
    have hc_le : (c_win : ℝ) ≤ 30 * L := by
      dsimp only [c_win]; push_cast; linarith
    have hm_ceil_pos : 1 ≤ ⌈64 * Real.sqrt (K : ℝ)⌉₊ := by
      have : (1 : ℝ) ≤ 64 * Real.sqrt (K : ℝ) := by linarith
      exact Nat.one_le_iff_ne_zero.mpr (by
        intro h0
        have := Nat.le_ceil (64 * Real.sqrt (K : ℝ))
        rw [h0, Nat.cast_zero] at this; linarith)
    have hm_le : (m_win : ℝ) ≤ 130 * Real.sqrt (K : ℝ) := by
      have h1 : (m_win : ℝ) ≤ 2 * (⌈64 * Real.sqrt (K : ℝ)⌉₊ : ℝ) := by
        exact_mod_cast pow_clog2_le_two_mul _ hm_ceil_pos
      have h2 : (⌈64 * Real.sqrt (K : ℝ)⌉₊ : ℝ) < 64 * Real.sqrt (K : ℝ) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      linarith
    have hcm_pos : 1 ≤ c_win * m_win :=
      Nat.mul_pos (by dsimp only [c_win]; omega) (Nat.pow_pos Nat.zero_lt_two)
    have hD_le1 : (D : ℝ) ≤ 7800 * L * Real.sqrt (K : ℝ) := by
      have h1 : (D : ℝ) ≤ 2 * ((c_win : ℝ) * (m_win : ℝ)) := by
        have hnat := pow_clog2_le_two_mul (c_win * m_win) hcm_pos
        simpa [D, q_D, Nat.cast_mul] using (Nat.cast_le (α := ℝ)).mpr hnat
      have h2 : (c_win : ℝ) * (m_win : ℝ) ≤ (30 * L) * (130 * Real.sqrt (K : ℝ)) :=
        mul_le_mul hc_le hm_le (Nat.cast_nonneg _) (by positivity)
      linarith
    have hcm_le_B44 : ((c_win * m_win : ℕ) : ℝ) ≤ B ^ (44 : ℕ) := by
      push_cast
      have hcB : (c_win : ℝ) ≤ B ^ (7 : ℕ) := by
        have h60 : (60 : ℝ) ≤ B ^ (6 : ℕ) :=
          (by norm_num : (60 : ℝ) ≤ 2 ^ (6 : ℕ)).trans (pow_le_pow_left₀ (by norm_num) hB 6)
        have : (c_win : ℝ) ≤ 60 * B := by linarith
        calc (c_win : ℝ) ≤ 60 * B := this
          _ ≤ B ^ (6 : ℕ) * B := mul_le_mul_of_nonneg_right h60 (by linarith)
          _ = B ^ (7 : ℕ) := by ring
      have hmB : (m_win : ℝ) ≤ B ^ (37 : ℕ) := by
        have h130 : (130 : ℝ) ≤ B ^ (8 : ℕ) :=
          (by norm_num : (130 : ℝ) ≤ 2 ^ (8 : ℕ)).trans (pow_le_pow_left₀ (by norm_num) hB 8)
        calc (m_win : ℝ) ≤ 130 * Real.sqrt (K : ℝ) := hm_le
          _ ≤ B ^ (8 : ℕ) * B ^ (29 : ℕ) := mul_le_mul h130 hsqrtK_le_B29 (by positivity) (by positivity)
          _ = B ^ (37 : ℕ) := by ring
      calc (c_win : ℝ) * (m_win : ℝ) ≤ B ^ (7 : ℕ) * B ^ (37 : ℕ) :=
            mul_le_mul hcB hmB (Nat.cast_nonneg _) (by positivity)
        _ = B ^ (44 : ℕ) := by ring
    have hD_le_B45 : (D : ℝ) ≤ B ^ (45 : ℕ) := by
      have h1 : (D : ℝ) ≤ 2 * ((c_win * m_win : ℕ) : ℝ) := by
        exact_mod_cast pow_clog2_le_two_mul (c_win * m_win) hcm_pos
      calc (D : ℝ) ≤ 2 * B ^ (44 : ℕ) := by linarith [hcm_le_B44]
        _ ≤ B * B ^ (44 : ℕ) := mul_le_mul_of_nonneg_right hB (by positivity)
        _ = B ^ (45 : ℕ) := by ring
    have hqD_le : (q_D : ℝ) ≤ 45 * L := by
      simpa using clog2_le_paperLog (k := 44) hB hcm_le_B44
    have hrg_le : (r_g : ℝ) ≤ 31201 * L := by
      have hdiv : 2 * ((D : ℝ) / (J : ℝ)) ≤ 31200 * L := by
        have h1 : (D : ℝ) / (J : ℝ) ≤ (7800 * L * Real.sqrt (K : ℝ)) / (J : ℝ) :=
          div_le_div_of_nonneg_right hD_le1 hJ_posR.le
        have h2 : (7800 * L * Real.sqrt (K : ℝ)) / (J : ℝ) = 7800 * L * (Real.sqrt (K : ℝ) / (J : ℝ)) := by ring
        rw [h2] at h1
        have h3 : 7800 * L * (Real.sqrt (K : ℝ) / (J : ℝ)) ≤ 7800 * L * 2 :=
          mul_le_mul_of_nonneg_left hsqrtK_div_J (by positivity)
        linarith
      have hceil : (⌈2 * ((D : ℝ) / (J : ℝ))⌉₊ : ℝ) ≤ 31201 * L := by
        have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 2 * ((D : ℝ) / (J : ℝ)))
        linarith
      dsimp only [r_g]
      rw [Nat.cast_max, Nat.cast_one]
      exact max_le (by linarith) hceil
    have hrg_le_B17 : (r_g : ℝ) ≤ B ^ (17 : ℕ) := by
      have h62 : (62402 : ℝ) ≤ B ^ (16 : ℕ) :=
        (by norm_num : (62402 : ℝ) ≤ 2 ^ (16 : ℕ)).trans (pow_le_pow_left₀ (by norm_num) hB 16)
      calc (r_g : ℝ) ≤ 31201 * (2 * B) := hrg_le.trans (mul_le_mul_of_nonneg_left hL2B (by norm_num))
        _ = 62402 * B := by ring
        _ ≤ B ^ (16 : ℕ) * B := mul_le_mul_of_nonneg_right h62 (by linarith)
        _ = B ^ (17 : ℕ) := by ring
    have hJ_le_B29 : (J : ℝ) ≤ B ^ (29 : ℕ) := hJ_le_sqrtK.trans hsqrtK_le_B29
    have harg_mtay : 16 * (J : ℝ) * (r_g : ℝ) * (X : ℝ) ≤ B ^ (79 : ℕ) := by
      have h16 : (16 : ℝ) ≤ B ^ (4 : ℕ) :=
        (by norm_num : (16 : ℝ) ≤ 2 ^ (4 : ℕ)).trans (pow_le_pow_left₀ (by norm_num) hB 4)
      calc 16 * (J : ℝ) * (r_g : ℝ) * (X : ℝ)
          ≤ B ^ (4 : ℕ) * B ^ (29 : ℕ) * B ^ (17 : ℕ) * B ^ (29 : ℕ) :=
            mul_le_mul (mul_le_mul (mul_le_mul h16 hJ_le_B29 (by positivity) (by positivity))
              hrg_le_B17 (by positivity) (by positivity)) hX_le_B29 (by positivity) (by positivity)
        _ = B ^ (79 : ℕ) := by ring
    have hmtay_le : (m_tay : ℝ) ≤ 159 * L := by
      have hlog : Real.logb 2 (16 * (J : ℝ) * (r_g : ℝ) * (X : ℝ)) ≤ 79 * L := by
        have h1 := Real.logb_le_logb_of_le (b := 2) one_lt_two (by positivity) harg_mtay
        rw [Real.logb_pow] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left (logb_two_le_paperLog B) (by norm_num))
      have hpos : 0 ≤ 2 * Real.logb 2 (16 * (J : ℝ) * (r_g : ℝ) * (X : ℝ)) := by
        have hJ1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ_pos
        have hr1 : (1 : ℝ) ≤ (r_g : ℝ) := by exact_mod_cast (le_max_left 1 _ : 1 ≤ r_g)
        have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (Nat.pow_pos Nat.zero_lt_two : 0 < X)
        have hge1 : (1 : ℝ) ≤ 16 * (J : ℝ) * (r_g : ℝ) * (X : ℝ) := by
          have h1 := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hJ1 hr1) hX1
          linarith
        have hln := Real.logb_nonneg one_lt_two hge1
        linarith
      have hceil := Nat.ceil_lt_add_one hpos
      dsimp only [m_tay]; linarith
    have hqlen_le : (h7QLen m_tay : ℝ) ≤ 161 * L := by
      have h1R : (h7QLen m_tay : ℝ) ≤ (m_tay : ℝ) + 2 := by exact_mod_cast h7QLen_le_add_two m_tay
      linarith
    have hcb_le : (counterBits m_tay : ℝ) ≤ 161 * L := by
      have h1R : (counterBits m_tay : ℝ) ≤ (m_tay : ℝ) + 2 := by exact_mod_cast counterBits_le_add_two m_tay
      linarith
    have h2qlen_le : ((2 ^ h7QLen m_tay : ℕ) : ℝ) ≤ 322 * L := by
      have h1 : ((2 ^ h7QLen m_tay : ℕ) : ℝ) ≤ 2 * ((m_tay : ℝ) + 2) := by
        exact_mod_cast h7QLen_pow_le m_tay
      linarith
    exact ⟨hqM_le, hqb_le, hc_le, hm_le, hD_le1, hD_le_B45, hqD_le, hrg_le, hrg_le_B17,
      hmtay_le, hqlen_le, hcb_le, h2qlen_le⟩
  -- Part 2: ACTUAL ancilla bound using base `B₀ = M / ε`!
  have hanc_bd : ((h1IdxAnc q_M m_tay q_b q_D a + q_M : ℕ) : ℝ) ≤
      75 * ((a : ℝ) + 450 * paperLog ((M : ℝ) / ε)) := by
    obtain ⟨hqM0, hqb0, _, _, _, _, hqD0, _, _, _, hqlen0, hcb0, _⟩ :=
      hparams_of_base ((M : ℝ) / ε) hMeps2 le_rfl
    have haR : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg _
    have hL0 : 1 ≤ paperLog ((M : ℝ) / ε) := paperLog_ge_one _
    have hancR : ((h1IdxAnc q_M m_tay q_b q_D a + q_M : ℕ) : ℝ) =
        8 * (h7QLen m_tay : ℝ) + 4 * (counterBits m_tay : ℝ) + 4 * (a : ℝ) +
        5 * (q_M : ℝ) + 4 * (q_b : ℝ) + 8 * (q_D : ℝ) + 39 := by
      exact_mod_cast hanc_eq
    rw [hancR]; linarith only [hqM0, hqb0, hqD0, hqlen0, hcb0, haR, hL0]
  -- Part 1: ACTUAL Clifford+T gate bound on `w_idx.length` using base `B = max 2 (M*(n+1)*S/ε)`!
  refine ⟨?_, hanc_bd⟩
  set B : ℝ := max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε)
  have hB2 : 2 ≤ B := le_max_left _ _
  have hMeps_le_B : (M : ℝ) / ε ≤ B := by
    refine le_trans ?_ (le_max_right _ _)
    have hns : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * (S : ℝ) := one_le_mul_of_one_le_of_one_le hn1 hS1
    have h1 : (M : ℝ) ≤ (M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) := by
      calc (M : ℝ) = (M : ℝ) * 1 := (mul_one _).symm
        _ ≤ (M : ℝ) * (((n + 1 : ℕ) : ℝ) * (S : ℝ)) := mul_le_mul_of_nonneg_left hns (by positivity)
        _ = (M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) := by ring
    exact div_le_div_of_nonneg_right h1 hε0.le
  obtain ⟨hqM_le, hqb_le, _, _, hD_le1, hD_le_B45, hqD_le, hrg_le, hrg_le_B17,
    hmtay_le, hqlen_le, hcb_le, h2qlen_le⟩ := hparams_of_base B hB2 hMeps_le_B
  have hL1 : 1 ≤ L_gate := paperLog_ge_one B
  have hL2B : L_gate ≤ 2 * B := paperLog_le_two_mul hB2
  have hM_le_B : (M : ℝ) ≤ B :=
    ((le_div_iff₀ hε0).mpr (mul_le_of_le_one_right (Nat.cast_nonneg M) hε1)).trans hMeps_le_B
  have hS_le_B : (S : ℝ) ≤ B := by
    refine le_trans ?_ (le_max_right _ _)
    have hmn : (1 : ℝ) ≤ (M : ℝ) * ((n + 1 : ℕ) : ℝ) := one_le_mul_of_one_le_of_one_le hM1 hn1
    have h1 : (S : ℝ) ≤ (M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) := le_mul_of_one_le_left (Nat.cast_nonneg S) hmn
    exact ((le_div_iff₀ hε0).mpr (mul_le_of_le_one_right (Nat.cast_nonneg S) hε1)).trans
      (div_le_div_of_nonneg_right h1 hε0.le)
  have hJ_le_B29 : (J : ℝ) ≤ B ^ (29 : ℕ) := by
    have h1 : (J : ℝ) ≤ (K : ℝ) := by
      have : J ≤ K := Nat.le_mul_of_pos_right J (Nat.pow_pos Nat.zero_lt_two)
      exact_mod_cast this
    rw [hK_eq] at h1
    exact h1.trans (hK_poly.trans (pow_le_pow_left₀ (by positivity) hMeps_le_B 29))
  have hX_le_B29 : (X : ℝ) ≤ B ^ (29 : ℕ) := by
    dsimp only [X]; exact hX_poly.trans (pow_le_pow_left₀ (by positivity) hMeps_le_B 29)
  have hpg_le : (p_g : ℝ) ≤ 95 * L_gate := by
    have hqD_B8 : (q_D : ℝ) ≤ B ^ (8 : ℕ) := by
      have h90 : (90 : ℝ) ≤ B ^ (7 : ℕ) :=
        (by norm_num : (90 : ℝ) ≤ 2 ^ (7 : ℕ)).trans (pow_le_pow_left₀ (by norm_num) hB2 7)
      calc (q_D : ℝ) ≤ 45 * (2 * B) := hqD_le.trans (mul_le_mul_of_nonneg_left hL2B (by norm_num))
        _ = 90 * B := by ring
        _ ≤ B ^ (7 : ℕ) * B := mul_le_mul_of_nonneg_right h90 (by linarith only [hB2])
        _ = B ^ (8 : ℕ) := by ring
    have hmtay_B10 : (m_tay : ℝ) ≤ B ^ (10 : ℕ) := by
      have h318 : (318 : ℝ) ≤ B ^ (9 : ℕ) :=
        (by norm_num : (318 : ℝ) ≤ 2 ^ (9 : ℕ)).trans (pow_le_pow_left₀ (by norm_num) hB2 9)
      calc (m_tay : ℝ) ≤ 159 * (2 * B) := hmtay_le.trans (mul_le_mul_of_nonneg_left hL2B (by norm_num))
        _ = 318 * B := by ring
        _ ≤ B ^ (9 : ℕ) * B := mul_le_mul_of_nonneg_right h318 (by linarith only [hB2])
        _ = B ^ (10 : ℕ) := by ring
    have harg_pg : 4 * (X : ℝ) * (((q_D ^ 2 + D : ℕ) : ℝ) +
        3 * (J : ℝ) * (r_g : ℝ) * ((m_tay : ℝ) * ((M : ℝ) * (S : ℝ)) + 4 * ((m_tay : ℝ) + 2))) ≤ B ^ (94 : ℕ) := by
      have hqD2 : (q_D : ℝ) ^ 2 ≤ B ^ (45 : ℕ) := by
        calc (q_D : ℝ) ^ 2 ≤ (B ^ (8 : ℕ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hqD_B8 2
          _ = B ^ (16 : ℕ) := by ring
          _ ≤ B ^ (45 : ℕ) := pow_le_pow_right₀ (by linarith only [hB2]) (by omega)
      have hqDD : ((q_D ^ 2 + D : ℕ) : ℝ) ≤ B ^ (46 : ℕ) := by
        push_cast
        have hsum : (q_D : ℝ) ^ 2 + (D : ℝ) ≤ 2 * B ^ (45 : ℕ) := by linarith only [hqD2, hD_le_B45]
        calc (q_D : ℝ) ^ 2 + (D : ℝ) ≤ 2 * B ^ (45 : ℕ) := hsum
          _ ≤ B * B ^ (45 : ℕ) := mul_le_mul_of_nonneg_right hB2 (by positivity)
          _ = B ^ (46 : ℕ) := by ring
      have hMS : (M : ℝ) * (S : ℝ) ≤ B ^ (2 : ℕ) := by
        calc (M : ℝ) * (S : ℝ) ≤ B * B := mul_le_mul hM_le_B hS_le_B (by positivity) (by positivity)
          _ = B ^ (2 : ℕ) := by ring
      have hinner : (m_tay : ℝ) * ((M : ℝ) * (S : ℝ)) + 4 * ((m_tay : ℝ) + 2) ≤ B ^ (14 : ℕ) := by
        have h1 : (m_tay : ℝ) * ((M : ℝ) * (S : ℝ)) ≤ B ^ (12 : ℕ) := by
          calc _ ≤ B ^ (10 : ℕ) * B ^ (2 : ℕ) := mul_le_mul hmtay_B10 hMS (by positivity) (by positivity)
            _ = B ^ (12 : ℕ) := by ring
        have h2 : 4 * ((m_tay : ℝ) + 2) ≤ 3 * B ^ (12 : ℕ) := by
          have hB1 : (1 : ℝ) ≤ B := by linarith only [hB2]
          have hB10 : (2 : ℝ) ≤ B ^ (10 : ℕ) := hB2.trans (le_self_pow₀ hB1 (by decide))
          have hB2_4 : (4 : ℝ) ≤ B ^ (2 : ℕ) :=
            (by norm_num : (4 : ℝ) ≤ 2 ^ (2 : ℕ)).trans (pow_le_pow_left₀ (by norm_num) hB2 2)
          have h8 : 4 * ((m_tay : ℝ) + 2) ≤ 8 * B ^ (10 : ℕ) := by linarith only [hmtay_B10, hB10]
          have hB12_nn : (0 : ℝ) ≤ B ^ (12 : ℕ) := by positivity
          calc 4 * ((m_tay : ℝ) + 2) ≤ 8 * B ^ (10 : ℕ) := h8
            _ = 2 * 4 * B ^ (10 : ℕ) := by ring
            _ ≤ 2 * B ^ (2 : ℕ) * B ^ (10 : ℕ) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB2_4 (by norm_num)) (by positivity)
            _ = 2 * B ^ (12 : ℕ) := by ring
            _ ≤ 3 * B ^ (12 : ℕ) := by linarith only [hB12_nn]
        have h4le : (4 : ℝ) * B ^ (12 : ℕ) ≤ B ^ (14 : ℕ) := by
          have hB2_4 : (4 : ℝ) ≤ B ^ (2 : ℕ) :=
            (by norm_num : (4 : ℝ) ≤ 2 ^ (2 : ℕ)).trans (pow_le_pow_left₀ (by norm_num) hB2 2)
          calc 4 * B ^ (12 : ℕ) ≤ B ^ (2 : ℕ) * B ^ (12 : ℕ) := mul_le_mul_of_nonneg_right hB2_4 (by positivity)
            _ = B ^ (14 : ℕ) := by ring
        linarith only [h1, h2, h4le]
      have hmid : 3 * (J : ℝ) * (r_g : ℝ) * ((m_tay : ℝ) * ((M : ℝ) * (S : ℝ)) + 4 * ((m_tay : ℝ) + 2)) ≤
          3 * B ^ (60 : ℕ) := by
        have hJr : (J : ℝ) * (r_g : ℝ) ≤ B ^ (46 : ℕ) := by
          calc _ ≤ B ^ (29 : ℕ) * B ^ (17 : ℕ) := mul_le_mul hJ_le_B29 hrg_le_B17 (by positivity) (by positivity)
            _ = B ^ (46 : ℕ) := by ring
        have hprod : (J : ℝ) * (r_g : ℝ) * ((m_tay : ℝ) * ((M : ℝ) * (S : ℝ)) + 4 * ((m_tay : ℝ) + 2)) ≤ B ^ (60 : ℕ) := by
          calc _ ≤ B ^ (46 : ℕ) * B ^ (14 : ℕ) := mul_le_mul hJr hinner (by positivity) (by positivity)
            _ = B ^ (60 : ℕ) := by ring
        linarith only [hprod]
      have hsum_le : ((q_D ^ 2 + D : ℕ) : ℝ) +
          3 * (J : ℝ) * (r_g : ℝ) * ((m_tay : ℝ) * ((M : ℝ) * (S : ℝ)) + 4 * ((m_tay : ℝ) + 2)) ≤
          B ^ (63 : ℕ) := by
        have h46_60 : B ^ (46 : ℕ) ≤ B ^ (60 : ℕ) := pow_le_pow_right₀ (by linarith only [hB2]) (by decide)
        have h4_B3 : (4 : ℝ) ≤ B ^ (3 : ℕ) :=
          (by norm_num : (4 : ℝ) ≤ 2 ^ (3 : ℕ)).trans (pow_le_pow_left₀ (by norm_num) hB2 3)
        calc _ ≤ 4 * B ^ (60 : ℕ) := by linarith only [hqDD, h46_60, hmid]
          _ ≤ B ^ (3 : ℕ) * B ^ (60 : ℕ) := mul_le_mul_of_nonneg_right h4_B3 (by positivity)
          _ = B ^ (63 : ℕ) := by ring
      have h4_B2 : (4 : ℝ) ≤ B ^ (2 : ℕ) :=
        (by norm_num : (4 : ℝ) ≤ 2 ^ (2 : ℕ)).trans (pow_le_pow_left₀ (by norm_num) hB2 2)
      calc 4 * (X : ℝ) * _ ≤ B ^ (2 : ℕ) * B ^ (29 : ℕ) * B ^ (63 : ℕ) :=
            mul_le_mul (mul_le_mul h4_B2 hX_le_B29 (by positivity) (by positivity))
              hsum_le (by positivity) (by positivity)
        _ = B ^ (94 : ℕ) := by ring
    have hlog : Real.logb 2 (4 * (X : ℝ) * (((q_D ^ 2 + D : ℕ) : ℝ) +
        3 * (J : ℝ) * (r_g : ℝ) * ((m_tay : ℝ) * ((M : ℝ) * (S : ℝ)) + 4 * ((m_tay : ℝ) + 2)))) ≤ 94 * L_gate := by
      have hD_posR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos Nat.zero_lt_two)
      have hX_posR : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos Nat.zero_lt_two)
      have hpos : 0 < 4 * (X : ℝ) * (((q_D ^ 2 + D : ℕ) : ℝ) +
          3 * (J : ℝ) * (r_g : ℝ) * ((m_tay : ℝ) * ((M : ℝ) * (S : ℝ)) + 4 * ((m_tay : ℝ) + 2))) := by
        push_cast; positivity
      have h1 := Real.logb_le_logb_of_le (b := 2) one_lt_two hpos harg_pg
      rw [Real.logb_pow] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (logb_two_le_paperLog B) (by norm_num))
    have hceil : (⌈Real.logb 2 (4 * (X : ℝ) * (((q_D ^ 2 + D : ℕ) : ℝ) +
        3 * (J : ℝ) * (r_g : ℝ) * ((m_tay : ℝ) * ((M : ℝ) * (S : ℝ)) + 4 * ((m_tay : ℝ) + 2))))⌉₊ : ℝ) ≤
        95 * L_gate := by
      by_cases hneg : Real.logb 2 (4 * (X : ℝ) * (((q_D ^ 2 + D : ℕ) : ℝ) +
          3 * (J : ℝ) * (r_g : ℝ) * ((m_tay : ℝ) * ((M : ℝ) * (S : ℝ)) + 4 * ((m_tay : ℝ) + 2)))) ≤ 0
      · rw [Nat.ceil_eq_zero.mpr hneg]; push_cast; linarith only [hL1]
      · have hlt := Nat.ceil_lt_add_one (le_of_not_ge hneg); linarith only [hlt, hlog, hL1]
    dsimp only [p_g]
    rw [Nat.cast_max, Nat.cast_one]
    exact max_le (by linarith only [hL1]) hceil
  -- Bound `fsk.gateCount 2 p_g` and `ctrlLocalGateCount fsk p_g` by `G_syn`!
  set C_syn : ℝ := max 1 fsk.constC
  set G_syn : ℝ := C_syn * (1520 : ℝ) ^ fsk.polyDeg * L_gate ^ fsk.polyDeg
  have hCsyn1 : 1 ≤ C_syn := le_max_left _ _
  have hGsyn1 : 1 ≤ G_syn := by
    dsimp only [G_syn]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hCsyn1 (one_le_pow₀ (by norm_num)))
      (one_le_pow₀ hL1)
  have hgc_le : ∀ q : ℕ, q ≤ 4 → (fsk.gateCount q p_g : ℝ) ≤ G_syn := fun q hq => by
    have h1 := fsk.gateCount_poly q p_g (le_max_left 1 _)
    have h2q : ((2 : ℝ) ^ q) ≤ 16 :=
      (pow_le_pow_right₀ (by norm_num) hq).trans (by norm_num)
    have hpow : (((2 : ℝ) ^ q) ^ fsk.polyDeg) * (p_g : ℝ) ^ fsk.polyDeg ≤
        (1520 : ℝ) ^ fsk.polyDeg * L_gate ^ fsk.polyDeg := by
      have ha : ((2 : ℝ) ^ q) ^ fsk.polyDeg ≤ (16 : ℝ) ^ fsk.polyDeg :=
        pow_le_pow_left₀ (by positivity) h2q _
      have hb : (p_g : ℝ) ^ fsk.polyDeg ≤ (95 * L_gate) ^ fsk.polyDeg :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hpg_le _
      calc _ ≤ (16 : ℝ) ^ fsk.polyDeg * (95 * L_gate) ^ fsk.polyDeg :=
            mul_le_mul ha hb (by positivity) (by positivity)
        _ = (16 * 95 : ℝ) ^ fsk.polyDeg * L_gate ^ fsk.polyDeg := by rw [mul_pow, mul_pow]; ring
        _ = (1520 : ℝ) ^ fsk.polyDeg * L_gate ^ fsk.polyDeg := by norm_num
    calc (fsk.gateCount q p_g : ℝ)
        ≤ fsk.constC * ((2 : ℝ) ^ q) ^ fsk.polyDeg * (p_g : ℝ) ^ fsk.polyDeg := h1
      _ = fsk.constC * (((2 : ℝ) ^ q) ^ fsk.polyDeg * (p_g : ℝ) ^ fsk.polyDeg) := by ring
      _ ≤ C_syn * ((1520 : ℝ) ^ fsk.polyDeg * L_gate ^ fsk.polyDeg) :=
          mul_le_mul (le_max_right _ _) hpow (by positivity) (by positivity)
      _ = G_syn := by ring
  have hgc2 : (fsk.gateCount 2 p_g : ℝ) ≤ G_syn := hgc_le 2 (by omega)
  have hgc4 : (ctrlLocalGateCount fsk p_g : ℝ) ≤ G_syn := by
    unfold ctrlLocalGateCount
    rw [Nat.cast_max]
    exact max_le (hgc_le 2 (by omega)) (hgc_le 3 (by omega))
  -- Bound the pieces of `hw_len_nat` in ℝ (explicit monotonicity, zero `nlinarith`!)
  have hMS1 : (1 : ℝ) ≤ (M : ℝ) * (S : ℝ) := one_le_mul_of_one_le_of_one_le hM1 hS1
  have hL2_ge1 : (1 : ℝ) ≤ L_gate ^ 2 := one_le_pow₀ hL1
  have hL_le_L2 : L_gate ≤ L_gate ^ 2 := by rw [sq]; exact le_mul_of_one_le_right (by positivity) hL1
  have hL2_le_L3 : L_gate ^ 2 ≤ L_gate ^ 3 := by
    rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) hL1
  have hS_le_MS : (S : ℝ) ≤ (M : ℝ) * (S : ℝ) := le_mul_of_one_le_left (Nat.cast_nonneg S) hM1
  have ha_le_S : (a : ℝ) ≤ (M : ℝ) * (S : ℝ) := by exact_mod_cast haS
  have hL_MS : L_gate ≤ L_gate * ((M : ℝ) * (S : ℝ)) := le_mul_of_one_le_right (by positivity) hMS1
  have hSL : (M : ℝ) * (S : ℝ) ≤ L_gate * ((M : ℝ) * (S : ℝ)) :=
    le_mul_of_one_le_left (by positivity) hL1
  have hGL_MS : L_gate ≤ G_syn * L_gate * ((M : ℝ) * (S : ℝ)) := by
    calc L_gate ≤ G_syn * L_gate := le_mul_of_one_le_left (by positivity) hGsyn1
      _ ≤ G_syn * L_gate * ((M : ℝ) * (S : ℝ)) := le_mul_of_one_le_right (by positivity) hMS1
  have hGL2_MS : L_gate ^ 2 ≤ G_syn * L_gate ^ 2 * ((M : ℝ) * (S : ℝ)) := by
    calc L_gate ^ 2 ≤ G_syn * L_gate ^ 2 := le_mul_of_one_le_left (by positivity) hGsyn1
      _ ≤ G_syn * L_gate ^ 2 * ((M : ℝ) * (S : ℝ)) := le_mul_of_one_le_right (by positivity) hMS1
  have hidxAnc_le : (idxAncWidth q_M q_b q_D a : ℝ) ≤ 132 * L_gate * ((M : ℝ) * (S : ℝ)) := by
    have h1 : idxAncWidth q_M q_b q_D a = a + q_M + q_b + 2 * q_D + 6 := by
      have := ccAncWidth_formula q_b q_D (a + q_M + 1); unfold idxAncWidth; omega
    have h1R : (idxAncWidth q_M q_b q_D a : ℝ) = (a : ℝ) + (q_M : ℝ) + (q_b : ℝ) + 2 * (q_D : ℝ) + 6 := by
      rw [h1]; push_cast; ring
    rw [h1R]; linarith only [ha_le_S, hSL, hqM_le, hqb_le, hqD_le, hL1, hL_MS]
  have hcoreAnc_le : (h7CoreAncCount m_tay (idxAncWidth q_M q_b q_D a) : ℝ) ≤
      1237 * L_gate * ((M : ℝ) * (S : ℝ)) := by
    have h1 : (h7CoreAncCount m_tay (idxAncWidth q_M q_b q_D a) : ℝ) =
        4 * (h7QLen m_tay : ℝ) + 2 * (counterBits m_tay : ℝ) + 2 * (idxAncWidth q_M q_b q_D a : ℝ) + 7 := by
      unfold h7CoreAncCount h6WorkQubits; push_cast; ring
    rw [h1]; linarith only [hqlen_le, hcb_le, hidxAnc_le, hL1, hL_MS]
  have hGcc_le : ((M * (S * ctrlLocalGateCount fsk p_g + 108 * q_M + 12) +
      34 * (2 ^ q_b - 1) * n + 98 * q_D + 2 * q_b + 29 : ℕ) : ℝ) ≤
      4726 * G_syn * L_gate * ((M : ℝ) * (S : ℝ)) + 34 * ((2 ^ q_b : ℕ) : ℝ) * (n : ℝ) := by
    have hsub : ((2 ^ q_b - 1 : ℕ) : ℝ) ≤ ((2 ^ q_b : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_le (2 ^ q_b) 1
    have h1 : ((M * (S * ctrlLocalGateCount fsk p_g + 108 * q_M + 12) : ℕ) : ℝ) ≤
        229 * G_syn * L_gate * ((M : ℝ) * (S : ℝ)) := by
      push_cast
      have ht1 : (S : ℝ) * (ctrlLocalGateCount fsk p_g : ℝ) ≤ G_syn * L_gate * (S : ℝ) := by
        have h1' : (ctrlLocalGateCount fsk p_g : ℝ) ≤ G_syn * L_gate :=
          hgc4.trans (le_mul_of_one_le_right (by positivity) hL1)
        calc (S : ℝ) * (ctrlLocalGateCount fsk p_g : ℝ)
            ≤ (S : ℝ) * (G_syn * L_gate) := mul_le_mul_of_nonneg_left h1' (Nat.cast_nonneg S)
          _ = G_syn * L_gate * (S : ℝ) := by ring
      have ht2 : 108 * (q_M : ℝ) + 12 ≤ 228 * G_syn * L_gate * (S : ℝ) := by
        have hGL : L_gate ≤ G_syn * L_gate * (S : ℝ) :=
          (le_mul_of_one_le_left (by positivity) hGsyn1).trans (le_mul_of_one_le_right (by positivity) hS1)
        linarith only [hqM_le, hL1, hGL]
      calc (M : ℝ) * ((S : ℝ) * (ctrlLocalGateCount fsk p_g : ℝ) + 108 * (q_M : ℝ) + 12)
          ≤ (M : ℝ) * (G_syn * L_gate * (S : ℝ) + 228 * G_syn * L_gate * (S : ℝ)) :=
            mul_le_mul_of_nonneg_left (by linarith only [ht1, ht2]) (Nat.cast_nonneg M)
        _ = 229 * G_syn * L_gate * ((M : ℝ) * (S : ℝ)) := by ring
    have h2 : ((34 * (2 ^ q_b - 1) * n : ℕ) : ℝ) ≤ 34 * ((2 ^ q_b : ℕ) : ℝ) * (n : ℝ) := by
      have hsub' : ((2 ^ q_b - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ q_b := by push_cast at hsub; exact hsub
      push_cast
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsub' (by norm_num)) (Nat.cast_nonneg n)
    have h3 : ((98 * q_D + 2 * q_b + 29 : ℕ) : ℝ) ≤ 4497 * G_syn * L_gate * ((M : ℝ) * (S : ℝ)) := by
      push_cast; linarith only [hqD_le, hqb_le, hL1, hGL_MS]
    push_cast at h1 h2 h3 ⊢; linarith only [h1, h2, h3]
  -- Bound the three top-level summands of `w_idx.length`!
  have hw_len_R : (w_idx.length : ℝ) ≤
      (((q_D ^ 2 * fsk.gateCount 2 p_g + 3 * q_D : ℕ) : ℝ) +
       (J : ℝ) * ((r_g : ℝ) * (3 * ((m_tay : ℝ) *
          (((M * (S * ctrlLocalGateCount fsk p_g + 108 * q_M + 12) +
              34 * (2 ^ q_b - 1) * n + 98 * q_D + 2 * q_b + 29 : ℕ) : ℝ) +
            120 * (h7QLen m_tay : ℝ) + 108 * (idxAncWidth q_M q_b q_D a : ℝ) +
            31 * (counterBits m_tay : ℝ) + 28) +
          2 * (((2 ^ h7QLen m_tay : ℕ) : ℝ) * ((fsk.gateCount 2 p_g : ℝ) + 108 * (h7QLen m_tay : ℝ) + 12)) +
          54 * (h7QLen m_tay : ℝ) + 8) +
          2 * (108 * (h7CoreAncCount m_tay (idxAncWidth q_M q_b q_D a) : ℝ) + 16))) +
       (D : ℝ) * ((fsk.gateCount 2 p_g : ℝ) + 108 * (q_D : ℝ) + 12)) := by
    have hcast : (w_idx.length : ℝ) ≤ _ := (Nat.cast_le (α := ℝ)).mpr hw_len_nat
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcast
  have hT1 : ((q_D ^ 2 * fsk.gateCount 2 p_g + 3 * q_D : ℕ) : ℝ) ≤
      2160 * G_syn * L_gate ^ 3 * (Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) := by
    push_cast
    have hqD2 : (q_D : ℝ) ^ 2 ≤ 2025 * L_gate ^ 2 := by
      calc (q_D : ℝ) ^ 2 ≤ (45 * L_gate) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hqD_le 2
        _ = 2025 * L_gate ^ 2 := by ring
    have ha : (q_D : ℝ) ^ 2 * (fsk.gateCount 2 p_g : ℝ) ≤ 2025 * G_syn * L_gate ^ 2 := by
      calc _ ≤ (2025 * L_gate ^ 2) * G_syn := mul_le_mul hqD2 hgc2 (Nat.cast_nonneg _) (by positivity)
        _ = 2025 * G_syn * L_gate ^ 2 := by ring
    have hb : 3 * (q_D : ℝ) ≤ 135 * L_gate := by linarith only [hqD_le]
    have hsum : (q_D : ℝ) ^ 2 * (fsk.gateCount 2 p_g : ℝ) + 3 * (q_D : ℝ) ≤ 2160 * G_syn * L_gate ^ 3 := by
      have hL23 : G_syn * L_gate ^ 2 ≤ G_syn * L_gate ^ 3 := mul_le_mul_of_nonneg_left hL2_le_L3 (by positivity)
      have hL13 : L_gate ≤ G_syn * L_gate ^ 3 :=
        (hL_le_L2.trans hL2_le_L3).trans (le_mul_of_one_le_left (by positivity) hGsyn1)
      linarith only [ha, hb, hL23, hL13]
    have hmul : 1 ≤ Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ) := by
      have := one_le_mul_of_one_le_of_one_le hsqrtK_ge1 hMS1; linarith only [this]
    exact hsum.trans (le_mul_of_one_le_right (by positivity) hmul)
  have hT3 : (D : ℝ) * ((fsk.gateCount 2 p_g : ℝ) + 108 * (q_D : ℝ) + 12) ≤
      40000000 * G_syn * L_gate ^ 3 * (Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) := by
    have hf : (fsk.gateCount 2 p_g : ℝ) + 108 * (q_D : ℝ) + 12 ≤ 4873 * G_syn * L_gate := by
      have ha : (fsk.gateCount 2 p_g : ℝ) ≤ G_syn * L_gate :=
        hgc2.trans (le_mul_of_one_le_right (by positivity) hL1)
      have hb : L_gate ≤ G_syn * L_gate := le_mul_of_one_le_left (by positivity) hGsyn1
      linarith only [ha, hb, hqD_le, hL1]
    calc (D : ℝ) * ((fsk.gateCount 2 p_g : ℝ) + 108 * (q_D : ℝ) + 12)
        ≤ (7800 * L_gate * Real.sqrt (K : ℝ)) * (4873 * G_syn * L_gate) :=
          mul_le_mul hD_le1 hf (by positivity) (by positivity)
      _ = 38009400 * G_syn * (L_gate ^ 2 * Real.sqrt (K : ℝ)) := by ring
      _ ≤ 38009400 * G_syn * (L_gate ^ 3 * (Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hB' : Real.sqrt (K : ℝ) ≤ Real.sqrt (K : ℝ) * ((M : ℝ) * (S : ℝ)) :=
            le_mul_of_one_le_right (Real.sqrt_nonneg _) hMS1
          have := mul_le_mul hL2_le_L3 hB' (Real.sqrt_nonneg _) (by positivity)
          linarith only [this]
      _ ≤ 40000000 * G_syn * L_gate ^ 3 * (Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) := by
          have hnn : 0 ≤ G_syn * L_gate ^ 3 * (Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) := by positivity
          have hrew : 38009400 * G_syn * (L_gate ^ 3 * (Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ))) =
              38009400 * (G_syn * L_gate ^ 3 * (Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ))) := by ring
          linarith only [hrew, hnn]
  have hT2 : (J : ℝ) * ((r_g : ℝ) * (3 * ((m_tay : ℝ) *
          (((M * (S * ctrlLocalGateCount fsk p_g + 108 * q_M + 12) +
              34 * (2 ^ q_b - 1) * n + 98 * q_D + 2 * q_b + 29 : ℕ) : ℝ) +
            120 * (h7QLen m_tay : ℝ) + 108 * (idxAncWidth q_M q_b q_D a : ℝ) +
            31 * (counterBits m_tay : ℝ) + 28) +
          2 * (((2 ^ h7QLen m_tay : ℕ) : ℝ) * ((fsk.gateCount 2 p_g : ℝ) + 108 * (h7QLen m_tay : ℝ) + 12)) +
          54 * (h7QLen m_tay : ℝ) + 8) +
          2 * (108 * (h7CoreAncCount m_tay (idxAncWidth q_M q_b q_D a) : ℝ) + 16))) ≤
      (2 : ℝ) ^ (41 : ℕ) * G_syn * L_gate ^ 3 * ((K : ℝ) * (n : ℝ) + Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) := by
    have hA : ((M * (S * ctrlLocalGateCount fsk p_g + 108 * q_M + 12) +
        34 * (2 ^ q_b - 1) * n + 98 * q_D + 2 * q_b + 29 : ℕ) : ℝ) +
        120 * (h7QLen m_tay : ℝ) + 108 * (idxAncWidth q_M q_b q_D a : ℝ) +
        31 * (counterBits m_tay : ℝ) + 28 ≤
        43323 * G_syn * L_gate * ((M : ℝ) * (S : ℝ)) + 34 * ((2 ^ q_b : ℕ) : ℝ) * (n : ℝ) := by
      have hidxG : (idxAncWidth q_M q_b q_D a : ℝ) ≤ 132 * G_syn * L_gate * ((M : ℝ) * (S : ℝ)) := by
        have hGL : L_gate ≤ G_syn * L_gate := le_mul_of_one_le_left (by positivity) hGsyn1
        have h1 : 132 * L_gate * ((M : ℝ) * (S : ℝ)) ≤ 132 * G_syn * L_gate * ((M : ℝ) * (S : ℝ)) := by
          calc 132 * L_gate * ((M : ℝ) * (S : ℝ))
              = 132 * (L_gate * ((M : ℝ) * (S : ℝ))) := by ring
            _ ≤ 132 * ((G_syn * L_gate) * ((M : ℝ) * (S : ℝ))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hGL (by positivity)) (by norm_num)
            _ = 132 * G_syn * L_gate * ((M : ℝ) * (S : ℝ)) := by ring
        linarith only [hidxAnc_le, h1]
      linarith only [hGcc_le, hqlen_le, hidxG, hcb_le, hGL_MS, hL1]
    have hB_term : (m_tay : ℝ) * (((M * (S * ctrlLocalGateCount fsk p_g + 108 * q_M + 12) +
          34 * (2 ^ q_b - 1) * n + 98 * q_D + 2 * q_b + 29 : ℕ) : ℝ) +
          120 * (h7QLen m_tay : ℝ) + 108 * (idxAncWidth q_M q_b q_D a : ℝ) +
          31 * (counterBits m_tay : ℝ) + 28) ≤
        6888357 * G_syn * L_gate ^ 2 * ((M : ℝ) * (S : ℝ)) + 5406 * L_gate * ((2 ^ q_b : ℕ) : ℝ) * (n : ℝ) := by
      calc (m_tay : ℝ) * (((M * (S * ctrlLocalGateCount fsk p_g + 108 * q_M + 12) +
            34 * (2 ^ q_b - 1) * n + 98 * q_D + 2 * q_b + 29 : ℕ) : ℝ) +
            120 * (h7QLen m_tay : ℝ) + 108 * (idxAncWidth q_M q_b q_D a : ℝ) +
            31 * (counterBits m_tay : ℝ) + 28)
          ≤ (159 * L_gate) * (43323 * G_syn * L_gate * ((M : ℝ) * (S : ℝ)) +
              34 * ((2 ^ q_b : ℕ) : ℝ) * (n : ℝ)) :=
            mul_le_mul hmtay_le hA (by positivity) (by positivity)
        _ = 6888357 * G_syn * L_gate ^ 2 * ((M : ℝ) * (S : ℝ)) +
              5406 * L_gate * ((2 ^ q_b : ℕ) : ℝ) * (n : ℝ) := by ring
    have hC_term : 2 * (((2 ^ h7QLen m_tay : ℕ) : ℝ) * ((fsk.gateCount 2 p_g : ℝ) + 108 * (h7QLen m_tay : ℝ) + 12)) ≤
        11206244 * G_syn * L_gate ^ 2 * ((M : ℝ) * (S : ℝ)) := by
      have hf : (fsk.gateCount 2 p_g : ℝ) + 108 * (h7QLen m_tay : ℝ) + 12 ≤ 17401 * G_syn * L_gate := by
        have ha : (fsk.gateCount 2 p_g : ℝ) ≤ G_syn * L_gate :=
          hgc2.trans (le_mul_of_one_le_right (by positivity) hL1)
        have hb : L_gate ≤ G_syn * L_gate := le_mul_of_one_le_left (by positivity) hGsyn1
        linarith only [ha, hb, hqlen_le, hL1]
      have h1 : ((2 ^ h7QLen m_tay : ℕ) : ℝ) * ((fsk.gateCount 2 p_g : ℝ) + 108 * (h7QLen m_tay : ℝ) + 12) ≤
          (322 * L_gate) * (17401 * G_syn * L_gate) :=
        mul_le_mul h2qlen_le hf (by positivity) (by positivity)
      have h2 : 2 * ((322 * L_gate) * (17401 * G_syn * L_gate)) = 11206244 * (G_syn * L_gate ^ 2) := by ring
      have h3 : G_syn * L_gate ^ 2 ≤ G_syn * L_gate ^ 2 * ((M : ℝ) * (S : ℝ)) :=
        le_mul_of_one_le_right (by positivity) hMS1
      linarith only [h1, h2, h3]
    have hD_term : 54 * (h7QLen m_tay : ℝ) + 8 ≤ 8702 * G_syn * L_gate ^ 2 * ((M : ℝ) * (S : ℝ)) := by
      have hL12 : L_gate ≤ G_syn * L_gate ^ 2 * ((M : ℝ) * (S : ℝ)) := hL_le_L2.trans hGL2_MS
      linarith only [hqlen_le, hL1, hL12]
    have hE_term : 2 * (108 * (h7CoreAncCount m_tay (idxAncWidth q_M q_b q_D a) : ℝ) + 16) ≤
        267224 * G_syn * L_gate ^ 2 * ((M : ℝ) * (S : ℝ)) := by
      have hcoreG : (h7CoreAncCount m_tay (idxAncWidth q_M q_b q_D a) : ℝ) ≤
          1237 * G_syn * L_gate ^ 2 * ((M : ℝ) * (S : ℝ)) := by
        have h1 : L_gate * ((M : ℝ) * (S : ℝ)) ≤ G_syn * L_gate ^ 2 * ((M : ℝ) * (S : ℝ)) :=
          mul_le_mul_of_nonneg_right (hL_le_L2.trans (le_mul_of_one_le_left (by positivity) hGsyn1)) (by positivity)
        linarith only [hcoreAnc_le, h1]
      have h12 : (1 : ℝ) ≤ G_syn * L_gate ^ 2 * ((M : ℝ) * (S : ℝ)) := hL1.trans (hL_le_L2.trans hGL2_MS)
      linarith only [hcoreG, h12]
    have hinner_tot : 3 * ((m_tay : ℝ) * (((M * (S * ctrlLocalGateCount fsk p_g + 108 * q_M + 12) +
          34 * (2 ^ q_b - 1) * n + 98 * q_D + 2 * q_b + 29 : ℕ) : ℝ) +
          120 * (h7QLen m_tay : ℝ) + 108 * (idxAncWidth q_M q_b q_D a : ℝ) +
          31 * (counterBits m_tay : ℝ) + 28) +
        2 * (((2 ^ h7QLen m_tay : ℕ) : ℝ) * ((fsk.gateCount 2 p_g : ℝ) + 108 * (h7QLen m_tay : ℝ) + 12)) +
        54 * (h7QLen m_tay : ℝ) + 8) +
        2 * (108 * (h7CoreAncCount m_tay (idxAncWidth q_M q_b q_D a) : ℝ) + 16) ≤
        54577133 * G_syn * L_gate ^ 2 * ((M : ℝ) * (S : ℝ)) + 16218 * L_gate * ((2 ^ q_b : ℕ) : ℝ) * (n : ℝ) := by
      linarith only [hB_term, hC_term, hD_term, hE_term]
    have hrg_mul := mul_le_mul hrg_le hinner_tot (by positivity) (by positivity)
    have hJ_mul := mul_le_mul_of_nonneg_left hrg_mul hJ_posR.le
    have hJ2qb : (J : ℝ) * ((2 ^ q_b : ℕ) : ℝ) = (K : ℝ) := by exact_mod_cast rfl
    have hJ_rhs : (J : ℝ) * ((31201 * L_gate) *
        (54577133 * G_syn * L_gate ^ 2 * ((M : ℝ) * (S : ℝ)) +
          16218 * L_gate * ((2 ^ q_b : ℕ) : ℝ) * (n : ℝ))) ≤
        (2 : ℝ) ^ (41 : ℕ) * G_syn * L_gate ^ 3 *
          ((K : ℝ) * (n : ℝ) + Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) := by
      have hexp : (J : ℝ) * ((31201 * L_gate) *
          (54577133 * G_syn * L_gate ^ 2 * ((M : ℝ) * (S : ℝ)) +
            16218 * L_gate * ((2 ^ q_b : ℕ) : ℝ) * (n : ℝ))) =
          (31201 * 54577133 : ℝ) * (G_syn * L_gate ^ 3 * ((J : ℝ) * ((M : ℝ) * (S : ℝ)))) +
          (31201 * 16218 : ℝ) * (L_gate ^ 2 * ((K : ℝ) * (n : ℝ))) := by
        rw [← hJ2qb]; ring
      rw [hexp]
      have h1 : G_syn * L_gate ^ 3 * ((J : ℝ) * ((M : ℝ) * (S : ℝ))) ≤
          G_syn * L_gate ^ 3 * (Real.sqrt (K : ℝ) * ((M : ℝ) * (S : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hJ_le_sqrtK (by positivity)) (by positivity)
      have h2 : L_gate ^ 2 * ((K : ℝ) * (n : ℝ)) ≤ G_syn * L_gate ^ 3 * ((K : ℝ) * (n : ℝ)) :=
        mul_le_mul_of_nonneg_right (hL2_le_L3.trans (le_mul_of_one_le_left (by positivity) hGsyn1)) (by positivity)
      have hc1 : (31201 * 54577133 : ℝ) ≤ (2 : ℝ) ^ (41 : ℕ) := by norm_num
      have hc2 : (31201 * 16218 : ℝ) ≤ (2 : ℝ) ^ (41 : ℕ) := by norm_num
      calc _ ≤ (2 : ℝ) ^ (41 : ℕ) * (G_syn * L_gate ^ 3 * (Real.sqrt (K : ℝ) * ((M : ℝ) * (S : ℝ)))) +
            (2 : ℝ) ^ (41 : ℕ) * (G_syn * L_gate ^ 3 * ((K : ℝ) * (n : ℝ))) :=
          add_le_add
            (mul_le_mul hc1 h1 (by positivity) (by positivity))
            (mul_le_mul hc2 h2 (by positivity) (by positivity))
        _ = _ := by ring
    exact hJ_mul.trans hJ_rhs
  have hsum_all : (w_idx.length : ℝ) ≤
      ((2 : ℝ) ^ (41 : ℕ) + 2160 + 40000000) * G_syn * L_gate ^ 3 *
        ((K : ℝ) * (n : ℝ) + Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) := by
    have hpad : (2160 + 40000000 : ℝ) * (G_syn * L_gate ^ 3) * (Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) ≤
        (2160 + 40000000 : ℝ) * (G_syn * L_gate ^ 3) * ((K : ℝ) * (n : ℝ) + Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
    linarith only [hw_len_R, hT1, hT2, hT3, hpad]
  have hnum : ((2 : ℝ) ^ (41 : ℕ) + 2160 + 40000000 : ℝ) ≤ (2 : ℝ) ^ (42 : ℕ) := by norm_num
  have hrew : (2 : ℝ) ^ (42 : ℕ) * G_syn * L_gate ^ 3 *
      ((K : ℝ) * (n : ℝ) + Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) =
      (2 : ℝ) ^ (42 : ℕ) * C_syn * (1520 : ℝ) ^ fsk.polyDeg *
        ((K : ℝ) * (n : ℝ) + Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) * L_gate ^ (fsk.polyDeg + 3) := by
    dsimp only [G_syn]; rw [pow_add]; ring
  rw [← hrew]
  exact hsum_all.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnum (by positivity)) (by positivity))
    (by positivity))

private lemma pow_clog_le_two_mul {M : ℕ} (hM : 1 ≤ M) : 2 ^ Nat.clog 2 M ≤ 2 * M := by
  by_cases h1 : M ≤ 1
  · have hMeq : M = 1 := by omega
    subst hMeq
    have hc : Nat.clog 2 1 = 0 := by decide
    rw [hc]; omega
  · have hM2 : 2 ≤ M := by omega
    have hpos : 1 ≤ Nat.clog 2 M := by
      by_contra h0
      have hc0 : Nat.clog 2 M = 0 := by omega
      have hle := Nat.le_pow_clog (by norm_num : 1 < 2) M
      rw [hc0, pow_zero] at hle; omega
    have hlt : 2 ^ (Nat.clog 2 M - 1) < M :=
      Nat.pow_pred_clog_lt_self (by norm_num : 1 < 2) (by omega : 1 < M)
    have hpow : 2 ^ Nat.clog 2 M = 2 * 2 ^ (Nat.clog 2 M - 1) := by
      conv_lhs => rw [show Nat.clog 2 M = (Nat.clog 2 M - 1) + 1 by omega, pow_succ]
      ring
    omega

theorem lem_h1_coherent_indexed_effect {M a n S : ℕ} (fsk : FiniteSynthSpec)
    (kExp xExp b_acc : ℕ) (hxExp : 1 ≤ xExp)
    (C : Selector M a n S)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO_norm : ∀ i, ‖(O i).mat‖ ≤ 1)
    (hO_zb : ∀ i, zeroBlock (evalLocalCircuit (C.ref i)) = (O i).mat) :
    let q_M : ℕ := Nat.clog 2 M
    let hqM : M ≤ 2 ^ q_M := Nat.le_pow_clog (by norm_num) M
    let q_J : ℕ := kExp / 2
    let q_b : ℕ := kExp - kExp / 2
    let J : ℕ := 2 ^ q_J
    let K : ℕ := J * 2 ^ q_b
    let X : ℕ := 2 ^ xExp
    let c_win : ℕ := 1 + xExp
    let m_win : ℕ := 2 ^ Nat.clog 2 ⌈64 * Real.sqrt (K : ℝ)⌉₊
    let q_D : ℕ := Nat.clog 2 (c_win * m_win)
    let D : ℕ := 2 ^ q_D
    let s_dyad : ℕ := Nat.clog 2 ⌈4 * Real.sqrt (K : ℝ)⌉₊
    let r_g : ℕ := max 1 ⌈2 * ((D : ℝ) / (J : ℝ))⌉₊
    let m_tay : ℕ := ⌈2 * Real.logb 2 (16 * (J : ℝ) * (r_g : ℝ) * (X : ℝ))⌉₊
    let p_g : ℕ := max 1 ⌈Real.logb 2 (4 * (X : ℝ) *
      (((q_D ^ 2 + D : ℕ) : ℝ) +
        3 * (J : ℝ) * (r_g : ℝ) * ((m_tay : ℝ) * ((M : ℝ) * (S : ℝ)) + 4 * ((m_tay : ℝ) + 2))))⌉₊
    let w_idx := compiledIndexedPhaseSamplerWord (J := J) (q_b := q_b) (m_tay := m_tay) (q_D := q_D)
      fsk p_g q_M hqM m_win c_win r_g C
    let w_at := fun i : Fin M => compiledIndexedPhaseSamplerAtWord (J := J) (q_b := q_b) (m_tay := m_tay) (q_D := q_D)
      fsk p_g q_M hqM m_win c_win r_g C i
    let eS := h1IdxSplitEquiv q_M J q_b m_tay q_D a n
    let V_real := fun i : Fin M => reindexMat eS (evalCliffordTWord (w_at i))
    have hV_real : ∀ i, V_real i ∈ Matrix.unitaryGroup _ ℂ :=
      fun i => reindexMat_mem_unitary eS (evalCliffordTWord_mem_unitary (w_at i))
    let V_id := fun i : Fin M =>
      idealPhaseUnitary (K := K) (O i) m_win c_win (2 ^ q_D) (Nat.pow_pos Nat.zero_lt_two)
    K = 2 ^ kExp ∧
    (∀ (i : Fin M) (ρ : MState (QubitVec n)),
      tvDist ((samplerPOVM (V_real i) (hV_real i)).measure (ρ ⊗ᴹ^ K))
        ((samplerPOVM (V_id i) (idealPhaseUnitary_unitary (O i) (Nat.pow_pos Nat.zero_lt_two) (by omega)
          (Nat.le_pow_clog (by norm_num) _))).measure (ρ ⊗ᴹ^ K)) ≤ 1 / (2 * (X : ℝ)) ∧
      ∃ ν : ProbDistribution (Fin (2 ^ q_D) × (Fin K → QubitVec n)),
        probMap Prod.fst ν = (samplerPOVM (V_real i) (hV_real i)).measure (ρ ⊗ᴹ^ K) ∧
        probMap Prod.snd ν = probProdPi (fun _ => spectralLaw (O i) ρ) ∧
        probEvent ν (fun p => 1 / (2 * Real.sqrt (K : ℝ)) <
            |dyadicPhase s_dyad (2 ^ q_D) p.1 - copyAvgEig K (O i) p.2|) ≤ 1 / (X : ℝ)) ∧
    (∀ (acc : Fin M → Fin (2 ^ q_D) → ℕ), (∀ i y, acc i y ≤ 2 ^ b_acc) → ∀ (flipOnReject : Bool),
      let w_coh := coherentIndexedEffectWord (b_acc := b_acc)
        (h1IdxAddrEmb q_M J q_b m_tay q_D a n) (h1IdxJRegEmb q_M J q_b m_tay q_D a n)
        w_idx (padAccTable M hqM acc) flipOnReject
      let U_coh := reindexMat (cohEffSplitEquiv (q_M := q_M) (b_acc := b_acc) eS) (evalCliffordTWord w_coh)
      let E_target := paddedIndexedBlockDiag M hqM
        (fun i => if flipOnReject then (compiledEffect (b := b_acc) V_real hV_real acc i).mat
          else 1 - (compiledEffect (b := b_acc) V_real hV_real acc i).mat)
        (if flipOnReject then 0 else 1)
      w_coh.length ≤ 2 * w_idx.length + 2 * q_M + 2 * b_acc +
          2 ^ q_M * 2 ^ q_D * (108 * (q_M + q_D) + 120 * b_acc + 51) ∧
      effExtraWidth (q_M + q_D) b_acc = 3 * b_acc + q_M + q_D + 6 ∧
      IsBlockEncoding U_coh E_target 1 0 ∧
      (∀ (ψ : Fin (2 ^ q_M) × (Fin K → QubitVec n) → ℂ) (a_idx : Fin (2 ^ q_M)) (xs : Fin K → QubitVec n),
        (zeroBlock U_coh *ᵥ ψ) (a_idx, xs) =
          if h : a_idx.val < M then
            ((if flipOnReject then (compiledEffect (b := b_acc) V_real hV_real acc ⟨a_idx.val, h⟩).mat
              else 1 - (compiledEffect (b := b_acc) V_real hV_real acc ⟨a_idx.val, h⟩).mat) *ᵥ
              (fun ys => ψ (a_idx, ys))) xs
          else
            ((if flipOnReject then (0 : Matrix (Fin K → QubitVec n) (Fin K → QubitVec n) ℂ) else 1) *ᵥ
              (fun ys => ψ (a_idx, ys))) xs)) := by
  intro q_M hqM q_J q_b J K X c_win m_win q_D D s_dyad r_g m_tay p_g w_idx w_at eS V_real hV_real V_id
  have hmain := lem_compiled_indexed_projective_phase fsk kExp xExp hxExp C O hO_norm hO_zb
  refine ⟨hmain.1, hmain.2.2.2.2, fun acc hacc flipOnReject => ?_⟩
  exact evalCliffordTWord_coherentIndexedEffectWord hqM eS
    (h1IdxAddrEmb q_M J q_b m_tay q_D a n)
    (h1IdxJRegEmb q_M J q_b m_tay q_D a n)
    (h1IdxSplitEquiv_jReg q_M J q_b m_tay q_D a n)
    (h1IdxSplitEquiv_xorAddr q_M J q_b m_tay q_D a n)
    (h1IdxSplitEquiv_addrZero q_M J q_b m_tay q_D a n)
    w_idx acc hacc flipOnReject

theorem lem_h1_coherent_indexed_effect_asymptotic {M a n S : ℕ} {ε : ℝ}
    (fsk : FiniteSynthSpec) (kExp xExp b_acc c_acc : ℕ)
    (hM : 1 ≤ M) (haS : a ≤ M * S) (hS : 1 ≤ S)
    (hk1 : 1 ≤ kExp) (hx1 : 1 ≤ xExp) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (hK_poly : ((2 ^ kExp : ℕ) : ℝ) ≤ ((M : ℝ) / ε) ^ (29 : ℕ))
    (hX_poly : ((2 ^ xExp : ℕ) : ℝ) ≤ ((M : ℝ) / ε) ^ (29 : ℕ))
    (hb_acc : b_acc ≤ c_acc * xExp)
    (C : Selector M a n S)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO_norm : ∀ i, ‖(O i).mat‖ ≤ 1)
    (hO_zb : ∀ i, zeroBlock (evalLocalCircuit (C.ref i)) = (O i).mat) :
    let q_M : ℕ := Nat.clog 2 M
    let hqM : M ≤ 2 ^ q_M := Nat.le_pow_clog (by norm_num) M
    let q_J : ℕ := kExp / 2
    let q_b : ℕ := kExp - kExp / 2
    let J : ℕ := 2 ^ q_J
    let K : ℕ := J * 2 ^ q_b
    let X : ℕ := 2 ^ xExp
    let c_win : ℕ := 1 + xExp
    let m_win : ℕ := 2 ^ Nat.clog 2 ⌈64 * Real.sqrt (K : ℝ)⌉₊
    let q_D : ℕ := Nat.clog 2 (c_win * m_win)
    let D : ℕ := 2 ^ q_D
    let r_g : ℕ := max 1 ⌈2 * ((D : ℝ) / (J : ℝ))⌉₊
    let m_tay : ℕ := ⌈2 * Real.logb 2 (16 * (J : ℝ) * (r_g : ℝ) * (X : ℝ))⌉₊
    let p_g : ℕ := max 1 ⌈Real.logb 2 (4 * (X : ℝ) *
      (((q_D ^ 2 + D : ℕ) : ℝ) +
        3 * (J : ℝ) * (r_g : ℝ) * ((m_tay : ℝ) * ((M : ℝ) * (S : ℝ)) + 4 * ((m_tay : ℝ) + 2))))⌉₊
    let w_idx := compiledIndexedPhaseSamplerWord (J := J) (q_b := q_b) (m_tay := m_tay) (q_D := q_D)
      fsk p_g q_M hqM m_win c_win r_g C
    let L_gate : ℝ := paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε))
    ∀ (acc : Fin M → Fin (2 ^ q_D) → ℕ) (flipOnReject : Bool),
      let w_coh := coherentIndexedEffectWord (b_acc := b_acc)
        (h1IdxAddrEmb q_M J q_b m_tay q_D a n) (h1IdxJRegEmb q_M J q_b m_tay q_D a n)
        w_idx (padAccTable M hqM acc) flipOnReject
      (w_coh.length : ℝ) ≤
        (2 : ℝ) ^ (44 : ℕ) * max 1 fsk.constC * ((c_acc + 1 : ℕ) : ℝ) * (1520 : ℝ) ^ fsk.polyDeg *
          ((K : ℝ) * (n : ℝ) + Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) *
          L_gate ^ (fsk.polyDeg + 3) ∧
      ((h1IdxAnc q_M m_tay q_b q_D a + q_M + q_D + effExtraWidth (q_M + q_D) b_acc : ℕ) : ℝ) ≤
        75 * ((a : ℝ) + (452 + 2 * (c_acc : ℝ)) * paperLog ((M : ℝ) / ε)) := by
  intro q_M hqM q_J q_b J K X c_win m_win q_D D r_g m_tay p_g w_idx L_gate acc flipOnReject w_coh
  have hasymp := lem_compiled_indexed_projective_phase_asymptotic fsk kExp xExp hM haS hS hk1 hx1
    hε0 hε1 hMeps2 hK_poly hX_poly C O hO_norm hO_zb
  have hw_idx_le : (w_idx.length : ℝ) ≤
      (2 : ℝ) ^ (42 : ℕ) * max 1 fsk.constC * (1520 : ℝ) ^ fsk.polyDeg *
        ((K : ℝ) * (n : ℝ) + Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) *
        L_gate ^ (fsk.polyDeg + 3) := hasymp.1
  have hanc_base : ((h1IdxAnc q_M m_tay q_b q_D a + q_M : ℕ) : ℝ) ≤
      75 * ((a : ℝ) + 450 * paperLog ((M : ℝ) / ε)) := hasymp.2
  have hK_eq : K = 2 ^ kExp := by
    dsimp only [K, J, q_J, q_b]
    rw [← pow_add, Nat.add_sub_cancel' (Nat.div_le_self kExp 2)]
  have hK_ge1 : 1 ≤ K := by rw [hK_eq]; exact Nat.one_le_pow _ _ (by norm_num)
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
  have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n + 1 by omega)
  have hsqrtK1 : (1 : ℝ) ≤ Real.sqrt (K : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hK_ge1)
  have hPL_ge1 : (1 : ℝ) ≤ paperLog ((M : ℝ) / ε) := paperLog_ge_one _
  have hPL_le_L : paperLog ((M : ℝ) / ε) ≤ L_gate := by
    apply paperLog_mono (by positivity)
    have h1 : (M : ℝ) / ε ≤ (M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε := by
      have hmul : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * (S : ℝ) := one_le_mul_of_one_le_of_one_le hn1 hS1
      calc (M : ℝ) / ε = (M : ℝ) * 1 / ε := by ring
        _ ≤ (M : ℝ) * (((n + 1 : ℕ) : ℝ) * (S : ℝ)) / ε := by gcongr
        _ = (M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε := by ring
    exact le_max_of_le_right h1
  have hL1 : (1 : ℝ) ≤ L_gate := hPL_ge1.trans hPL_le_L
  -- Elementary bounds on `kExp, xExp, q_M, D, q_D, b_acc` in terms of `paperLog (M / ε)`!
  have hlog2_le : Real.logb 2 ((M : ℝ) / ε) ≤ paperLog ((M : ℝ) / ε) := le_max_right _ _
  have hkExp_le : (kExp : ℝ) ≤ 29 * paperLog ((M : ℝ) / ε) := by
    have h1 : (2 : ℝ) ^ (kExp : ℝ) ≤ ((M : ℝ) / ε) ^ (29 : ℕ) := by
      rw [Real.rpow_natCast]; exact_mod_cast hK_poly
    have h2 : (kExp : ℝ) ≤ Real.logb 2 (((M : ℝ) / ε) ^ (29 : ℕ)) :=
      (Real.le_logb_iff_rpow_le one_lt_two (by positivity)).mpr h1
    rw [Real.logb_pow] at h2
    linarith only [h2, hlog2_le]
  have hxExp_le : (xExp : ℝ) ≤ 29 * paperLog ((M : ℝ) / ε) := by
    have h1 : (2 : ℝ) ^ (xExp : ℝ) ≤ ((M : ℝ) / ε) ^ (29 : ℕ) := by
      rw [Real.rpow_natCast]; exact_mod_cast hX_poly
    have h2 : (xExp : ℝ) ≤ Real.logb 2 (((M : ℝ) / ε) ^ (29 : ℕ)) :=
      (Real.le_logb_iff_rpow_le one_lt_two (by positivity)).mpr h1
    rw [Real.logb_pow] at h2
    linarith only [h2, hlog2_le]
  have hqM_le : (q_M : ℝ) ≤ 2 * paperLog ((M : ℝ) / ε) := by
    by_cases hM1' : M ≤ 1
    · have hMeq : M = 1 := by omega
      have hc1 : Nat.clog 2 1 = 0 := by decide
      have hqM0 : q_M = 0 := by dsimp only [q_M]; rw [hMeq, hc1]
      rw [hqM0, Nat.cast_zero]; linarith only [hPL_ge1]
    · have hpos : 1 ≤ q_M := by
        by_contra h0
        have hc0 : q_M = 0 := by omega
        have hle := hqM; rw [hc0, pow_zero] at hle; omega
      have hlt : ((q_M - 1 : ℕ) : ℝ) < Real.logb 2 (M : ℝ) := by
        have hpow : (2 : ℝ) ^ ((q_M - 1 : ℕ) : ℝ) < (M : ℝ) := by
          rw [Real.rpow_natCast]
          exact_mod_cast Nat.pow_pred_clog_lt_self (by norm_num : 1 < 2) (by omega : 1 < M)
        exact (Real.lt_logb_iff_rpow_lt one_lt_two (by positivity)).mpr hpow
      rw [Nat.cast_sub hpos, Nat.cast_one] at hlt
      have hM_le_Meps : (M : ℝ) ≤ (M : ℝ) / ε := by
        rw [le_div_iff₀ hε0]; nlinarith only [hM1, hε1]
      have hlogM : Real.logb 2 (M : ℝ) ≤ Real.logb 2 ((M : ℝ) / ε) :=
        Real.logb_le_logb_of_le one_lt_two (by positivity) hM_le_Meps
      linarith only [hlt, hlogM, hlog2_le, hPL_ge1]
  have hD_le : (D : ℝ) ≤ 7800 * Real.sqrt (K : ℝ) * paperLog ((M : ℝ) / ε) := by
    have hm_ceil : (⌈64 * Real.sqrt (K : ℝ)⌉₊ : ℝ) ≤ 65 * Real.sqrt (K : ℝ) := by
      have h1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 64 * Real.sqrt (K : ℝ))).le
      linarith only [h1, hsqrtK1]
    have hm_pos : 1 ≤ ⌈64 * Real.sqrt (K : ℝ)⌉₊ :=
      Nat.one_le_iff_ne_zero.mpr (by intro h0; have := (Nat.ceil_eq_zero.mp h0); linarith only [this, hsqrtK1])
    have hm_le : (m_win : ℝ) ≤ 130 * Real.sqrt (K : ℝ) := by
      have h1 : (m_win : ℝ) ≤ 2 * (⌈64 * Real.sqrt (K : ℝ)⌉₊ : ℝ) := by
        exact_mod_cast pow_clog_le_two_mul hm_pos
      linarith only [h1, hm_ceil]
    have hc_le : (c_win : ℝ) ≤ 30 * paperLog ((M : ℝ) / ε) := by
      dsimp only [c_win]; push_cast; linarith only [hxExp_le, hPL_ge1]
    have hcm_pos : 1 ≤ c_win * m_win :=
      Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by dsimp only [c_win]; omega) (Nat.pow_pos Nat.zero_lt_two).ne')
    have hD_2 : (D : ℝ) ≤ 2 * ((c_win : ℝ) * (m_win : ℝ)) := by
      have := pow_clog_le_two_mul hcm_pos
      have hR : (D : ℝ) ≤ 2 * ((c_win * m_win : ℕ) : ℝ) := by exact_mod_cast this
      simpa only [Nat.cast_mul] using hR
    calc (D : ℝ) ≤ 2 * ((c_win : ℝ) * (m_win : ℝ)) := hD_2
      _ ≤ 2 * ((30 * paperLog ((M : ℝ) / ε)) * (130 * Real.sqrt (K : ℝ))) := by
            gcongr
      _ = 7800 * Real.sqrt (K : ℝ) * paperLog ((M : ℝ) / ε) := by ring
  have hqD_le : (q_D : ℝ) ≤ 40 * paperLog ((M : ℝ) / ε) := by
    by_cases hqD0 : q_D = 0
    · rw [hqD0, Nat.cast_zero]; linarith only [hPL_ge1]
    · have hpos : 1 ≤ q_D := by omega
      have hlt : ((q_D - 1 : ℕ) : ℝ) < Real.logb 2 (D : ℝ) := by
        have hpow : (2 : ℝ) ^ ((q_D - 1 : ℕ) : ℝ) < (D : ℝ) := by
          rw [Real.rpow_natCast]
          have h1 : 2 ^ (q_D - 1) < 2 ^ q_D := Nat.pow_lt_pow_right (by norm_num) (by omega)
          exact_mod_cast h1
        exact (Real.lt_logb_iff_rpow_lt one_lt_two (by positivity)).mpr hpow
      rw [Nat.cast_sub hpos, Nat.cast_one] at hlt
      have hD_pos : (0 : ℝ) < (D : ℝ) := by positivity
      have hlogD : Real.logb 2 (D : ℝ) ≤ Real.logb 2 (7800 * Real.sqrt (K : ℝ) * paperLog ((M : ℝ) / ε)) :=
        Real.logb_le_logb_of_le one_lt_two hD_pos hD_le
      have h7800 : (7800 : ℝ) ≤ (2 : ℝ) ^ (13 : ℕ) := by norm_num
      have hPL_pow : paperLog ((M : ℝ) / ε) ≤ (2 : ℝ) ^ (paperLog ((M : ℝ) / ε)) := by
        have hln2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
        have hrpow : (2 : ℝ) ^ (paperLog ((M : ℝ) / ε)) = Real.exp (Real.log 2 * paperLog ((M : ℝ) / ε)) := by
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
        rw [hrpow]
        have h2 : (1 / 2 : ℝ) * (Real.log 2 * paperLog ((M : ℝ) / ε)) ^ 2 +
            (Real.log 2 * paperLog ((M : ℝ) / ε)) + 1 ≤ Real.exp (Real.log 2 * paperLog ((M : ℝ) / ε)) := by
          have := Real.sum_le_exp_of_nonneg (x := Real.log 2 * paperLog ((M : ℝ) / ε))
            (by positivity) 3
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
            pow_zero, div_one, pow_one, zero_add] at this
          push_cast at this
          linarith only [this]
        have hmul1 : (1 / 2 : ℝ) * paperLog ((M : ℝ) / ε) ≤ Real.log 2 * paperLog ((M : ℝ) / ε) := by
          nlinarith only [hln2, hPL_ge1]
        have hsq1 : ((1 / 2 : ℝ) * paperLog ((M : ℝ) / ε)) ^ 2 ≤ (Real.log 2 * paperLog ((M : ℝ) / ε)) ^ 2 := by
          nlinarith only [hmul1, hPL_ge1]
        nlinarith only [h2, hmul1, hsq1, sq_nonneg (paperLog ((M : ℝ) / ε) - 2)]
      have hsqrt_half : Real.sqrt (K : ℝ) ≤ (2 : ℝ) ^ ((kExp : ℝ) / 2) := by
        rw [hK_eq]
        have h1 : ((2 ^ kExp : ℕ) : ℝ) = ((2 : ℝ) ^ ((kExp : ℝ) / 2)) ^ 2 := by
          rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) kExp,
            ← Real.rpow_natCast ((2 : ℝ) ^ ((kExp : ℝ) / 2)) 2, ← Real.rpow_mul (by norm_num)]
          congr 1; push_cast; ring
        rw [h1, Real.sqrt_sq (by positivity)]
      have h2_bound' : 7800 * Real.sqrt (K : ℝ) * paperLog ((M : ℝ) / ε) ≤
          (2 : ℝ) ^ ((13 : ℝ) + (kExp : ℝ) / 2 + paperLog ((M : ℝ) / ε)) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num),
          show (2 : ℝ) ^ (13 : ℝ) = (2 : ℝ) ^ (13 : ℕ) from Real.rpow_natCast 2 13]
        gcongr
      have hlog_rhs' : Real.logb 2 (7800 * Real.sqrt (K : ℝ) * paperLog ((M : ℝ) / ε)) ≤
          13 + (kExp : ℝ) / 2 + paperLog ((M : ℝ) / ε) := by
        calc Real.logb 2 (7800 * Real.sqrt (K : ℝ) * paperLog ((M : ℝ) / ε))
            ≤ Real.logb 2 ((2 : ℝ) ^ ((13 : ℝ) + (kExp : ℝ) / 2 + paperLog ((M : ℝ) / ε))) :=
              Real.logb_le_logb_of_le one_lt_two (by positivity) h2_bound'
          _ = 13 + (kExp : ℝ) / 2 + paperLog ((M : ℝ) / ε) :=
              Real.logb_rpow (by norm_num) (by norm_num)
      linarith only [hlt, hlogD, hlog_rhs', hkExp_le, hPL_ge1]
  have hb_le : (b_acc : ℝ) ≤ 29 * (c_acc : ℝ) * paperLog ((M : ℝ) / ε) := by
    have h1 : (b_acc : ℝ) ≤ (c_acc : ℝ) * (xExp : ℝ) := by exact_mod_cast hb_acc
    have h2 : (c_acc : ℝ) * (xExp : ℝ) ≤ (c_acc : ℝ) * (29 * paperLog ((M : ℝ) / ε)) :=
      mul_le_mul_of_nonneg_left hxExp_le (Nat.cast_nonneg c_acc)
    linarith only [h1, h2]
  constructor
  · -- Part 1: Total Clifford+T gate bound `≤ 2^44 * max 1 fsk.constC * (c_acc + 1) * 1520^d * (Kn + √K MS) * L_gate^(d+3)`
    have hlen_nat := coherentIndexedEffectWord_length_le (b_acc := b_acc)
      (h1IdxAddrEmb q_M J q_b m_tay q_D a n) (h1IdxJRegEmb q_M J q_b m_tay q_D a n)
      w_idx (padAccTable M hqM acc) flipOnReject
    have h2qM : ((2 ^ q_M : ℕ) : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast pow_clog_le_two_mul hM
    have hlen_R : (w_coh.length : ℝ) ≤
        2 * (w_idx.length : ℝ) + 2 * (q_M : ℝ) + 2 * (b_acc : ℝ) +
          ((2 ^ q_M : ℕ) : ℝ) * (D : ℝ) * (108 * ((q_M : ℝ) + (q_D : ℝ)) + 120 * (b_acc : ℝ) + 51) := by
      have hcast : (w_coh.length : ℝ) ≤
          ((2 * w_idx.length + 2 * q_M + 2 * b_acc +
            2 ^ q_M * 2 ^ q_D * (108 * (q_M + q_D) + 120 * b_acc + 51) : ℕ) : ℝ) := by
        exact_mod_cast hlen_nat
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, D] using hcast
    have hc1 : (1 : ℝ) ≤ ((c_acc + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ c_acc + 1 by omega)
    have hC1 : (1 : ℝ) ≤ max 1 fsk.constC := le_max_left _ _
    have h1520 : (1 : ℝ) ≤ (1520 : ℝ) ^ fsk.polyDeg := one_le_pow₀ (by norm_num)
    have hL2_le : L_gate ^ 2 ≤ L_gate ^ (fsk.polyDeg + 3) :=
      pow_le_pow_right₀ hL1 (by omega)
    have hL1_le : L_gate ≤ L_gate ^ (fsk.polyDeg + 3) := by
      calc L_gate = L_gate ^ 1 := (pow_one L_gate).symm
        _ ≤ L_gate ^ (fsk.polyDeg + 3) := pow_le_pow_right₀ hL1 (by omega)
    have hbase_ge_MS : Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ) ≤
        (K : ℝ) * (n : ℝ) + Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ) :=
      le_add_of_nonneg_left (by positivity)
    have hbase_ge_1 : (1 : ℝ) ≤ Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hsqrtK1 hM1) hS1
    have htable_factor : 108 * ((q_M : ℝ) + (q_D : ℝ)) + 120 * (b_acc : ℝ) + 51 ≤
        4600 * ((c_acc + 1 : ℕ) : ℝ) * paperLog ((M : ℝ) / ε) := by
      have hc_cast : ((c_acc + 1 : ℕ) : ℝ) = (c_acc : ℝ) + 1 := by push_cast; ring
      rw [hc_cast]
      nlinarith only [hqM_le, hqD_le, hb_le, hPL_ge1, show (0 : ℝ) ≤ (c_acc : ℝ) from Nat.cast_nonneg c_acc]
    have htable_le : ((2 ^ q_M : ℕ) : ℝ) * (D : ℝ) *
          (108 * ((q_M : ℝ) + (q_D : ℝ)) + 120 * (b_acc : ℝ) + 51) ≤
        71760000 * ((c_acc + 1 : ℕ) : ℝ) * (Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) * L_gate ^ 2 := by
      have hMD : ((2 ^ q_M : ℕ) : ℝ) * (D : ℝ) ≤
          15600 * (Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) * paperLog ((M : ℝ) / ε) := by
        calc ((2 ^ q_M : ℕ) : ℝ) * (D : ℝ)
            ≤ (2 * (M : ℝ)) * (7800 * Real.sqrt (K : ℝ) * paperLog ((M : ℝ) / ε)) := by gcongr
          _ = 15600 * (Real.sqrt (K : ℝ) * (M : ℝ) * 1) * paperLog ((M : ℝ) / ε) := by ring
          _ ≤ 15600 * (Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) * paperLog ((M : ℝ) / ε) := by gcongr
      calc ((2 ^ q_M : ℕ) : ℝ) * (D : ℝ) *
              (108 * ((q_M : ℝ) + (q_D : ℝ)) + 120 * (b_acc : ℝ) + 51)
          ≤ (15600 * (Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) * paperLog ((M : ℝ) / ε)) *
              (4600 * ((c_acc + 1 : ℕ) : ℝ) * paperLog ((M : ℝ) / ε)) := by gcongr
        _ = 71760000 * ((c_acc + 1 : ℕ) : ℝ) * (Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) *
              (paperLog ((M : ℝ) / ε)) ^ 2 := by ring
        _ ≤ 71760000 * ((c_acc + 1 : ℕ) : ℝ) * (Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) * L_gate ^ 2 := by
              gcongr
    have hlin_le : 2 * (q_M : ℝ) + 2 * (b_acc : ℝ) ≤
        62 * ((c_acc + 1 : ℕ) : ℝ) * (Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) * L_gate ^ 2 := by
      have h1 : 2 * (q_M : ℝ) + 2 * (b_acc : ℝ) ≤ 62 * ((c_acc + 1 : ℕ) : ℝ) * paperLog ((M : ℝ) / ε) := by
        have hc_cast : ((c_acc + 1 : ℕ) : ℝ) = (c_acc : ℝ) + 1 := by push_cast; ring
        rw [hc_cast]
        nlinarith only [hqM_le, hb_le, hPL_ge1, show (0 : ℝ) ≤ (c_acc : ℝ) from Nat.cast_nonneg c_acc]
      have hPL_L2 : paperLog ((M : ℝ) / ε) ≤ L_gate ^ 2 := by
        calc paperLog ((M : ℝ) / ε) ≤ L_gate := hPL_le_L
          _ = L_gate ^ 1 := (pow_one L_gate).symm
          _ ≤ L_gate ^ 2 := pow_le_pow_right₀ hL1 (by omega)
      calc 2 * (q_M : ℝ) + 2 * (b_acc : ℝ)
          ≤ 62 * ((c_acc + 1 : ℕ) : ℝ) * 1 * paperLog ((M : ℝ) / ε) := by linarith only [h1]
        _ ≤ 62 * ((c_acc + 1 : ℕ) : ℝ) * (Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) * L_gate ^ 2 := by
              gcongr
    have hextra_le : 2 * (q_M : ℝ) + 2 * (b_acc : ℝ) +
          ((2 ^ q_M : ℕ) : ℝ) * (D : ℝ) * (108 * ((q_M : ℝ) + (q_D : ℝ)) + 120 * (b_acc : ℝ) + 51) ≤
        (2 : ℝ) ^ (43 : ℕ) * max 1 fsk.constC * ((c_acc + 1 : ℕ) : ℝ) * (1520 : ℝ) ^ fsk.polyDeg *
          ((K : ℝ) * (n : ℝ) + Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) * L_gate ^ (fsk.polyDeg + 3) := by
      have h72M : (71760062 : ℝ) ≤ (2 : ℝ) ^ (43 : ℕ) := by norm_num
      have hsum : 2 * (q_M : ℝ) + 2 * (b_acc : ℝ) +
            ((2 ^ q_M : ℕ) : ℝ) * (D : ℝ) * (108 * ((q_M : ℝ) + (q_D : ℝ)) + 120 * (b_acc : ℝ) + 51) ≤
          71760062 * ((c_acc + 1 : ℕ) : ℝ) * (Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) * L_gate ^ 2 := by
        linarith only [hlin_le, htable_le]
      calc _ ≤ 71760062 * 1 * ((c_acc + 1 : ℕ) : ℝ) * 1 *
                (Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) * L_gate ^ 2 := by linarith only [hsum]
        _ ≤ (2 : ℝ) ^ (43 : ℕ) * max 1 fsk.constC * ((c_acc + 1 : ℕ) : ℝ) * (1520 : ℝ) ^ fsk.polyDeg *
              ((K : ℝ) * (n : ℝ) + Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) * L_gate ^ (fsk.polyDeg + 3) := by
              gcongr
    have h2w_le : 2 * (w_idx.length : ℝ) ≤
        (2 : ℝ) ^ (43 : ℕ) * max 1 fsk.constC * ((c_acc + 1 : ℕ) : ℝ) * (1520 : ℝ) ^ fsk.polyDeg *
          ((K : ℝ) * (n : ℝ) + Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) * L_gate ^ (fsk.polyDeg + 3) := by
      have h43 : 2 * (2 : ℝ) ^ (42 : ℕ) = (2 : ℝ) ^ (43 : ℕ) := by norm_num
      calc 2 * (w_idx.length : ℝ)
          ≤ 2 * ((2 : ℝ) ^ (42 : ℕ) * max 1 fsk.constC * (1520 : ℝ) ^ fsk.polyDeg *
              ((K : ℝ) * (n : ℝ) + Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) * L_gate ^ (fsk.polyDeg + 3)) := by
                gcongr
        _ = (2 * (2 : ℝ) ^ (42 : ℕ)) * max 1 fsk.constC * 1 * (1520 : ℝ) ^ fsk.polyDeg *
              ((K : ℝ) * (n : ℝ) + Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) * L_gate ^ (fsk.polyDeg + 3) := by ring
        _ = (2 : ℝ) ^ (43 : ℕ) * max 1 fsk.constC * 1 * (1520 : ℝ) ^ fsk.polyDeg *
              ((K : ℝ) * (n : ℝ) + Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) * L_gate ^ (fsk.polyDeg + 3) := by
                rw [h43]
        _ ≤ _ := by gcongr
    have h44 : (2 : ℝ) ^ (43 : ℕ) + (2 : ℝ) ^ (43 : ℕ) = (2 : ℝ) ^ (44 : ℕ) := by norm_num
    calc (w_coh.length : ℝ)
        ≤ 2 * (w_idx.length : ℝ) + (2 * (q_M : ℝ) + 2 * (b_acc : ℝ) +
            ((2 ^ q_M : ℕ) : ℝ) * (D : ℝ) * (108 * ((q_M : ℝ) + (q_D : ℝ)) + 120 * (b_acc : ℝ) + 51)) := by
              linarith only [hlen_R]
      _ ≤ (2 : ℝ) ^ (43 : ℕ) * max 1 fsk.constC * ((c_acc + 1 : ℕ) : ℝ) * (1520 : ℝ) ^ fsk.polyDeg *
            ((K : ℝ) * (n : ℝ) + Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) * L_gate ^ (fsk.polyDeg + 3) +
          (2 : ℝ) ^ (43 : ℕ) * max 1 fsk.constC * ((c_acc + 1 : ℕ) : ℝ) * (1520 : ℝ) ^ fsk.polyDeg *
            ((K : ℝ) * (n : ℝ) + Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) * L_gate ^ (fsk.polyDeg + 3) :=
            add_le_add h2w_le hextra_le
      _ = _ := by
            have : ∀ t : ℝ, (2 : ℝ) ^ (43 : ℕ) * t + (2 : ℝ) ^ (43 : ℕ) * t = (2 : ℝ) ^ (44 : ℕ) * t :=
              fun t => by rw [← add_mul, h44]
            simpa only [mul_assoc] using this _
  · -- Part 2: Total clean ancillas `≤ 75 * (a + (452 + 2 * c_acc) * paperLog (M / ε))`
    have hex_f : effExtraWidth (q_M + q_D) b_acc = 3 * b_acc + (q_M + q_D) + 6 :=
      effExtraWidth_formula (q_M + q_D) b_acc
    have hsplit : ((h1IdxAnc q_M m_tay q_b q_D a + q_M + q_D + effExtraWidth (q_M + q_D) b_acc : ℕ) : ℝ) =
        ((h1IdxAnc q_M m_tay q_b q_D a + q_M : ℕ) : ℝ) + (q_M : ℝ) + 2 * (q_D : ℝ) + 3 * (b_acc : ℝ) + 6 := by
      rw [hex_f]; push_cast; ring
    rw [hsplit]
    have htail : (q_M : ℝ) + 2 * (q_D : ℝ) + 3 * (b_acc : ℝ) + 6 ≤
        75 * ((2 + 2 * (c_acc : ℝ)) * paperLog ((M : ℝ) / ε)) := by
      nlinarith only [hqM_le, hqD_le, hb_le, hPL_ge1, show (0 : ℝ) ≤ (c_acc : ℝ) from Nat.cast_nonneg c_acc]
    linarith only [hanc_base, htail]

-- ε only occurs in the estimates. Enlarging M/ε by a fixed power
-- leaves the compiled word, table and all sampler parameters unchanged.
set_option maxHeartbeats 2000000 in
theorem lem_h1_coherent_indexed_effect_polynomial {M a n S : ℕ} {ε : ℝ}
    (fsk : FiniteSynthSpec) (kExp xExp b_acc c_acc d : ℕ)
    (hM : 1 ≤ M) (haS : a ≤ M * S) (hS : 1 ≤ S)
    (hk1 : 1 ≤ kExp) (hx1 : 1 ≤ xExp) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (hK_poly : ((2 ^ kExp : ℕ) : ℝ) ≤ ((M : ℝ) / ε) ^ d)
    (hX_poly : ((2 ^ xExp : ℕ) : ℝ) ≤ ((M : ℝ) / ε) ^ d)
    (hb_acc : b_acc ≤ c_acc * xExp)
    (C : Selector M a n S)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO_norm : ∀ i, ‖(O i).mat‖ ≤ 1)
    (hO_zb : ∀ i, zeroBlock (evalLocalCircuit (C.ref i)) = (O i).mat) :
    let q_M : ℕ := Nat.clog 2 M
    let hqM : M ≤ 2 ^ q_M := Nat.le_pow_clog (by norm_num) M
    let q_J : ℕ := kExp / 2
    let q_b : ℕ := kExp - kExp / 2
    let J : ℕ := 2 ^ q_J
    let K : ℕ := J * 2 ^ q_b
    let X : ℕ := 2 ^ xExp
    let c_win : ℕ := 1 + xExp
    let m_win : ℕ := 2 ^ Nat.clog 2 ⌈64 * Real.sqrt (K : ℝ)⌉₊
    let q_D : ℕ := Nat.clog 2 (c_win * m_win)
    let D : ℕ := 2 ^ q_D
    let r_g : ℕ := max 1 ⌈2 * ((D : ℝ) / (J : ℝ))⌉₊
    let m_tay : ℕ := ⌈2 * Real.logb 2 (16 * (J : ℝ) * (r_g : ℝ) * (X : ℝ))⌉₊
    let p_g : ℕ := max 1 ⌈Real.logb 2 (4 * (X : ℝ) *
      (((q_D ^ 2 + D : ℕ) : ℝ) +
        3 * (J : ℝ) * (r_g : ℝ) * ((m_tay : ℝ) * ((M : ℝ) * (S : ℝ)) + 4 * ((m_tay : ℝ) + 2))))⌉₊
    let w_idx := compiledIndexedPhaseSamplerWord (J := J) (q_b := q_b) (m_tay := m_tay) (q_D := q_D)
      fsk p_g q_M hqM m_win c_win r_g C
    let L_gate : ℝ := paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε))
    ∀ (acc : Fin M → Fin (2 ^ q_D) → ℕ) (flipOnReject : Bool),
      let w_coh := coherentIndexedEffectWord (b_acc := b_acc)
        (h1IdxAddrEmb q_M J q_b m_tay q_D a n) (h1IdxJRegEmb q_M J q_b m_tay q_D a n)
        w_idx (padAccTable M hqM acc) flipOnReject
      (w_coh.length : ℝ) ≤
        (2 : ℝ) ^ (44 : ℕ) * max 1 fsk.constC * ((c_acc + 1 : ℕ) : ℝ) * (1520 : ℝ) ^ fsk.polyDeg *
          ((K : ℝ) * (n : ℝ) + Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) *
          (((d : ℝ) + 1) * L_gate) ^ (fsk.polyDeg + 3) ∧
      ((h1IdxAnc q_M m_tay q_b q_D a + q_M + q_D + effExtraWidth (q_M + q_D) b_acc : ℕ) : ℝ) ≤
        75 * ((a : ℝ) + (452 + 2 * (c_acc : ℝ)) * (((d : ℝ) + 1) * paperLog ((M : ℝ) / ε))) := by
  let x := (M : ℝ) / ε
  let e := ε / x ^ d
  have hx : 1 ≤ x := one_le_two.trans hMeps2
  have hp : 1 ≤ x ^ d := one_le_pow₀ hx
  have he : 0 < e := div_pos hε0 (by linarith)
  have he1 : e ≤ 1 := (div_le_one (by linarith : 0 < x^d)).mpr (hε1.trans hp)
  have hratio : (M : ℝ) / e = x * x^d := by
    unfold e x
    rw [div_div_eq_mul_div, div_mul_eq_mul_div]
  have hr : 2 ≤ (M : ℝ) / e := by
    rw [hratio]
    exact hMeps2.trans (le_mul_of_one_le_right (by linarith : 0 ≤ x) hp)
  have hb : x ^ d ≤ ((M : ℝ) / e) ^ (29 : ℕ) := by
    calc x ^ d ≤ (M : ℝ) / e := by
           rw [hratio]
           exact le_mul_of_one_le_left (by linarith) hx
         _ ≤ _ := le_self_pow₀ (by linarith) (by decide)
  have hl : paperLog ((M : ℝ) / e) ≤ ((d : ℝ) + 1) * paperLog ((M : ℝ) / ε) := by
    rw [hratio, ← pow_succ']
    simpa [x] using paperLog_pow_le hx (k := d+1) (by omega)
  let z := ((n+1 : ℕ) : ℝ) * S
  have hz : 1 ≤ z := one_le_mul_of_one_le_of_one_le (by simp) (by exact_mod_cast hS)
  have hL : paperLog (max 2 ((M : ℝ) * ((n+1 : ℕ) : ℝ) * S / e)) ≤
      ((d : ℝ) + 1) * paperLog (max 2 ((M : ℝ) * ((n+1 : ℕ) : ℝ) * S / ε)) := by
    have eq (t : ℝ) : (M : ℝ) * ((n+1 : ℕ) : ℝ) * S / t = z * ((M : ℝ) / t) := by
      unfold z
      ring
    rw [eq e, eq ε, max_eq_right (hr.trans (le_mul_of_one_le_left (by linarith) hz)),
      max_eq_right (hMeps2.trans (le_mul_of_one_le_left (by linarith) hz)), hratio, ← mul_assoc]
    apply (paperLog_mono (mul_pos (by linarith [one_le_mul_of_one_le_of_one_le hz hx]) (by linarith))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith : 0 ≤ x)
        (le_mul_of_one_le_left (by linarith) hz) d) (by linarith [one_le_mul_of_one_le_of_one_le hz hx]))).trans
    rw [← pow_succ']
    simpa using paperLog_pow_le (one_le_mul_of_one_le_of_one_le hz hx) (k := d+1) (by omega)
  intro q_M hqM q_J q_b J K X c_win m_win q_D D r_g m_tay p_g w_idx L_gate acc flipOnReject w_coh
  obtain ⟨hg, hw⟩ := lem_h1_coherent_indexed_effect_asymptotic fsk kExp xExp b_acc c_acc
    hM haS hS hk1 hx1 he he1 hr (hK_poly.trans hb) (hX_poly.trans hb) hb_acc C O hO_norm hO_zb acc flipOnReject
  constructor
  · refine hg.trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact pow_le_pow_left₀ (paperLog_pos _).le hL _
  · refine hw.trans ?_
    gcongr


theorem lem_h1_selector_cost {M a n Ξ : ℕ} {ε : ℝ}
    (fsk : FiniteSynthSpec) (kExp xExp b_acc c_acc d : ℕ)
    (hM : 1 ≤ M) (ha : a ≤ 2 * Ξ)
    (hk1 : 1 ≤ kExp) (hx1 : 1 ≤ xExp) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (hK_poly : ((2 ^ kExp : ℕ) : ℝ) ≤ ((M : ℝ) / ε) ^ d)
    (hX_poly : ((2 ^ xExp : ℕ) : ℝ) ≤ ((M : ℝ) / ε) ^ d)
    (hb_acc : b_acc ≤ c_acc * xExp)
    (C : Selector M a n (1 + 2 * Ξ / M))
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO_norm : ∀ i, ‖(O i).mat‖ ≤ 1)
    (hO_zb : ∀ i, zeroBlock (evalLocalCircuit (C.ref i)) = (O i).mat) :
    let S := 1 + 2 * Ξ / M
    let q_M : ℕ := Nat.clog 2 M
    let hqM : M ≤ 2 ^ q_M := Nat.le_pow_clog (by norm_num) M
    let q_J : ℕ := kExp / 2
    let q_b : ℕ := kExp - kExp / 2
    let J : ℕ := 2 ^ q_J
    let K : ℕ := J * 2 ^ q_b
    let X : ℕ := 2 ^ xExp
    let c_win : ℕ := 1 + xExp
    let m_win : ℕ := 2 ^ Nat.clog 2 ⌈64 * Real.sqrt (K : ℝ)⌉₊
    let q_D : ℕ := Nat.clog 2 (c_win * m_win)
    let D : ℕ := 2 ^ q_D
    let r_g : ℕ := max 1 ⌈2 * ((D : ℝ) / (J : ℝ))⌉₊
    let m_tay : ℕ := ⌈2 * Real.logb 2 (16 * (J : ℝ) * (r_g : ℝ) * (X : ℝ))⌉₊
    let p_g : ℕ := max 1 ⌈Real.logb 2 (4 * (X : ℝ) *
      (((q_D ^ 2 + D : ℕ) : ℝ) +
        3 * (J : ℝ) * (r_g : ℝ) * ((m_tay : ℝ) * ((M : ℝ) * (S : ℝ)) + 4 * ((m_tay : ℝ) + 2))))⌉₊
    let w_idx := compiledIndexedPhaseSamplerWord (J := J) (q_b := q_b) (m_tay := m_tay) (q_D := q_D)
      fsk p_g q_M hqM m_win c_win r_g C
    let L_gate : ℝ := paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε))
    ∀ (acc : Fin M → Fin (2 ^ q_D) → ℕ) (flipOnReject : Bool),
      let w_coh := coherentIndexedEffectWord (b_acc := b_acc)
        (h1IdxAddrEmb q_M J q_b m_tay q_D a n) (h1IdxJRegEmb q_M J q_b m_tay q_D a n)
        w_idx (padAccTable M hqM acc) flipOnReject
      (w_coh.length : ℝ) ≤
        (2 : ℝ) ^ (44 : ℕ) * max 1 fsk.constC * ((c_acc + 1 : ℕ) : ℝ) * (1520 : ℝ) ^ fsk.polyDeg *
          ((K : ℝ) * (n : ℝ) + Real.sqrt (K : ℝ) * ((M : ℝ) + 2 * (Ξ : ℝ))) *
          (((d : ℝ) + 1) * L_gate) ^ (fsk.polyDeg + 3) ∧
      ((h1IdxAnc q_M m_tay q_b q_D a + q_M + q_D + effExtraWidth (q_M + q_D) b_acc : ℕ) : ℝ) ≤
        75 * ((a : ℝ) + (452 + 2 * (c_acc : ℝ)) * (((d : ℝ) + 1) * paperLog ((M : ℝ) / ε))) := by

  intro S q_M hqM q_J q_b J K X c_win m_win q_D D r_g m_tay p_g w_idx L_gate acc flipOnReject w_coh
  obtain ⟨lo, hi⟩ := selectorBudget hM Ξ
  obtain ⟨hg, hw⟩ := lem_h1_coherent_indexed_effect_polynomial fsk kExp xExp b_acc c_acc d
    hM (ha.trans lo) (Nat.le_add_right 1 _) hk1 hx1 hε0 hε1 hMeps2 hK_poly hX_poly hb_acc C O hO_norm hO_zb acc flipOnReject
  refine ⟨hg.trans ?_, hw⟩
  have hms : (M : ℝ) * (S : ℝ) ≤ (M : ℝ) + 2 * (Ξ : ℝ) := by exact_mod_cast hi
  have hlog : 0 ≤ L_gate := (paperLog_pos _).le
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine add_le_add le_rfl ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hms (Real.sqrt_nonneg _)

end WUP.GeneralTomography.Supplied
end
