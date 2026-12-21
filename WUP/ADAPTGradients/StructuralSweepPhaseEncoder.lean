import WUP.ADAPTGradients.PaperClaimsClosureSweep
import WUP.GeneralTomography.StructuralSpaceH8Slot

set_option maxHeartbeats 6000000
set_option maxRecDepth 4096


open BigOperators Complex Matrix WUP.Foundations WUP.BlockEncoding WUP.WeakMeasurement WUP.GeneralTomography
open WUP.PauliTomography
open scoped ComplexOrder Kronecker HermitianMat RealInnerProductSpace Matrix.Norms.L2Operator

namespace WUP.ADAPTGradients

noncomputable section
/-- The clean subspace specification applies only to the ideal sweep. -/
def IdealSweepAction {R m n a_w : ℕ}
    (G_mat : Fin R → Matrix (QubitVec n) (QubitVec n) ℂ)
    (gap : Fin m → Fin R) (Q : Fin m → PauliString n)
    (U : Matrix (QubitVec (sweepTotalQubits m n a_w)) (QubitVec (sweepTotalQubits m n a_w)) ℂ) : Prop :=
  ∀ lbl flag data x,
    U x (sweepPackClean m n a_w lbl flag data) =
      if ∃ (f' : Qubit) (d' : QubitVec n), x = sweepPackClean m n a_w lbl f' d' then
        (sweepExtObs G_mat gap Q (qubitVecEquivFin (Nat.clog 2 m) lbl)).mat
          (Fin.cons (x (sweepFlagWire m n a_w)) (fun q => x (sweepDataEmb m n a_w q)))
          (Fin.cons flag data)
      else 0

def phaseSweepTarget {R m n a_w J q_b q_D : ℕ} (g : Fin J)
    (U : Matrix (QubitVec (sweepTotalQubits m n a_w)) (QubitVec (sweepTotalQubits m n a_w)) ℂ)
    (_gap : Fin m → Fin R) (_Q : Fin m → PauliString n) :
    Matrix (QubitVec (idxLocalTotal (Nat.clog 2 m) J q_b q_D a_w (n + 1)))
      (QubitVec (idxLocalTotal (Nat.clog 2 m) J q_b q_D a_w (n + 1))) ℂ :=
  let q_M := Nat.clog 2 m
  let P := liftSubsetMat (idxCCEmb q_M J q_b q_D a_w (n + 1)) (evalCliffordTWord (ccPrepWord (a := a_w + q_M + 1) g))
  let Pad := liftSubsetMat (idxCCEmb q_M J q_b q_D a_w (n + 1)) (evalCliffordTWord (ccLocalPadWord J q_b q_D (a_w + q_M + 1) (n + 1)))
  let Sel := liftSubsetMat (sweepInIdxEmb (m := m) (J := J) (q_b := q_b) (q_D := q_D) (n := n) (a_w := a_w) g)
    (U)
  Pᴴ * (Pad * Sel) * P

private lemma sweep_sel_on_clean {R m n a_w J q_b q_D : ℕ} (g : Fin J)
    (U : Matrix (QubitVec (sweepTotalQubits m n a_w)) (QubitVec (sweepTotalQubits m n a_w)) ℂ)
    (G_mat : Fin R → Matrix (QubitVec n) (QubitVec n) ℂ)
    (_hG_u : ∀ r : Fin R, G_mat r ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (gap : Fin m → Fin R) (Q : Fin m → PauliString n)
    (hact : IdealSweepAction (a_w := a_w) G_mat gap Q U)
    (a1 a2 : QubitVec (Nat.clog 2 m))
    (z1 z2 : QubitVec (ccLocalTotal J q_b q_D (a_w + Nat.clog 2 m + 1) (n + 1)))
    (hclean : ∀ r : Fin (a_w + Nat.clog 2 m + 1),
      z2 (ccShAncEmb J q_b q_D (a_w + Nat.clog 2 m + 1) (n + 1) r) = 0) :
    liftSubsetMat (sweepInIdxEmb (m := m) (J := J) (q_b := q_b) (q_D := q_D) (n := n) (a_w := a_w) g)
        (U)
        (idxSplitAddrEquiv (Nat.clog 2 m) J q_b q_D a_w (n + 1) (a1, z1))
        (idxSplitAddrEquiv (Nat.clog 2 m) J q_b q_D a_w (n + 1) (a2, z2)) =
      if a1 = a2 then
        liftSubsetMat (ccShSlot0Emb (J := J) (q_b := q_b) (q_D := q_D) (a := a_w + Nat.clog 2 m + 1) (n := n + 1) g)
          (sweepUeff (a_w := a_w) G_mat gap Q a2) z1 z2
      else 0 := by
  let q_M := Nat.clog 2 m
  let y := idxSplitAddrEquiv q_M J q_b q_D a_w (n + 1) (a1, z1)
  let x := idxSplitAddrEquiv q_M J q_b q_D a_w (n + 1) (a2, z2)
  have hy_addr : ∀ r : Fin q_M, y (idxAddrEmb q_M J q_b q_D a_w (n + 1) r) = a1 r := fun r =>
    congrFun (congrArg Prod.fst ((idxSplitAddrEquiv q_M J q_b q_D a_w (n + 1)).left_inv (a1, z1))) r
  have hy_cc : ∀ s, y (idxCCEmb q_M J q_b q_D a_w (n + 1) s) = z1 s := fun s =>
    congrFun (congrArg Prod.snd ((idxSplitAddrEquiv q_M J q_b q_D a_w (n + 1)).left_inv (a1, z1))) s
  have hx_addr : ∀ r : Fin q_M, x (idxAddrEmb q_M J q_b q_D a_w (n + 1) r) = a2 r := fun r =>
    congrFun (congrArg Prod.fst ((idxSplitAddrEquiv q_M J q_b q_D a_w (n + 1)).left_inv (a2, z2))) r
  have hx_cc : ∀ s, x (idxCCEmb q_M J q_b q_D a_w (n + 1) s) = z2 s := fun s =>
    congrFun (congrArg Prod.snd ((idxSplitAddrEquiv q_M J q_b q_D a_w (n + 1)).left_inv (a2, z2))) s
  have hsw_lbl : ∀ (u : Fin (sweepTotalQubits m n a_w)) (h1 : u.val < q_M),
      sweepInIdxEmb (m := m) (J := J) (q_b := q_b) (q_D := q_D) (n := n) (a_w := a_w) g u =
        idxAddrEmb q_M J q_b q_D a_w (n + 1) ⟨u.val, h1⟩ := fun u h1 => by
    unfold sweepInIdxEmb; dsimp only; exact dite_eq_left h1
  have hpack_of_clean : ∀ (a_v : QubitVec q_M)
      (z : QubitVec (ccLocalTotal J q_b q_D (a_w + q_M + 1) (n + 1))),
      (∀ r : Fin (a_w + q_M + 1), z (ccShAncEmb J q_b q_D (a_w + q_M + 1) (n + 1) r) = 0) →
      (fun u => idxSplitAddrEquiv q_M J q_b q_D a_w (n + 1) (a_v, z)
          (sweepInIdxEmb (m := m) (J := J) (q_b := q_b) (q_D := q_D) (n := n) (a_w := a_w) g u)) =
        sweepPackClean m n a_w a_v
          (z (ccShSlot0Emb (J := J) (q_b := q_b) (q_D := q_D) (a := a_w + q_M + 1) (n := n + 1) g ⟨a_w + q_M + 1, by omega⟩))
          (fun q => z (ccShSlot0Emb (J := J) (q_b := q_b) (q_D := q_D) (a := a_w + q_M + 1) (n := n + 1) g ⟨a_w + q_M + 2 + q.val, by omega⟩)) := by
    intro a_v z hz_c
    have ha_v : ∀ r : Fin q_M, idxSplitAddrEquiv q_M J q_b q_D a_w (n + 1) (a_v, z) (idxAddrEmb q_M J q_b q_D a_w (n + 1) r) = a_v r :=
      fun r => congrFun (congrArg Prod.fst ((idxSplitAddrEquiv q_M J q_b q_D a_w (n + 1)).left_inv (a_v, z))) r
    have hcc_v : ∀ s, idxSplitAddrEquiv q_M J q_b q_D a_w (n + 1) (a_v, z) (idxCCEmb q_M J q_b q_D a_w (n + 1) s) = z s :=
      fun s => congrFun (congrArg Prod.snd ((idxSplitAddrEquiv q_M J q_b q_D a_w (n + 1)).left_inv (a_v, z))) s
    funext u
    let fl_z := z (ccShSlot0Emb (J := J) (q_b := q_b) (q_D := q_D) (a := a_w + q_M + 1) (n := n + 1) g ⟨a_w + q_M + 1, by omega⟩)
    let dt_z : QubitVec n := fun q => z (ccShSlot0Emb (J := J) (q_b := q_b) (q_D := q_D) (a := a_w + q_M + 1) (n := n + 1) g ⟨a_w + q_M + 2 + q.val, by omega⟩)
    have hw_all := sweepPackClean_wires m n a_w a_v fl_z dt_z
    by_cases h1 : u.val < q_M
    · have hu_lbl : u = sweepLblWire m n a_w ⟨u.val, h1⟩ := Fin.ext rfl
      rw [hsw_lbl u h1, ha_v]
      exact ((congrArg (sweepPackClean m n a_w a_v fl_z dt_z) hu_lbl).trans (hw_all.1 ⟨u.val, h1⟩)).symm
    · by_cases h2 : u.val < q_M + q_M
      · have hu_anc : u = sweepAncWire m n a_w ⟨u.val - q_M, by omega⟩ := Fin.ext (by dsimp [sweepAncWire]; omega)
        have hr_eq : sweepNoLblEmb m n a_w ⟨a_w + (u.val - q_M), by omega⟩ = u := by
          rw [sweepNoLblEmb_anc m n a_w (by dsimp only; omega) (by dsimp only; omega)]
          apply Fin.ext; dsimp only [sweepAncWire]; omega
        rw [← hr_eq, sweepNoLblEmb_comp, hcc_v]
        have hcc0 : ccShSlot0Emb (J := J) (q_b := q_b) (q_D := q_D) (a := a_w + q_M + 1) (n := n + 1) g
            ⟨a_w + (u.val - q_M), by omega⟩ = ccShAncEmb J q_b q_D (a_w + q_M + 1) (n + 1) ⟨a_w + (u.val - q_M), by omega⟩ := by
          change (if h : a_w + (u.val - q_M) < a_w + q_M + 1 then _ else _) = _
          exact dite_eq_left (by omega)
        rw [hcc0, hz_c]
        exact ((congrArg (sweepPackClean m n a_w a_v fl_z dt_z) (hr_eq.trans hu_anc)).trans (hw_all.2.1 ⟨u.val - q_M, by omega⟩)).symm
      · by_cases h3 : u.val = q_M + q_M
        · have hu_eq : u = sweepEqFlagWire m n a_w := Fin.ext h3
          have hr_eq : sweepNoLblEmb m n a_w ⟨a_w + q_M, by omega⟩ = u := by
            rw [sweepNoLblEmb_eqFlag m n a_w rfl]
            apply Fin.ext; dsimp only [sweepEqFlagWire]; omega
          rw [← hr_eq, sweepNoLblEmb_comp, hcc_v]
          have hcc0 : ccShSlot0Emb (J := J) (q_b := q_b) (q_D := q_D) (a := a_w + q_M + 1) (n := n + 1) g
              ⟨a_w + q_M, by omega⟩ = ccShAncEmb J q_b q_D (a_w + q_M + 1) (n + 1) ⟨a_w + q_M, by omega⟩ := by
            change (if h : a_w + q_M < a_w + q_M + 1 then _ else _) = _
            exact dite_eq_left (by omega)
          rw [hcc0, hz_c]
          exact ((congrArg (sweepPackClean m n a_w a_v fl_z dt_z) (hr_eq.trans hu_eq)).trans hw_all.2.2.1).symm
        · by_cases h4 : u.val = q_M + q_M + 1
          · have hu_fl : u = sweepFlagWire m n a_w := Fin.ext h4
            have hr_eq : sweepNoLblEmb m n a_w ⟨a_w + q_M + 1, by omega⟩ = u := by
              rw [sweepNoLblEmb_flag m n a_w rfl]
              apply Fin.ext; dsimp only [sweepFlagWire]; omega
            rw [← hr_eq, sweepNoLblEmb_comp, hcc_v]
            exact ((congrArg (sweepPackClean m n a_w a_v fl_z dt_z) (hr_eq.trans hu_fl)).trans hw_all.2.2.2.1).symm
          · by_cases h5 : u.val < q_M + q_M + 1 + 1 + n
            · have hu_d : u = sweepDataEmb m n a_w ⟨u.val - (q_M + q_M + 2), by omega⟩ :=
                Fin.ext (by change u.val = q_M + q_M + 1 + 1 + (u.val - (q_M + q_M + 2)); omega)
              have hr_eq : sweepNoLblEmb m n a_w ⟨a_w + q_M + 2 + (u.val - (q_M + q_M + 2)), by omega⟩ = u := by
                rw [sweepNoLblEmb_data m n a_w (by dsimp only; omega)]
                apply Fin.ext
                change q_M + q_M + 1 + 1 + (a_w + q_M + 2 + (u.val - (q_M + q_M + 2)) - (a_w + q_M + 2)) = u.val; omega
              rw [← hr_eq, sweepNoLblEmb_comp, hcc_v]
              exact ((congrArg (sweepPackClean m n a_w a_v fl_z dt_z) (hr_eq.trans hu_d)).trans (hw_all.2.2.2.2.1 ⟨u.val - (q_M + q_M + 2), by omega⟩)).symm
            · have hu_w : u = sweepWorkWire m n a_w ⟨u.val - (q_M + q_M + 2 + n), by have := u.isLt; unfold sweepTotalQubits at this; omega⟩ :=
                Fin.ext (by dsimp [sweepWorkWire]; omega)
              have hr_eq : sweepNoLblEmb m n a_w ⟨u.val - (q_M + q_M + 2 + n), by have := u.isLt; unfold sweepTotalQubits at this; omega⟩ = u := by
                rw [sweepNoLblEmb_work m n a_w (by have := u.isLt; unfold sweepTotalQubits at this; dsimp only; omega)]
                apply Fin.ext; dsimp only [sweepWorkWire]; omega
              rw [← hr_eq, sweepNoLblEmb_comp, hcc_v]
              have hcc0 : ccShSlot0Emb (J := J) (q_b := q_b) (q_D := q_D) (a := a_w + q_M + 1) (n := n + 1) g
                  ⟨u.val - (q_M + q_M + 2 + n), by have := u.isLt; unfold sweepTotalQubits at this; omega⟩ =
                  ccShAncEmb J q_b q_D (a_w + q_M + 1) (n := n + 1) ⟨u.val - (q_M + q_M + 2 + n), by have := u.isLt; unfold sweepTotalQubits at this; omega⟩ := by
                change (if h : u.val - (q_M + q_M + 2 + n) < a_w + q_M + 1 then _ else _) = _
                exact dite_eq_left (by have := u.isLt; unfold sweepTotalQubits at this; omega)
              rw [hcc0, hz_c]
              exact ((congrArg (sweepPackClean m n a_w a_v fl_z dt_z) (hr_eq.trans hu_w)).trans (hw_all.2.2.2.2.2 ⟨u.val - (q_M + q_M + 2 + n), by have := u.isLt; unfold sweepTotalQubits at this; omega⟩)).symm
  have hout_iff : (∀ u, u ∉ Set.range (sweepInIdxEmb (m := m) (J := J) (q_b := q_b) (q_D := q_D) (n := n) (a_w := a_w) g) → y u = x u) ↔
      (∀ s, s ∉ Set.range (ccShSlot0Emb (J := J) (q_b := q_b) (q_D := q_D) (a := a_w + q_M + 1) (n := n + 1) g) → z1 s = z2 s) := by
    constructor
    · intro h s hs
      rw [← hy_cc s, ← hx_cc s]
      apply h (idxCCEmb q_M J q_b q_D a_w (n + 1) s)
      rintro ⟨u, hu⟩
      by_cases hlt : u.val < q_M
      · rw [hsw_lbl u hlt] at hu
        have hv := congrArg Fin.val hu; rw [offsetEmb_apply, idxCCEmb_val] at hv
        split_ifs at hv <;> omega
      · let r : Fin ((a_w + q_M + 1) + (n + 1)) :=
          if h2 : u.val < q_M + q_M then ⟨a_w + (u.val - q_M), by omega⟩
          else if h3 : u.val = q_M + q_M then ⟨a_w + q_M, by omega⟩
          else if h4 : u.val = q_M + q_M + 1 then ⟨a_w + q_M + 1, by omega⟩
          else if h5 : u.val < q_M + q_M + 2 + n then ⟨a_w + q_M + 2 + (u.val - (q_M + q_M + 2)), by omega⟩
          else ⟨u.val - (q_M + q_M + 2 + n), by have := u.isLt; unfold sweepTotalQubits at this; omega⟩
        have hru : sweepNoLblEmb m n a_w r = u := by
          have hu_lt := u.isLt; unfold sweepTotalQubits at hu_lt
          dsimp only [r]
          by_cases h2 : u.val < q_M + q_M
          · rw [dite_eq_left h2, sweepNoLblEmb_anc m n a_w (by dsimp only; omega) (by dsimp only [q_M] at *; omega)]
            exact Fin.ext (by dsimp only [sweepAncWire, q_M]; omega)
          · by_cases h3 : u.val = q_M + q_M
            · rw [dite_eq_right h2, dite_eq_left h3, sweepNoLblEmb_eqFlag m n a_w rfl]
              exact Fin.ext (by dsimp only [sweepEqFlagWire, q_M] at *; omega)
            · by_cases h4 : u.val = q_M + q_M + 1
              · rw [dite_eq_right h2, dite_eq_right h3, dite_eq_left h4, sweepNoLblEmb_flag m n a_w rfl]
                exact Fin.ext (by dsimp only [sweepFlagWire, q_M] at *; omega)
              · by_cases h5 : u.val < q_M + q_M + 2 + n
                · rw [dite_eq_right h2, dite_eq_right h3, dite_eq_right h4, dite_eq_left h5,
                    sweepNoLblEmb_data m n a_w (by dsimp only [q_M]; omega)]
                  exact Fin.ext (by change Nat.clog 2 m + Nat.clog 2 m + 1 + 1 + _ = u.val; dsimp only [q_M] at *; omega)
                · rw [dite_eq_right h2, dite_eq_right h3, dite_eq_right h4, dite_eq_right h5,
                    sweepNoLblEmb_work m n a_w (by dsimp only [q_M] at *; omega)]
                  exact Fin.ext (by dsimp only [sweepWorkWire, q_M] at *; omega)
        rw [← hru, sweepNoLblEmb_comp] at hu
        exact hs ⟨r, (idxCCEmb q_M J q_b q_D a_w (n + 1)).injective hu⟩
    · intro h u hu
      by_cases hcc : u ∈ Set.range (idxCCEmb q_M J q_b q_D a_w (n + 1))
      · obtain ⟨s, rfl⟩ := hcc
        rw [hy_cc s, hx_cc s]
        apply h s; rintro ⟨r, rfl⟩
        exact hu ⟨sweepNoLblEmb m n a_w r, sweepNoLblEmb_comp g r⟩
      · exfalso
        have ha_range : u ∈ Set.range (idxAddrEmb q_M J q_b q_D a_w (n + 1)) := by
          by_cases h1 : u.val < idxAncWidth q_M q_b q_D a_w
          · exfalso; refine hcc ⟨⟨u.val, by unfold ccLocalTotal idxAncWidth at *; omega⟩, Fin.ext ?_⟩
            rw [idxCCEmb_val]; dsimp only; rw [ite_eq_left h1]
          · by_cases h2 : u.val < idxAncWidth q_M q_b q_D a_w + q_M
            · refine ⟨⟨u.val - idxAncWidth q_M q_b q_D a_w, by omega⟩, Fin.ext ?_⟩
              change idxAncWidth q_M q_b q_D a_w + (u.val - idxAncWidth q_M q_b q_D a_w) = u.val; omega
            · exfalso; have hn : ¬ u.val - q_M < idxAncWidth q_M q_b q_D a_w := by omega
              have hu_sub : u.val - q_M < ccLocalTotal J q_b q_D (a_w + q_M + 1) (n + 1) := by
                have hu_lt := u.isLt
                dsimp only [q_M] at hu_lt ⊢
                unfold idxLocalTotal idxDataWidth idxAncWidth at hu_lt
                unfold ccLocalTotal; omega
              refine hcc ⟨⟨u.val - q_M, hu_sub⟩, Fin.ext ?_⟩
              rw [idxCCEmb_val]; dsimp only; rw [ite_eq_right hn]; omega
        obtain ⟨r, rfl⟩ := ha_range
        exact hu ⟨sweepLblWire m n a_w r, hsw_lbl (sweepLblWire m n a_w r) r.isLt⟩
  have hy_clean_iff : (∃ (f' : Qubit) (d' : QubitVec n),
        (fun u => y (sweepInIdxEmb g u)) = sweepPackClean m n a_w a2 f' d') ↔
      (a1 = a2 ∧ ∀ r : Fin (a_w + q_M + 1), z1 (ccShAncEmb J q_b q_D (a_w + q_M + 1) (n + 1) r) = 0) := by
    constructor
    · rintro ⟨f', d', hy_eq⟩
      refine ⟨funext fun r => ?_, fun r => ?_⟩
      · have h1 := congrFun hy_eq (sweepLblWire m n a_w r)
        rw [(sweepPackClean_wires m n a_w a2 f' d').1, hsw_lbl (sweepLblWire m n a_w r) r.isLt, hy_addr] at h1
        exact h1
      · have h1 := congrFun hy_eq (sweepNoLblEmb m n a_w ⟨r.val, by omega⟩)
        have hcc : ccShSlot0Emb (J := J) (q_b := q_b) (q_D := q_D) (a := a_w + q_M + 1) (n := n + 1) g ⟨r.val, by omega⟩ =
            ccShAncEmb J q_b q_D (a_w + q_M + 1) (n + 1) r := by
          change (if h : r.val < a_w + q_M + 1 then _ else _) = _; exact dite_eq_left r.isLt
        rw [sweepNoLblEmb_comp, hcc, hy_cc] at h1
        rw [h1]
        by_cases hr1 : r.val < a_w
        · rw [sweepNoLblEmb_work m n a_w hr1]; exact (sweepPackClean_wires m n a_w a2 f' d').2.2.2.2.2 _
        · by_cases hr2 : r.val < a_w + q_M
          · rw [sweepNoLblEmb_anc m n a_w hr1 hr2]; exact (sweepPackClean_wires m n a_w a2 f' d').2.1 _
          · have hr3 : r.val = a_w + q_M := by omega
            rw [sweepNoLblEmb_eqFlag m n a_w hr3]; exact (sweepPackClean_wires m n a_w a2 f' d').2.2.1
    · rintro ⟨rfl, hz1_clean⟩
      exact ⟨_, _, hpack_of_clean a1 z1 hz1_clean⟩
  unfold liftSubsetMat
  have hx_in := hpack_of_clean a2 z2 hclean
  change (if ∀ j, j ∉ Set.range (sweepInIdxEmb g) → y j = x j then
      U (fun i => y (sweepInIdxEmb g i)) (fun i => x (sweepInIdxEmb g i))
    else 0) = _
  unfold IdealSweepAction at hact
  rw [hx_in, hact]
  by_cases hout : ∀ u, u ∉ Set.range (sweepInIdxEmb (m := m) (J := J) (q_b := q_b) (q_D := q_D) (n := n) (a_w := a_w) g) → y u = x u
  · rw [ite_eq_left hout]
    have hout_cc := hout_iff.mp hout
    by_cases ha : a1 = a2
    · subst ha
      rw [ite_eq_left rfl, ite_eq_left hout_cc]
      have hz2_c : ∀ r : Fin (a_w + Nat.clog 2 m + 1),
          z2 (ccShSlot0Emb (J := J) (q_b := q_b) (q_D := q_D) (a := a_w + q_M + 1) (n := n + 1) g ⟨r.val, by omega⟩) = 0 :=
        fun r => by
          have hcc : ccShSlot0Emb (J := J) (q_b := q_b) (q_D := q_D) (a := a_w + q_M + 1) (n := n + 1) g ⟨r.val, by omega⟩ =
              ccShAncEmb J q_b q_D (a_w + q_M + 1) (n + 1) r := by
            change (if h : r.val < a_w + q_M + 1 then _ else _) = _; exact dite_eq_left r.isLt
          rw [hcc]; exact hclean r
      by_cases hz1_c : ∀ r : Fin (a_w + q_M + 1), z1 (ccShAncEmb J q_b q_D (a_w + q_M + 1) (n + 1) r) = 0
      · rw [ite_eq_left (hy_clean_iff.mpr ⟨rfl, hz1_c⟩)]
        have hz1_c' : ∀ r : Fin (a_w + Nat.clog 2 m + 1),
            z1 (ccShSlot0Emb (J := J) (q_b := q_b) (q_D := q_D) (a := a_w + q_M + 1) (n := n + 1) g ⟨r.val, by omega⟩) = 0 :=
          fun r => by
            have hcc : ccShSlot0Emb (J := J) (q_b := q_b) (q_D := q_D) (a := a_w + q_M + 1) (n := n + 1) g ⟨r.val, by omega⟩ =
                ccShAncEmb J q_b q_D (a_w + q_M + 1) (n + 1) r := by
              change (if h : r.val < a_w + q_M + 1 then _ else _) = _; exact dite_eq_left r.isLt
            rw [hcc]; exact hz1_c r
        simp only [sweepUeff, hz1_c', hz2_c, implies_true, and_self, ↓reduceIte]
        have harg1 : Fin.cons (y (sweepInIdxEmb (m := m) (J := J) (q_b := q_b) (q_D := q_D) (n := n) (a_w := a_w) g (sweepFlagWire m n a_w)))
            (fun q => y (sweepInIdxEmb (m := m) (J := J) (q_b := q_b) (q_D := q_D) (n := n) (a_w := a_w) g (sweepDataEmb m n a_w q))) =
            fun i : Fin (n + 1) => z1 (ccShSlot0Emb (J := J) (q_b := q_b) (q_D := q_D) (a := a_w + q_M + 1) (n := n + 1) g ⟨a_w + q_M + 1 + i.val, by omega⟩) := by
          funext i; refine Fin.cases ?_ (fun q => ?_) i
          · simp only [Fin.cons_zero]
            have hr_eq : sweepNoLblEmb m n a_w ⟨a_w + q_M + 1, by omega⟩ = sweepFlagWire m n a_w :=
              sweepNoLblEmb_flag m n a_w rfl
            rw [← hr_eq, sweepNoLblEmb_comp, hy_cc]
            rfl
          · simp only [Fin.cons_succ]
            have hr_eq : sweepNoLblEmb m n a_w ⟨a_w + q_M + 2 + q.val, by omega⟩ = sweepDataEmb m n a_w q := by
              rw [sweepNoLblEmb_data m n a_w (by dsimp only [q_M]; omega)]
              congr 1; exact Fin.ext (by dsimp only [q_M]; omega)
            rw [← hr_eq, sweepNoLblEmb_comp, hy_cc]
            congr 2; apply Fin.ext; dsimp only [q_M]; rw [Fin.val_succ]; omega
        have harg2 : Fin.cons (z2 (ccShSlot0Emb (J := J) (q_b := q_b) (q_D := q_D) (a := a_w + q_M + 1) (n := n + 1) g ⟨a_w + q_M + 1, by omega⟩))
            (fun q => z2 (ccShSlot0Emb (J := J) (q_b := q_b) (q_D := q_D) (a := a_w + q_M + 1) (n := n + 1) g ⟨a_w + q_M + 2 + q.val, by omega⟩)) =
            fun i : Fin (n + 1) => z2 (ccShSlot0Emb (J := J) (q_b := q_b) (q_D := q_D) (a := a_w + q_M + 1) (n := n + 1) g ⟨a_w + q_M + 1 + i.val, by omega⟩) := by
          funext i; refine Fin.cases ?_ (fun q => ?_) i
          · rfl
          · simp only [Fin.cons_succ]; congr 2; apply Fin.ext; dsimp only [q_M]; rw [Fin.val_succ]; omega
        rw [harg1, harg2]
      · rw [ite_eq_right (fun h => hz1_c (hy_clean_iff.mp h).2)]
        have hz1_nc' : ¬ ∀ r : Fin (a_w + Nat.clog 2 m + 1),
            z1 (ccShSlot0Emb (J := J) (q_b := q_b) (q_D := q_D) (a := a_w + q_M + 1) (n := n + 1) g ⟨r.val, by omega⟩) = 0 :=
          fun h => hz1_c fun r => by
            have hcc : ccShSlot0Emb (J := J) (q_b := q_b) (q_D := q_D) (a := a_w + q_M + 1) (n := n + 1) g ⟨r.val, by omega⟩ =
                ccShAncEmb J q_b q_D (a_w + q_M + 1) (n + 1) r := by
              change (if h : r.val < a_w + q_M + 1 then _ else _) = _; exact dite_eq_left r.isLt
            rw [← hcc]; exact h r
        have hne_z : (fun r => z1 (ccShSlot0Emb (J := J) (q_b := q_b) (q_D := q_D) (a := a_w + q_M + 1) (n := n + 1) g r)) ≠
            (fun r => z2 (ccShSlot0Emb (J := J) (q_b := q_b) (q_D := q_D) (a := a_w + q_M + 1) (n := n + 1) g r)) :=
          fun h => hz1_nc' fun r => by rw [congrFun h ⟨r.val, by omega⟩]; exact hz2_c r
        unfold sweepUeff; rw [ite_eq_right (fun h => hz1_nc' h.1), ite_eq_right hne_z]
    · rw [ite_eq_right ha, ite_eq_right (fun h => ha (hy_clean_iff.mp h).1)]
  · rw [ite_eq_right hout]
    have hout_nc := mt hout_iff.mpr hout
    by_cases ha : a1 = a2
    · rw [ite_eq_left ha, ite_eq_right hout_nc]
    · rw [ite_eq_right ha]

private lemma sweep_idx_zeroBlock {R m n a_w J q_b q_D : ℕ} (g : Fin J)
    (U : Matrix (QubitVec (sweepTotalQubits m n a_w)) (QubitVec (sweepTotalQubits m n a_w)) ℂ)
    (G_mat : Fin R → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hG_u : ∀ r : Fin R, G_mat r ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (gap : Fin m → Fin R) (Q : Fin m → PauliString n)
    (hact : IdealSweepAction (a_w := a_w) G_mat gap Q U) :
    let q_M := Nat.clog 2 m
    let U_idx := phaseSweepTarget (J := J) (q_b := q_b) (q_D := q_D) g U gap Q
    zeroBlock (fun p q : QubitVec (idxAncWidth q_M q_b q_D a_w) × QubitVec (idxDataWidth q_M J q_b q_D (n + 1)) =>
      U_idx (splitAddEquiv (idxAncWidth q_M q_b q_D a_w) (idxDataWidth q_M J q_b q_D (n + 1)) p)
        (splitAddEquiv (idxAncWidth q_M q_b q_D a_w) (idxDataWidth q_M J q_b q_D (n + 1)) q)) =
      (idxCommonClockGroupHerm (M := 2 ^ q_M) (q_M := q_M) g (sweepExtObs G_mat gap Q)).mat := by
  let q_M := Nat.clog 2 m
  set P_cc := evalCliffordTWord (ccPrepWord (J := J) (q_b := q_b) (q_D := q_D) (a := a_w + q_M + 1) (n := n + 1) g)
  set Pad_cc := evalCliffordTWord (ccLocalPadWord J q_b q_D (a_w + q_M + 1) (n + 1))
  set P := liftSubsetMat (idxCCEmb q_M J q_b q_D a_w (n + 1)) P_cc
  set Pad := liftSubsetMat (idxCCEmb q_M J q_b q_D a_w (n + 1)) Pad_cc
  set Sel := liftSubsetMat (sweepInIdxEmb (m := m) (J := J) (q_b := q_b) (q_D := q_D) (n := n) (a_w := a_w) g)
    (U)
  have hlift_cc : ∀ (A : Matrix (QubitVec (ccLocalTotal J q_b q_D (a_w + q_M + 1) (n + 1)))
        (QubitVec (ccLocalTotal J q_b q_D (a_w + q_M + 1) (n + 1))) ℂ)
      (a1 a2 : QubitVec q_M) (z1 z2 : QubitVec (ccLocalTotal J q_b q_D (a_w + q_M + 1) (n + 1))),
      liftSubsetMat (idxCCEmb q_M J q_b q_D a_w (n + 1)) A
        (idxSplitAddrEquiv q_M J q_b q_D a_w (n + 1) (a1, z1))
        (idxSplitAddrEquiv q_M J q_b q_D a_w (n + 1) (a2, z2)) =
      if a1 = a2 then A z1 z2 else 0 := by
    intro A a1 a2 z1 z2
    have hleft1 := (idxSplitAddrEquiv q_M J q_b q_D a_w (n + 1)).left_inv (a1, z1)
    have hleft2 := (idxSplitAddrEquiv q_M J q_b q_D a_w (n + 1)).left_inv (a2, z2)
    have hz1 : (fun r => idxSplitAddrEquiv q_M J q_b q_D a_w (n + 1) (a1, z1) (idxCCEmb q_M J q_b q_D a_w (n + 1) r)) = z1 :=
      congrArg Prod.snd hleft1
    have hz2 : (fun r => idxSplitAddrEquiv q_M J q_b q_D a_w (n + 1) (a2, z2) (idxCCEmb q_M J q_b q_D a_w (n + 1) r)) = z2 :=
      congrArg Prod.snd hleft2
    have ha1 : (fun r => idxSplitAddrEquiv q_M J q_b q_D a_w (n + 1) (a1, z1) (idxAddrEmb q_M J q_b q_D a_w (n + 1) r)) = a1 :=
      congrArg Prod.fst hleft1
    have ha2 : (fun r => idxSplitAddrEquiv q_M J q_b q_D a_w (n + 1) (a2, z2) (idxAddrEmb q_M J q_b q_D a_w (n + 1) r)) = a2 :=
      congrArg Prod.fst hleft2
    have hout_iff : (∀ u, u ∉ Set.range (idxCCEmb q_M J q_b q_D a_w (n + 1)) →
          idxSplitAddrEquiv q_M J q_b q_D a_w (n + 1) (a1, z1) u =
          idxSplitAddrEquiv q_M J q_b q_D a_w (n + 1) (a2, z2) u) ↔ a1 = a2 := by
      constructor
      · intro h; rw [← ha1, ← ha2]; funext r
        apply h (idxAddrEmb q_M J q_b q_D a_w (n + 1) r); rintro ⟨s, hs⟩
        have hv := congrArg Fin.val hs; rw [idxCCEmb_val, offsetEmb_apply] at hv
        split_ifs at hv <;> have := r.isLt <;> omega
      · rintro rfl u hu
        by_cases h1 : u.val < idxAncWidth q_M q_b q_D a_w
        · exfalso; refine hu ⟨⟨u.val, by unfold ccLocalTotal idxAncWidth at *; omega⟩, Fin.ext ?_⟩
          rw [idxCCEmb_val]; dsimp only; rw [ite_eq_left h1]
        · by_cases h2 : u.val < idxAncWidth q_M q_b q_D a_w + q_M
          · simp [idxSplitAddrEquiv, h1, h2]
          · exfalso; have hnot : ¬ (u.val - q_M < idxAncWidth q_M q_b q_D a_w) := by omega
            refine hu ⟨⟨u.val - q_M, by have := u.isLt; unfold idxLocalTotal idxDataWidth ccLocalTotal idxAncWidth at *; omega⟩, Fin.ext ?_⟩
            rw [idxCCEmb_val]; dsimp only; rw [ite_eq_right hnot]; omega
    unfold liftSubsetMat
    by_cases ha : a1 = a2
    · rw [ite_eq_left (hout_iff.mpr ha), ite_eq_left ha, hz1, hz2]
    · rw [ite_eq_right (mt hout_iff.mp ha), ite_eq_right ha]
  have hsplit_eq : ∀ (a_v : QubitVec q_M) (dv : QubitVec (ccDataWidth J q_b q_D (n + 1))),
      splitAddEquiv (idxAncWidth q_M q_b q_D a_w) (idxDataWidth q_M J q_b q_D (n + 1))
        (0, splitAddEquiv q_M (ccDataWidth J q_b q_D (n + 1)) (a_v, dv)) =
      idxSplitAddrEquiv q_M J q_b q_D a_w (n + 1)
        (a_v, splitAddEquiv (ccAncWidth q_b q_D (a_w + q_M + 1)) (ccDataWidth J q_b q_D (n + 1)) (0, dv)) := by
    intro a_v dv; funext u
    simp only [splitAddEquiv, idxSplitAddrEquiv, Equiv.coe_fn_mk]
    by_cases h1 : u.val < idxAncWidth q_M q_b q_D a_w
    · simp [h1]
    · by_cases h2 : u.val < idxAncWidth q_M q_b q_D a_w + q_M
      · have hsub : u.val - idxAncWidth q_M q_b q_D a_w < q_M := by omega
        simp [h1, h2, hsub]
      · have hsub : ¬ u.val - idxAncWidth q_M q_b q_D a_w < q_M := by omega
        have hcc : ¬ u.val - q_M < ccAncWidth q_b q_D (a_w + q_M + 1) := by unfold idxAncWidth at *; omega
        simp only [h1, h2, hsub, hcc, ↓reduceDIte]
        congr 1; apply Fin.ext; dsimp only; unfold idxAncWidth; omega
  ext u v
  set p_u := (splitAddEquiv q_M (ccDataWidth J q_b q_D (n + 1))).symm u
  set p_v := (splitAddEquiv q_M (ccDataWidth J q_b q_D (n + 1))).symm v
  have hu_eq : u = splitAddEquiv q_M (ccDataWidth J q_b q_D (n + 1)) (p_u.1, p_u.2) :=
    ((splitAddEquiv q_M (ccDataWidth J q_b q_D (n + 1))).apply_symm_apply u).symm
  have hv_eq : v = splitAddEquiv q_M (ccDataWidth J q_b q_D (n + 1)) (p_v.1, p_v.2) :=
    ((splitAddEquiv q_M (ccDataWidth J q_b q_D (n + 1))).apply_symm_apply v).symm
  have hpad_ext : padObs (sweepExtObs G_mat gap Q) (qubitVecToNat p_v.1) =
      sweepExtObs G_mat gap Q (qubitVecEquivFin q_M p_v.1) := by
    have hlt : qubitVecToNat p_v.1 < 2 ^ Nat.clog 2 m := (qubitVecEquivFin (Nat.clog 2 m) p_v.1).isLt
    unfold padObs; rw [dite_eq_left hlt]; rfl
  change phaseSweepTarget (J := J) (q_b := q_b) (q_D := q_D) g U gap Q
      (splitAddEquiv _ _ (0, u)) (splitAddEquiv _ _ (0, v)) =
    if p_u.1 = p_v.1 then (commonClockGroupHerm g (padObs (sweepExtObs G_mat gap Q) (qubitVecToNat p_u.1))).mat p_u.2 p_v.2 else 0
  rw [hu_eq, hv_eq, hsplit_eq, hsplit_eq]
  set y0 := splitAddEquiv (ccAncWidth q_b q_D (a_w + q_M + 1)) (ccDataWidth J q_b q_D (n + 1)) (0, p_u.2)
  set x0 := splitAddEquiv (ccAncWidth q_b q_D (a_w + q_M + 1)) (ccDataWidth J q_b q_D (n + 1)) (0, p_v.2)
  change (Pᴴ * (Pad * Sel) * P) (idxSplitAddrEquiv q_M J q_b q_D a_w (n + 1) (p_u.1, y0))
    (idxSplitAddrEquiv q_M J q_b q_D a_w (n + 1) (p_v.1, x0)) = _
  rw [Matrix.mul_apply, ← Equiv.sum_comp (idxSplitAddrEquiv q_M J q_b q_D a_w (n + 1)), Fintype.sum_prod_type]
  have hP_e : ∀ a2 z2, P (idxSplitAddrEquiv q_M J q_b q_D a_w (n + 1) (a2, z2))
      (idxSplitAddrEquiv q_M J q_b q_D a_w (n + 1) (p_v.1, x0)) =
      if a2 = p_v.1 then P_cc z2 x0 else 0 := fun a2 z2 => hlift_cc P_cc a2 p_v.1 z2 x0
  simp_rw [hP_e]
  rw [Finset.sum_eq_single p_v.1]
  swap; · intro a2 _ ha2; refine Finset.sum_eq_zero fun _ _ => by simp [ha2]
  swap; · simp
  simp only [↓reduceIte]
  let slotEmb := ccShSlot0Emb (J := J) (q_b := q_b) (q_D := q_D) (a := a_w + q_M + 1) (n := n + 1) g
  have hstep_z2 : ∀ z2 : QubitVec (ccLocalTotal J q_b q_D (a_w + q_M + 1) (n + 1)),
      (Pᴴ * (Pad * Sel)) (idxSplitAddrEquiv q_M J q_b q_D a_w (n + 1) (p_u.1, y0))
        (idxSplitAddrEquiv q_M J q_b q_D a_w (n + 1) (p_v.1, z2)) * P_cc z2 x0 =
      if p_u.1 = p_v.1 then
        (P_ccᴴ * (Pad_cc * liftSubsetMat slotEmb (sweepUeff (a_w := a_w) G_mat gap Q p_v.1))) y0 z2 * P_cc z2 x0
      else 0 := by
    intro z2
    by_cases hPz2 : P_cc z2 x0 = 0
    · rw [hPz2, mul_zero]; split_ifs <;> simp
    · have hsh0 := sweep_ccPrep_preserves_shAnc g p_v.2 z2 hPz2
      rw [Matrix.mul_apply, ← Equiv.sum_comp (idxSplitAddrEquiv q_M J q_b q_D a_w (n + 1)), Fintype.sum_prod_type]
      have hPH_e : ∀ a1 z1, Pᴴ (idxSplitAddrEquiv q_M J q_b q_D a_w (n + 1) (p_u.1, y0))
          (idxSplitAddrEquiv q_M J q_b q_D a_w (n + 1) (a1, z1)) =
          if a1 = p_u.1 then P_ccᴴ y0 z1 else 0 := fun a1 z1 => by
        rw [Matrix.conjTranspose_apply]; dsimp only [P]; rw [hlift_cc P_cc a1 p_u.1 z1 y0]
        split_ifs <;> simp [Matrix.conjTranspose_apply]
      simp_rw [hPH_e]
      rw [Finset.sum_eq_single p_u.1]
      swap; · intro a1 _ ha1; refine Finset.sum_eq_zero fun _ _ => by simp [ha1]
      swap; · simp
      simp only [↓reduceIte]
      have hPadSel : ∀ z1, (Pad * Sel) (idxSplitAddrEquiv q_M J q_b q_D a_w (n + 1) (p_u.1, z1))
          (idxSplitAddrEquiv q_M J q_b q_D a_w (n + 1) (p_v.1, z2)) =
          if p_u.1 = p_v.1 then
            (Pad_cc * liftSubsetMat slotEmb (sweepUeff (a_w := a_w) G_mat gap Q p_v.1)) z1 z2
          else 0 := fun z1 => by
        rw [Matrix.mul_apply, ← Equiv.sum_comp (idxSplitAddrEquiv q_M J q_b q_D a_w (n + 1)), Fintype.sum_prod_type]
        have hPad_e : ∀ a' z', Pad (idxSplitAddrEquiv q_M J q_b q_D a_w (n + 1) (p_u.1, z1))
            (idxSplitAddrEquiv q_M J q_b q_D a_w (n + 1) (a', z')) =
            if p_u.1 = a' then Pad_cc z1 z' else 0 := fun a' z' => hlift_cc Pad_cc p_u.1 a' z1 z'
        simp_rw [hPad_e]
        rw [Finset.sum_eq_single p_u.1]
        swap; · intro a' _ ha'; refine Finset.sum_eq_zero fun _ _ => by simp [Ne.symm ha']
        swap; · simp
        simp only [↓reduceIte]
        have hS_clean : ∀ z', Sel (idxSplitAddrEquiv q_M J q_b q_D a_w (n + 1) (p_u.1, z'))
            (idxSplitAddrEquiv q_M J q_b q_D a_w (n + 1) (p_v.1, z2)) =
            if p_u.1 = p_v.1 then liftSubsetMat slotEmb (sweepUeff (a_w := a_w) G_mat gap Q p_v.1) z' z2 else 0 :=
          fun z' => sweep_sel_on_clean g U G_mat hG_u gap Q hact p_u.1 p_v.1 z' z2 hsh0
        simp_rw [hS_clean]
        by_cases hau : p_u.1 = p_v.1
        · simp only [hau, ↓reduceIte]; rfl
        · simp [hau]
      simp_rw [hPadSel]
      by_cases hau : p_u.1 = p_v.1
      · simp only [hau, ↓reduceIte]; rfl
      · simp [hau]
  simp_rw [hstep_z2]
  by_cases hau : p_u.1 = p_v.1
  · simp only [hau, ↓reduceIte]
    set N_d := ccLocalTotal J q_b q_D (a_w + q_M + 1) (n + 1) + 1
    let ctrl_d : Fin N_d := ⟨ccLocalTotal J q_b q_D (a_w + q_M + 1) (n + 1), by omega⟩
    let emb_d : Fin (ccLocalTotal J q_b q_D (a_w + q_M + 1) (n + 1)) ↪ Fin N_d :=
      offsetEmb N_d 0 (ccLocalTotal J q_b q_D (a_w + q_M + 1) (n + 1)) (by omega)
    have hctrl_d : ∀ r, ctrl_d ≠ emb_d r := offsetEmb_ne_wire _ _ (Or.inr (by omega))
    have hctrl_sh : ∀ r, ctrl_d ≠ (slotEmb.trans emb_d) r := fun r => hctrl_d _
    have hUeff_u := sweepUeff_unitary (a_w := a_w) G_mat hG_u gap Q p_v.1
    have hUeff_zb := sweepUeff_zeroBlock (a_w := a_w) G_mat gap Q p_v.1
    have hnorm_dummy : ‖(1 : Matrix (QubitVec N_d) (QubitVec N_d) ℂ) -
        ctrlEmbeddedMat ctrl_d (slotEmb.trans emb_d) (sweepUeff (a_w := a_w) G_mat gap Q p_v.1)‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      have h1 : ‖(1 : Matrix (QubitVec N_d) (QubitVec N_d) ℂ)‖ ≤ 1 := unitary_l2_opNorm_le_one (one_mem _)
      have h2 : ‖ctrlEmbeddedMat ctrl_d (slotEmb.trans emb_d) (sweepUeff (a_w := a_w) G_mat gap Q p_v.1)‖ ≤ 1 :=
        unitary_l2_opNorm_le_one (ctrlEmbeddedMat_mem_unitary ctrl_d _ hctrl_sh hUeff_u)
      linarith
    have hcc_zb := (evalCliffordTWord_commonClockGroupEncOf (N := N_d)
      (J := J) (q_b := q_b) (q_D := q_D) (a := a_w + q_M + 1) (n := n + 1)
      ctrl_d emb_d hctrl_d g [] (sweepUeff (a_w := a_w) G_mat gap Q p_v.1) hUeff_u
      (sweepExtObs G_mat gap Q (qubitVecEquivFin q_M p_v.1)) hUeff_zb 0 (by simp) 2
      ⟨0, by simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul, evalCliffordTWord]; exact hnorm_dummy⟩).2.2.2
    have hent := congrFun₂ hcc_zb p_u.2 p_v.2
    rw [hpad_ext]
    simpa [zeroBlock, commonClockGroupEncTarget, Matrix.mul_apply, y0, x0, P_cc, Pad_cc, slotEmb] using hent
  · simp [hau]
/-- **Main Theorem for Shared-Suffix Common-Clock Group Block-Encoding (`phaseSweepEncoder`):**
    Replaces `O(m S)` with `O(Ξ * gateCount)` directly inside the actual executed Clifford+T circuit,
    with exact accumulated synthesis error `≤ len * 2^{-p_g}` and exact `zeroBlock` equal to
    `idxCommonClockGroupHerm g (sweepExtObs G_mat gap Q)`! -/
theorem phaseSweepEncoder {R m n a_w N J q_b q_D : ℕ}
    (fsk : FiniteSynthSpec) (p_g : ℕ) (hp_g : 1 ≤ p_g)
    (ctrl : Fin N) (emb : Fin (idxLocalTotal (Nat.clog 2 m) J q_b q_D a_w (n + 1)) ↪ Fin N)
    (hctrl : ∀ r, ctrl ≠ emb r) (g : Fin J)
    (G_circ : Fin R → List (CliffordTGate (n + a_w)))
    (G_mat : Fin R → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hG_u : ∀ r : Fin R, G_mat r ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (gap : Fin m → Fin R) (Q : Fin m → PauliString n)
    (U : Matrix (QubitVec (sweepTotalQubits m n a_w)) (QubitVec (sweepTotalQubits m n a_w)) ℂ)
    (hu : U ∈ Matrix.unitaryGroup _ ℂ)
    (hact : IdealSweepAction (a_w := a_w) G_mat gap Q U)
    (herrSw : ‖evalCliffordTWord (singleSweepFlagCircuitWord G_circ gap Q) - U‖ ≤ (2 : ℝ) ^ (-(p_g : ℝ))) :
    let q_M := Nat.clog 2 m
    let len := (singleSweepFlagCircuitWord G_circ gap Q).length + 1
    let w_idx := idxSweepCommonClockGroupEncWord (J := J) (q_b := q_b) (q_D := q_D) fsk p_g ctrl emb hctrl g G_circ gap Q
    let U_idx := phaseSweepTarget (J := J) (q_b := q_b) (q_D := q_D) g U gap Q
    w_idx.length ≤ len * ctrl1CliffordTGateCount fsk p_g +
        34 * (2 ^ q_b - 1) * (n + 1) + 98 * q_D + 2 * q_b + 29 ∧
    U_idx ∈ Matrix.unitaryGroup (QubitVec (idxLocalTotal q_M J q_b q_D a_w (n + 1))) ℂ ∧
    (∃ φ : ℝ,
      ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w_idx -
        ctrlEmbeddedMat ctrl emb U_idx‖ ≤ (len : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ))) ∧
    zeroBlock (fun p q : QubitVec (idxAncWidth q_M q_b q_D a_w) × QubitVec (idxDataWidth q_M J q_b q_D (n + 1)) =>
      U_idx (splitAddEquiv (idxAncWidth q_M q_b q_D a_w) (idxDataWidth q_M J q_b q_D (n + 1)) p)
        (splitAddEquiv (idxAncWidth q_M q_b q_D a_w) (idxDataWidth q_M J q_b q_D (n + 1)) q)) =
      (idxCommonClockGroupHerm (M := 2 ^ q_M) (q_M := q_M) g (sweepExtObs G_mat gap Q)).mat := by
  intro q_M len w_idx U_idx
  set embCC := (idxCCEmb q_M J q_b q_D a_w (n + 1)).trans emb
  set P_cc := evalCliffordTWord (ccPrepWord (J := J) (q_b := q_b) (q_D := q_D) (a := a_w + q_M + 1) (n := n + 1) g)
  set Pad_cc := evalCliffordTWord (ccLocalPadWord J q_b q_D (a_w + q_M + 1) (n + 1))
  set P := liftSubsetMat (idxCCEmb q_M J q_b q_D a_w (n + 1)) P_cc
  set Pad := liftSubsetMat (idxCCEmb q_M J q_b q_D a_w (n + 1)) Pad_cc
  set U_sw := U
  set Sel := liftSubsetMat (sweepInIdxEmb (m := m) (J := J) (q_b := q_b) (q_D := q_D) (n := n) (a_w := a_w) g) U_sw
  have hsel := evalCliffordTWord_ctrl1CliffordTWord fsk p_g hp_g ctrl
    ((sweepInIdxEmb (m := m) (J := J) (q_b := q_b) (q_D := q_D) (n := n) (a_w := a_w) g).trans emb)
    (fun r => hctrl (sweepInIdxEmb g r)) (singleSweepFlagCircuitWord G_circ gap Q)
  have hP_u : P ∈ Matrix.unitaryGroup _ ℂ := liftSubsetMat_mem_unitary _ (evalCliffordTWord_mem_unitary _)
  have hPH_u : Pᴴ ∈ Matrix.unitaryGroup _ ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
    exact (Matrix.mem_unitaryGroup_iff').mp hP_u
  have hPad_u : Pad ∈ Matrix.unitaryGroup _ ℂ := liftSubsetMat_mem_unitary _ (evalCliffordTWord_mem_unitary _)
  have hSel_u : Sel ∈ Matrix.unitaryGroup _ ℂ := liftSubsetMat_mem_unitary _ hu
  have hU_idx_u : U_idx ∈ Matrix.unitaryGroup _ ℂ :=
    Submonoid.mul_mem _ (Submonoid.mul_mem _ hPH_u (Submonoid.mul_mem _ hPad_u hSel_u)) hP_u
  -- 1. Length bound
  have hprep_len := ccPrepWord_length (J := J) (q_b := q_b) (q_D := q_D) (a := a_w + q_M + 1) (n := n + 1) g
  have hpad_len := ccCtrlPadWord_length (J := J) (q_b := q_b) (q_D := q_D) (a := a_w + q_M + 1) (n := n + 1)
    ctrl embCC (fun r => hctrl (idxCCEmb q_M J q_b q_D a_w (n + 1) r))
  have hlen : w_idx.length ≤ len * ctrl1CliffordTGateCount fsk p_g +
      34 * (2 ^ q_b - 1) * (n + 1) + 98 * q_D + 2 * q_b + 29 := by
    simp only [w_idx, idxSweepCommonClockGroupEncWord, List.length_append,
      WUP.GeneralTomography.adjointCliffordTWord_length, WUP.GeneralTomography.embedCliffordTWord_length]
    have h1 := hsel.1
    unfold len
    rw [Nat.add_mul]
    change (ccPrepWord (a := a_w + q_M + 1) g).length +
      ((ccCtrlPadWord ctrl embCC (fun r => hctrl (idxCCEmb q_M J q_b q_D a_w (n + 1) r))).length + _) +
      (ccPrepWord (a := a_w + q_M + 1) g).length ≤ _
    rw [hpad_len, hprep_len]
    linarith
  -- 2. Operator-norm error bound `≤ len * 2^{-p_g}`
  have hctrl_trans : ∀ {d1 d2 : ℕ} (f : Fin d1 ↪ Fin d2) (A : Matrix (QubitVec d1) (QubitVec d1) ℂ)
      (h : Fin d2 ↪ Fin N) (hc : ∀ r, ctrl ≠ h r),
      ctrlEmbeddedMat ctrl (f.trans h) A = ctrlEmbeddedMat ctrl h (liftSubsetMat f A) := by
    intro d1 d2 f A h hc; ext y x; unfold ctrlEmbeddedMat liftSubsetMat
    by_cases h1 : y ctrl = 1 ∧ x ctrl = 1
    · rw [ite_eq_left h1, ite_eq_left h1]
      have hiff : (∀ j, j ∉ Set.range (f.trans h) → y j = x j) ↔
          ((∀ j, j ∉ Set.range h → y j = x j) ∧ ∀ i, i ∉ Set.range f → y (h i) = x (h i)) := by
        constructor
        · intro hh; refine ⟨fun j hj => hh j (fun ⟨r, hr⟩ => hj ⟨f r, hr⟩),
            fun i hi => hh (h i) (fun ⟨r, hr⟩ => hi ⟨r, h.injective hr⟩)⟩
        · rintro ⟨ho, hi⟩ j hj
          by_cases hje : j ∈ Set.range h
          · obtain ⟨i, rfl⟩ := hje; exact hi i (fun ⟨r, hr⟩ => hj ⟨r, congrArg h hr⟩)
          · exact ho j hje
      by_cases hc' : ∀ j, j ∉ Set.range (f.trans h) → y j = x j
      · have hp := hiff.mp hc'; rw [ite_eq_left hc', ite_eq_left hp.1, ite_eq_left hp.2]; rfl
      · rw [ite_eq_right hc']
        by_cases ho : ∀ j, j ∉ Set.range h → y j = x j
        · rw [ite_eq_left ho, ite_eq_right (fun hi => hc' (hiff.mpr ⟨ho, hi⟩))]
        · rw [ite_eq_right ho]
    · rw [ite_eq_right h1, ite_eq_right h1]
  have hlift_trans : ∀ {d1 d2 d3 : ℕ} (f : Fin d1 ↪ Fin d2) (h : Fin d2 ↪ Fin d3)
      (A : Matrix (QubitVec d1) (QubitVec d1) ℂ),
      liftSubsetMat (f.trans h) A = liftSubsetMat h (liftSubsetMat f A) := by
    intro d1 d2 d3 f h A; ext y x; unfold liftSubsetMat
    have hiff : (∀ j, j ∉ Set.range (f.trans h) → y j = x j) ↔
        ((∀ j, j ∉ Set.range h → y j = x j) ∧ ∀ i, i ∉ Set.range f → y (h i) = x (h i)) := by
      constructor
      · intro hh; refine ⟨fun j hj => hh j (fun ⟨r, hr⟩ => hj ⟨f r, hr⟩),
          fun i hi => hh (h i) (fun ⟨r, hr⟩ => hi ⟨r, h.injective hr⟩)⟩
      · rintro ⟨ho, hi⟩ j hj
        by_cases hje : j ∈ Set.range h
        · obtain ⟨i, rfl⟩ := hje; exact hi i (fun ⟨r, hr⟩ => hj ⟨r, congrArg h hr⟩)
        · exact ho j hje
    by_cases hc' : ∀ j, j ∉ Set.range (f.trans h) → y j = x j
    · have hp := hiff.mp hc'; rw [ite_eq_left hc', ite_eq_left hp.1, ite_eq_left hp.2]; rfl
    · rw [ite_eq_right hc']
      by_cases ho : ∀ j, j ∉ Set.range h → y j = x j
      · rw [ite_eq_left ho, ite_eq_right (fun hi => hc' (hiff.mpr ⟨ho, hi⟩))]
      · rw [ite_eq_right ho]
  have herr : ∃ φ : ℝ,
      ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w_idx -
        ctrlEmbeddedMat ctrl emb U_idx‖ ≤ (len : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ)) := by
    obtain ⟨φ, hφ0⟩ := hsel.2
    let e := (sweepInIdxEmb (m := m) (J := J) (q_b := q_b) (q_D := q_D) (n := n) (a_w := a_w) g).trans emb
    have tri : ∀ A B C : Matrix (QubitVec N) (QubitVec N) ℂ, ‖A - C‖ ≤ ‖A - B‖ + ‖B - C‖ := by
      intro A B C
      simpa only [sub_add_sub_cancel] using norm_add_le (A-B) (B-C)
    have hφ := (tri _ (ctrlEmbeddedMat ctrl e (evalCliffordTWord (singleSweepFlagCircuitWord G_circ gap Q)))
      (ctrlEmbeddedMat ctrl e U_sw)).trans (add_le_add hφ0
        ((ctrlEmbeddedMat_sub_l2_opNorm_le ctrl e _ U_sw).trans herrSw))
    dsimp only [e] at hφ
    rw [hctrl_trans (sweepInIdxEmb g) U_sw emb hctrl] at hφ
    refine ⟨φ, ?_⟩
    have hpad_eval : evalCliffordTWord (ccCtrlPadWord (J := J) (q_b := q_b) (q_D := q_D)
        (a := a_w + q_M + 1) (n := n + 1) ctrl embCC (fun r => hctrl (idxCCEmb q_M J q_b q_D a_w (n + 1) r))) =
        ctrlEmbeddedMat ctrl emb Pad := by
      rw [← hctrl_trans (idxCCEmb q_M J q_b q_D a_w (n + 1)) Pad_cc emb hctrl]
      have hctrl_cc : ∀ r, ctrl ≠ embCC r := fun r => hctrl (idxCCEmb q_M J q_b q_D a_w (n + 1) r)
      have henc_ne : ccEnCC J q_b q_D (a_w + q_M + 1) (n + 1) ≠ ccPad J q_b q_D (a_w + q_M + 1) (n + 1) := by
        intro h; have := congrArg Fin.val h; dsimp only at this; omega
      have hpad_local : Pad_cc =
          permMat (Equiv.mk
            (fun x => Function.update x (ccPad J q_b q_D (a_w + q_M + 1) (n + 1))
              (if x (ccEnCC J q_b q_D (a_w + q_M + 1) (n + 1)) = 0 then
                1 - x (ccPad J q_b q_D (a_w + q_M + 1) (n + 1)) else x (ccPad J q_b q_D (a_w + q_M + 1) (n + 1))))
            (fun x => Function.update x (ccPad J q_b q_D (a_w + q_M + 1) (n + 1))
              (if x (ccEnCC J q_b q_D (a_w + q_M + 1) (n + 1)) = 0 then
                1 - x (ccPad J q_b q_D (a_w + q_M + 1) (n + 1)) else x (ccPad J q_b q_D (a_w + q_M + 1) (n + 1))))
            (fun x => by
              funext u; dsimp only
              by_cases hu : u = ccPad J q_b q_D (a_w + q_M + 1) (n + 1)
              · subst hu; simp only [Function.update_self, Function.update_of_ne henc_ne]
                by_cases he : x (ccEnCC J q_b q_D (a_w + q_M + 1) (n + 1)) = 0
                · simp only [he, ↓reduceIte]; generalize hq : x (ccPad J q_b q_D (a_w + q_M + 1) (n + 1)) = q; fin_cases q <;> simp
                · simp [he]
              · rw [Function.update_of_ne hu, Function.update_of_ne hu])
            (fun x => by
              funext u; dsimp only
              by_cases hu : u = ccPad J q_b q_D (a_w + q_M + 1) (n + 1)
              · subst hu; simp only [Function.update_self, Function.update_of_ne henc_ne]
                by_cases he : x (ccEnCC J q_b q_D (a_w + q_M + 1) (n + 1)) = 0
                · simp only [he, ↓reduceIte]; generalize hq : x (ccPad J q_b q_D (a_w + q_M + 1) (n + 1)) = q; fin_cases q <;> simp
                · simp [he]
              · rw [Function.update_of_ne hu, Function.update_of_ne hu])) := by
        simp only [Pad_cc, ccLocalPadWord, evalCliffordTWord_append, evalCliffordTWord_pauliX,
          evalCliffordTWord, evalCliffordTGate, Matrix.mul_one]
        rw [cnotQubitGate_eq_permMat _ _ henc_ne, permMat_mul, permMat_mul]
        congr 1; ext x u
        dsimp only [Equiv.trans_apply, Equiv.coe_fn_mk, flipBitEquiv, cnotEquiv]
        by_cases hu : u = ccPad J q_b q_D (a_w + q_M + 1) (n + 1)
        · subst hu; simp only [Function.update_of_ne henc_ne.symm, Function.update_self, ↓reduceIte]
          generalize he : x (ccEnCC J q_b q_D (a_w + q_M + 1) (n + 1)) = e
          generalize hp : x (ccPad J q_b q_D (a_w + q_M + 1) (n + 1)) = p
          fin_cases e <;> fin_cases p <;> simp
        · by_cases he : u = ccEnCC J q_b q_D (a_w + q_M + 1) (n + 1)
          · subst he; simp only [Function.update_self, Function.update_of_ne henc_ne, henc_ne, ↓reduceIte]
            generalize hv : x (ccEnCC J q_b q_D (a_w + q_M + 1) (n + 1)) = v; fin_cases v <;> simp
          · simp [Function.update_of_ne he, hu]
      have hpad_ctrl : evalCliffordTWord (ccCtrlPadWord (J := J) (q_b := q_b) (q_D := q_D)
          (a := a_w + q_M + 1) (n := n + 1) ctrl embCC hctrl_cc) =
          permMat (Equiv.mk
            (fun x : QubitVec N => Function.update x (embCC (ccPad J q_b q_D (a_w + q_M + 1) (n + 1)))
              (if x ctrl = 1 ∧ x (embCC (ccEnCC J q_b q_D (a_w + q_M + 1) (n + 1))) = 0 then
                1 - x (embCC (ccPad J q_b q_D (a_w + q_M + 1) (n + 1)))
              else x (embCC (ccPad J q_b q_D (a_w + q_M + 1) (n + 1)))))
            (fun x : QubitVec N => Function.update x (embCC (ccPad J q_b q_D (a_w + q_M + 1) (n + 1)))
              (if x ctrl = 1 ∧ x (embCC (ccEnCC J q_b q_D (a_w + q_M + 1) (n + 1))) = 0 then
                1 - x (embCC (ccPad J q_b q_D (a_w + q_M + 1) (n + 1)))
              else x (embCC (ccPad J q_b q_D (a_w + q_M + 1) (n + 1)))))
            (fun x => by
              funext u; dsimp only
              by_cases hu : u = embCC (ccPad J q_b q_D (a_w + q_M + 1) (n + 1))
              · subst hu
                simp only [Function.update_self, Function.update_of_ne (hctrl_cc _),
                  Function.update_of_ne (embCC.injective.ne henc_ne)]
                by_cases hcond : x ctrl = 1 ∧ x (embCC (ccEnCC J q_b q_D (a_w + q_M + 1) (n + 1))) = 0
                · simp only [hcond]; generalize hp : x (embCC (ccPad J q_b q_D (a_w + q_M + 1) (n + 1))) = p
                  fin_cases p <;> simp
                · simp [hcond]
              · rw [Function.update_of_ne hu, Function.update_of_ne hu])
            (fun x => by
              funext u; dsimp only
              by_cases hu : u = embCC (ccPad J q_b q_D (a_w + q_M + 1) (n + 1))
              · subst hu
                simp only [Function.update_self, Function.update_of_ne (hctrl_cc _),
                  Function.update_of_ne (embCC.injective.ne henc_ne)]
                by_cases hcond : x ctrl = 1 ∧ x (embCC (ccEnCC J q_b q_D (a_w + q_M + 1) (n + 1))) = 0
                · simp only [hcond]; generalize hp : x (embCC (ccPad J q_b q_D (a_w + q_M + 1) (n + 1))) = p
                  fin_cases p <;> simp
                · simp [hcond]
              · rw [Function.update_of_ne hu, Function.update_of_ne hu])) := by
        simp only [ccCtrlPadWord, evalCliffordTWord_append, evalCliffordTWord_pauliX, evalCliffordTWord_toffoli]
        rw [permMat_mul, permMat_mul]
        congr 1; ext x u
        dsimp only [Equiv.trans_apply, Equiv.coe_fn_mk, flipBitEquiv, toffoliEquiv]
        by_cases hu : u = embCC (ccPad J q_b q_D (a_w + q_M + 1) (n + 1))
        · subst hu
          simp only [Function.update_of_ne (embCC.injective.ne henc_ne.symm), Function.update_self,
            Function.update_of_ne (hctrl_cc _), ↓reduceIte]
          generalize hc : x ctrl = c
          generalize he : x (embCC (ccEnCC J q_b q_D (a_w + q_M + 1) (n + 1))) = e
          generalize hp : x (embCC (ccPad J q_b q_D (a_w + q_M + 1) (n + 1))) = p
          fin_cases c <;> fin_cases e <;> fin_cases p <;> simp
        · by_cases he : u = embCC (ccEnCC J q_b q_D (a_w + q_M + 1) (n + 1))
          · subst he
            simp only [Function.update_self, Function.update_of_ne (embCC.injective.ne henc_ne),
              embCC.injective.ne henc_ne, ↓reduceIte]
            generalize hv : x (embCC (ccEnCC J q_b q_D (a_w + q_M + 1) (n + 1))) = v; fin_cases v <;> simp
          · simp [Function.update_of_ne he, hu]
      rw [hpad_ctrl, hpad_local]
      ext y x; unfold permMat ctrlEmbeddedMat; unfold liftSubsetMat; dsimp only
      change (if y = Function.update x (embCC (ccPad J q_b q_D (a_w + q_M + 1) (n + 1)))
          (if x ctrl = 1 ∧ x (embCC (ccEnCC J q_b q_D (a_w + q_M + 1) (n + 1))) = 0 then
            1 - x (embCC (ccPad J q_b q_D (a_w + q_M + 1) (n + 1)))
          else x (embCC (ccPad J q_b q_D (a_w + q_M + 1) (n + 1)))) then 1 else 0) =
        if y ctrl = 1 ∧ x ctrl = 1 then
          if ∀ j, j ∉ Set.range embCC → y j = x j then
            if (fun i => y (embCC i)) = Function.update (fun i => x (embCC i)) (ccPad J q_b q_D (a_w + q_M + 1) (n + 1))
              (if x (embCC (ccEnCC J q_b q_D (a_w + q_M + 1) (n + 1))) = 0 then
                1 - x (embCC (ccPad J q_b q_D (a_w + q_M + 1) (n + 1)))
              else x (embCC (ccPad J q_b q_D (a_w + q_M + 1) (n + 1)))) then 1 else 0
          else 0
        else if y = x then 1 else 0
      by_cases h1 : y ctrl = 1 ∧ x ctrl = 1
      · rw [ite_eq_left h1]
        have hiff : y = Function.update x (embCC (ccPad J q_b q_D (a_w + q_M + 1) (n + 1)))
            (if x ctrl = 1 ∧ x (embCC (ccEnCC J q_b q_D (a_w + q_M + 1) (n + 1))) = 0 then
              1 - x (embCC (ccPad J q_b q_D (a_w + q_M + 1) (n + 1)))
            else x (embCC (ccPad J q_b q_D (a_w + q_M + 1) (n + 1)))) ↔
            ((∀ j, j ∉ Set.range embCC → y j = x j) ∧
             (fun i => y (embCC i)) = Function.update (fun i => x (embCC i)) (ccPad J q_b q_D (a_w + q_M + 1) (n + 1))
               (if x (embCC (ccEnCC J q_b q_D (a_w + q_M + 1) (n + 1))) = 0 then
                 1 - x (embCC (ccPad J q_b q_D (a_w + q_M + 1) (n + 1)))
               else x (embCC (ccPad J q_b q_D (a_w + q_M + 1) (n + 1))))) := by
          constructor
          · intro hy; subst hy
            refine ⟨fun j hj => Function.update_of_ne (fun h => hj ⟨ccPad J q_b q_D (a_w + q_M + 1) (n + 1), h.symm⟩) _ _,
              funext fun i => ?_⟩
            by_cases hi : i = ccPad J q_b q_D (a_w + q_M + 1) (n + 1)
            · subst hi; simp [h1.2]
            · rw [Function.update_of_ne (embCC.injective.ne hi), Function.update_of_ne hi]
          · rintro ⟨ho, hin⟩; funext u
            by_cases hu : u ∈ Set.range embCC
            · obtain ⟨i, rfl⟩ := hu; have hi := congrFun hin i
              by_cases hip : i = ccPad J q_b q_D (a_w + q_M + 1) (n + 1)
              · subst hip; simpa [h1.2] using hi
              · rw [Function.update_of_ne (embCC.injective.ne hip)]; simpa [hip] using hi
            · rw [Function.update_of_ne (fun h => hu ⟨ccPad J q_b q_D (a_w + q_M + 1) (n + 1), h.symm⟩)]; exact ho u hu
        by_cases hy : y = Function.update x (embCC (ccPad J q_b q_D (a_w + q_M + 1) (n + 1)))
            (if x ctrl = 1 ∧ x (embCC (ccEnCC J q_b q_D (a_w + q_M + 1) (n + 1))) = 0 then
              1 - x (embCC (ccPad J q_b q_D (a_w + q_M + 1) (n + 1)))
            else x (embCC (ccPad J q_b q_D (a_w + q_M + 1) (n + 1))))
        · have h2 := hiff.mp hy
          rw [ite_eq_left hy, ite_eq_left h2.1, ite_eq_left h2.2]
        · rw [ite_eq_right hy]
          by_cases ho : ∀ j, j ∉ Set.range embCC → y j = x j
          · rw [ite_eq_left ho, ite_eq_right (fun hin => hy (hiff.mpr ⟨ho, hin⟩))]
          · rw [ite_eq_right ho]
      · rw [ite_eq_right h1]
        by_cases hx1 : x ctrl = 1
        · have hy0 : y ctrl ≠ 1 := fun hy1 => h1 ⟨hy1, hx1⟩
          have hne1 : y ≠ x := fun h => hy0 (h ▸ hx1)
          have hne2 : y ≠ Function.update x (embCC (ccPad J q_b q_D (a_w + q_M + 1) (n + 1)))
              (if x ctrl = 1 ∧ x (embCC (ccEnCC J q_b q_D (a_w + q_M + 1) (n + 1))) = 0 then
                1 - x (embCC (ccPad J q_b q_D (a_w + q_M + 1) (n + 1)))
              else x (embCC (ccPad J q_b q_D (a_w + q_M + 1) (n + 1)))) := by
            intro h; apply hy0
            have := congrFun h ctrl; rw [Function.update_of_ne (hctrl_cc _), hx1] at this; exact this
          simp [hne1, hne2]
        · simp [hx1]
    have hprep_eval : evalCliffordTWord (WUP.GeneralTomography.embedCliffordTWord embCC (ccPrepWord (a := a_w + q_M + 1) g)) =
        liftSubsetMat emb P := by
      rw [WUP.GeneralTomography.evalCliffordTWord_embed]; exact hlift_trans _ _ _
    have hprep_adj : evalCliffordTWord (WUP.GeneralTomography.adjointCliffordTWord (WUP.GeneralTomography.embedCliffordTWord embCC (ccPrepWord (a := a_w + q_M + 1) g))) =
        liftSubsetMat emb Pᴴ := by
      rw [WUP.GeneralTomography.evalCliffordTWord_adjoint, hprep_eval, liftSubsetMat_conjTranspose]
    have hw_eval : Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w_idx - ctrlEmbeddedMat ctrl emb U_idx =
        (liftSubsetMat emb Pᴴ * ctrlEmbeddedMat ctrl emb Pad) *
          (Complex.exp (Complex.I * (φ : ℂ)) •
            evalCliffordTWord (ctrl1CliffordTWord fsk p_g ctrl ((sweepInIdxEmb g).trans emb)
              (fun r => hctrl (sweepInIdxEmb g r)) (singleSweepFlagCircuitWord G_circ gap Q)) -
            ctrlEmbeddedMat ctrl emb Sel) *
          liftSubsetMat emb P := by
      have hconj := sweep_conj_ctrlEmbeddedMat ctrl emb hctrl P (Pad * Sel) hP_u
      dsimp only [w_idx, idxSweepCommonClockGroupEncWord, U_idx, phaseSweepTarget]
      rw [evalCliffordTWord_append, evalCliffordTWord_append, evalCliffordTWord_append,
        hprep_adj, hpad_eval, hprep_eval, ← hconj, ctrlEmbeddedMat_mul ctrl emb hctrl]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    rw [hw_eval]
    have hL_u : liftSubsetMat emb Pᴴ * ctrlEmbeddedMat ctrl emb Pad ∈ Matrix.unitaryGroup (QubitVec N) ℂ :=
      Submonoid.mul_mem _ (liftSubsetMat_mem_unitary emb hPH_u) (ctrlEmbeddedMat_mem_unitary ctrl emb hctrl hPad_u)
    have hR_u : liftSubsetMat emb P ∈ Matrix.unitaryGroup (QubitVec N) ℂ := liftSubsetMat_mem_unitary emb hP_u
    set M_mid := Complex.exp (Complex.I * (φ : ℂ)) •
        evalCliffordTWord (ctrl1CliffordTWord fsk p_g ctrl ((sweepInIdxEmb g).trans emb)
          (fun r => hctrl (sweepInIdxEmb g r)) (singleSweepFlagCircuitWord G_circ gap Q)) -
        ctrlEmbeddedMat ctrl emb Sel
    calc ‖(liftSubsetMat emb Pᴴ * ctrlEmbeddedMat ctrl emb Pad) * M_mid * liftSubsetMat emb P‖
        ≤ ‖(liftSubsetMat emb Pᴴ * ctrlEmbeddedMat ctrl emb Pad) * M_mid‖ * ‖liftSubsetMat emb P‖ :=
          Matrix.l2_opNorm_mul _ _
      _ ≤ (‖liftSubsetMat emb Pᴴ * ctrlEmbeddedMat ctrl emb Pad‖ * ‖M_mid‖) * 1 :=
          mul_le_mul (Matrix.l2_opNorm_mul _ _) (unitary_l2_opNorm_le_one hR_u) (norm_nonneg _) (by positivity)
      _ ≤ (1 * ‖M_mid‖) * 1 := by
          have := mul_le_mul_of_nonneg_right (unitary_l2_opNorm_le_one hL_u) (norm_nonneg M_mid)
          linarith
      _ = ‖M_mid‖ := by ring
      _ ≤ (len : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ)) := by
        unfold len
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        exact hφ
  exact ⟨hlen, hU_idx_u, herr, sweep_idx_zeroBlock g U G_mat hG_u gap Q hact⟩

end
end WUP.ADAPTGradients
