import WUP.GeneralTomography.StructuralGateSource

namespace WUP.GeneralTomography
open WUP.Foundations WUP.BlockEncoding SynthesisWork
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

/-- The executable data passed to the finite synthesizer. The arity including
the two control wires selects the required input precision. -/
inductive GateResponse (d : ℕ)
  | one (i : Fin d) (data : DyadicMat 1)
  | two (i j : Fin d) (hne : i ≠ j) (data : DyadicMat 2)

def GateRecipe.read {d : ℕ} (P : GateMachine) (p : ℕ) : GateRecipe d → GateResponse d
  | .one i code => .one i (P.entries 1 code (finiteEntryBits 3 p))
  | .two i j h code => .two i j h (P.entries 2 code (finiteEntryBits 4 p))

def GateResponse.word {d N : ℕ} (p : ℕ)
    (c1 c2 : Fin N) (emb : Fin d ↪ Fin N)
    (hc12 : c1 ≠ c2) (hc1 : ∀ r, c1 ≠ emb r) (hc2 : ∀ r, c2 ≠ emb r) :
    GateResponse d → List (CliffordTGate N)
  | .one i data =>
      let b := unconditionalFiniteSynthSpec.entryBits 3 p
      embedCliffordTWord (tripleEmb c1 c2 (emb i) hc12 (hc1 i) (hc2 i))
        (unconditionalFiniteSynthSpec.synth 3 p (ctrl1DyadicMat b (ctrl1DyadicMat b data)))
  | .two i j hne data =>
      let b := unconditionalFiniteSynthSpec.entryBits 4 p
      embedCliffordTWord
        (quadEmb c1 c2 (emb i) (emb j) hc12 (hc1 i) (hc1 j) (hc2 i) (hc2 j) (emb.injective.ne hne))
        (unconditionalFiniteSynthSpec.synth 4 p (ctrl1DyadicMat b (ctrl1DyadicMat b data)))

def GateResponse.steps {d : ℕ} (p : ℕ) : GateResponse d → ℕ
  | .one _ data =>
      let b := unconditionalFiniteSynthSpec.entryBits 3 p
      unconditionalFiniteSynthSpec.synthSteps 3 p (ctrl1DyadicMat b (ctrl1DyadicMat b data))
  | .two _ _ _ data =>
      let b := unconditionalFiniteSynthSpec.entryBits 4 p
      unconditionalFiniteSynthSpec.synthSteps 4 p (ctrl1DyadicMat b (ctrl1DyadicMat b data))

lemma GateRecipe.Supplies.compile {d N L : ℕ} {P : GateMachine} {r : GateRecipe d}
    {g : LocalGate d} (h : r.Supplies P L g) (p : ℕ)
    (c1 c2 : Fin N) (emb : Fin d ↪ Fin N)
    (hc12 : c1 ≠ c2) (hc1 : ∀ r, c1 ≠ emb r) (hc2 : ∀ r, c2 ≠ emb r) :
    (r.read P p).word p c1 c2 emb hc12 hc1 hc2 =
      compiledCtrl2LocalGateWord unconditionalFiniteSynthSpec p c1 c2 emb hc12 hc1 hc2 g ∧
    (r.read P p).steps p = compiledCtrl2LocalGateSteps unconditionalFiniteSynthSpec p g := by
  cases h <;> exact ⟨rfl,rfl⟩

structure ResponseCircuit (a n S : ℕ) where
  gates : List (GateResponse (a+n))

def SourceCircuit.read {a n S : ℕ} (P : GateMachine) (p : ℕ) (c : SourceCircuit a n S) :
    ResponseCircuit a n S := ⟨c.gates.map (GateRecipe.read P p)⟩

def responseCtrlWord {a n S N : ℕ} (p_g : ℕ)
    (c1 c2 : Fin N) (emb : Fin (a + n) ↪ Fin N)
    (hc12 : c1 ≠ c2) (hc1 : ∀ r, c1 ≠ emb r) (hc2 : ∀ r, c2 ≠ emb r)
    (C : ResponseCircuit a n S) : List (CliffordTGate N) :=
  C.gates.flatMap (GateResponse.word p_g c1 c2 emb hc12 hc1 hc2)

def responseCtrlSteps {a n S : ℕ} (p_g : ℕ)
    (C : ResponseCircuit a n S) : ℕ :=
  (C.gates.map (GateResponse.steps p_g)).sum

def responseSelectWord {M a n S d_full N : ℕ} (p_g : ℕ)
    (q_M : ℕ) (hqM : M ≤ 2 ^ q_M)
    (en : Fin N) (emb_full : Fin d_full ↪ Fin N) (hen : ∀ r, en ≠ emb_full r)
    (addr anc : Fin q_M → Fin d_full) (flag : Fin d_full) (emb_obs : Fin (a + n) ↪ Fin d_full)
    (hdisj_aa : ∀ r s, addr r ≠ anc s) (hanc_inj : Function.Injective anc)
    (hf_anc : ∀ s, flag ≠ anc s) (hf_emb : ∀ r, flag ≠ emb_obs r)
    (C : Fin M → ResponseCircuit a n S) : List (CliffordTGate N) :=
  let _ := hqM
  (List.finRange M).flatMap fun i =>
    let w_m := embedCliffordTWord emb_full
      (mcxPatternWord q_M addr anc flag hdisj_aa hanc_inj hf_anc (natToQubitVec q_M i.val))
    adjointCliffordTWord w_m ++
      responseCtrlWord p_g en (emb_full flag) (emb_obs.trans emb_full)
        (hen flag) (fun r => hen (emb_obs r)) (fun r => emb_full.injective.ne (hf_emb r)) (C i) ++
      w_m

def responseSelectSteps {M a n S : ℕ} (p_g : ℕ)
    (C : Fin M → ResponseCircuit a n S) : ℕ :=
  ((List.finRange M).map fun i => responseCtrlSteps p_g (C i)).sum

private lemma idxSel_disj_addr (q_M J q_b q_D a n : ℕ) :
    ∀ r s, idxAddrEmb q_M J q_b q_D a n r ≠ idxSelAncEmb q_M J q_b q_D a n s := fun r s h => by
  have hv := congrArg Fin.val h; simp only [offsetEmb_apply, idxAncWidth, ccAncWidth] at hv
  have := s.isLt; omega

private lemma idxSelFlag_ne_selAnc (q_M J q_b q_D a n : ℕ) :
    ∀ s, idxSelFlag q_M J q_b q_D a n ≠ idxSelAncEmb q_M J q_b q_D a n s := fun s h => by
  have hv := congrArg Fin.val h; simp only [offsetEmb_apply] at hv; have := s.isLt; omega


private lemma idxSelFlag_ne_obs {q_M J q_b q_D a n : ℕ} (g : Fin J) :
    ∀ r, idxSelFlag q_M J q_b q_D a n ≠ idxObsEmb (q_M := q_M) (q_b := q_b) (q_D := q_D) (a := a) (n := n) g r :=
  fun r h => by
    have hv := congrArg Fin.val h
    rw [idxObsEmb_val] at hv
    dsimp only at hv
    split_ifs at hv with hr
    · omega
    · rw [idxCCEmb_val] at hv
      have hge : ¬ (ccGroupSlots (J := J) (q_b := q_b) (q_D := q_D) (a := a + q_M + 1) (n := n) g 0
          ⟨r.val - a, by have := r.isLt; omega⟩).val < idxAncWidth q_M q_b q_D a := by
        simp only [ccGroupSlots, offsetEmb_apply, idxAncWidth]; omega
      rw [ite_eq_right hge] at hv
      simp only [ccGroupSlots, offsetEmb_apply, ccAncWidth] at hv; omega


def responseGroup {M a n S N J q_b q_D : ℕ}
    (p_g : ℕ) (q_M : ℕ) (hqM : M ≤ 2 ^ q_M)
    (ctrl : Fin N) (emb : Fin (idxLocalTotal q_M J q_b q_D a n) ↪ Fin N)
    (hctrl : ∀ r, ctrl ≠ emb r) (g : Fin J)
    (C : Fin M → ResponseCircuit a n S) : List (CliffordTGate N) :=
  let embCC := (idxCCEmb q_M J q_b q_D a n).trans emb
  let w_prep := embedCliffordTWord embCC (ccPrepWord (a := a + q_M + 1) g)
  let w_pad := ccCtrlPadWord (J := J) (q_b := q_b) (q_D := q_D) (a := a + q_M + 1) (n := n)
    ctrl embCC (fun r => hctrl (idxCCEmb q_M J q_b q_D a n r))
  let w_sel := responseSelectWord p_g q_M hqM ctrl emb hctrl
    (idxAddrEmb q_M J q_b q_D a n) (idxSelAncEmb q_M J q_b q_D a n) (idxSelFlag q_M J q_b q_D a n)
    (idxObsEmb g) (idxSel_disj_addr q_M J q_b q_D a n) (idxSelAncEmb q_M J q_b q_D a n).injective
    (idxSelFlag_ne_selAnc q_M J q_b q_D a n) (idxSelFlag_ne_obs g) C
  adjointCliffordTWord w_prep ++ (w_pad ++ w_sel) ++ w_prep

def responseSampler {M J q_b m_tay q_D a n S : ℕ}
    (p_g q_M : ℕ) (hqM : M ≤ 2 ^ q_M) (m_win c_win r_g : ℕ)
    (C : Fin M → ResponseCircuit a n S) :
    List (CliffordTGate (h1IdxTotal q_M J q_b m_tay q_D a n)) :=
  embedCliffordTWord (h1IdxJRegEmb q_M J q_b m_tay q_D a n) (finiteInv p_g q_D) ++
  (List.finRange J).reverse.flatMap (fun g =>
    finiteSim p_g (2 ^ q_D) J r_g
      (responseGroup p_g q_M hqM
        (h6En (h7QLen m_tay) m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n))
        (h6ShDataEmb (h7QLen m_tay) m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n))
        (offsetEmb_ne_wire _ _ (Or.inr (by unfold idxLocalTotal; omega))) g C)) ++
  finitePrep p_g
    (h1IdxJRegEmb q_M J q_b m_tay q_D a n)
    (h1IdxPrepAncEmb q_M J q_b m_tay q_D a n)
    (h1IdxPrepFlag q_M J q_b m_tay q_D a n)
    (h1IdxJRegEmb q_M J q_b m_tay q_D a n).injective
    (h1IdxPrepAncEmb q_M J q_b m_tay q_D a n).injective
    (h1IdxJReg_disj_prepAnc q_M J q_b m_tay q_D a n)
    (h1IdxPrepFlag_ne_jReg q_M J q_b m_tay q_D a n)
    (h1IdxPrepFlag_ne_prepAnc q_M J q_b m_tay q_D a n)
    (fejerPrepWeight m_win c_win q_D)


variable {a n S M L : ℕ} {P : GateMachine}

lemma SourceCircuit.Supplies.word {N : ℕ} {c : SourceCircuit a n S}
    {C : LocalGateCircuitDesc a n S} (h : c.Supplies P L C) (p : ℕ)
    (c1 c2 : Fin N) (emb : Fin (a+n) ↪ Fin N)
    (hc12 : c1 ≠ c2) (hc1 : ∀ r, c1 ≠ emb r) (hc2 : ∀ r, c2 ≠ emb r) :
    responseCtrlWord p c1 c2 emb hc12 hc1 hc2 (c.read P p) =
      compiledCtrl2CircuitWord unconditionalFiniteSynthSpec p c1 c2 emb hc12 hc1 hc2 C := by
  unfold SourceCircuit.Supplies at h
  simp only [SourceCircuit.read, responseCtrlWord, compiledCtrl2CircuitWord]
  generalize c.gates = xs, C.gates = ys at h ⊢
  induction h with
  | nil => rfl
  | cons h _ ih =>
    simp only [List.map_cons,List.flatMap_cons,(h.compile p c1 c2 emb hc12 hc1 hc2).1,ih]

lemma SourceCircuit.Supplies.steps {c : SourceCircuit a n S}
    {C : LocalGateCircuitDesc a n S} (h : c.Supplies P L C) (p : ℕ) :
    responseCtrlSteps p (c.read P p) =
      compiledCtrl2CircuitSteps unconditionalFiniteSynthSpec p C := by
  unfold SourceCircuit.Supplies at h
  simp only [SourceCircuit.read, responseCtrlSteps, compiledCtrl2CircuitSteps]
  generalize c.gates = xs, C.gates = ys at h ⊢
  induction h with
  | nil => rfl
  | cons h _ ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    cases h <;> rfl


theorem SourceCircuit.sampler_eq {J q_b m_tay q_D : ℕ}
    {c : Fin M → SourceCircuit a n S} {C : Fin M → LocalGateCircuitDesc a n S}
    (h : ∀ i, (c i).Supplies P L (C i))
    (p q_M : ℕ) (hqM : M ≤ 2^q_M) (m_win c_win r_g : ℕ) :
    responseSampler (J:=J) (q_b:=q_b) (m_tay:=m_tay) (q_D:=q_D)
        p q_M hqM m_win c_win r_g (fun i => (c i).read P p) =
      finiteIndexedSampler (J:=J) (q_b:=q_b) (m_tay:=m_tay) (q_D:=q_D)
        p q_M hqM m_win c_win r_g C ∧
    responseSelectSteps p (fun i => (c i).read P p) =
      ctrlSelectCircuitSteps unconditionalFiniteSynthSpec p C := by
  constructor
  · have hw {N : ℕ} (i : Fin M) (u v : Fin N) (e : Fin (a+n) ↪ Fin N)
        (huv : u ≠ v) (hu : ∀ r, u ≠ e r) (hv : ∀ r, v ≠ e r) :=
      (h i).word p u v e huv hu hv
    simp only [responseSampler,finiteIndexedSampler,responseGroup,idxCommonClockGroupEncWord,
      responseSelectWord,ctrlSelectCircuitWord]
    refine congrArg₂ List.append (congrArg₂ List.append rfl ?_) rfl
    refine congrArg₂ List.flatMap ?_ rfl
    funext g
    refine congrArg (finiteSim p (2^q_D) J r_g) ?_
    refine congrArg₂ List.append (congrArg₂ List.append rfl (congrArg₂ List.append rfl ?_)) rfl
    refine congrArg₂ List.flatMap ?_ rfl
    funext i
    refine congrArg₂ List.append (congrArg₂ List.append rfl ?_) rfl
    exact hw i _ _ _ _ _ _
  · simp only [responseSelectSteps,ctrlSelectCircuitSteps,fun i => (h i).steps]

end
end WUP.GeneralTomography
