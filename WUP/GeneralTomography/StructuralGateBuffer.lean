import WUP.Foundations.StructuralCostModel

/-! A reusable, dynamically decoded Clifford+T buffer. Loading a supplied
finite gate list and reading the buffer on each shot are separately priced.
Generation of the supplied list belongs to the caller. -/
namespace WUP.GeneralTomography.GateBuffer
open WUP.Foundations
open RealizedProtocol
set_option maxHeartbeats 1200000

variable {R M W q n B : ℕ} {Out : Type}

private def writes (base : ℕ) (w : List (CliffordTGate q)) (start : ℕ)
    (a v : Fin R) : SRamProg R M W :=
  SRamProg.seqList ((w.zipIdx start).map fun ⟨g,i⟩ =>
    SRamProg.seqList [
      .instr (.loadConst a (sramWrap W (base+i))),
      .instr (.loadConst v (encodeCliffordTGate W g)),
      .instr (.storeMem a v)])

private lemma seq_cons (p : SRamProg R M W) (ps : List (SRamProg R M W))
    (cs : ℕ → Bool) (st : SRamState R M W) :
    (execSRam (SRamProg.seqList (p::ps)) cs st).1 =
    (execSRam (SRamProg.seqList ps) cs (execSRam p cs st).1).1 := by
  cases ps <;> rfl

private lemma writes_spec (base : ℕ) (w : List (CliffordTGate q)) (start : ℕ)
    (a v : Fin R) (hav : a ≠ v) (cs : ℕ → Bool) (st : SRamState R M W)
    (hmem : base+start+w.length ≤ M) (haddr : base+start+w.length ≤ 2^W) :
    let s := (execSRam (writes base w start a v) cs st).1
    (∀ i : ℕ, ∀ hi : i < w.length,
      s.mem ⟨base+start+i,by omega⟩ = encodeCliffordTGate W w[i]) ∧
    (∀ j : Fin M, j.val < base+start ∨ base+start+w.length ≤ j.val → s.mem j = st.mem j) ∧
    (∀ r, r ≠ a → r ≠ v → s.regs r = st.regs r) ∧ s.coinIdx = st.coinIdx := by
  induction w generalizing start st with
  | nil => exact ⟨fun _ hi => by simp at hi, fun _ _ => rfl, fun _ _ _ => rfl, rfl⟩
  | cons g w ih =>
    simp only [List.length_cons] at hmem haddr
    have hM : 0 < M := by omega
    have hm : base+start < M := by omega
    have ha : base+start < 2^W := by omega
    let t := ((st.setReg a (sramWrap W (base+start))).setReg v (encodeCliffordTGate W g)).setMem
      ⟨base+start,hm⟩ (encodeCliffordTGate W g)
    have he : (execSRam (writes base (g::w) start a v) cs st).1 =
        (execSRam (writes base w (start+1) a v) cs t).1 := by
      simp only [writes, List.zipIdx_cons, List.map_cons, seq_cons]
      simp only [SRamProg.seqList, execSRam_instr, execSRamInstr, SRamState.setReg,
        Function.update_self, Function.update_of_ne hav, sramWrap_val_of_lt ha,
        SRamState.writeMemNat, dite_eq_left hM, Nat.mod_eq_of_lt hm]
      rfl
    have hp (j : Fin M) (hj : j.val ≠ base+start) : t.mem j = st.mem j := by
      exact Function.update_of_ne (show j ≠ ⟨base+start,hm⟩ by
        intro e; exact hj (congrArg Fin.val e)) _ _
    obtain ⟨h₁,h₂,h₃,h₄⟩ := ih (start+1) t (by omega) (by omega)
    dsimp only
    rw [he]
    refine ⟨?_,?_,?_,h₄⟩
    · intro i hi
      cases i with
      | zero =>
        rw [h₂ _ (Or.inl (by dsimp; omega))]
        simp [t,SRamState.setMem]
      | succ i =>
        rw [List.getElem_cons_succ]
        have hshift := h₁ i (by simpa using hi)
        simpa only [Nat.add_assoc,Nat.add_comm 1 i] using hshift
    · intro j hj
      simp only [List.length_cons] at hj
      rw [h₂ _ (by omega),hp j (by omega)]
    · intro r h₁ h₂
      rw [h₃ r h₁ h₂]
      simp [t,SRamState.setReg,SRamState.setMem,h₁,h₂]

def Loaded (st : SRamState R M W) (base : ℕ) (l : Fin R) (w : List (CliffordTGate q)) :=
  (st.regs l).val = w.length ∧ readGateBuf st base w.length q = w

theorem emit_spec (base : ℕ) (w : List (CliffordTGate q)) (a v l : Fin R) (hav : a ≠ v)
    (cs : ℕ → Bool) (st : SRamState R M W)
    (hmem : base+w.length ≤ M) (haddr : base+w.length ≤ 2^W)
    (hlen : w.length < 2^W) (hW : 2 ≤ W) (hq : q ≤ 2^sramGateWireBits W) :
    let s := (execSRam (sramEmitStaticCircuit base w a v l) cs st).1
    Loaded s base l w ∧
    (∀ j : Fin M, j.val < base ∨ base+w.length ≤ j.val → s.mem j = st.mem j) ∧
    (∀ r, r ≠ a → r ≠ v → r ≠ l → s.regs r = st.regs r) ∧ s.coinIdx = st.coinIdx := by
  obtain ⟨hw,hf,hr,hc⟩ := writes_spec base w 0 a v hav cs st hmem haddr
  let t := (execSRam (writes base w 0 a v) cs st).1
  let s := t.setReg l (sramWrap W w.length)
  change Loaded s base l w ∧ _ ∧ _ ∧ _
  refine ⟨⟨?_,?_⟩,hf,?_,hc⟩
  · simp [s,SRamState.setReg,Nat.mod_eq_of_lt hlen]
  · have hread (i : ℕ) (hi : i < w.length) :
        decodeCliffordTGate W q (s.readMemNat (base+i)) = some w[i] := by
      have hm : base+i < M := by omega
      simp only [SRamState.readMemNat,dite_eq_left (by omega : 0 < M),Nat.mod_eq_of_lt hm]
      change decodeCliffordTGate W q (t.mem _) = _
      exact (congrArg (decodeCliffordTGate W q) (hw i hi)).trans
        (decodeCliffordTGate_encodeCliffordTGate hW hq _)
    have hpartial (k : ℕ) (hk : k ≤ w.length) : readGateBuf s base k q = w.take k := by
      induction k with
      | zero => simp [readGateBuf]
      | succ k ih =>
        unfold readGateBuf at *
        rw [List.range_succ,List.filterMap_append,ih (by omega),
          List.take_succ_eq_append_getElem (by omega)]
        simp [hread k (by omega)]
    simpa using hpartial w.length le_rfl
  · intro r ha hv hl
    change s.regs r = st.regs r
    simp only [s,SRamState.setReg,Function.update_of_ne hl]
    exact hr r ha hv

lemma Loaded.write {st : SRamState R M W} {base out : ℕ} {l : Fin R}
    {w : List (CliffordTGate q)} (h : Loaded st base l w)
    (hmem : base+w.length ≤ M) (hout : out+q ≤ M)
    (hsep : base+w.length ≤ out ∨ out+q ≤ base) (y : QubitVec q) :
    Loaded (writeMeasBits out y st) base l w := by
  have hframe (m : ℕ) (hm : m ≤ q) :
      let t := Fin.foldl m (fun s (i : Fin m) =>
        s.writeMemNat (out+i.val) (sramWrap W (y ⟨i.val,by omega⟩).val)) st
      t.regs = st.regs ∧
      ∀ j : Fin M, base ≤ j.val → j.val < base+w.length → t.mem j = st.mem j := by
    induction m with
    | zero => exact ⟨rfl,fun _ _ _ => rfl⟩
    | succ m ih =>
      have hp := ih (by omega)
      dsimp only
      rw [Fin.foldl_succ_last]
      simp only [Fin.val_last,SRamState.writeMemNat,dite_eq_left (by omega : 0 < M),
        Nat.mod_eq_of_lt (by omega : out+m < M),SRamState.setMem] at hp ⊢
      refine ⟨hp.1,?_⟩
      intro j hlo hhi
      rw [Function.update_of_ne (show j ≠ ⟨out+m,by omega⟩ by
        intro e; have := congrArg Fin.val e; dsimp at this; omega)]
      exact hp.2 j hlo hhi
  have hs := hframe q le_rfl
  change (writeMeasBits out y st).regs = st.regs ∧ _ at hs
  refine ⟨by rw [hs.1,h.1],Eq.trans ?_ h.2⟩
  unfold readGateBuf
  apply List.filterMap_congr
  intro i hi
  have hi' := List.mem_range.mp hi
  have hm : base+i < M := by omega
  simp only [SRamState.readMemNat,dite_eq_left (by omega : 0 < M),Nat.mod_eq_of_lt hm]
  exact congrArg _ (hs.2 _ (by dsimp; omega) (by dsimp; omega))

theorem dynamic_eq (s : RealizedQuantumStep n B) (st : SRamState R M W)
    (base : ℕ) (l : Fin R) (cap out : ℕ) (hcap : s.circuit.length ≤ cap)
    (h : Loaded st base l s.circuit)
    (P : RealizedProtocol n B R M W)
    (k : SRamState R M W → CostedBatchProtocol (QubitVec n) Out B) :
    (qMeasureDynamic s.k s.hk s.q_anc base l cap out P).toCostedK st k =
      addRootBitOps (s.circuit.length * sramMemOpCost M W)
        ((qMeasureStatic s out P).toCostedK st k) := by
  cases s with
  | mk K hK A w =>
    dsimp only at hcap h ⊢
    let F := fun (m : ℕ) (v : List (CliffordTGate (K*n+A))) =>
      let step : RealizedQuantumStep n B := ⟨K,hK,A,v⟩
      CostedBatchProtocol.measure hK step.stepPOVM v.length 0
        ((m+(K*n+A))*sramMemOpCost M W) (K*n+A)
        (fun y => P.toCostedK (writeMeasBits out y st) k)
    have hm : min (st.regs l).val cap = w.length := by rw [h.1,min_eq_left hcap]
    have he : readGateBuf st base (min (st.regs l).val cap) (K*n+A) = w := by
      rw [hm,h.2]
    refine (congrArg₂ F hm he).trans ?_
    simp only [F,toCostedK,CostedBatchProtocol.measure,addRootBitOps,
      RealizedQuantumStep.stepLiveQubits,RealizedQuantumStep.stepGateCount,Nat.add_mul]

def staticLoop (s : RealizedQuantumStep n B) (out iters : ℕ)
    (P : RealizedProtocol n B R M W) :=
  seqLoop iters (qMeasureStatic s out .halt) P

def dynamicLoop (s : RealizedQuantumStep n B) (base : ℕ) (l : Fin R) (out iters : ℕ)
    (P : RealizedProtocol n B R M W) :=
  seqLoop iters (qMeasureDynamic s.k s.hk s.q_anc base l s.circuit.length out .halt) P

theorem dynamicLoop_eq (s : RealizedQuantumStep n B) (st : SRamState R M W)
    (base : ℕ) (l : Fin R) (out iters : ℕ)
    (h : Loaded st base l s.circuit)
    (hmem : base+s.circuit.length ≤ M) (hout : out+s.stepLiveQubits ≤ M)
    (hsep : base+s.circuit.length ≤ out ∨ out+s.stepLiveQubits ≤ base)
    (P : RealizedProtocol n B R M W)
    (k : SRamState R M W → CostedBatchProtocol (QubitVec n) Out B) :
    ((dynamicLoop s base l out iters P).toCostedK st k).toProtocol =
      ((staticLoop s out iters P).toCostedK st k).toProtocol := by
  let D : RealizedProtocol n B R M W :=
    qMeasureDynamic s.k s.hk s.q_anc base l s.circuit.length out .halt
  let S : RealizedProtocol n B R M W := qMeasureStatic s out .halt
  let done := fun u => P.toCostedK u k
  change (iterK D.toCostedK iters st done).toProtocol =
    (iterK S.toCostedK iters st done).toProtocol
  induction iters generalizing st with
  | zero => simp only [iterK]
  | succ i ih =>
    simp only [iterK]
    have single (k' : SRamState R M W → CostedBatchProtocol (QubitVec n) Out B) :
        (D.toCostedK st k').toProtocol = (S.toCostedK st k').toProtocol := by
      exact (congrArg CostedBatchProtocol.toProtocol
        (dynamic_eq s st base l s.circuit.length out le_rfl h .halt k')).trans
        (addRootBitOps_toProtocol _ _)
    rw [single]
    have body (k₁ k₂ : SRamState R M W → CostedBatchProtocol (QubitVec n) Out B)
        (hnext : ∀ y : QubitVec (s.k*n+s.q_anc),
          (k₁ (writeMeasBits out y st)).toProtocol = (k₂ (writeMeasBits out y st)).toProtocol) :
        (S.toCostedK st k₁).toProtocol = (S.toCostedK st k₂).toProtocol := by
      simp only [S,toCostedK,CostedBatchProtocol.measure,CostedBatchProtocol.toProtocol]
      exact congrArg (AdaptiveBatchProtocol.step _ _ _ _ _)
        (funext fun j => hnext ((Fintype.equivFin (QubitVec (s.k*n+s.q_anc))).symm j))
    apply body
    intro y
    exact ih _ (h.write hmem hout hsep y)

/-- Load once, then reuse the same gate buffer across all iterations.
An arbitrary continuation may overwrite the scratch region afterwards. -/
def loop (s : RealizedQuantumStep n B) (base : ℕ) (a v l : Fin R) (out iters : ℕ)
    (P : RealizedProtocol n B R M W) :=
  runSRam (sramEmitStaticCircuit base s.circuit a v l)
    (dynamicLoop s base l out iters P)

def loadedState (s : RealizedQuantumStep n B) (base : ℕ) (a v l : Fin R)
    (st : SRamState R M W) :=
  (execSRam (sramEmitStaticCircuit base s.circuit a v l) (fun _ => false) st).1

theorem loop_eq (s : RealizedQuantumStep n B) (st : SRamState R M W)
    (base : ℕ) (a v l : Fin R) (hav : a ≠ v) (out iters : ℕ)
    (hmem : base+s.circuit.length ≤ M) (haddr : base+s.circuit.length ≤ 2^W)
    (hlen : s.circuit.length < 2^W) (hW : 2 ≤ W)
    (hq : s.stepLiveQubits ≤ 2^sramGateWireBits W)
    (hout : out+s.stepLiveQubits ≤ M)
    (hsep : base+s.circuit.length ≤ out ∨ out+s.stepLiveQubits ≤ base)
    (P : RealizedProtocol n B R M W)
    (k : SRamState R M W → CostedBatchProtocol (QubitVec n) Out B) :
    ((loop s base a v l out iters P).toCostedK st k).toProtocol =
      ((staticLoop s out iters P).toCostedK (loadedState s base a v l st) k).toProtocol := by
  simp only [loop,toCostedK,ite_eq_left (sramEmitStaticCircuit_maxCoins ..),addRootBitOps_toProtocol]
  exact dynamicLoop_eq s _ base l out iters
    (emit_spec base s.circuit a v l hav _ st hmem haddr hlen hW hq).1 hmem hout hsep P k

def charge (M W G Q iters : ℕ) :=
  G*(2*sramAluCost W+sramMemOpCost M W)+sramAluCost W +
    iters*((G+Q)*sramMemOpCost M W)

theorem loop_cost (s : RealizedQuantumStep n B) (base : ℕ) (a v l : Fin R)
    (out iters : ℕ) (P : RealizedProtocol n B R M W) :
    let r := loop s base a v l out iters P
    r.worstCopies = iters*s.k + P.worstCopies ∧
    r.worstGates = iters*s.stepGateCount + P.worstGates ∧
    r.worstPeakQubits ≤ max s.stepLiveQubits P.worstPeakQubits ∧
    r.worstBitOps = charge M W s.stepGateCount s.stepLiveQubits iters + P.worstBitOps := by
  simp only [loop,dynamicLoop,worstCopies,worstGates,worstPeakQubits,worstBitOps,
    RealizedQuantumStep.stepGateCount,RealizedQuantumStep.stepLiveQubits,
    sramEmitStaticCircuit_worstBitOps,charge,max_zero, Nat.add_zero, Nat.add_assoc]
  split <;> simp

abbrev cells (G Q : ℕ) := G+Q+1
abbrev width (G Q : ℕ) := 2*(G+Q+1)+4

def cost (G Q iters : ℕ) : ℕ :=
  let M := cells G Q
  let W := width G Q
  G*(8*W+(M+W))+4*W + iters*((G+Q)*(M+W))

def compiled (s : RealizedQuantumStep n B) (G Q iters : ℕ) :
    RealizedProtocol n B 3 (cells G Q) (width G Q) :=
  loop s 0 0 1 2 G iters .halt

variable {G Q : ℕ}

theorem compiled_spec (s : RealizedQuantumStep n B) (hG : s.stepGateCount ≤ G)
    (hQ : s.stepLiveQubits ≤ Q) (iters : ℕ)
    (st : SRamState 3 (cells G Q) (width G Q)) :
    (compiled s G Q iters).toAdaptive st =
      (staticLoop s G iters .halt).toAdaptive (loadedState s 0 0 1 2 st) := by
  have hw : 2 ≤ width G Q := by unfold width; omega
  have ha : s.circuit.length < 2^width G Q :=
    lt_of_le_of_lt hG ((show G ≤ width G Q by unfold width; omega).trans_lt (Nat.lt_two_pow_self))
  have hq : Q ≤ 2^sramGateWireBits (width G Q) := by
    apply le_trans _ (Nat.lt_two_pow_self.le)
    unfold sramGateWireBits width
    omega
  unfold RealizedQuantumStep.stepGateCount at hG
  exact loop_eq s st 0 0 1 2 (by decide) G iters
    (by unfold cells; omega) (by omega) ha hw (hQ.trans hq) (by unfold cells; omega)
    (Or.inl (by omega)) .halt (fun t => .halt t 0 0)

theorem compiled_cost (s : RealizedQuantumStep n B) (hG : s.stepGateCount ≤ G)
    (hQ : s.stepLiveQubits ≤ Q) (iters : ℕ) :
    let r := compiled s G Q iters
    r.worstCopies = iters*s.k ∧ r.worstGates = iters*s.stepGateCount ∧
    r.worstPeakQubits ≤ s.stepLiveQubits ∧ r.worstBitOps ≤ cost G Q iters := by
  have h := loop_cost (M:=cells G Q) (W:=width G Q) (R:=3) s 0 0 1 2 G iters .halt
  simp only [worstCopies,worstGates,worstPeakQubits,worstBitOps, Nat.add_zero,max_zero] at h
  refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.le.trans ?_⟩
  have had : sramAddrWidth (cells G Q) ≤ cells G Q := by
    apply max_le (by unfold cells; omega)
    exact Nat.clog_le_of_le_pow (Nat.lt_two_pow_self.le)
  have hw : sramWordWidth (width G Q) = width G Q :=
    max_eq_right (by unfold width; omega)
  simp only [cost,charge,sramAluCost,sramMemOpCost,hw, ← Nat.mul_assoc 2 4]
  gcongr

end WUP.GeneralTomography.GateBuffer
namespace WUP.GeneralTomography.GateBuffer
open WUP.Foundations RealizedProtocol
variable {R M W n B q G Q : ℕ} {Out : Type}

/-- Observations outside the three scratch registers and the gate buffer. -/
def Frame (base len : ℕ) (a v l : Fin R) (s t : SRamState R M W) : Prop :=
  (∀ j : Fin M, j.val < base ∨ base+len ≤ j.val → s.mem j = t.mem j) ∧
  (∀ r, r ≠ a → r ≠ v → r ≠ l → s.regs r = t.regs r) ∧ s.coinIdx = t.coinIdx

lemma Frame.write {base len : ℕ} {a v l : Fin R} {s t : SRamState R M W}
    (h : Frame base len a v l s t) (out : ℕ) (y : QubitVec q) :
    Frame base len a v l (writeMeasBits out y s) (writeMeasBits out y t) := by
  let run := fun (m : ℕ) (hm : m ≤ q) (st : SRamState R M W) =>
    Fin.foldl m (fun z (i : Fin m) =>
      z.writeMemNat (out+i.val) (sramWrap W (y ⟨i.val,by omega⟩).val)) st
  have loop (m : ℕ) (hm : m ≤ q) :
      Frame base len a v l (run m hm s) (run m hm t) := by
    induction m with
    | zero => exact h
    | succ m ih =>
      have hp := ih (by omega)
      have he (st : SRamState R M W) : run (m+1) hm st =
          (run m (by omega) st).writeMemNat (out+m) (sramWrap W (y ⟨m,by omega⟩).val) := by
        unfold run; rw [Fin.foldl_succ_last]; rfl
      rw [he,he]
      by_cases hM : 0 < M
      · simp only [SRamState.writeMemNat,dite_eq_left hM,SRamState.setMem]
        refine ⟨?_,hp.2⟩
        intro j hj
        simp only [Function.update_apply]
        split
        · rfl
        · exact hp.1 j hj
      · simpa only [SRamState.writeMemNat,dite_eq_right hM] using hp
  exact loop q le_rfl

theorem staticLoop_frame (s : RealizedQuantumStep n B) (out iters : ℕ)
    {base len : ℕ} {a v l : Fin R} {u t : SRamState R M W}
    (h : Frame base len a v l u t)
    (k : SRamState R M W → CostedBatchProtocol (QubitVec n) Out B)
    (hk : ∀ u t, Frame base len a v l u t → (k u).toProtocol = (k t).toProtocol) :
    ((staticLoop s out iters .halt).toCostedK u k).toProtocol =
      ((staticLoop s out iters .halt).toCostedK t k).toProtocol := by
  simp only [staticLoop,toCostedK]
  induction iters generalizing u t with
  | zero => exact hk _ _ h
  | succ i ih =>
    simp only [iterK,CostedBatchProtocol.measure,CostedBatchProtocol.toProtocol]
    congr 1
    funext j
    exact ih (h.write out _)

theorem loop_law (s : RealizedQuantumStep n B) (st : SRamState R M W)
    (base : ℕ) (a v l : Fin R) (hav : a ≠ v) (out iters : ℕ)
    (hmem : base+s.circuit.length ≤ M) (haddr : base+s.circuit.length ≤ 2^W)
    (hlen : s.circuit.length < 2^W) (hW : 2 ≤ W)
    (hq : s.stepLiveQubits ≤ 2^sramGateWireBits W)
    (hout : out+s.stepLiveQubits ≤ M)
    (hsep : base+s.circuit.length ≤ out ∨ out+s.stepLiveQubits ≤ base)
    (k : SRamState R M W → CostedBatchProtocol (QubitVec n) Out B)
    (hk : ∀ u t, Frame base s.circuit.length a v l u t →
      (k u).toProtocol = (k t).toProtocol) :
    ((loop s base a v l out iters .halt).toCostedK st k).toProtocol =
      ((staticLoop s out iters .halt).toCostedK st k).toProtocol := by
  rw [loop_eq s st base a v l hav out iters hmem haddr hlen hW hq hout hsep]
  exact staticLoop_frame s out iters
    (emit_spec base s.circuit a v l hav (fun _ => false) st hmem haddr hlen hW hq).2 k hk

end WUP.GeneralTomography.GateBuffer


namespace WUP.GeneralTomography.GateBuffer
open WUP.Foundations RealizedProtocol
variable {n B G Q : ℕ} {Out : Type}

/-- A caller inspecting only the readout region observes exactly the original
static shot from the original input state. -/
theorem compiled_shot (s : RealizedQuantumStep n B) (hG : s.stepGateCount ≤ G)
    (hQ : s.stepLiveQubits ≤ Q)
    (st : SRamState 3 (cells G Q) (width G Q))
    (f : (Fin Q → Fin (2^width G Q)) → CostedBatchProtocol (QubitVec n) Out B) :
    let k := fun u : SRamState 3 (cells G Q) (width G Q) =>
      f (fun i => u.readMemNat (G+i.val))
    ((compiled s G Q 1).toCostedK st k).toProtocol =
      ((qMeasureStatic s G .halt).toCostedK st k).toProtocol := by
  intro k
  have hw : 2 ≤ width G Q := by unfold width; omega
  have ha : s.circuit.length < 2^width G Q :=
    lt_of_le_of_lt hG ((show G ≤ width G Q by unfold width; omega).trans_lt Nat.lt_two_pow_self)
  have hq : Q ≤ 2^sramGateWireBits (width G Q) := by
    apply le_trans _ Nat.lt_two_pow_self.le
    unfold sramGateWireBits width
    omega
  unfold RealizedQuantumStep.stepGateCount at hG
  have hk (u t : SRamState 3 (cells G Q) (width G Q))
      (h : Frame 0 s.circuit.length 0 1 2 u t) : (k u).toProtocol = (k t).toProtocol := by
    have he : (fun i : Fin Q => u.readMemNat (G+i.val)) =
        (fun i : Fin Q => t.readMemNat (G+i.val)) := by
      funext i
      have hi : G+i.val < cells G Q := by unfold cells; omega
      simp only [SRamState.readMemNat,dite_eq_left (by omega : 0 < cells G Q),
        Nat.mod_eq_of_lt hi]
      exact h.1 _ (Or.inr (by dsimp; omega))
    simp only [k,he]
  have h := loop_law s st 0 0 1 2 (by decide) G 1
    (by unfold cells; omega) (by omega) ha hw (hQ.trans hq) (by unfold cells; omega)
    (Or.inl (by omega)) k hk
  simpa only [compiled,staticLoop,toCostedK,iterK] using h

end WUP.GeneralTomography.GateBuffer






