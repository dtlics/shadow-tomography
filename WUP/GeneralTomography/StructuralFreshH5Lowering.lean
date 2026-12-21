import WUP.GeneralTomography.StructuralFreshH5Controller

/-! Executed-work lowering for a finite specialized tree. The cost of generating
the tree and the static size of its description are separate questions. -/
noncomputable section
namespace WUP.GeneralTomography.FreshTree
open WUP.Foundations
variable {n B M W q : ℕ} {Out : Type}

lemma extra_add (a b : ℕ) (P : CostedBatchProtocol (QubitVec n) Out B) :
    addRootBitOps a (addRootBitOps b P) = addRootBitOps (a+b) P := by
  cases P <;> simp [addRootBitOps, Nat.add_assoc]

def readCost (M W : ℕ) := sramAluCost W + sramMemOpCost M W + sramWordWidth W

def dispatch : (k : ℕ) → (BitWord k → RealizedProtocol n B 2 M W) → RealizedProtocol n B 2 M W
  | 0, next => next Fin.elim0
  | k+1, next =>
      .runSRam (.seq (.instr (.loadConst 0 (sramWrap W k))) (.instr (.loadMem 0 0)))
        (.ifRegNz 0 (dispatch k fun x => next (Fin.snoc x true))
          (dispatch k fun x => next (Fin.snoc x false)))

theorem dispatch_spec (k : ℕ) (hk : k ≤ 2^W)
    (next : BitWord k → RealizedProtocol n B 2 M W)
    (post : SRamState 2 M W → CostedBatchProtocol (QubitVec n) Out B)
    (P : BitWord k → CostedBatchProtocol (QubitVec n) Out B)
    (hnext : ∀ y st, (next y).toCostedK st post = P y)
    (y : BitWord k) (st : SRamState 2 M W)
    (hmem : ∀ i : Fin k, ((st.readMemNat i.val).val ≠ 0 ↔ y i = true)) :
    (dispatch k next).toCostedK st post = addRootBitOps (k * readCost M W) (P y) := by
  induction k generalizing st with
  | zero =>
    rw [dispatch, hnext, Nat.zero_mul, show (Fin.elim0 : BitWord 0) = y from Subsingleton.elim _ _]
    cases P y <;> simp [addRootBitOps]
  | succ k ih =>
    let st' := (st.setReg 0 (sramWrap W k)).setReg 0 ((st.setReg 0 (sramWrap W k)).readMemNat k)
    have hread : ∀ i : Fin k, ((st'.readMemNat i.val).val ≠ 0 ↔ y i.castSucc = true) :=
      fun i => hmem i.castSucc
    have hl : (st'.regs 0).val ≠ 0 ↔ y (Fin.last k) = true := by
      simp only [st', SRamState.setReg, Function.update_self]
      exact hmem (Fin.last k)
    have he : Fin.snoc (fun i : Fin k => y i.castSucc) (y (Fin.last k)) = y := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
    rw [dispatch, RealizedProtocol.toCostedK, ite_eq_left (by rfl)]
    dsimp only [execSRam, execSRamInstr, sramInstrCost]
    have addr : ((st.setReg 0 (sramWrap W k)).regs 0).val = k := by
      simp [SRamState.setReg, Nat.mod_eq_of_lt (show k < 2^W by omega)]
    rw [addr, RealizedProtocol.toCostedK]
    dsimp only [st'] at hl
    simp only [hl]
    cases h : y (Fin.last k) <;> rw [h] at he <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · rw [ih (by omega) _ _ (fun x => hnext (Fin.snoc x false)) _ st' hread, he,
        extra_add, extra_add]
      simp only [Nat.succ_mul, readCost]; congr 1; omega
    · rw [ih (by omega) _ _ (fun x => hnext (Fin.snoc x true)) _ st' hread, he,
        extra_add, extra_add]
      simp only [Nat.succ_mul, readCost]; congr 1; omega

def drawBits : ℕ → SRamProg 2 M W
  | 0 => .nop
  | k+1 => .seq (drawBits k)
      (.seq (.instr (.loadConst 0 (sramWrap W k)))
        (.seq (.instr (.drawCoin 1)) (.instr (.storeMem 0 1))))

lemma drawBits_maxCoins (k : ℕ) : sramMaxCoins (drawBits (M := M) (W := W) k) = k := by
  induction k <;> simp [drawBits, sramMaxCoins, sramInstrCoins, *]

def drawCost (M W : ℕ) := sramAluCost W + (1 + sramMemOpCost M W)

lemma drawBits_spec (k : ℕ) (hk : k ≤ M) (hm : M ≤ 2 ^ W) (hw : 1 ≤ W)
    (cs : ℕ → Bool) (st : SRamState 2 M W) :
    let r := execSRam (drawBits k) cs st
    r.1.coinIdx = st.coinIdx + k ∧ r.2 = k * drawCost M W ∧
      ∀ i : Fin k, (r.1.mem ⟨i.val, by omega⟩).val ≠ 0 ↔ cs (st.coinIdx + i.val) = true := by
  induction k with
  | zero => exact ⟨rfl, (Nat.zero_mul _).symm, fun i => i.elim0⟩
  | succ k ih =>
    have prev := ih (by omega)
    have hpos : 0 < M := by omega
    have hlt : k < M := hk
    have hone : 1 < 2^W := Nat.one_lt_pow (by omega) (by decide)
    rw [drawBits, execSRam]
    dsimp only [execSRam, execSRamInstr, sramInstrCost]
    simp only [SRamState.setReg, Function.update_self, Function.update_of_ne
      (show (0 : Fin 2) ≠ 1 by decide), SRamState.writeMemNat, dite_eq_left hpos,
      sramWrap_val_of_lt (show k < 2 ^ W by omega), Nat.mod_eq_of_lt hlt, SRamState.setMem,
      prev.1, prev.2.1]
    refine ⟨by omega, by rw [Nat.succ_mul]; rfl, ?_⟩
    intro i
    by_cases hi : i.val = k
    · simp only [hi, Function.update_self]
      cases cs (st.coinIdx + k) <;> simp [sramWrap, Nat.mod_eq_of_lt hone]
    · rw [Function.update_of_ne (by intro e; exact hi (congrArg Fin.val e))]
      exact prev.2.2 ⟨i.val, by omega⟩


/-- Helper lemma: reading back memory after `writeMeasBits` recovers the exact `q` measured bits
    at `[outAddr, outAddr + q)` and leaves all other memory cells untouched. -/
lemma writeMeasBits_mem {R M_mem W q : ℕ} (hW : 1 ≤ W) (outAddr : ℕ)
    (hfit : outAddr + q ≤ M_mem) (y : QubitVec q) (st : SRamState R M_mem W) :
    let st' := writeMeasBits outAddr y st
    (∀ i : Fin q, (st'.mem ⟨outAddr + i.val, by omega⟩).val = (y i).val) ∧
    (∀ a : Fin M_mem, (a.val < outAddr ∨ outAddr + q ≤ a.val) → st'.mem a = st.mem a) ∧
    st'.regs = st.regs ∧ st'.coinIdx = st.coinIdx := by
  have h1lt : 1 < 2 ^ W := by
    calc 1 < 2 ^ 1 := by decide
      _ ≤ 2 ^ W := Nat.pow_le_pow_right (by omega) hW
  have hinv : ∀ (m : ℕ) (hm : m ≤ q),
      let sm := Fin.foldl m (fun s (i : Fin m) =>
        s.writeMemNat (outAddr + i.val) (sramWrap W (y ⟨i.val, by omega⟩).val)) st
      (∀ (j : ℕ) (hj : j < m), (sm.mem ⟨outAddr + j, by omega⟩).val = (y ⟨j, by omega⟩).val) ∧
      (∀ a : Fin M_mem, (a.val < outAddr ∨ outAddr + m ≤ a.val) → sm.mem a = st.mem a) ∧
      sm.regs = st.regs ∧ sm.coinIdx = st.coinIdx := by
    intro m
    induction m with
    | zero =>
        intro _
        refine ⟨fun j hj => by omega, fun a _ => rfl, rfl, rfl⟩
    | succ m ih =>
        intro hm
        have hstep : Fin.foldl (m + 1) (fun s (i : Fin (m + 1)) =>
            s.writeMemNat (outAddr + i.val) (sramWrap W (y ⟨i.val, by omega⟩).val)) st =
            (Fin.foldl m (fun s (i : Fin m) =>
              s.writeMemNat (outAddr + i.val) (sramWrap W (y ⟨i.val, by omega⟩).val)) st).writeMemNat
              (outAddr + m) (sramWrap W (y ⟨m, by omega⟩).val) := by
          rw [Fin.foldl_succ_last]; rfl
        have prev := ih (by omega)
        set sm := Fin.foldl m (fun s (i : Fin m) =>
          s.writeMemNat (outAddr + i.val) (sramWrap W (y ⟨i.val, by omega⟩).val)) st
        have hltM : outAddr + m < M_mem := by omega
        have hM_pos' : 0 < M_mem := by omega
        have hy_lt : (y ⟨m, by omega⟩).val < 2 ^ W := by
          have := (y ⟨m, by omega⟩).isLt; omega
        dsimp only
        rw [hstep]
        simp only [SRamState.writeMemNat, dite_eq_left hM_pos', Nat.mod_eq_of_lt hltM, SRamState.setMem]
        refine ⟨?_, ?_, prev.2.2.1, prev.2.2.2⟩
        · intro j hj
          by_cases hjm : j = m
          · subst hjm
            simp only [Function.update_self, sramWrap_val_of_lt hy_lt]
          · have hne : (⟨outAddr + j, by omega⟩ : Fin M_mem) ≠ ⟨outAddr + m, hltM⟩ := by
              intro h; apply hjm; have := congrArg Fin.val h; dsimp only at this; omega
            rw [Function.update_of_ne hne]
            exact prev.1 j (by omega)
        · intro a ha
          have hne : a ≠ ⟨outAddr + m, hltM⟩ := by
            intro h; subst h; dsimp only at ha; omega
          rw [Function.update_of_ne hne]
          exact prev.2.1 a (by rcases ha with h | h <;> [left; right] <;> omega)
  by_cases hq0 : q = 0
  · subst hq0
    refine ⟨fun i => i.elim0, fun _ _ => rfl, rfl, rfl⟩
  · have hres := hinv q le_rfl
    exact ⟨fun i => hres.1 i.val i.isLt, hres.2.1, hres.2.2.1, hres.2.2.2⟩

/-- Same `writeMeasBits` lemma without requiring `0 < M_mem` when `q = 0` (already handled cleanly). -/
lemma writeMeasBits_readMemNat {R M_mem W q : ℕ} (hW : 1 ≤ W) (outAddr : ℕ)
    (hfit : outAddr + q ≤ M_mem) (y : QubitVec q) (st : SRamState R M_mem W) (i : Fin q) :
    ((writeMeasBits outAddr y st).readMemNat (outAddr + i.val)).val = (y i).val := by
  have hi := i.isLt
  have hM_pos : 0 < M_mem := by omega
  have hltM : outAddr + i.val < M_mem := by omega
  simp only [SRamState.readMemNat, dite_eq_left hM_pos, Nat.mod_eq_of_lt hltM]
  exact (writeMeasBits_mem hW outAddr hfit y st).1 i


def toQ (y : BitWord q) : QubitVec q := fun i => if y i then 1 else 0

def lower (encode : Out → Fin (2^W)) : FreshTree n B Out → RealizedProtocol n B 2 M W
  | .halt x => .runSRam (.instr (.loadConst 0 (encode x))) .halt
  | .measure s next => .qMeasureStatic s 0 (dispatch s.stepLiveQubits
      fun y => lower encode (next (toQ y)))
  | .coin k next => .runSRam (drawBits (k+1)) (dispatch (k+1) fun y => lower encode (next y))

def costed (M W : ℕ) : FreshTree n B Out → CostedBatchProtocol (QubitVec n) Out B
  | .halt x => .halt x (sramAluCost W) 0
  | .measure s next =>
    CostedBatchProtocol.measure s.hk s.stepPOVM s.stepGateCount 0
      (s.stepLiveQubits * sramMemOpCost M W) s.stepLiveQubits
      (fun y => addRootBitOps (s.stepLiveQubits * readCost M W) (costed M W (next y)))
  | .coin k next =>
    CostedBatchProtocol.measure (Nat.zero_le B) (realizedCoinPOVM n (k+1)) 0 0 0 0
      (fun y => addRootBitOps ((k+1) * (drawCost M W + readCost M W)) (costed M W (next y)))

def decodeK (decode : Fin (2^W) → Out) (st : SRamState 2 M W) :
    CostedBatchProtocol (QubitVec n) Out B := .halt (decode (st.regs 0)) 0 0


lemma runCoins (p : SRamProg 2 M W) (next : RealizedProtocol n B 2 M W)
    (st : SRamState 2 M W) (post : SRamState 2 M W → CostedBatchProtocol (QubitVec n) Out B)
    (k : ℕ) (h : sramMaxCoins p = k) (hp : k ≠ 0) :
    (RealizedProtocol.runSRam p next).toCostedK st post =
      CostedBatchProtocol.measure (Nat.zero_le B) (realizedCoinPOVM n k) 0 0 0 0
        (fun cs =>
          let res := execSRam p (sramCoinStream st.coinIdx k cs) st
          addRootBitOps res.2 (next.toCostedK res.1 post)) := by
  subst k
  rw [RealizedProtocol.toCostedK, ite_eq_right hp]

theorem lower_spec (encode : Out → Fin (2^W)) (decode : Fin (2^W) → Out)
    (hd : Function.LeftInverse decode encode) (hm : M ≤ 2^W) (hw : 1 ≤ W)
    (T : FreshTree n B Out) {C G Q D : ℕ} (hb : T.Bounds C G Q D) (hD : D ≤ M)
    (st : SRamState 2 M W) :
    (T.lower encode).toCostedK st (decodeK decode) = T.costed M W := by
  induction T generalizing C G Q D st with
  | halt x =>
    simp [lower, RealizedProtocol.toCostedK, sramMaxCoins, sramInstrCoins, execSRam,
      execSRamInstr, SRamState.setReg, decodeK, addRootBitOps, sramInstrCost, costed, hd x]
  | measure s next ih =>
    rw [Bounds] at hb
    obtain ⟨_, _, _, hs, hnext⟩ := hb
    rw [lower, RealizedProtocol.toCostedK, costed]
    congr 1
    funext y
    let bits : BitWord s.stepLiveQubits := fun i => decide ((y i).val ≠ 0)
    have he : toQ bits = y := by
      funext i
      simp only [toQ, bits, decide_eq_true_eq]
      split <;> apply Fin.ext <;> simp <;> omega
    have hx := dispatch_spec s.stepLiveQubits (hs.trans (hD.trans hm))
      (fun z => lower encode (next (toQ z))) (decodeK decode)
      (fun z => costed M W (next (toQ z)))
      (fun z => ih _ (hnext _) (by omega)) bits (writeMeasBits 0 y st)
    rw [he] at hx
    apply hx
    intro i
    have hy := writeMeasBits_readMemNat hw 0 (by rw [Nat.zero_add]; exact hs.trans hD) y st i
    simp only [Nat.zero_add] at hy
    simp [hy, bits]

  | coin k next ih =>
    rw [Bounds] at hb
    obtain ⟨hk, hnext⟩ := hb
    rw [lower, runCoins _ _ _ _ (k+1) (drawBits_maxCoins _) (Nat.succ_ne_zero _), costed]
    congr 1
    funext y
    let cs := sramCoinStream st.coinIdx (k+1) y
    have hr := drawBits_spec (k+1) (hk.trans hD) hm hw cs st
    dsimp only at hr
    have hx := dispatch_spec (k+1) (hk.trans (hD.trans hm))
      (fun z => lower encode (next z)) (decodeK decode) (fun z => costed M W (next z))
      (fun z => ih _ (hnext _) (by omega)) y (execSRam (drawBits (k+1)) cs st).1
    have hmem : ∀ i : Fin (k+1),
        (((execSRam (drawBits (k+1)) cs st).1.readMemNat i.val).val ≠ 0 ↔ y i = true) := by
      intro i
      have hlt : i.val < M := by omega
      simp only [SRamState.readMemNat, dite_eq_left (show 0 < M by omega), Nat.mod_eq_of_lt hlt,
        hr.2.2 i]
      have hp : st.coinIdx ≤ st.coinIdx + i.val ∧ st.coinIdx + i.val < st.coinIdx + (k+1) := by omega
      simp [cs, sramCoinStream, hp]
    dsimp only
    rw [hx hmem, hr.2.1, extra_add, Nat.mul_add]
    
end WUP.GeneralTomography.FreshTree



