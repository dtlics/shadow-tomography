import WUP.PauliTomography.UniformNatExpr

/-! Stack compiler for unsigned expressions. Evaluation preserves lower registers,
memory and the coin cursor. A separate store commits one expression result. -/
namespace WUP.PauliTomography.NatExpr
open WUP.Foundations
variable {R M W : ℕ}

def slot (R i : ℕ) : Fin (R+1) := ⟨i % (R+1), Nat.mod_lt _ (by omega)⟩

private lemma slot_ne {i j : ℕ} (h : i < j) (hj : j ≤ R) : slot R i ≠ slot R j := by
  simp [slot, Nat.mod_eq_of_lt (show i < R+1 by omega), Nat.mod_eq_of_lt (show j < R+1 by omega)]
  omega

def Holds (i v : ℕ) (st st' : SRamState (R+1) M W) : Prop :=
  st'.mem = st.mem ∧ st'.coinIdx = st.coinIdx ∧ (st'.regs (slot R i)).val = v ∧
    ∀ j, j < i → st'.regs (slot R j) = st.regs (slot R j)

private lemma put_ok (st : SRamState (R+1) M W) (i v : ℕ) (hi : i ≤ R) (hv : v < 2^W) :
    Holds i v st (st.setReg (slot R i) (sramWrap W v)) := by
  refine ⟨rfl, rfl, ?_, fun j hj => Function.update_of_ne (slot_ne hj hi) _ _⟩
  simp [SRamState.setReg, Nat.mod_eq_of_lt hv]

private lemma frame {s t u : SRamState (R+1) M W} {i j v w : ℕ}
    (h : Holds j w s t) (h' : Holds i v t u) (hij : i ≤ j) : Holds i v s u :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.1, fun k hk =>
    (h'.2.2.2 k hk).trans (h.2.2.2 k (by omega))⟩

private inductive Bin where
  | add | mul | sub | le | eq | div

private def calcBin : Bin → ℕ → ℕ → ℕ
  | .add, x, y => x + y
  | .mul, x, y => x * y
  | .sub, x, y => x - y
  | .le, x, y => if x ≤ y then 1 else 0
  | .eq, x, y => if x = y then 1 else 0
  | .div, x, y => x / y

private def binCode (p q r : Fin (R+1)) : Bin → SRamProg (R+1) M W
  | .add => .instr (.addMod p p q)
  | .mul => .instr (.mulLo p p q)
  | .sub => .seq (.instr (.cmpLt r p q))
      (.ifNz r (.instr (.loadConst p (sramZero W))) (.instr (.subMod p p q)))
  | .le => .seq (.instr (.cmpLt p q p))
      (.ifNz p (.instr (.loadConst p (sramZero W))) (.instr (.loadConst p (sramWrap W 1))))
  | .eq => .instr (.cmpEq p p q)
  | .div => .instr (.divMod p q p q)

private theorem binCode_ok (op : Bin) (st : SRamState (R+1) M W) (cs : ℕ → Bool)
    (i : ℕ) (hi : i+2 ≤ R) (hw : 1 ≤ W) (x y : ℕ)
    (hx : (st.regs (slot R i)).val = x) (hy : (st.regs (slot R (i+1))).val = y)
    (hv : calcBin op x y < 2^W) :
    Holds i (calcBin op x y) st
      (execSRam (binCode (slot R i) (slot R (i+1)) (slot R (i+2)) op) cs st).1 := by
  have h1 : 1 < 2^W := Nat.one_lt_pow (by omega) (by decide)
  have hp : i ≤ R := by omega
  have hpq := slot_ne (show i < i+1 by omega) (show i+1 ≤ R by omega)
  have hpr := slot_ne (show i < i+2 by omega) hi
  have hqr := slot_ne (show i+1 < i+2 by omega) hi
  cases op <;> simp only [calcBin] at hv ⊢
  case add | mul | eq =>
    simp only [binCode, execSRam, execSRamInstr, hx, hy]
    exact put_ok st i _ hp hv
  case div =>
    have hd : (if y = 0 then 0 else x / y) = x / y := by split <;> simp_all
    simp only [binCode, execSRam, execSRamInstr, hx, hy, hd]
    refine ⟨rfl, rfl, ?_, ?_⟩
    · simp [SRamState.setReg, hpq, Nat.mod_eq_of_lt hv]
    · intro j hj
      simp [SRamState.setReg, slot_ne hj hp, slot_ne (show j < i+1 by omega) (show i+1 ≤ R by omega)]
  case le =>
    by_cases h : y < x
    · simp [binCode, execSRam, execSRamInstr, hx, hy, h, SRamState.setReg, sramZero,
        show W ≠ 0 by omega, Holds, not_le.mpr h]
      intro j hj; simp [slot_ne hj hp]
    · simp [binCode, execSRam, execSRamInstr, hx, hy, h, SRamState.setReg,
        show 0 < W by omega, Holds, le_of_not_gt h]
      intro j hj; simp [slot_ne hj hp]


  case sub =>
    have hmod (h : ¬ x < y) : (x + 2^W - y) % 2^W = x - y := by

      rw [show x + 2^W - y = x - y + 2^W by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hv]
    by_cases h : x < y
    · simp [binCode, execSRam, execSRamInstr, hx, hy, h, SRamState.setReg, sramZero, Holds,
        show W ≠ 0 by omega, Nat.sub_eq_zero_of_le h.le]
      intro j hj; simp [slot_ne hj hp, slot_ne (show j < i+2 by omega) hi]
    · simp [binCode, execSRam, execSRamInstr, hx, hy, h, SRamState.setReg, hpr, hqr, Holds,
        hmod h]
      intro j hj; simp [slot_ne hj hp, slot_ne (show j < i+2 by omega) hi]

def compile (R M W : ℕ) : NatExpr → ℕ → SRamProg (R+1) M W
  | .const a, i => .instr (.loadConst (slot R i) (sramWrap W a))
  | .load j, i => .seq (.instr (.loadConst (slot R i) (sramWrap W j)))
      (.instr (.loadMem (slot R i) (slot R i)))
  | .sqrt a, i => .seq (compile R M W a i) (.instr (.sqrtWord (slot R i) (slot R i)))
  | .mux c t e, i => .seq (compile R M W c i)
      (.ifNz (slot R i) (compile R M W t i) (compile R M W e i))
  | .add a b, i => .seq (compile R M W a i) (.seq (compile R M W b (i+1))
      (binCode (slot R i) (slot R (i+1)) (slot R (i+2)) .add))
  | .mul a b, i => .seq (compile R M W a i) (.seq (compile R M W b (i+1))
      (binCode (slot R i) (slot R (i+1)) (slot R (i+2)) .mul))
  | .sub a b, i => .seq (compile R M W a i) (.seq (compile R M W b (i+1))
      (binCode (slot R i) (slot R (i+1)) (slot R (i+2)) .sub))
  | .le a b, i => .seq (compile R M W a i) (.seq (compile R M W b (i+1))
      (binCode (slot R i) (slot R (i+1)) (slot R (i+2)) .le))
  | .eq a b, i => .seq (compile R M W a i) (.seq (compile R M W b (i+1))
      (binCode (slot R i) (slot R (i+1)) (slot R (i+2)) .eq))
  | .div a b, i => .seq (compile R M W a i) (.seq (compile R M W b (i+1))
      (binCode (slot R i) (slot R (i+1)) (slot R (i+2)) .div))


private lemma read_eq {s t : SRamState (R+1) M W} (h : t.mem = s.mem) (j : ℕ) :
    t.readMemNat j = s.readMemNat j := by simp [SRamState.readMemNat, h]

set_option maxHeartbeats 2000000 in
theorem compile_bounded (e : NatExpr) (mem : ℕ → ℕ) (cs : ℕ → Bool)
    (st : SRamState (R+1) M W) (hx : ∀ j, j < e.span → (st.readMemNat j).val = mem j)
    (i : ℕ) (hi : i + e.size ≤ R) (hw : 1 ≤ W) (hs : e.span < 2^W) (hp : e.peak mem < 2^W) :
    Holds i (e.eval mem) st (execSRam (e.compile R M W i) cs st).1 := by
  induction e generalizing i st with
  | const x => exact put_ok st i x (by omega) hp
  | load j =>
    simp only [span] at hs hx
    simp only [compile, eval, execSRam, execSRamInstr, SRamState.setReg, Function.update_self,
      sramWrap_val_of_lt (show j < 2^W by omega)]
    refine ⟨rfl, rfl, ?_, ?_⟩
    · change (Function.update (Function.update st.regs (slot R i) (sramWrap W j)) (slot R i) (st.readMemNat j) (slot R i)).val = mem j
      rw [Function.update_self]; exact hx j (by omega)
    · intro k hk
      simp [slot_ne hk (show i ≤ R by omega)]
  | sqrt a ia =>
    simp only [size, peak, span, max_lt_iff] at hi hp hs hx
    have ha := ia st hx i (by omega) hs hp.1
    rw [compile, execSRam_seq]
    refine frame ha ?_ le_rfl
    simp only [execSRam_instr, execSRamInstr, ha.2.2.1]
    exact put_ok _ i _ (by omega) hp.2
  | mux c t e ic it ie =>
    simp only [size, peak, span, max_lt_iff] at hi hp hs hx
    have hc := ic st (fun j hj => hx j (by omega)) i (by omega) hs.1.1 hp.1.1.1
    let s := (execSRam (compile R M W c i) cs st).1
    have hm : ∀ j, j < max (max c.span t.span) e.span → (s.readMemNat j).val = mem j :=
      fun j hj => (congrArg Fin.val (read_eq hc.1 j)).trans (hx j hj)
    simp only [compile, eval, execSRam_seq, execSRam, hc.2.2.1]
    split
    · exact frame hc (it s (fun j hj => hm j (by omega)) i (by omega) hs.1.2 hp.1.1.2) le_rfl
    · exact frame hc (ie s (fun j hj => hm j (by omega)) i (by omega) hs.2 hp.1.2) le_rfl
  | add a b ia ib =>
    simp only [size, peak, span, max_lt_iff] at hi hp hs hx
    have ha := ia st (fun j hj => hx j (by omega)) i (by omega) hs.1 hp.1.1
    let s := (execSRam (compile R M W a i) cs st).1
    have hb := ib s (fun j hj => (congrArg Fin.val (read_eq ha.1 j)).trans (hx j (by omega)))
      (i+1) (by omega) hs.2 hp.1.2
    have hh := a.size_pos
    exact frame ha (frame hb (binCode_ok .add _ cs i (by omega) hw (a.eval mem) (b.eval mem)
      ((congrArg Fin.val (hb.2.2.2 i (by omega))).trans ha.2.2.1) hb.2.2.1 hp.2) (by omega)) le_rfl
  | mul a b ia ib =>
    simp only [size, peak, span, max_lt_iff] at hi hp hs hx
    have ha := ia st (fun j hj => hx j (by omega)) i (by omega) hs.1 hp.1.1
    let s := (execSRam (compile R M W a i) cs st).1
    have hb := ib s (fun j hj => (congrArg Fin.val (read_eq ha.1 j)).trans (hx j (by omega)))
      (i+1) (by omega) hs.2 hp.1.2
    have hh := a.size_pos
    exact frame ha (frame hb (binCode_ok .mul _ cs i (by omega) hw (a.eval mem) (b.eval mem)
      ((congrArg Fin.val (hb.2.2.2 i (by omega))).trans ha.2.2.1) hb.2.2.1 hp.2) (by omega)) le_rfl
  | sub a b ia ib =>
    simp only [size, peak, span, max_lt_iff] at hi hp hs hx
    have ha := ia st (fun j hj => hx j (by omega)) i (by omega) hs.1 hp.1.1
    let s := (execSRam (compile R M W a i) cs st).1
    have hb := ib s (fun j hj => (congrArg Fin.val (read_eq ha.1 j)).trans (hx j (by omega)))
      (i+1) (by omega) hs.2 hp.1.2
    have hh := a.size_pos
    exact frame ha (frame hb (binCode_ok .sub _ cs i (by omega) hw (a.eval mem) (b.eval mem)
      ((congrArg Fin.val (hb.2.2.2 i (by omega))).trans ha.2.2.1) hb.2.2.1 hp.2) (by omega)) le_rfl
  | le a b ia ib =>
    simp only [size, peak, span, max_lt_iff] at hi hp hs hx
    have ha := ia st (fun j hj => hx j (by omega)) i (by omega) hs.1 hp.1.1
    let s := (execSRam (compile R M W a i) cs st).1
    have hb := ib s (fun j hj => (congrArg Fin.val (read_eq ha.1 j)).trans (hx j (by omega)))
      (i+1) (by omega) hs.2 hp.1.2
    have hh := a.size_pos
    exact frame ha (frame hb (binCode_ok .le _ cs i (by omega) hw (a.eval mem) (b.eval mem)
      ((congrArg Fin.val (hb.2.2.2 i (by omega))).trans ha.2.2.1) hb.2.2.1 hp.2) (by omega)) le_rfl
  | eq a b ia ib =>
    simp only [size, peak, span, max_lt_iff] at hi hp hs hx
    have ha := ia st (fun j hj => hx j (by omega)) i (by omega) hs.1 hp.1.1
    let s := (execSRam (compile R M W a i) cs st).1
    have hb := ib s (fun j hj => (congrArg Fin.val (read_eq ha.1 j)).trans (hx j (by omega)))
      (i+1) (by omega) hs.2 hp.1.2
    have hh := a.size_pos
    exact frame ha (frame hb (binCode_ok .eq _ cs i (by omega) hw (a.eval mem) (b.eval mem)
      ((congrArg Fin.val (hb.2.2.2 i (by omega))).trans ha.2.2.1) hb.2.2.1 hp.2) (by omega)) le_rfl
  | div a b ia ib =>
    simp only [size, peak, span, max_lt_iff] at hi hp hs hx
    have ha := ia st (fun j hj => hx j (by omega)) i (by omega) hs.1 hp.1.1
    let s := (execSRam (compile R M W a i) cs st).1
    have hb := ib s (fun j hj => (congrArg Fin.val (read_eq ha.1 j)).trans (hx j (by omega)))
      (i+1) (by omega) hs.2 hp.1.2
    have hh := a.size_pos
    exact frame ha (frame hb (binCode_ok .div _ cs i (by omega) hw (a.eval mem) (b.eval mem)
      ((congrArg Fin.val (hb.2.2.2 i (by omega))).trans ha.2.2.1) hb.2.2.1 hp.2) (by omega)) le_rfl


theorem compile_spec (e : NatExpr) (mem : ℕ → ℕ) (cs : ℕ → Bool)
    (st : SRamState (R+1) M W) (hx : ∀ j, (st.readMemNat j).val = mem j)
    (i : ℕ) (hi : i + e.size ≤ R) (hw : 1 ≤ W) (hs : e.span < 2^W) (hp : e.peak mem < 2^W) :
    Holds i (e.eval mem) st (execSRam (e.compile R M W i) cs st).1 :=
  compile_bounded e mem cs st (fun j _ => hx j) i hi hw hs hp

def unitCost (M W : ℕ) :=
  4 * sramAluCost W + sramMemOpCost M W + sramWordWidth W + sramMulCost W

def syntaxNodes {R M W : ℕ} : SRamProg R M W → ℕ
  | .nop | .instr _ => 1
  | .seq a b | .ifNz _ a b => syntaxNodes a + syntaxNodes b + 1
  | .repeatN _ a | .whileNz _ _ a => syntaxNodes a + 1

set_option maxHeartbeats 1200000 in
theorem compile_resources (e : NatExpr) (R M W i : ℕ) :
    sramMaxCoins (e.compile R M W i) = 0 ∧
    sramWorstBitOps (e.compile R M W i) ≤ e.size * unitCost M W ∧
    syntaxNodes (e.compile R M W i) ≤ 7 * e.size := by
  induction e generalizing i with
  | const x | load x =>
    simp [compile, size, sramMaxCoins, sramInstrCoins, sramWorstBitOps, sramInstrCost,
      unitCost, syntaxNodes] <;> omega
  | sqrt a ia =>
    obtain ⟨ha,ha',ha''⟩ := ia i
    simp only [compile, size, sramMaxCoins, sramInstrCoins, sramWorstBitOps, sramInstrCost,
      syntaxNodes, Nat.succ_mul, ha]
    unfold unitCost at *
    exact ⟨by first | trivial | omega, by omega, by omega⟩
  | mux c a b ic ia ib =>
    obtain ⟨ha,ha',ha''⟩ := ia i
    obtain ⟨hb,hb',hb''⟩ := ib i
    obtain ⟨hc,hc',hc''⟩ := ic i
    simp only [compile, size, sramMaxCoins, sramWorstBitOps, syntaxNodes, Nat.succ_mul, Nat.add_mul, ha, hb, hc]
    unfold unitCost at *
    exact ⟨by omega, by omega, by omega⟩
  | add a b ia ib | mul a b ia ib | sub a b ia ib | le a b ia ib | eq a b ia ib | div a b ia ib =>
    obtain ⟨ha,ha',ha''⟩ := ia i
    obtain ⟨hb,hb',hb''⟩ := ib (i+1)
    simp only [compile, binCode, size, sramMaxCoins, sramInstrCoins, sramWorstBitOps, sramInstrCost,
      syntaxNodes, Nat.succ_mul, Nat.add_mul, ha, hb]
    unfold unitCost at *
    exact ⟨by first | trivial | omega, by omega, by omega⟩

theorem compile_cost (e : NatExpr) (R M W i : ℕ) :
    sramMaxCoins (e.compile R M W i) = 0 ∧
    sramWorstBitOps (e.compile R M W i) ≤ e.size * unitCost M W :=
  ⟨(compile_resources e R M W i).1, (compile_resources e R M W i).2.1⟩

def store (R M W : ℕ) (e : NatExpr) (j : ℕ) : SRamProg (R+1) M W :=
  .seq (e.compile R M W 0)
    (.seq (.instr (.loadConst (slot R 1) (sramWrap W j))) (.instr (.storeMem (slot R 1) (slot R 0))))

theorem store_cost (e : NatExpr) (R M W j : ℕ) :
    sramMaxCoins (e.store R M W j) = 0 ∧
    sramWorstBitOps (e.store R M W j) ≤ (e.size + 1) * unitCost M W := by
  obtain ⟨ha,hb⟩ := compile_cost e R M W 0
  simp only [store, sramMaxCoins, sramWorstBitOps, sramInstrCost, sramInstrCoins, Nat.succ_mul, ha]
  unfold unitCost at *
  exact ⟨by first | trivial | omega, by omega⟩

theorem store_spec (e : NatExpr) (mem : ℕ → ℕ) (cs : ℕ → Bool) (st : SRamState (R+1) M W)
    (hx : ∀ k, k < M → (st.readMemNat k).val = mem k) (j : ℕ) (hi : e.size ≤ R)
    (hs : e.span ≤ M) (hj : j < M) (hp : e.peak mem < 2^W) (hM : M < 2^W) :
    ∀ k, k < M → ((sramFinalState (e.store R M W j) cs st).readMemNat k).val =
      if k=j then e.eval mem else mem k := by
  have hW : 1 ≤ W := by by_contra! h; interval_cases W; norm_num at hM; omega
  have hR := e.size_pos
  have hslot : slot R 0 ≠ slot R 1 := slot_ne (by decide) (by omega)
  have hc := compile_bounded e mem cs st (fun k hk => hx k (hk.trans_le hs)) 0
    (by omega) hW (hs.trans_lt hM) hp
  intro k hk
  have hm : 0 < M := by omega
  have hxk := hx k hk
  simp only [SRamState.readMemNat, hm, ↓reduceDIte, Nat.mod_eq_of_lt hk] at hxk
  simp only [store, sramFinalState, execSRam_seq, execSRam_instr, execSRamInstr, SRamState.setReg,
    Function.update_self, Function.update_of_ne hslot, sramWrap_val_of_lt (hj.trans hM),
    SRamState.readMemNat, SRamState.writeMemNat, SRamState.setMem, hm, ↓reduceDIte,
    Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hk, hc.1]
  by_cases h : k = j
  · subst k; simpa only [↓reduceIte, Function.update_self] using hc.2.2.1
  · simp [h, hxk]

lemma unitCost_le (M W : ℕ) :
    unitCost M W ≤ 40 * (sramAddrWidth M + W + 1)^2 := by
  unfold unitCost sramAluCost sramMemOpCost sramMulCost sramWordWidth
  rcases le_total 1 W with hw | hw
  · rw [max_eq_right hw]
    nlinarith [Nat.zero_le (sramAddrWidth M * W)]
  · rw [max_eq_left hw]
    nlinarith [Nat.zero_le (sramAddrWidth M * W)]

end WUP.PauliTomography.NatExpr
