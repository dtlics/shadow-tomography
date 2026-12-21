import WUP.GeneralTomography.StructuralFreshH5Sign
import WUP.GeneralTomography.StructuralFreshH5Bind

noncomputable section
namespace WUP.GeneralTomography.FreshExpr
open WUP.Foundations WUP.InfoGain WUP.FeedbackInfo

variable {R m W : ℕ}

def materialize (tape : Fin m → Fin (2^W)) : ℕ → SRamProg (R+1) m W
  | 0 => .nop
  | k+1 =>
    if h : k < m then
      .seq (materialize tape k)
        (.seq (.instr (.loadConst 0 (sramWrap W k)))
          (.seq (.instr (.loadConst (slot R 1) (tape ⟨k,h⟩))) (.instr (.storeMem 0 (slot R 1)))))
    else .nop

lemma materialize_cost (tape : Fin m → Fin (2^W)) (k : ℕ) (hk : k ≤ m) :
    sramMaxCoins (materialize (R := R) tape k) = 0 ∧
    sramWorstBitOps (materialize (R := R) tape k) =
      k * (sramAluCost W + (sramAluCost W + sramMemOpCost m W)) := by
  induction k with
  | zero => simp [materialize, sramMaxCoins, sramWorstBitOps]
  | succ k ih =>
    have hl : k < m := hk
    simp only [materialize, dite_eq_left hl, sramMaxCoins, sramWorstBitOps, sramInstrCoins,
      sramInstrCost, ih hl.le, Nat.succ_mul, Nat.zero_add, and_self]
  
lemma materialize_spec (tape : Fin m → Fin (2^W)) (hm : m ≤ 2^W) (hr : 1 ≤ R)
    (st : SRamState (R+1) m W) (cs : ℕ → Bool) (k : ℕ) (hk : k ≤ m) :
    ∀ i : Fin m, i.val < k → (execSRam (materialize tape k) cs st).1.mem i = tape i := by
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
    have hl : k < m := hk
    have hp : 0 < m := by omega
    intro i hi
    rw [materialize, dite_eq_left hl, execSRam]
    dsimp only [execSRam, execSRamInstr]
    simp only [SRamState.setReg, Function.update_self, Function.update_of_ne
      (show (0 : Fin (R+1)) ≠ slot R 1 by simp [slot, Nat.mod_eq_of_lt (show 1 < R+1 by omega)]), SRamState.writeMemNat, dite_eq_left hp,
      sramWrap_val_of_lt (hl.trans_le hm), Nat.mod_eq_of_lt hl, SRamState.setMem]
    by_cases he : i = ⟨k,hl⟩
    · rw [he, Function.update_self]
    · rw [Function.update_of_ne he]
      exact ih hl.le i (by have : i.val ≠ k := fun heq => he (Fin.ext heq); omega)



variable {d : Type} [Fintype d] [DecidableEq d] {r g M B : ℕ} {γ : ℝ}

def expense (m L M : ℕ) : ℕ :=
  m * (sramAluCost L + (sramAluCost L + sramMemOpCost m L)) +
  M * (L * unitCost m L)

def terminal (S : StateIndepFeedbackSpec d r g M B γ) (a : ℕ)
    (σ : PeelingSigns M) (h : FullHistory S) :=
  let L := reportCost r g (rotStep r γ) B M a
  let m := frame g (rotStep r γ) B M
  SRamProg.seq (materialize (inputTape S h σ L) m)
    (batch (M+L) m L (fun i => report S i a) M)

def extract {L : ℕ} (st : SRamState (M+L+1) m L) : PeelingSigns M :=
  fun i => decide ((st.regs (slot (M+L) i.val)).val = 1)

theorem terminal_spec (hg : 1 ≤ g) (hgr : g ≤ r) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hb : 1 ≤ B) (S : StateIndepFeedbackSpec d r g M B γ)
    (hN : ∀ j i, S.N_cnt j i = 1) (a : ℕ) (σ : PeelingSigns M) (h : FullHistory S) :
    let L := reportCost r g (rotStep r γ) B M a
    let m := frame g (rotStep r γ) B M
    let p := terminal S a σ h
    sramMaxCoins p = 0 ∧ sramWorstBitOps p ≤ expense m L M ∧
    ∀ st cs, extract (M := M) (L := L) (execSRam p cs st).1 =
      nextPeelingSigns σ (S.hHat ((1 / 2 : ℝ)^a) h) := by
  intro L m p
  let tape := inputTape S h σ L
  have hr : 1 ≤ L := by unfold L reportCost; omega
  have hm : m ≤ 2^L := le_trans (by unfold m L frame reportCost; omega : m ≤ L) (Nat.lt_two_pow_self).le
  have ht := materialize_cost (R := M+L) tape m le_rfl
  have he := execute_signs hg hgr hγ0 hγ1 hb S hN a
  refine ⟨congrArg₂ Nat.add ht.1 he.1, Nat.add_le_add ht.2.le he.2.1, ?_⟩
  intro st cs
  let s := (execSRam (materialize tape m) cs st).1
  have hmem : s.mem = tape :=
    funext fun i => materialize_spec tape hm (by omega) st cs m le_rfl i i.isLt
  have hi := reportsInput_init S hN h σ (M+L+1) L hr
  have hread : ∀ j, s.readMemNat j = (sramInitState (M+L+1) m L tape).readMemNat j := by
    intro j
    simp only [SRamState.readMemNat, hmem, sramInitState]
    rfl
  have hs : ReportsInput S h σ s := by
    unfold ReportsInput
    simp only [hread]
    exact hi
  funext i
  have hx := (he.2.2 h σ).2 s hs cs i
  apply Bool.eq_iff_iff.mpr
  rw [extract, decide_eq_true_eq]
  exact (eq_iff_eq_cancel_right.mpr hx).trans (by simp)




/-- The equality is at the tree level, before taking laws. A terminal chooses
only its raw input tape. The arithmetic program is fixed across all histories. -/
theorem terminal_map {n b : ℕ} (hg : 1 ≤ g) (hgr : g ≤ r) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hb : 1 ≤ B) (S : StateIndepFeedbackSpec d r g M B γ)
    (hN : ∀ j i, S.N_cnt j i = 1) (a : ℕ) (σ : PeelingSigns M)
    (T : FreshTree n b (FullHistory S)) :
    let L := reportCost r g (rotStep r γ) B M a
    let m := frame g (rotStep r γ) B M
    (∀ h, sramWorstBitOps (terminal S a σ h) ≤ expense m L M) ∧
    ∀ (st : SRamState (M+L+1) m L) cs,
      T.map (fun h => extract (M := M) (L := L) (execSRam (terminal S a σ h) cs st).1) =
        T.map (nextPeelingSigns σ ∘ S.hHat ((1 / 2 : ℝ)^a)) := by
  intro L m
  have ht := terminal_spec hg hgr hγ0 hγ1 hb S hN a σ
  refine ⟨fun h => (ht h).2.1, ?_⟩
  intro st cs
  exact congrArg (fun f => T.map f) (funext fun h => (ht h).2.2 st cs)

/-- Explicit polynomial bound, with no logarithm hidden in the RAM addressing price. -/
def bitPoly (m L M : ℕ) :=
  (m + M * L) * (m + 1 + 10 * L + 16 * L^2)

lemma expense_le (m L M : ℕ) (hL : 1 ≤ L) : expense m L M ≤ bitPoly m L M := by
  have ha : Nat.clog 2 m ≤ m :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (Nat.lt_two_pow_self (n := m)).le
  unfold expense bitPoly unitCost sramAluCost sramMemOpCost sramMulCost sramAddrWidth sramWordWidth
  rw [max_eq_right hL, Nat.add_mul m, ← Nat.mul_assoc M]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (by omega))

theorem fresh_terminal {n b q X : ℕ} (hq2 : 2 ≤ q) (hX2 : 2 ≤ X)
    (tests : Fin M → QuantumTest d) (σ : PeelingSigns M) :
    let η := 1 / (64 * (q : ℝ))
    let fp := freshParams (X : ℝ) η 1 true
    let S := freshFeedbackSpec tests (X : ℝ) η 1
    let L := reportCost fp.r fp.g fp.s fp.B M fp.aStar
    let m := frame fp.g fp.s fp.B M
    (∀ h, sramMaxCoins (terminal S fp.aStar σ h) = 0 ∧
      sramWorstBitOps (terminal S fp.aStar σ h) ≤ bitPoly m L M) ∧
    ∀ (T : FreshTree n b (FullHistory S)) (st : SRamState (M+L+1) m L) cs,
      T.map (fun h => extract (M := M) (L := L) (execSRam (terminal S fp.aStar σ h) cs st).1) =
        T.map (nextPeelingSigns σ ∘ S.hHat (freshUStar (X : ℝ) η 1 true)) := by
  intro η fp S L m
  obtain ⟨h1, hg, hgr, _, hb, _⟩ := freshParams_peeling_bounds hq2 hX2
  have hN : ∀ j i, S.N_cnt j i = 1 := by
    intro j i
    change (if j = 0 then fp.N else fp.N) = 1
    rw [ite_self]; exact h1
  have hL : 1 ≤ L := by unfold L reportCost; omega
  constructor
  · intro h
    have hs := terminal_spec hg hgr zero_lt_one le_rfl hb S hN fp.aStar σ h
    exact ⟨hs.1, hs.2.1.trans (expense_le m L M hL)⟩
  · intro T
    exact (terminal_map hg hgr zero_lt_one le_rfl hb S hN fp.aStar σ T).2

/-- Program nodes include both arms of each conditional, executed or not. -/
def codeSize {R m W : ℕ} : SRamProg R m W → ℕ
  | .nop | .instr _ => 1
  | .seq p q | .ifNz _ p q => codeSize p + codeSize q + 1
  | .repeatN _ p | .whileNz _ _ p => codeSize p + 1

lemma compile_code (e : FreshExpr) (R m W i : ℕ) :
    codeSize (e.compile R m W i) ≤ 7 * e.size := by
  induction e generalizing i with
  | lit j | powTwo j | bit j v => simp only [compile, codeSize, size]; omega
  | bin op a b ia ib =>
    have ha := ia i
    have hb := ib (i+1)
    simp only [compile, codeSize, size]
    omega

lemma batch_code (R m L : ℕ) (f : Fin M → FreshExpr) (hf : ∀ i, (f i).size ≤ L)
    (k : ℕ) (hk : k ≤ M) :
    codeSize (batch R m L f k) ≤ k * (7*L+1) + 1 := by
  induction k with
  | zero => simp [batch, codeSize]
  | succ k ih =>
    have hl : k < M := hk
    have h1 := ih hl.le
    have h2 := compile_code (f ⟨k,hl⟩) R m L k
    have h3 := hf ⟨k,hl⟩
    rw [batch, dite_eq_left hl, codeSize, Nat.succ_mul]
    omega

lemma materialize_code (tape : Fin m → Fin (2^W)) (k : ℕ) (hk : k ≤ m) :
    codeSize (materialize (R := R) tape k) = k*6+1 := by
  induction k with
  | zero => simp [materialize, codeSize]
  | succ k ih =>
    have hl : k < m := hk
    simp only [materialize, dite_eq_left hl, codeSize, ih hl.le]
    omega

theorem terminal_code (hg : 1 ≤ g) (hgr : g ≤ r) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (S : StateIndepFeedbackSpec d r g M B γ) (hN : ∀ j i, S.N_cnt j i = 1)
    (a : ℕ) (σ : PeelingSigns M) (h : FullHistory S) :
    let L := reportCost r g (rotStep r γ) B M a
    let m := frame g (rotStep r γ) B M
    codeSize (terminal S a σ h) ≤ m * 6 + M * (7*L+1) + 3 := by
  intro L m
  have hs := (rotStep_bounds (le_trans hg hgr) hγ0 hγ1).1
  have hb := batch_code (M+L) m L (fun i => report S i a)
    (fun i => report_size S hs hN i a) M le_rfl
  unfold terminal
  dsimp only
  rw [codeSize, materialize_code _ _ le_rfl]
  exact (Nat.add_le_add_right (Nat.add_le_add_left hb _) 1).trans (by omega) 

end WUP.GeneralTomography.FreshExpr




