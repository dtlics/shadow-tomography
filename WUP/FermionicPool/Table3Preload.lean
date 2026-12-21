import WUP.FermionicPool.Table3Normalized

/-! In-place unpacking of signed fixed-point records for Table 3.
Each distinct word occurs once, with its sign in the low bit. Reading the
records backwards allows the input and expanded table to share the same RAM. -/
namespace WUP.FermionicPool
open WUP.Foundations
noncomputable section
set_option maxHeartbeats 2000000
variable {M W n C : ℕ} {isOcc : Fin n → Bool}

def signedRecord (W : ℕ) (z : ℤ) : Fin (2^W) :=
  sramWrap W (2*z.natAbs + if z < 0 then 1 else 0)

def preloadCellCost (M W : ℕ) :=
  5 * sramAluCost W + 2 * sramMemOpCost M W + sramMulCost W

namespace Preload

private def put (a : Fin M) : SRamProg 15 M W :=
  SRamProg.seqList [.instr (.loadConst 0 (sramWrap W a.val)), .instr (.storeMem 0 1),
    .instr (.loadConst 0 (sramZero W)), .instr (.loadConst 1 (sramZero W))]

private def get (i : Fin M) (sign : Bool) : SRamProg 15 M W :=
  SRamProg.seqList [.instr (.loadConst 0 (sramWrap W i.val)), .instr (.loadMem 0 0),
    .instr (.loadConst 1 (sramWrap W 2)),
    .instr (.divMod (if sign then 0 else 1) (if sign then 1 else 0) 0 1)]

private lemma seqFinal (p q : SRamProg 15 M W) (coins : ℕ → Bool)
    (st : SRamState 15 M W) :
    sramFinalState (.seq p q) coins st = sramFinalState q coins (sramFinalState p coins st) := rfl

private lemma put_spec (a : Fin M) (hW : M < 2^W) (coins : ℕ → Bool)
    (s : SRamState 15 M W) (h : ∀ i : Fin 15, i ≠ 0 → i ≠ 1 → s.regs i = sramZero W)
    (hc : s.coinIdx = 0) :
    sramFinalState (put a) coins s = sramInitState _ _ _ (Function.update s.mem a (s.regs 1)) := by
  have ha := a.isLt
  simp only [put, SRamProg.seqList, sramFinalState, execSRam_seq, execSRam_instr,
    execSRamInstr, SRamState.setReg, SRamState.writeMemNat,
    SRamState.setMem, Function.update_self, Function.update_of_ne (by decide : (1 : Fin 15) ≠ 0),
    sramWrap_val_of_lt (ha.trans hW), dite_eq_left (show 0 < M by omega),
    Nat.mod_eq_of_lt ha, hc, sramInitState]
  congr 1
  funext r
  by_cases hr : r = 0
  · subst r; simp
  by_cases hr' : r = 1
  · subst r; simp
  simp [hr, hr', h r hr hr']

private lemma get_spec (i : Fin M) (sign : Bool) (hW : M < 2^W) (hw : 2 < 2^W)
    (coins : ℕ → Bool) (m : Fin M → Fin (2^W)) (z : ℤ) (hz : 32*z.natAbs < 2^W)
    (hi : m i = signedRecord W z) :
    let s := sramFinalState (get i sign) coins (sramInitState _ _ _ m)
    s.mem = m ∧ s.coinIdx = 0 ∧
    (∀ r : Fin 15, r ≠ 0 → r ≠ 1 → s.regs r = sramZero W) ∧
    s.regs 1 = if sign then (intToSRamSigned W z).1 else (intToSRamSigned W z).2 := by
  have hfit : 2*z.natAbs + (if z < 0 then 1 else 0) < 2^W := by split <;> omega
  have ha := i.isLt
  intro s
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro r hr hr'
    cases sign <;> simp [s, get, SRamProg.seqList, sramFinalState, execSRam_seq, execSRam_instr,
      execSRamInstr, SRamState.setReg, sramInitState, hr, hr']
  · cases sign <;> simp [s, get, SRamProg.seqList, sramFinalState, execSRam_seq, execSRam_instr,
      execSRamInstr, SRamState.setReg, SRamState.readMemNat, sramInitState,
      Nat.mod_eq_of_lt (ha.trans hW), show 0 < M by omega, Nat.mod_eq_of_lt ha, hi,
      signedRecord, Nat.mod_eq_of_lt hfit, Nat.mod_eq_of_lt hw, intToSRamSigned] <;>
      congr 1 <;> split <;> omega

variable {K : Type}

private lemma pack (key : Fin M → Option K) (l : ℕ) (hl : l ≤ M) :
    ∃ (d : ℕ) (f : Fin M → Option K), d ≤ l ∧
      (∀ i, f i ≠ none ↔ i.val < d) ∧
      (∀ i j k, f i = some k → f j = some k → i = j) ∧
      (∀ a : Fin M, a.val < l → ∀ k, key a = some k → ∃ i, i ≤ a ∧ f i = some k) := by
  classical
  induction l with
  | zero => exact ⟨0, fun _ => none, le_rfl, by simp, by simp, by simp⟩
  | succ l ih =>
    obtain ⟨d,f,hd,hf,hinj,hcov⟩ := ih (by omega)
    let a : Fin M := ⟨l,hl⟩
    by_cases ok : ∀ k, key a = some k → ∃ i, i ≤ a ∧ f i = some k
    · refine ⟨d,f,by omega,hf,hinj,fun b hb => ?_⟩
      by_cases h : b.val < l
      · exact hcov b h
      have : b = a := Fin.ext (by dsimp [a]; omega)
      exact this.symm ▸ ok
    push Not at ok
    obtain ⟨k,hk,hnew⟩ := ok
    let t : Fin M := ⟨d, by omega⟩
    have hmiss (i : Fin M) : f i ≠ some k := by
      intro hi
      have := (hf i).mp (by simp [hi])
      exact hnew i (show i.val ≤ l by omega) hi
    refine ⟨d+1,Function.update f t (some k),by omega,?_,?_,?_⟩
    · intro i
      by_cases h : i = t
      · subst i; simp [t]
      rw [Function.update_of_ne h, hf]
      have : i.val ≠ d := fun hi => h (Fin.ext hi)
      omega
    · intro i j x hi hj
      by_cases h : i = t
      · subst i
        rw [Function.update_self, Option.some.injEq] at hi
        subst x
        by_contra h
        rw [Function.update_of_ne (Ne.symm h)] at hj
        exact hmiss j hj
      rw [Function.update_of_ne h] at hi
      by_cases h' : j = t
      · subst j
        rw [Function.update_self, Option.some.injEq] at hj
        subst x
        exact False.elim (hmiss i hi)
      rw [Function.update_of_ne h'] at hj
      exact hinj i j x hi hj
    · intro b hb x hx
      by_cases h : b.val < l
      · obtain ⟨i,hi,hi'⟩ := hcov b h x hx
        have hlt := (hf i).mp (by simp [hi'])
        have hne : i ≠ t := fun he => (Nat.ne_of_lt hlt) (congrArg Fin.val he)
        exact ⟨i,hi,by rw [Function.update_of_ne hne, hi']⟩
      have : b = a := Fin.ext (by dsimp [a]; omega)
      subst b
      rw [hk,Option.some.injEq] at hx
      exact ⟨t,hd, by rw [Function.update_self, hx]⟩

private def value (w : K → ℤ) : Fin (2^W) ⊕ (K × Bool) → Fin (2^W)
  | .inl z => z
  | .inr (k,sign) => if sign then (intToSRamSigned W (w k)).1 else (intToSRamSigned W (w k)).2

private def keyOf : Fin (2^W) ⊕ (K × Bool) → Option K
  | .inl _ => none
  | .inr (k,_) => some k

private lemma cell (a : Fin M) (hW : M < 2^W) (hw : 2 < 2^W)
    (x : Fin (2^W) ⊕ (K × Bool)) (f : Fin M → Option K)
    (h : ∀ k, keyOf x = some k → ∃ i, i ≤ a ∧ f i = some k) :
    ∃ p : SRamProg 15 M W, sramMaxCoins p = 0 ∧ sramWorstBitOps p ≤ preloadCellCost M W ∧
    ∀ (w : K → ℤ), (∀ k, 32*(w k).natAbs < 2^W) → ∀ coins (m : Fin M → Fin (2^W)),
    (∀ i, i ≤ a → ∀ k, f i = some k → m i = signedRecord W (w k)) →
    sramFinalState p coins (sramInitState _ _ _ m) =
      sramInitState _ _ _ (Function.update m a (value w x)) := by
  rcases x with z | ⟨k,b⟩
  · refine ⟨.seq (.instr (.loadConst 1 z)) (put a),rfl,?_,?_⟩
    · simp only [put, SRamProg.seqList, sramWorstBitOps, sramInstrCost, preloadCellCost]
      omega
    intro w _ coins m _
    rw [seqFinal, put_spec a hW coins _ _ rfl]
    · simp [sramFinalState, execSRamInstr, SRamState.setReg, value, sramInitState]
    · intro i _ hi
      simp [sramFinalState, execSRamInstr, SRamState.setReg, hi, sramInitState]
  · obtain ⟨i,hi,hf⟩ := h k rfl
    refine ⟨.seq (get i b) (put a),rfl,?_,?_⟩
    · simp only [get, put, SRamProg.seqList, sramWorstBitOps, sramInstrCost, preloadCellCost]
      omega
    intro w hfit coins m hm
    obtain ⟨he,hc,hr,hv⟩ := get_spec i b hW hw coins m (w k) (hfit k) (hm i hi k hf)
    rw [seqFinal, put_spec a hW coins _ hr hc, he, hv]
    rfl

private lemma sweep (hW : M < 2^W) (hw : 2 < 2^W)
    (x : Fin M → Fin (2^W) ⊕ (K × Bool)) (f : Fin M → Option K)
    (h : ∀ a k, keyOf (x a) = some k → ∃ i, i ≤ a ∧ f i = some k) (l : ℕ) (hl : l ≤ M) :
    ∃ p : SRamProg 15 M W, sramMaxCoins p = 0 ∧ sramWorstBitOps p ≤ l * preloadCellCost M W ∧
    ∀ (w : K → ℤ), (∀ k, 32*(w k).natAbs < 2^W) → ∀ coins (m : Fin M → Fin (2^W)),
    (∀ i : Fin M, i.val < l → ∀ k, f i = some k → m i = signedRecord W (w k)) →
    (∀ i : Fin M, l ≤ i.val → m i = value w (x i)) →
    sramFinalState p coins (sramInitState _ _ _ m) =
      sramInitState _ _ _ (fun i => value w (x i)) := by
  induction l with
  | zero =>
    refine ⟨.nop,rfl,by simp [sramWorstBitOps],fun w _ _ m _ hm => ?_⟩
    exact congrArg (sramInitState _ _ _) (funext fun i => hm i (Nat.zero_le _))
  | succ l ih =>
    let a : Fin M := ⟨l,hl⟩
    obtain ⟨p,hp,hpc,hps⟩ := cell a hW hw (x a) f (h a)
    obtain ⟨q,hq,hqc,hqs⟩ := ih (by omega)
    refine ⟨.seq p q,by simp [sramMaxCoins,hp,hq],?_,?_⟩
    · rw [sramWorstBitOps,Nat.succ_mul]; omega
    intro w hfit coins m hin hout
    rw [seqFinal,hps w hfit coins m (fun i hi => hin i (Nat.lt_succ_of_le hi))]
    apply hqs w hfit
    · intro i hi k hk
      have hne : i ≠ a := fun he => (Nat.ne_of_lt hi) (congrArg Fin.val he)
      rw [Function.update_of_ne hne]
      exact hin i (by omega) k hk
    · intro i hi
      by_cases he : i = a
      · subst i; rw [Function.update_self]
      have : i.val ≠ l := fun he' => he (Fin.ext he')
      rw [Function.update_of_ne he]
      exact hout i (by omega)

end Preload

abbrev PreloadWord (n : ℕ) := {T : Finset (Fin (2*n)) // T.card = 2 ∨ T.card = 4}

def signedRecordInit (W : ℕ) (f : Fin M → Option (PreloadWord n))
    (w : Finset (Fin (2*n)) → ℤ) : SRamState 15 M W :=
  sramInitState _ _ _ fun i =>
    match f i with
    | none => sramZero W
    | some T => signedRecord W (w T.val)


def IsPackedWordList (f : Fin M → Option (PreloadWord n)) : Prop :=
  (∃ d ≤ M, ∀ i, f i ≠ none ↔ i.val < d) ∧
  (∀ i j k, f i = some k → f j = some k → i = j)

/-- The packed input contains no duplicates, auxiliary coefficients, or indices.
The program regenerates the entire argument table, including its static fields. -/
theorem signedArgmaxPreload (hW : 42*C < 2^W) (hw : 2 < 2^W)
    (e : Fin C → ExcitationCandidate n isOcc) :
    ∃ (f : Fin (42*C) → Option (PreloadWord n)) (p : SRamProg 15 (42*C) W),
      IsPackedWordList f ∧ sramMaxCoins p = 0 ∧
      sramWorstBitOps p ≤ 42*C * preloadCellCost (42*C) W ∧
      ∀ w : Finset (Fin (2*n)) → ℤ,
      (∀ T, (T.card = 2 ∨ T.card = 4) → 32 * (w T).natAbs < 2^W) →
      ∀ coins, sramFinalState p coins (signedRecordInit W f w) = signedArgmaxFPInit W e w := by
  classical
  have layout (a : Fin (42*C)) :
      ∃ x : Fin (2^W) ⊕ (PreloadWord n × Bool), ∀ w : Finset (Fin (2*n)) → ℤ,
      (signedArgmaxFPInit W e w).mem a = Preload.value (fun t => w t.val) x := by
    rcases signedArgmaxFPInit_mem W e a with ⟨z,hz⟩ | ⟨T,hT,h|h⟩
    · exact ⟨.inl z,hz⟩
    · exact ⟨.inr (⟨T,hT⟩,true),h⟩
    · exact ⟨.inr (⟨T,hT⟩,false),h⟩
  choose x hx using layout
  obtain ⟨d,f,hd,hf,hinj,hcov⟩ := Preload.pack (fun a => Preload.keyOf (x a)) (42*C) le_rfl
  obtain ⟨p,hp,hcost,hs⟩ := Preload.sweep hW hw x f (fun a => hcov a a.isLt) (42*C) le_rfl
  refine ⟨f,p,⟨⟨d,hd,hf⟩,hinj⟩,hp,hcost,fun w hw' coins => ?_⟩
  unfold signedRecordInit
  rw [hs (fun t => w t.val) (fun t => hw' _ t.property) coins _ ?_ ?_]
  · have he := funext fun a => (hx a w).symm
    rw [he]
    rfl
  · intro i _ k hk; simp [hk]
  · intro i hi; omega


lemma preloadCost_le (C W : ℕ) :
    42*C * preloadCellCost (42*C) W ≤ 6 * signedArgmaxCost C W := by
  unfold preloadCellCost sramAluCost sramMulCost signedArgmaxCost
  ring_nf
  omega

/-- The word width and memory length also fit the same polynomial budget. -/
lemma normWidth_le (hC : 1 ≤ C) (L : ℝ) :
    42*C ≤ normWidth C L ∧ normWidth C L ≤ signedArgmaxCost C (normWidth C L) := by
  constructor
  · unfold normWidth; omega
  · let W := normWidth C L
    have h : W ≤ sramWordWidth W := le_max_right _ _
    have ht : sramWordWidth W ≤ (25*C+16)*sramWordWidth W :=
      Nat.le_mul_of_pos_left _ (by omega)
    change W ≤ signedArgmaxCost C W
    unfold signedArgmaxCost
    omega

/-- Postprocessing begins at a dense array of distinct signed integer records.
Only the input/output convention refers to the real scale. The program itself
uses integer instructions throughout, including the load and unpack stages. -/
def IsPreloadedArgmax (H : FermionicObjective n) (ε : ℝ) (b : ℕ)
    (g : (Finset (Fin (2*n)) → ℝ) →
      (ExcitationCandidate n isOcc → ℝ) × ExcitationCandidate n isOcc) : Prop :=
  let C := Fintype.card (ExcitationCandidate n isOcc)
  let W := normWidth C (H.lambdaH/ε)
  ∃ (e : Fin C ≃ ExcitationCandidate n isOcc)
    (f : Fin (42*C) → Option (PreloadWord n)) (p : SRamProg 15 (42*C) W),
    let P := realizedDetRAM n 1 p
    IsPackedWordList f ∧ sramMaxCoins p = 0 ∧ isPureCliffordStatic P ∧
    (∀ st, AllExecutedCircuitsPureClifford P st) ∧
    P.worstCopies = 0 ∧ P.worstPeakQubits = 0 ∧ P.worstGates = 0 ∧ P.worstBitOps ≤ b ∧
    ∀ w, let init := signedRecordInit W f (normInput H ε w)
         let st := sramFinalState p (fun _ => false) init
         P.toCosted init = .halt st (sramBitOps p (fun _ => false) init) 0 ∧
         ∃ h : (st.regs 0).val < C,
           g w = ((fun c => H.lambdaH * ((signedArgmaxOut st (e.symm c) : ℝ) /
             (4 * 2^normBits (H.lambdaH/ε)))), e ⟨_,h⟩)

theorem IsNormalizedArgmax.preload {H : FermionicObjective n} {ε : ℝ} {b : ℕ}
    {g : (Finset (Fin (2*n)) → ℝ) →
      (ExcitationCandidate n isOcc → ℝ) × ExcitationCandidate n isOcc}
    (hg : IsNormalizedArgmax H ε b g) :
    let C := Fintype.card (ExcitationCandidate n isOcc)
    let W := normWidth C (H.lambdaH/ε)
    IsPreloadedArgmax H ε (6 * signedArgmaxCost C W + b) g := by
  intro C W
  obtain ⟨e,p,hp,_,_,_,_,_,hc,hr⟩ := hg
  have hW : 42*C < 2^W :=
    lt_of_le_of_lt (show 42*C ≤ W by unfold W normWidth; omega) Nat.lt_two_pow_self
  have hw : 2 < 2^W :=
    lt_of_le_of_lt (show 2 ≤ W by unfold W normWidth; omega) Nat.lt_two_pow_self
  obtain ⟨f,q,hf,hq,hcost,hload⟩ := signedArgmaxPreload hW hw e
  let r := SRamProg.seq q p
  have hcoin : sramMaxCoins r = 0 := by simp [r,sramMaxCoins,hp,hq]
  obtain ⟨ha,hd,hcp,hw',hgate,hbit,hout⟩ := realizedDetRAM_spec n 1 r hcoin
  refine ⟨e,f,r,hf,hcoin,ha,hd,hcp,hw',hgate,hbit.le.trans ?_,fun w => ⟨hout _,?_⟩⟩
  · exact Nat.add_le_add (hcost.trans (preloadCost_le C W)) hc
  · dsimp only [r]
    rw [Preload.seqFinal,hload _ (fun T _ => normInput_fits H ε C w T)]
    exact (hr w).2


theorem IsNormalizedArgmax.preload_poly {H : FermionicObjective n} {ε : ℝ} {b : ℕ}
    {g : (Finset (Fin (2*n)) → ℝ) →
      (ExcitationCandidate n isOcc → ℝ) × ExcitationCandidate n isOcc}
    (hg : IsNormalizedArgmax H ε b g) (hL : 1 ≤ H.lambdaH / ε)
    (hb : (b : ℝ) ≤ normalizedArgmaxWork n (H.lambdaH / ε)) :
    ∃ b' : ℕ, (b' : ℝ) ≤ 7 * normalizedArgmaxWork n (H.lambdaH / ε) ∧
      IsPreloadedArgmax H ε b' g := by
  refine ⟨_,?_,hg.preload⟩
  push_cast
  linarith only [hb, normCost_le n isOcc hL]

end
end WUP.FermionicPool
