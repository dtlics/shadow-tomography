import WUP.Foundations.StructuralResetTrees


noncomputable section
namespace WUP.PauliTomography
open WUP.Foundations AdaptiveBatchProtocol RealizedResetProtocol
variable {n B R N W C G Q D : ℕ} {Out : Type}

def resetReadCost (N W : ℕ) := sramAluCost W + sramMemOpCost N W + sramWordWidth W
def resetTreeUnit (N W : ℕ) := resetReadCost N W + sramMemOpCost N W + 1

private def fits (P : RealizedResetProtocol n B R N W) (c g q b : ℕ) :=
  P.worstCopies ≤ c ∧ P.worstGates ≤ g ∧ P.worstPeakQubits ≤ q ∧ P.worstBitOps ≤ b

private def loadAt (r : Fin R) (a : ℕ) : SRamProg R N W :=
  .seq (.instr (.loadConst r (sramWrap W a))) (.instr (.loadMem r r))

private def branch (r : Fin R) (a : ℕ) (t e : RealizedResetProtocol n B R N W) :=
  runSRam (loadAt r a) (ifRegNz r t e)

private lemma branch_eval (r : Fin R) (a : ℕ) (ha : a < 2^W)
    (t e : RealizedResetProtocol n B R N W) (s : SRamState R N W) :
    ∃ z : SRamState R N W, z.mem = s.mem ∧
      (branch r a t e).toAdaptive s =
        (if (s.readMemNat a).val ≠ 0 then t else e).toAdaptive z := by
  let z := (execSRam (loadAt r a) (fun _ => false) s).1
  have hz : (z.regs r).val = (s.readMemNat a).val := by
    simp [z, loadAt, execSRam, execSRamInstr, SRamState.setReg,
      SRamState.readMemNat, Nat.mod_eq_of_lt ha]
  refine ⟨z, rfl, ?_⟩
  have hc : sramMaxCoins (loadAt r a : SRamProg R N W) = 0 := rfl
  unfold branch toAdaptive toCosted
  rw [toCostedK, ite_eq_left hc, addRootBitOps_toProtocol, toCostedK, addRootBitOps_toProtocol]
  change CostedBatchProtocol.toProtocol (if (z.regs r).val ≠ 0 then _ else _) = _
  rw [hz]
  split <;> rfl

private lemma dispatch (r : Fin R) (q a : ℕ) (ha : a + q ≤ 2^W)
    (p : QubitVec q → RealizedResetProtocol n B R N W)
    (hp : ∀ y, fits (p y) C G Q D) :
    ∃ P : RealizedResetProtocol n B R N W, fits P C G Q (D + q * resetReadCost N W) ∧
      ∀ (s : SRamState R N W) (y : QubitVec q),
        (∀ i, (s.readMemNat (a + i.val)).val = (y i).val) →
        ∃ z : SRamState R N W, z.mem = s.mem ∧ P.toAdaptive s = (p y).toAdaptive z := by
  induction q generalizing a with
  | zero =>
    refine ⟨p 0, by simpa using hp 0, fun s y _ => ⟨s, rfl, ?_⟩⟩
    rw [Subsingleton.elim y 0]
  | succ q ih =>
    choose k hk he using fun b : Qubit =>
      ih (a+1) (by omega) (fun v => p (Fin.cons b v)) (fun _ => hp _)
    refine ⟨branch r a (k 1) (k 0), ?_, ?_⟩
    · have ht := hk 1
      have hf := hk 0
      simp only [fits, branch, worstCopies, worstGates, worstPeakQubits, worstBitOps,
        loadAt, sramWorstBitOps, sramInstrCost, Nat.succ_mul, resetReadCost] at *
      omega
    intro s y hy
    obtain ⟨z, hz, heq⟩ := branch_eval r a (by omega) (k 1) (k 0) s
    have hy0 : (s.readMemNat a).val = (y 0).val := by simpa using hy 0
    have hb : (if (s.readMemNat a).val ≠ 0 then k 1 else k 0) = k (y 0) := by
      rw [hy0]
      generalize y 0 = b
      fin_cases b <;> rfl
    obtain ⟨u, hu, he'⟩ := he (y 0) z (Fin.tail y) (by
      intro i
      have hid : a+1+i.val = a+i.succ.val := by simp; omega
      rw [hid]
      simpa [Fin.tail, SRamState.readMemNat, hz] using hy i.succ)
    rw [Fin.cons_self_tail] at he'
    exact ⟨u, hu.trans hz, by rw [heq, hb, he']⟩


private def bitIso (q : ℕ) : QubitVec q ≃ BitWord q :=
  Equiv.piCongrRight fun _ => (show Qubit ≃ Bool from
    { toFun := fun x => decide (x = 1)
      invFun := fun b => if b then 1 else 0
      left_inv := by intro x; fin_cases x <;> decide
      right_inv := by intro b; cases b <;> decide })

private def zeroLayout (n : ℕ) : (Fin 0 → QubitVec n) ≃ QubitVec (0*n) := by
  rw [zero_mul]
  exact Equiv.ofUnique _ _

private def fairStep (n B q : ℕ) : RealizedResetStep n B where
  k := 0
  hk := Nat.zero_le _
  stepBits := q
  stepPOVM := CostedBatchProtocol.reindexPOVM (bitIso q) (realizedCoinPOVM n q)
  stepGateCount := 0
  stepLiveQubits := 0
  stepBitOps := q
  layout := zeroLayout n
  wires := by
    have hi : IsEmpty (Fin (0*n)) := by rw [zero_mul]; infer_instance
    exact ⟨Equiv.equivOfIsEmpty _ _, fun _ i => Fin.elim0 i⟩
  cert := by
    let child := fun b : BitWord q => fun y : QubitVec q =>
      if b = bitIso q y then (1 : Matrix (Fin 0 → QubitVec n) (Fin 0 → QubitVec n) ℂ) else 0
    have sub : ∀ b, ResetEffects (zeroLayout n) (child b) 0 0 0 := by
      intro b
      have h := ResetEffects.readout (zeroLayout n) (child b) (fun _ => (bitIso q).symm b)
        (by
          intro y x z
          by_cases h : b = bitIso q y <;> simp [child, Matrix.one_apply, Equiv.symm_apply_eq, h])
      simpa using h
    refine ResetEffects.coin child sub ?_
    intro y
    change (((1 : ℝ) / 2 ^ q) • (1 : HermitianMat (Fin 0 → QubitVec n) ℂ)).mat = _
    rw [HermitianMat.mat_smul, HermitianMat.mat_one]
    simp [child]
    ext i j
    simp [Matrix.smul_apply, Complex.real_smul]

private lemma fair_expect (q : ℕ) (ρ : MState (QubitVec n)) (f : BitWord q → ℝ) :
    probExpect ((fairStep n B q).stepPOVM.measure (ρ ⊗ᴹ^ 0)) (fun y => f (bitIso q y)) =
      probExpect (ramUnifBitWordDist q) f := by
  rw [← realizedCoinPOVM_measure n q (ρ ⊗ᴹ^ 0)]
  exact Equiv.sum_comp (bitIso q) (fun b =>
    ((realizedCoinPOVM n q).measure (ρ ⊗ᴹ^ 0) b : ℝ) * f b)



private def correct (read : SRamState R N W → Out) (lo hi : ℕ)
    (s : SRamState R N W) (P : AdaptiveBatchProtocol (QubitVec n) (SRamState R N W) B)
    (E : MState (QubitVec n) → (Out → ℝ) → ℝ) : Prop :=
  (∀ τ : P.Transcript, ∀ j : ℕ, lo ≤ j → j < hi →
    (transcriptOut τ).readMemNat j = s.readMemNat j) ∧
  ∀ ρ f, probExpect (P.transcriptLaw (iidSupply ρ)) (fun τ => f (read (transcriptOut τ))) =
    E ρ f

/-- Helper lemma: reading back memory after `writeMeasBits` recovers the exact `q` measured bits
    at `[outAddr, outAddr + q)` and leaves all other memory cells untouched. -/
private lemma writeMeasBits_mem {R M_mem W q : ℕ} (hW : 1 ≤ W) (outAddr : ℕ)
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
private lemma writeMeasBits_readMemNat {R M_mem W q : ℕ} (hW : 1 ≤ W) (outAddr : ℕ)
    (hfit : outAddr + q ≤ M_mem) (y : QubitVec q) (st : SRamState R M_mem W) (i : Fin q) :
    ((writeMeasBits outAddr y st).readMemNat (outAddr + i.val)).val = (y i).val := by
  have hi := i.isLt
  have hM_pos : 0 < M_mem := by omega
  have hltM : outAddr + i.val < M_mem := by omega
  simp only [SRamState.readMemNat, dite_eq_left hM_pos, Nat.mod_eq_of_lt hltM]
  exact (writeMeasBits_mem hW outAddr hfit y st).1 i

private lemma compileNode {lo hi post k g q m b d : ℕ}
    (read : SRamState R N W → Out) (r : Fin R) (hW : 1 ≤ W)
    (hN : N ≤ 2^W) (hlo : lo ≤ N) (hhi : hi ≤ N) (hD : D ≤ lo)
    (hk : k ≤ B) (M : POVM (QubitVec m) (Fin k → QubitVec n))
    (ctor : RealizedResetProtocol n B R N W → RealizedResetProtocol n B R N W)
    (hc : k ≤ C) (hg : g ≤ G) (hq : q ≤ Q) (hd : d ≤ D) (hm : m ≤ d) (hb : b ≤ d)
    (cost : ∀ p, (ctor p).worstCopies = k + p.worstCopies ∧
      (ctor p).worstGates = g + p.worstGates ∧ (ctor p).worstPeakQubits = max q p.worstPeakQubits ∧
      (ctor p).worstBitOps = m * sramMemOpCost N W + b + p.worstBitOps)
    (sem : ∀ p s, (ctor p).toCosted s =
      CostedBatchProtocol.measure hk M g 0 (m * sramMemOpCost N W + b) q
        (fun y => p.toCosted (writeMeasBits 0 y s)))
    (E : QubitVec m → MState (QubitVec n) → (Out → ℝ) → ℝ)
    (ih : ∀ y, ∃ p : RealizedResetProtocol n B R N W,
      fits p (C-k) (G-g) Q (post + (D-d)*resetTreeUnit N W) ∧
      ∀ s, correct read lo hi s (p.toAdaptive s) (E y)) :
    ∃ P : RealizedResetProtocol n B R N W, fits P C G Q (post + D*resetTreeUnit N W) ∧
      ∀ s, correct read lo hi s (P.toAdaptive s)
        (fun ρ f => probExpect (M.measure (ρ ⊗ᴹ^ k)) (fun y => E y ρ f)) := by
  choose p hp he using ih
  obtain ⟨u, hu, hu'⟩ := dispatch r m 0 (by omega) p hp
  refine ⟨ctor u, ?_, fun s => ?_⟩
  · obtain ⟨c1,c2,c3,c4⟩ := cost u
    have h1 := Nat.mul_le_mul_right (resetReadCost N W) hm
    have h2 := Nat.mul_le_mul_right (sramMemOpCost N W) hm
    have h3 : D*resetTreeUnit N W = (D-d)*resetTreeUnit N W +
        d*resetReadCost N W + d*sramMemOpCost N W + d := by
      conv => lhs; lhs; rw [← Nat.sub_add_cancel hd]
      rw [Nat.add_mul]
      unfold resetTreeUnit
      ring
    unfold fits at hu ⊢
    omega


  have hs : ∀ y, correct read lo hi s (u.toAdaptive (writeMeasBits 0 y s)) (E y) := by
    intro y
    obtain ⟨z,hz,hzu⟩ := hu' (writeMeasBits 0 y s) y (writeMeasBits_readMemNat hW 0 (by omega) y s)
    rw [hzu]
    refine ⟨fun τ j hj hj' => ((he y z).1 τ j hj hj').trans ?_, (he y z).2⟩
    have hjN : j < N := by omega
    have heq := (writeMeasBits_mem hW 0 (by omega) y s).2.1 ⟨j,hjN⟩ (.inr (by simp; omega))
    simpa [SRamState.readMemNat, Nat.zero_lt_of_lt hjN, Nat.mod_eq_of_lt hjN, hz] using heq
  unfold toAdaptive
  rw [sem]
  constructor
  · intro τ j hj hj'
    rcases τ with ⟨i,t⟩
    exact (hs ((Fintype.equivFin (QubitVec m)).symm i)).1 t j hj hj'
  · intro ρ f
    refine (CostedBatchProtocol.measure_probExpect_out hk M g 0
      (m * sramMemOpCost N W + b) q (fun y => u.toCosted (writeMeasBits 0 y s))
      (iidSupply ρ) (fun st => f (read st))).trans ?_
    exact congrArg (probExpect (M.measure (ρ ⊗ᴹ^ k))) (funext fun y => (hs y).2 ρ f)


/-- Compile a finite measurement tree into a reset protocol. Memory below lo
is scratch. The interval [lo,hi) remains unchanged on all paths. -/
theorem compileResetFreshTree {lo hi post : ℕ} (T : ResetFreshTree n B Out)
    (ht : T.Bounds C G Q D) (hR : 1 ≤ R) (hW : 1 ≤ W) (hN : N ≤ 2^W)
    (hlo : lo ≤ N) (hhi : hi ≤ N) (hD : D ≤ lo)
    (write : Out → RealizedResetProtocol n B R N W)
    (read : SRamState R N W → Out) (clip : Out → Out)
    (hw : ∀ x, (write x).worstCopies = 0 ∧ (write x).worstGates = 0 ∧
      (write x).worstPeakQubits = 0 ∧ (write x).worstBitOps ≤ post ∧
      ∀ s, ∃ z, (write x).toAdaptive s = .halt z ∧ read z = clip x ∧
        ∀ j : ℕ, lo ≤ j → j < hi → z.readMemNat j = s.readMemNat j) :
    ∃ P : RealizedResetProtocol n B R N W, P.worstCopies ≤ C ∧ P.worstGates ≤ G ∧
      P.worstPeakQubits ≤ Q ∧ P.worstBitOps ≤ post + D * resetTreeUnit N W ∧
      (∀ s, ∀ τ : (P.toAdaptive s).Transcript, ∀ j : ℕ, lo ≤ j → j < hi →
        (transcriptOut τ).readMemNat j = s.readMemNat j) ∧
      ∀ s ρ f, probExpect ((P.toAdaptive s).transcriptLaw (iidSupply ρ))
        (fun τ => f (read (transcriptOut τ))) = T.expect ρ (f ∘ clip) := by
  suffices h : ∃ P : RealizedResetProtocol n B R N W, fits P C G Q (post+D*resetTreeUnit N W) ∧
      ∀ s, correct read lo hi s (P.toAdaptive s) (fun ρ f => T.expect ρ (f ∘ clip)) by
    obtain ⟨P,⟨hc,hg,hq,hb⟩,he⟩ := h
    exact ⟨P,hc,hg,hq,hb,fun s => (he s).1,fun s => (he s).2⟩
  let r : Fin R := ⟨0,hR⟩
  induction T generalizing C G D with
  | halt x =>
    obtain ⟨hc,hg,hq,hb,he⟩ := hw x
    refine ⟨write x, by unfold fits; omega, fun s => ?_⟩
    obtain ⟨z,hz,hr,hp⟩ := he s
    rw [hz]
    refine ⟨fun _ => hp, fun ρ f => ?_⟩
    simp [ResetFreshTree.expect, transcriptLaw, transcriptOut, probExpect_const, hr]
  | measure s next ih =>
    rw [ResetFreshTree.Bounds] at ht
    obtain ⟨hc,hg,hq,hd,h⟩ := ht
    simp only [ResetFreshTree.expect]
    exact compileNode (b := 0) read r hW hN hlo hhi hD s.hk s.stepPOVM
      (.qMeasureStatic s 0) hc hg hq hd le_rfl (Nat.zero_le _) (fun _ => ⟨rfl,rfl,rfl,rfl⟩)
      (fun _ _ => rfl) (fun y ρ f => (next y).expect ρ (f ∘ clip))
      (fun y => ih y (h y) (by omega))
  | reset s next ih =>
    rw [ResetFreshTree.Bounds] at ht
    obtain ⟨hc,hg,hq,hd,h⟩ := ht
    simp only [ResetFreshTree.expect]
    exact compileNode (b := s.stepBitOps) read r hW hN hlo hhi hD s.hk s.stepPOVM
      (.qReset s 0) hc hg hq hd (by omega) (by omega) (fun _ => ⟨rfl,rfl,rfl,rfl⟩)
      (fun _ _ => rfl) (fun y ρ f => (next y).expect ρ (f ∘ clip))
      (fun y => ih y (h y) (by omega))


  | coin q next ih =>
    rw [ResetFreshTree.Bounds] at ht
    obtain ⟨hd,h⟩ := ht
    have he := compileNode (b := q+1) (C := C) (G := G) (Q := Q) (post := post)
      (k := 0) (g := 0) (q := 0) (m := q+1)
      read r hW hN hlo hhi hD (Nat.zero_le B) (fairStep n B (q+1)).stepPOVM
      (.qReset (fairStep n B (q+1)) 0) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
      hd le_rfl le_rfl (fun _ => ⟨rfl,rfl,rfl,rfl⟩) (fun _ _ => rfl)
      (fun y ρ f => (next (bitIso (q+1) y)).expect ρ (f ∘ clip))
      (fun y => ih _ (h _) (by omega))
    obtain ⟨P,hp,he'⟩ := he
    refine ⟨P,hp,fun s => ⟨(he' s).1,fun ρ f => ((he' s).2 ρ f).trans ?_⟩⟩
    exact fair_expect (B := B) (q+1) ρ (fun y => (next y).expect ρ (f ∘ clip))

end WUP.PauliTomography



