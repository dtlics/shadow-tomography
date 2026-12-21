import WUP.PauliTomography.UniformRetry

/-! # Padded voting and counter transitions on bounded RAM -/
namespace WUP.PauliTomography.UniformRetry
open WUP.Foundations

variable {M N W L : ℕ}

def loadAt (a : ℕ) (r : Fin 8) : Prog N W :=
  .seq (.instr (.loadConst 1 (sramWrap W a))) (.instr (.loadMem r 1))

def masked (ν T : ℕ) (a : Fin M → ℕ) (i : Fin M) (maskAddr : ℕ) : Prog N W :=
  .seq (loadAt maskAddr 0) (.ifNz 0 (positions ν T a i) (.instr (.loadConst 0 (sramZero W))))

def advance (countAddr maskAddr presentAddr : ℕ) : Prog N W :=
  .seq (loadAt maskAddr 0) <|
  .seq (.ifNz 0 (loadAt presentAddr 2) (.instr (.loadConst 2 (sramWrap W 1)))) <|
  .seq (loadAt countAddr 3) (.instr (.addMod 0 3 2))

def paddedMask (active : Fin L → Bool) (i : Fin (max 2 L)) : Bool :=
  if h : i.val < L then active ⟨i,h⟩ else false

def present (votes : Fin L → Option Bool) (i : Fin (max 2 L)) : Bool :=
  if h : i.val < L then (votes ⟨i,h⟩).isSome else false

def update (active : Fin L → Bool) (v : Fin (max 2 L) → ℕ)
    (votes : Fin L → Option Bool) (i : Fin (max 2 L)) : ℕ :=
  v i + if (if h : i.val < L then
      if active ⟨i,h⟩ = true then (votes ⟨i,h⟩).isSome else true
    else true) then 1 else 0

def alloc (ν : ℕ) (active : Fin L → Bool) (v : Fin (max 2 L) → ℕ)
    (i : Fin (max 2 L)) : ℕ :=
  if h : i.val < L then
    if active ⟨i,h⟩ = true then pauliPosCountInt (max 2 L) ν (Finset.univ.sup v) v i else 0
  else 0

theorem update_bound {T t : ℕ} (active : Fin L → Bool) (v : Fin (max 2 L) → ℕ)
    (votes : Fin L → Option Bool) (hv : ∀ i, v i + (t+1) ≤ T) :
    ∀ i, update active v votes i + t ≤ T := by
  intro i
  have := hv i
  unfold update
  split_ifs <;> omega

variable (c : ℕ → Bool) (s : State N W)

private lemma read_congr {u : State N W} (h : u.mem = s.mem) :
    u.readMemNat = s.readMemNat := by
  funext a; simp [SRamState.readMemNat,h]

private lemma loadAt_spec {a : ℕ} (r : Fin 8) (ha : a < 2^W) :
    let u := sramFinalState (loadAt a r) c s
    u.mem = s.mem ∧ u.regs r = s.readMemNat a ∧
      ∀ j, j ≠ 1 → j ≠ r → u.regs j = s.regs j := by
  simp [loadAt,sramFinalState,execSRam,execSRamInstr,SRamState.setReg,
    SRamState.readMemNat,Nat.mod_eq_of_lt ha]
  intros; simp_all

theorem masked_spec {ν T : ℕ} (hw : width (max 2 L) N ν T ≤ W)
    (active : Fin L → Bool) (a v : Fin (max 2 L) → ℕ) (i : Fin (max 2 L))
    (ha : ∀ j, a j < N) (hv : ∀ j, v j ≤ T)
    (hr : ∀ j, (s.readMemNat (a j)).val = v j) {b : ℕ} (hb : b < N)
    (hm : (s.readMemNat b).val = (paddedMask active i).toNat) :
    let u := sramFinalState (masked ν T a i b) c s
    u.mem = s.mem ∧ (u.regs 0).val = alloc ν active v i := by
  have hw' : N < 2^W := by unfold width at hw; have : W < 2^W := Nat.lt_two_pow_self; omega
  let u := sramFinalState (loadAt b 0) c s
  have h := loadAt_spec c s 0 (hb.trans hw')
  have h0 : (u.regs 0).val = (paddedMask active i).toNat := (congrArg Fin.val h.2.1).trans hm
  have hp := positions_spec c u hw a v i ha hv (by
    intro j; rw [read_congr s h.1]; exact hr j)
  have he : alloc ν active v i =
      if (paddedMask active i).toNat ≠ 0 then pauliPosCountInt (max 2 L) ν (Finset.univ.sup v) v i else 0 := by
    by_cases hi : i.val < L
    · cases h : active ⟨i.val,hi⟩ <;> simp [alloc,paddedMask,hi,h]
    · simp [alloc,paddedMask,hi]
  rw [he, ← h0]
  change (sramFinalState (.ifNz 0 (positions ν T a i) (.instr (.loadConst 0 (sramZero W)))) c u).mem = _ ∧
    ((sramFinalState (.ifNz 0 (positions ν T a i) (.instr (.loadConst 0 (sramZero W)))) c u).regs 0).val = _
  by_cases hn : (u.regs 0).val ≠ 0
  · simp only [sramFinalState,execSRam,ite_eq_left hn]
    exact ⟨hp.1.trans h.1,hp.2⟩
  · simp only [sramFinalState,execSRam,hn,↓reduceIte,execSRamInstr,
      SRamState.setReg,Function.update_self,sramZero_val,and_true]
    exact h.1

theorem advance_spec {a b d : ℕ} (ha : a < 2^W) (hb : b < 2^W) (hd : d < 2^W)
    (h1 : 1 < 2^W)
    (active : Fin L → Bool) (v : Fin (max 2 L) → ℕ) (votes : Fin L → Option Bool)
    (i : Fin (max 2 L))
    (hv : (s.readMemNat a).val = v i)
    (hm : (s.readMemNat b).val = (paddedMask active i).toNat)
    (hp : (s.readMemNat d).val = (present votes i).toNat)
    (hfit : v i + 1 < 2^W) :
    let u := sramFinalState (advance a b d) c s
    u.mem = s.mem ∧ (u.regs 0).val = update active v votes i := by
  let u := sramFinalState (loadAt b 0) c s
  let p : Prog N W := .ifNz 0 (loadAt d 2) (.instr (.loadConst 2 (sramWrap W 1)))
  let t := sramFinalState p c u
  have h := loadAt_spec c s 0 hb
  have h0 : (u.regs 0).val = (paddedMask active i).toNat := (congrArg Fin.val h.2.1).trans hm
  have ht : t.mem = s.mem ∧ (t.regs 2).val =
      if (paddedMask active i).toNat ≠ 0 then (present votes i).toNat else 1 := by
    rw [← h0]
    by_cases hn : (u.regs 0).val ≠ 0
    · simp only [t,p,sramFinalState,execSRam,ite_eq_left hn]
      have h' := loadAt_spec c u 2 hd
      exact ⟨h'.1.trans h.1,(congrArg Fin.val h'.2.1).trans (by rw [read_congr s h.1]; exact hp)⟩
    · simp only [t,p,sramFinalState,execSRam,hn,↓reduceIte,execSRamInstr,
        SRamState.setReg,Function.update_self,sramWrap_val_of_lt h1,and_true]
      exact h.1
  let z := sramFinalState (loadAt a 3) c t
  have hz := loadAt_spec c t 3 ha
  have hz3 : (z.regs 3).val = v i :=
    (congrArg Fin.val hz.2.1).trans (by rw [read_congr s ht.1]; exact hv)
  refine ⟨hz.1.trans ht.1,?_⟩
  change ((z.regs 3).val + (z.regs 2).val) % 2^W = _
  rw [hz3, show z.regs 2 = t.regs 2 from hz.2.2 2 (by decide) (by decide), ht.2]
  have hfit0 : v i < 2^W := by omega
  by_cases hi : i.val < L
  · cases hA : active ⟨i.val,hi⟩ <;> cases hV : votes ⟨i.val,hi⟩ <;>
      simp [paddedMask,present,update,hi,hA,hV,Nat.mod_eq_of_lt hfit0,Nat.mod_eq_of_lt hfit]
  · simp [paddedMask,update,hi,Nat.mod_eq_of_lt hfit]

def loadCost (N W : ℕ) := sramAluCost W + sramMemOpCost N W

def maskCost (M N W : ℕ) := loadCost N W +
  (sramWordWidth W + max (positionCost M N W) (sramAluCost W))

def updateCost (N W : ℕ) := loadCost N W +
  ((sramWordWidth W + max (loadCost N W) (sramAluCost W)) +
    (loadCost N W + sramAluCost W))

theorem masked_cost (ν T : ℕ) (a : Fin M → ℕ) (i : Fin M) (b : ℕ) :
    sramWorstBitOps (masked (N:=N) (W:=W) ν T a i b) = maskCost M N W ∧
    sramMaxCoins (masked (N:=N) (W:=W) ν T a i b) = 0 := by
  obtain ⟨h,g⟩ := positions_cost (N:=N) (W:=W) ν T a i
  simp [masked,loadAt,sramWorstBitOps,sramInstrCost,sramMaxCoins,sramInstrCoins,
    maskCost,loadCost,h,g]

theorem advance_cost (a b d : ℕ) :
    sramWorstBitOps (advance (N:=N) (W:=W) a b d) = updateCost N W ∧
    sramMaxCoins (advance (N:=N) (W:=W) a b d) = 0 := by
  simp [advance,loadAt,sramWorstBitOps,sramInstrCost,sramMaxCoins,sramInstrCoins,
    updateCost,loadCost]

/-- Padded active bits, counters, and presence bits returned by the round. -/
def frame (W : ℕ) (active : Fin L → Bool) (v : Fin (max 2 L) → ℕ)
    (votes : Fin L → Option Bool) : State (3 * max 2 L) W :=
  let m := max 2 L
  sramInitState 8 (3*m) W fun a =>
    if h : a.val < m then sramWrap W (paddedMask active ⟨a.val,h⟩).toNat
    else if g : a.val < 2*m then sramWrap W (v ⟨a.val-m,by omega⟩)
    else sramWrap W (present votes ⟨a.val-2*m,by omega⟩).toNat

def controllerWidth (L ν T : ℕ) := width (max 2 L) (3 * max 2 L) ν T

private theorem frame_reads (ν T : ℕ) (active : Fin L → Bool) (v : Fin (max 2 L) → ℕ)
    (votes : Fin L → Option Bool) (hv : ∀ i, v i ≤ T) (i : Fin (max 2 L)) :
    let m := max 2 L
    let u := frame (controllerWidth L ν T) active v votes
    (u.readMemNat i.val).val = (paddedMask active i).toNat ∧
    (u.readMemNat (m+i.val)).val = v i ∧
    (u.readMemNat (2*m+i.val)).val = (present votes i).toNat := by
  intro m u
  have hi : i.val < m := i.isLt
  have hm : 0 < 3*m := by omega
  have hw : T + 1 < 2^(controllerWidth L ν T) := by
    refine lt_of_le_of_lt ?_ Nat.lt_two_pow_self
    unfold controllerWidth width; omega
  have h1 : 1 < 2^(controllerWidth L ν T) := by omega
  have hbit : ∀ b : Bool, b.toNat < 2^(controllerWidth L ν T) := by
    intro b; cases b
    · exact Nat.two_pow_pos _
    · exact h1
  have hval : v i < 2^(controllerWidth L ν T) := by have := hv i; omega
  have hi2 : m+i.val < 2*m := by omega
  have hi3 : 2*m+i.val < 3*m := by omega
  have hn : ¬m+i.val < m := by omega
  have hn2 : ¬2*m+i.val < m := by omega
  have hn3 : ¬2*m+i.val < 2*m := by omega
  dsimp only [m] at *
  simp only [u, frame,SRamState.readMemNat,sramInitState,dite_eq_left hm,
    Nat.mod_eq_of_lt (show i.val < 3*max 2 L by omega), Nat.mod_eq_of_lt (show max 2 L+i.val < 3*max 2 L by omega),
    Nat.mod_eq_of_lt hi3, dite_eq_left hi,dite_eq_right hn,dite_eq_left hi2,
    dite_eq_right hn2,dite_eq_right hn3,Nat.add_sub_cancel_left,Fin.eta,
    sramWrap_val_of_lt (hbit _), sramWrap_val_of_lt hval, and_self]

def runAlloc (ν T : ℕ) (active : Fin L → Bool) (v : Fin (max 2 L) → ℕ)
    (i : Fin (max 2 L)) : ℕ :=
  ((sramFinalState (masked ν T (fun j => max 2 L + j.val) i i.val) (fun _ => false)
    (frame (controllerWidth L ν T) active v (fun _ => none))).regs 0).val

def runUpdate (ν T : ℕ) (active : Fin L → Bool) (v : Fin (max 2 L) → ℕ)
    (votes : Fin L → Option Bool) (i : Fin (max 2 L)) : ℕ :=
  ((sramFinalState (advance (max 2 L + i.val) i.val (2*max 2 L+i.val)) (fun _ => false)
    (frame (controllerWidth L ν T) active v votes)).regs 0).val

theorem runAlloc_eq (ν T : ℕ) (active : Fin L → Bool) (v : Fin (max 2 L) → ℕ)
    (hv : ∀ i, v i ≤ T) : runAlloc ν T active v = alloc ν active v := by
  funext i
  have hr := frame_reads ν T active v (fun _ => none) hv
  exact (masked_spec (fun _ => false) (frame (controllerWidth L ν T) active v (fun _ => none))
    (ν:=ν) (T:=T) le_rfl active (fun j => max 2 L + j.val) v i (by intro j; omega) hv
    (fun j => (hr j).2.1) (b := i.val) (by omega) (hr i).1).2

theorem runUpdate_eq {T t : ℕ} (ν : ℕ) (active : Fin L → Bool) (v : Fin (max 2 L) → ℕ)
    (votes : Fin L → Option Bool) (hv : ∀ i, v i + (t+1) ≤ T) :
    runUpdate ν T active v votes = update active v votes := by
  funext i
  have hr := frame_reads ν T active v votes (by intro j; have := hv j; omega) i
  have hw : T + 3 * max 2 L + 1 < 2^(controllerWidth L ν T) := by
    refine lt_of_le_of_lt ?_ Nat.lt_two_pow_self
    unfold controllerWidth width; omega
  have := hv i
  exact (advance_spec (fun _ => false) (frame (controllerWidth L ν T) active v votes)
    (a:=max 2 L + i.val) (b:=i.val) (d:=2*max 2 L+i.val)
    (by omega) (by omega) (by omega) (by omega) active v votes i
    hr.2.1 hr.1 hr.2.2 (by omega)).2

end WUP.PauliTomography.UniformRetry
