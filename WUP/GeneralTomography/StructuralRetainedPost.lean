import WUP.GeneralTomography.StructuralRetainedCrossing

/-! Dynamic retained postprocessing. Registers 9 and 10 carry numerator and
denominator. Register 11 holds the bounded quotient throughout the bank scan.
All codes and all coefficients use the same program. -/
open WUP.Foundations WUP.WeakMeasurement
namespace WUP.GeneralTomography
open KeepScan
namespace KeepDynamic
variable {D W w : ℕ}

def ratio : Prog D W :=
  .seq (.instr (.mulLo 12 9 9)) <| .seq (.instr (.mulLo 13 10 10)) <|
  .seq (lit 14 65536) <| .seq (.instr (.mulLo 13 14 13)) (.instr (.divMod 11 15 12 13))

def clamp (N : ℕ) : Prog D W :=
  .seq (lit 14 N) <| .seq (.instr (.cmpLt 15 14 11)) (.ifNz 15 (lit 11 N) .nop)

def prepare (N : ℕ) : Prog D W :=
  .ifNz 10 (.seq ratio (clamp N)) (lit 11 N)

lemma ratio_spec (s : St D W) (hW : 2*w+17 ≤ W) (a d : BitWord w)
    (ha : (s.regs 9).val = wordToNat a) (hd : (s.regs 10).val = wordToNat d)
    (h : wordToNat d ≠ 0) :
    ((run ratio s).regs 11).val =
      wordToNat a * wordToNat a / (65536 * (wordToNat d * wordToNat d)) ∧
    ∀ i, (run ratio s).readMemNat i = s.readMemNat i := by
  have hsq (x : BitWord w) : wordToNat x * wordToNat x < 2^(2*w) := by
    rw [two_mul, pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt (wordToNat_lt _) (wordToNat_lt _)
  have he := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2*w ≤ W)
  have haa := (hsq a).trans_le he
  have hdd := (hsq d).trans_le he
  have hc : 65536 < 2^W := lt_of_lt_of_le (by decide : 65536 < 2^17)
    (Nat.pow_le_pow_right (by decide) (by omega))
  have hdc : 65536 * (wordToNat d * wordToNat d) < 2^W := by
    calc
      _ < 2^16 * 2^(2*w) := Nat.mul_lt_mul_of_pos_left (hsq d) (by decide : 0 < 65536)
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have hq := lt_of_le_of_lt (Nat.div_le_self _ (65536 * (wordToNat d * wordToNat d))) haa
  simp [ratio, lit, execSRamInstr, ha, hd, h, Nat.mod_eq_of_lt haa, Nat.mod_eq_of_lt hdd,
    Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hdc, Nat.mod_eq_of_lt hq]

lemma clamp_spec (s : St D W) (N : ℕ) (hn : N < 2^W) (ho : 1 < 2^W) :
    ((run (clamp N) s).regs 11).val = min N (s.regs 11).val ∧
    ∀ i, (run (clamp N) s).readMemNat i = s.readMemNat i := by
  by_cases hl : N < (s.regs 11).val
  · simp [clamp, lit, execSRamInstr, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt ho, hl, min_eq_left hl.le]
  · simp [clamp, lit, execSRamInstr, Nat.mod_eq_of_lt hn, hl, min_eq_right (le_of_not_gt hl)]

lemma prepare_spec (s : St D W) (N : ℕ) (a d : BitWord w) (hn : N < 2^W) (hW : 2*w+17 ≤ W)
    (ha : (s.regs 9).val = wordToNat a) (hd : (s.regs 10).val = wordToNat d) :
    (run (prepare N) s).regs 11 = sramWrap W (cut N a d) ∧
    ∀ i, (run (prepare N) s).readMemNat i = s.readMemNat i := by
  rw [prepare, run_if, hd, cut]
  split
  · simp [lit, execSRamInstr]
  · rename_i h
    obtain ⟨hr,hmem⟩ := ratio_spec s hW a d ha hd h
    have ho : 1 < 2^W := lt_of_lt_of_le (by decide : 1 < 2^1)
      (Nat.pow_le_pow_right (by decide) (by omega))
    obtain ⟨hc,hm⟩ := clamp_spec (run ratio s) N hn ho
    rw [run_seq]
    exact ⟨Fin.ext (by rw [hc, hr, sramWrap_val_of_lt (lt_of_le_of_lt (min_le_left _ _) hn)]),
      fun i => (hm i).trans (hmem i)⟩

def Stable (a : Prog D W) := ∀ s, (run a s).regs 11 = s.regs 11

lemma stable_seq {a b : Prog D W} (ha : Stable a) (hb : Stable b) : Stable (.seq a b) :=
  fun s => (hb (run a s)).trans (ha s)

lemma stable_if {a b : Prog D W} {i : Fin 16} (ha : Stable a) (hb : Stable b) :
    Stable (.ifNz i a b) := by
  intro s
  rw [run_if]
  split
  · apply hb
  · apply ha

lemma scan_stable (M N k : ℕ) : Stable (scan M N k : Prog D W) := by
  induction k with
  | zero => intro s; simp [scan, lit, execSRamInstr]
  | succ k ih =>
    rw [scan]
    apply stable_seq ih
    unfold step closeRun checkRun
    repeat' first | apply stable_seq | apply stable_if
    all_goals intro s; simp [lit, execSRamInstr]

def flipD (L i : ℕ) : Prog D W :=
  .seq (lit 6 i) <| .seq (.instr (.loadMem 7 6)) <|
  .seq (.instr (.mov 4 11)) <| .seq (.instr (.cmpLt 5 4 7)) <|
  .seq (lit 6 (L+i)) <| .seq (.instr (.loadMem 7 6)) <|
  .seq (.instr (.bitXor 7 7 5)) (.instr (.storeMem 6 7))

def flipsD (L : ℕ) : ℕ → Prog D W
  | 0 => .nop
  | k+1 => .seq (flipsD L k) (flipD L k)

def finishD (M L : ℕ) : Prog D W :=
  .seq (lit 4 M) <| .seq (.instr (.cmpLt 5 4 0)) <|
  .ifNz 5 (.ifNz 2 (.ifNz 1 .nop (flipsD L M)) .nop) .nop

lemma flipsD_spec (L c k : ℕ) (s : St D W) (h : s.regs 11 = sramWrap W c) :
    run (flipsD L k) s = run (flips L c k) s ∧ (run (flips L c k) s).regs 11 = s.regs 11 := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    rw [flipsD, flips, run_seq, run_seq, ih.1]
    simp [flipD, flipOne, lit, execSRamInstr, ih.2, h]

lemma finishD_spec (M L c : ℕ) (s : St D W) (h : s.regs 11 = sramWrap W c) :
    run (finishD M L) s = run (finish M L c) s := by
  rw [finishD, finish, run_seq, run_seq, run_seq, run_seq]
  generalize ht : run (.instr (.cmpLt 5 4 0)) (run (lit 4 M) s) = t
  have h' : t.regs 11 = sramWrap W c := by rw [← ht]; simp [lit, execSRamInstr, h]
  simp only [run_if, (flipsD_spec L c M t h').1]

end KeepDynamic
open KeepDynamic

def sramKeepPostDynamic (M P N W : ℕ) : SRamProg 16 (M+P+M) W :=
  .seq (prepare N) (.seq (scan M N (M+P)) (finishD M (M+P)))

theorem sramKeepPostDynamic_spec {M P N W w : ℕ} (num den : BitWord w) (σ : PeelingSigns M)
    (b : BankBits M P) (s : SRamState 16 (M+P+M) W) (hw : 17 ≤ w) (hn : N < 2^w)
    (h : M+P+M+M+N+2 < 2^W) (hW : 2*w+17 ≤ W)
    (ha : (s.regs 9).val = wordToNat num) (hd : (s.regs 10).val = wordToNat den)
    (hb : ∀ i : Fin (M+P), (s.readMemNat i.val).val = (b i).toNat)
    (hs : ∀ i : Fin M, (s.readMemNat (M+P+i.val)).val = (σ i).toNat) (i : Fin M) :
    ((sramFinalState (sramKeepPostDynamic M P N W) (fun _ => false) s).readMemNat
      (M+P+i.val)).val = ((ramKeepPeelingUpdate M w σ num den
        (fun j => natToWord w (keepBankDecode M P N b j).val)).val i).toNat := by
  obtain ⟨hc,hm⟩ := prepare_spec s N num den (by omega) hW ha hd
  let t := run (prepare N) s
  have h' : (run (scan M N (M+P)) t).regs 11 = sramWrap W (cut N num den) :=
    (scan_stable M N (M+P) t).trans hc
  change ((run (sramKeepPostDynamic M P N W) s).readMemNat _).val = _
  rw [sramKeepPostDynamic, run_seq, run_seq, finishD_spec _ _ _ _ h']
  exact sramKeepPost_spec num den σ b t hw hn h
    (fun j => by unfold t; rw [hm, hb]) (fun j => by unfold t; rw [hm, hs]) i

theorem sramKeepPostDynamic_worst (M P N W : ℕ) :
    sramWorstBitOps (sramKeepPostDynamic M P N W) ≤
      (M+P+M+1) * (64 * (sramAluCost W + sramMemOpCost (M+P+M) W)) +
        16 * (sramMulCost W + sramAluCost W) := by
  have hf (c k : ℕ) : sramWorstBitOps (flipsD (M+P) k : Prog (M+P+M) W) =
      sramWorstBitOps (flips (M+P) c k : Prog (M+P+M) W) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [flipsD, flips, sramWorstBitOps, sramWorstBitOps, ih]
      rfl
  have h := sramKeepPost_worst M P N W 0 Fin.elim0 Fin.elim0
  have hw : sramAluCost W = 4 * sramWordWidth W := rfl
  simp only [sramKeepPost, finish, sramWorstBitOps] at h
  rw [sramKeepPostDynamic, sramWorstBitOps, Nat.add_comm]
  apply Nat.add_le_add
  · simp only [finishD, sramWorstBitOps, hf (cut N (w := 0) Fin.elim0 Fin.elim0)]
    exact h
  · simp only [prepare, ratio, clamp, lit, sramWorstBitOps, sramInstrCost]
    omega

theorem sramKeepPostDynamic_coins (M P N W : ℕ) :
    sramMaxCoins (sramKeepPostDynamic M P N W) = 0 := by
  have h := sramKeepPost_coins M P N W 0 Fin.elim0 Fin.elim0
  rw [sramKeepPost, sramMaxCoins] at h
  have hscan := (Nat.add_eq_zero_iff.mp h).1
  have hf (k : ℕ) : sramMaxCoins (flipsD (M+P) k : Prog (M+P+M) W) = 0 := by
    induction k <;> simp_all [flipsD, flipD, lit, sramMaxCoins, sramInstrCoins]
  simp [sramKeepPostDynamic, prepare, ratio, clamp, hscan, finishD, lit,
    sramMaxCoins, sramInstrCoins, hf]

theorem sramKeepPostDynamic_nodes (M P N W : ℕ) :
    KeepSeed.syntaxNodes (sramKeepPostDynamic M P N W) = 37 + 30*(M+P) + 16*M := by
  have hs (k : ℕ) : KeepSeed.syntaxNodes (scan M N k : Prog (M+P+M) W) = 5 + 30*k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [scan, step, closeRun, inc, checkRun, lit, KeepSeed.syntaxNodes, ih]
      omega
  have hf (k : ℕ) : KeepSeed.syntaxNodes (flipsD (M+P) k : Prog (M+P+M) W) = 1 + 16*k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [flipsD, flipD, lit, KeepSeed.syntaxNodes, ih]
      omega
  simp only [sramKeepPostDynamic, prepare, ratio, clamp, finishD, lit, KeepSeed.syntaxNodes, hs, hf]
  omega

end WUP.GeneralTomography
