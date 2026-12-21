import WUP.GeneralTomography.SharpRetainedH3Core
import WUP.Foundations.StructuralCostModel

/-! Structural retained-bank readout. Each delimiter writes a count into the
already consumed prefix of the input bank. A second pass updates signs only
when the entire bank was canonical, including at least one padding zero. -/

open WUP.Foundations WUP.WeakMeasurement
namespace WUP.GeneralTomography

def keepBankDecode (M P N : ℕ) (b : BankBits M P) : Fin M → Fin (N + 1) :=
  fun i =>
    if h : isValidRunCode M P N b ∧ runReadoutCount M P b i ≤ N then
      ⟨runReadoutCount M P b i, Nat.lt_succ_of_le h.2⟩
    else 0

namespace KeepScan
variable {M P N W : ℕ}

def stream (cs : List ℕ) (r : ℕ) : List Bool :=
  cs.flatMap (fun x => List.replicate x true ++ [false]) ++ List.replicate r true

lemma stream_one (cs : List ℕ) (r : ℕ) :
    stream cs (r+1) = stream cs r ++ [true] := by
  simp [stream, List.replicate_succ', List.append_assoc]

lemma stream_zero (cs : List ℕ) (r : ℕ) :
    stream (cs ++ [r]) 0 = stream cs r ++ [false] := by
  simp [stream]

lemma stream_bounds (cs : List ℕ) (r : ℕ) :
    cs.length + r ≤ (stream cs r).length := by
  suffices h : cs.length ≤ (cs.flatMap (fun x => List.replicate x true ++ [false])).length by
    simpa only [stream, List.length_append, List.length_replicate] using Nat.add_le_add_right h r
  induction cs with
  | nil => simp
  | cons a cs ih =>
    simp only [List.length_cons, List.flatMap_cons, List.length_append,
      List.length_replicate, List.length_nil]
    omega

def parse (bs : List Bool) : List ℕ × ℕ :=
  bs.foldl (fun s x => if x then (s.1, s.2 + 1) else (s.1 ++ [s.2], 0)) ([],0)

lemma parse_stream (cs : List ℕ) (r : ℕ) : parse (stream cs r) = (cs,r) := by
  induction cs using List.reverseRecOn generalizing r with
  | nil =>
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [stream_one]
      simpa [parse, List.foldl_append] using congrArg (fun p : List ℕ × ℕ => (p.1, p.2+1)) ih
  | append_singleton cs a ih =>
    induction r with
    | zero =>
      rw [stream_zero]
      simpa [parse, List.foldl_append] using congrArg (fun p : List ℕ × ℕ => (p.1 ++ [p.2], (0 : ℕ))) (ih a)
    | succ r hr =>
      rw [stream_one]
      simpa [parse, List.foldl_append] using congrArg (fun p : List ℕ × ℕ => (p.1, p.2+1)) hr

def Good (M N : ℕ) (cs : List ℕ) : Prop :=
  ∀ i (hi : i < cs.length), cs[i] ≤ if i < M then N else 0

lemma good_snoc (cs : List ℕ) (r : ℕ) :
    Good M N (cs ++ [r]) ↔ Good M N cs ∧ r ≤ (if cs.length < M then N else 0) := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, ?_⟩
    · have hh := h i (by simp; omega)
      rw [List.getElem_append_left hi] at hh
      exact hh
    · simpa using h cs.length (by simp)
  · rintro ⟨h,hr⟩ i hi
    by_cases hlt : i < cs.length
    · rw [List.getElem_append_left hlt]; exact h i hlt
    · have : i = cs.length := by simp at hi; omega
      subst i; simpa using hr

def padded (c : Fin M → ℕ) (p : ℕ) : List ℕ :=
  (List.finRange M).map c ++ List.replicate p 0

lemma padded_len (c : Fin M → ℕ) (p : ℕ) : (padded c p).length = M + p := by
  simp [padded]

lemma padded_good (c : Fin M → ℕ) (p : ℕ) (hc : ∀ i, c i ≤ N) :
    Good M N (padded c p) := by
  intro i hi
  unfold padded at *
  by_cases hl : i < M
  · rw [ite_eq_left hl, List.getElem_append_left (by simpa using hl), List.getElem_map]
    apply hc
  · rw [ite_eq_right hl, List.getElem_append_right (by simp; omega), List.getElem_replicate]

lemma stream_padded (c : Fin M → ℕ) (p : ℕ) :
    stream (padded c p) 0 = runEncodeBody M c ++ List.replicate p false := by
  induction p with
  | zero => simp [stream, padded, runEncodeBody, List.flatMap_map]
  | succ p ih =>
    have h : padded c (p+1) = padded c p ++ [0] := by simp [padded, List.replicate_succ']
    rw [h, stream_zero, ih, List.replicate_succ', List.append_assoc]

lemma padded_of_good {cs : List ℕ} (hlen : M < cs.length) (hg : Good M N cs) :
    ∃ c : Fin M → ℕ, (∀ i, c i ≤ N) ∧ cs = padded c (cs.length - M) := by
  let c : Fin M → ℕ := fun i => cs[i.val]'(by omega)
  refine ⟨c, fun i => ?_, ?_⟩
  · simpa [c, i.isLt] using hg i.val (by omega)
  · apply List.ext_getElem
    · rw [padded_len]; omega
    · intro i hi hj
      unfold padded at hj ⊢
      by_cases h : i < M
      · rw [List.getElem_append_left (by simpa using h), List.getElem_map,
          List.getElem_finRange]; rfl
      · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
        simpa [h] using hg i hi

lemma valid_iff {cs : List ℕ} {r : ℕ} {b : BankBits M P}
    (hb : stream cs r = bankToList M P b) :
    isValidRunCode M P N b = true ↔ M < cs.length ∧ Good M N cs ∧ r = 0 := by
  rw [isValidRunCode_iff]
  constructor
  · rintro ⟨c, hsum, hc, rfl⟩
    rw [bankToList_runEncodeVec c hsum, runEncodeList, ← stream_padded] at hb
    have eq := congrArg parse hb
    rw [parse_stream, parse_stream, Prod.mk.injEq] at eq
    rw [eq.1, padded_len]
    exact ⟨by rw [runEncodeBody_length]; omega, padded_good _ _ hc, eq.2⟩
  · rintro ⟨hl,hg,rfl⟩
    obtain ⟨c,hc,he⟩ := padded_of_good hl hg
    rw [he, stream_padded] at hb
    have len := congrArg List.length hb
    rw [List.length_append, List.length_replicate, bankToList_length] at len
    have hp : cs.length - M = M + P - (runEncodeBody M c).length := by omega
    rw [runEncodeBody_length] at len
    have hs : ∑ i, c i < P := by omega
    refine ⟨c, hs, hc, ?_⟩
    rw [hp] at hb
    have eq : bankToList M P b = bankToList M P (runEncodeVec M P c) := by
      rw [bankToList_runEncodeVec c hs]; exact hb.symm
    funext i
    have hh := congrArg (fun l : List Bool => l[i.val]?) eq
    have hi : i.val < (List.finRange (M+P)).length := by simp
    simpa [bankToList, List.getElem?_eq_getElem hi] using hh

abbrev Prog (D W : ℕ) := SRamProg 16 D W
abbrev St (D W : ℕ) := SRamState 16 D W
variable {D : ℕ}

def run (p : Prog D W) (s : St D W) := sramFinalState p (fun _ => false) s

@[simp] lemma run_nop (s : St D W) : run .nop s = s := rfl
@[simp] lemma run_seq (p q : Prog D W) (s : St D W) :
    run (.seq p q) s = run q (run p s) := rfl
@[simp] lemma run_instr (a : SRamInstr 16 D W) (s : St D W) :
    run (.instr a) s = execSRamInstr a (fun _ => false) s := rfl
@[simp] lemma run_if (a : Fin 16) (p q : Prog D W) (s : St D W) :
    run (.ifNz a p q) s = if (s.regs a).val = 0 then run q s else run p s := by
  simp only [run, sramFinalState, execSRam]; split <;> simp_all

@[simp] lemma reg_set (s : St D W) (a i : Fin 16) v :
    (s.setReg a v).regs i = if i = a then v else s.regs i := by
  simp [SRamState.setReg, Function.update_apply]
@[simp] lemma mem_set (s : St D W) (a : Fin 16) v (i : ℕ) :
    (s.setReg a v).readMemNat i = s.readMemNat i := rfl
@[simp] lemma reg_write (s : St D W) (a : ℕ) v (i : Fin 16) :
    (s.writeMemNat a v).regs i = s.regs i := by
  unfold SRamState.writeMemNat; split <;> rfl

lemma mem_write (s : St D W) (a : ℕ) v (i : ℕ) (ha : a < D) (hi : i < D) :
    (s.writeMemNat a v).readMemNat i = if i = a then v else s.readMemNat i := by
  have hd : 0 < D := by omega
  simp [SRamState.writeMemNat, SRamState.readMemNat, hd, SRamState.setMem,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hi, Function.update_apply, Fin.ext_iff]

def lit (a : Fin 16) (x : ℕ) : Prog D W := .instr (.loadConst a (sramWrap W x))
def inc (a : Fin 16) : Prog D W := .seq (lit 8 1) (.instr (.addMod a a 8))
def checkRun (M N : ℕ) : Prog D W :=
  .seq (lit 4 M) <| .seq (.instr (.cmpLt 5 0 4)) <|
  .seq (.ifNz 5 (lit 4 N) (lit 4 0)) <|
  .seq (.instr (.cmpLt 5 4 1)) (.ifNz 5 (lit 2 0) .nop)

def closeRun (M N : ℕ) : Prog D W :=
  .seq (checkRun M N) <| .seq (.instr (.storeMem 0 1)) <|
  .seq (inc 0) (lit 1 0)

def step (M N i : ℕ) : Prog D W :=
  .seq (lit 6 i) <| .seq (.instr (.loadMem 7 6)) <|
  .ifNz 7 (inc 1) (closeRun M N)

def scan (M N : ℕ) : ℕ → Prog D W
  | 0 => .seq (lit 0 0) (.seq (lit 1 0) (lit 2 1))
  | k+1 => .seq (scan M N k) (step M N k)

set_option maxHeartbeats 1000000 in
lemma check_spec (s : St D W) (h : M+N+2 < 2^W) :
    let t := run (checkRun M N) s
    t.regs 0 = s.regs 0 ∧ t.regs 1 = s.regs 1 ∧
    ((t.regs 2).val ≠ 0 ↔ (s.regs 2).val ≠ 0 ∧
      (s.regs 1).val ≤ if (s.regs 0).val < M then N else 0) ∧
    ∀ i, t.readMemNat i = s.readMemNat i := by
  have hm : M % 2^W = M := Nat.mod_eq_of_lt (by omega)
  have hn : N % 2^W = N := Nat.mod_eq_of_lt (by omega)
  have ho : 1 % 2^W = 1 := Nat.mod_eq_of_lt (by omega)
  by_cases h0 : (s.regs 0).val < M
  · by_cases h1 : N < (s.regs 1).val <;>
      simp [checkRun, lit, execSRamInstr, hm, hn, ho, h0, h1]
    omega
  · by_cases h1 : 0 < (s.regs 1).val <;>
      simp [checkRun, lit, execSRamInstr, hm, ho, h0, h1] <;> simp only [Fin.ext_iff, Fin.val_zero] <;> omega

structure Inv (M N : ℕ) (cs : List ℕ) (r : ℕ) (s base : St D W) : Prop where
  ptr : (s.regs 0).val = cs.length
  cnt : (s.regs 1).val = r
  ok : (s.regs 2).val ≠ 0 ↔ Good M N cs
  past : ∀ i (hi : i < cs.length), (s.readMemNat i).val = cs[i]
  future : ∀ i, cs.length ≤ i → i < D → s.readMemNat i = base.readMemNat i

variable {cs : List ℕ} {r : ℕ} {s base : St D W}

lemma Inv.set {a : Fin 16} {v} (hs : Inv M N cs r s base)
    (ha : 3 ≤ a.val) : Inv M N cs r (s.setReg a v) base := by
  have h0 : (0 : Fin 16) ≠ a := by rintro rfl; revert ha; decide
  have h1 : (1 : Fin 16) ≠ a := by rintro rfl; revert ha; decide
  have h2 : (2 : Fin 16) ≠ a := by rintro rfl; revert ha; decide
  exact ⟨by simp [h0, hs.ptr], by simp [h1, hs.cnt], by simp [h2, hs.ok], hs.past, hs.future⟩

lemma Inv.one (hs : Inv M N cs r s base) (hr : r+1 < 2^W) :
    Inv M N cs (r+1) (run (inc 1) s) base := by
  have ho : 1 % 2^W = 1 := Nat.mod_eq_of_lt (by omega)
  refine ⟨?_,?_,?_,hs.past,hs.future⟩ <;>
    simp [inc, lit, execSRamInstr, hs.ptr, hs.cnt, hs.ok, ho, Nat.mod_eq_of_lt hr]

lemma Inv.zero (hs : Inv M N cs r s base) (h : D+M+N+2 < 2^W) (hc : cs.length < D) :
    Inv M N (cs ++ [r]) 0 (run (closeRun M N) s) base := by
  obtain ⟨h0,h1,h2,hmem⟩ := check_spec (M := M) (N := N) s (by omega)
  rw [hs.ptr, hs.cnt, hs.ok] at h2
  have ho : 1 % 2^W = 1 := Nat.mod_eq_of_lt (by omega)
  have hp : (cs.length+1) % 2^W = cs.length+1 := Nat.mod_eq_of_lt (by omega)
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp [closeRun, inc, lit, execSRamInstr, h0, hs.ptr, ho, hp]
  · simp [closeRun, lit, execSRamInstr]
  · simp [closeRun, inc, lit, execSRamInstr, h2, good_snoc]
  · intro i hi
    have hi' : i < D := by simp at hi; omega
    simp only [closeRun, inc, lit, run_seq, run_instr, execSRamInstr, mem_set,
      h0, hs.ptr, h1, mem_write _ _ _ i hc hi', hmem]
    by_cases he : i = cs.length
    · subst i; simp [hs.cnt]
    · have hl : i < cs.length := by simp at hi; omega
      rw [ite_eq_right he, List.getElem_append_left hl, hs.past i hl]
  · intro i hi hi'
    have he : i ≠ cs.length := by simp at hi; omega
    simp only [closeRun, inc, lit, run_seq, run_instr, execSRamInstr, mem_set,
      h0, hs.ptr, h1, mem_write _ _ _ i hc hi', hmem, ite_eq_right he]
    exact hs.future i (by simp at hi; omega) hi'

lemma scan_spec (b : BankBits M P) (s : St D W) (h : D+M+N+2 < 2^W) (hd : M+P ≤ D)
    (hb : ∀ i : Fin (M+P), (s.readMemNat i.val).val = (b i).toNat)
    (k : ℕ) (hk : k ≤ M+P) :
    ∃ cs r, stream cs r = (bankToList M P b).take k ∧ Inv M N cs r (run (scan M N k) s) s := by
  induction k with
  | zero =>
    have ho : 1 % 2^W = 1 := Nat.mod_eq_of_lt (by omega)
    refine ⟨[],0,by simp [stream], ?_,?_,?_,?_,?_⟩ <;>
      simp [scan, lit, execSRamInstr, ho, Good]
  | succ k ih =>
    obtain ⟨cs,r,hs,hinv⟩ := ih (by omega)
    have hl := stream_bounds cs r
    rw [hs, List.length_take, bankToList_length, min_eq_left (by omega)] at hl
    let i : Fin (M+P) := ⟨k, hk⟩
    let t := run (scan M N k) s
    let u := (t.setReg 6 (sramWrap W k)).setReg 7 (s.readMemNat k)
    have hu : Inv M N cs r u s :=
      (hinv.set (a := 6) (v := sramWrap W k) (by decide)).set (by decide)
    have he : run (scan M N (k+1)) s =
        if (b i).toNat = 0 then run (closeRun M N) u else run (inc 1) u := by
      have hm : k % 2^W = k := Nat.mod_eq_of_lt (by omega)
      have he := hb i
      change (s.readMemNat k).val = _ at he
      simp [scan, step, lit, execSRamInstr, hm, hinv.future k (by omega) (by omega), he, u, t]
    have ht : (bankToList M P b).take (k+1) = stream cs r ++ [b i] := by
      rw [hs, List.take_succ_eq_append_getElem (by rw [bankToList_length]; omega)]
      simp [bankToList,i]
    rw [he, ht]
    cases hh : b i with
    | false =>
      refine ⟨cs ++ [r], 0, stream_zero _ _, ?_⟩
      simpa using hu.zero h (by omega)
    | true =>
      refine ⟨cs, r+1, stream_one _ _, ?_⟩
      simpa using hu.one (by omega)

def flipOne (L c i : ℕ) : Prog D W :=
  .seq (lit 6 i) <| .seq (.instr (.loadMem 7 6)) <|
  .seq (lit 4 c) <| .seq (.instr (.cmpLt 5 4 7)) <|
  .seq (lit 6 (L+i)) <| .seq (.instr (.loadMem 7 6)) <|
  .seq (.instr (.bitXor 7 7 5)) (.instr (.storeMem 6 7))

def flips (L c : ℕ) : ℕ → Prog D W
  | 0 => .nop
  | k+1 => .seq (flips L c k) (flipOne L c k)

def finish (M L c : ℕ) : Prog D W :=
  .seq (lit 4 M) <| .seq (.instr (.cmpLt 5 4 0)) <|
  .ifNz 5 (.ifNz 2 (.ifNz 1 .nop (flips L c M)) .nop) .nop

lemma flipOne_mem {L c i j : ℕ} (h : D + c + 2 < 2^W) (hi : L+i < D) (hj : j < D) :
    ((run (flipOne L c i) s).readMemNat j).val =
    if j = L+i then
      ((s.readMemNat (L+i)).val ^^^ (if c < (s.readMemNat i).val then 1 else 0)) % 2^W
    else (s.readMemNat j).val := by
  have ho : 1 % 2^W = 1 := Nat.mod_eq_of_lt (by omega)
  have hc : c % 2^W = c := Nat.mod_eq_of_lt (by omega)
  have ha : (L+i) % 2^W = L+i := Nat.mod_eq_of_lt (by omega)
  have hb : i % 2^W = i := Nat.mod_eq_of_lt (by omega)
  by_cases he : j = L+i <;> by_cases ht : c < (s.readMemNat i).val <;>
    simp [flipOne, lit, execSRamInstr, hc, ha, hb, ho, ht, mem_write _ _ _ j hi hj, mem_write _ _ _ _ hi hi, he]

lemma flips_spec {L c : ℕ} (h : D+c+2 < 2^W) (k : ℕ) (hk : L+k ≤ D) (hl : k ≤ L)
    (j : ℕ) (hj : j < D) :
    ((run (flips L c k) s).readMemNat j).val =
    if L ≤ j ∧ j < L+k then
      ((s.readMemNat j).val ^^^ (if c < (s.readMemNat (j-L)).val then 1 else 0)) % 2^W
    else (s.readMemNat j).val := by
  induction k generalizing j with
  | zero => simp [flips]
  | succ k ih =>
    rw [flips, run_seq, flipOne_mem h (by omega) hj]
    by_cases he : j = L+k
    · subst j
      rw [ite_eq_left rfl, ih (by omega) (by omega) (L+k) hj,
        ih (by omega) (by omega) k (by omega), ite_eq_right (by omega),
        ite_eq_right (show ¬(L ≤ k ∧ k < L+k) by omega), ite_eq_left (show L ≤ L+k ∧ L+k < L+(k+1) by omega), Nat.add_sub_cancel_left]
    · rw [ite_eq_right he, ih (by omega) (by omega) j hj]
      have : (L ≤ j ∧ j < L + k) ↔ (L ≤ j ∧ j < L + (k+1)) := by omega
      simp only [this]

lemma finish_spec {L c : ℕ} (h : D+M+c+2 < 2^W) (hd : L+M ≤ D) (hl : M ≤ L)
    (i : Fin M) :
    ((run (finish M L c) s).readMemNat (L+i.val)).val =
    if M < (s.regs 0).val ∧ (s.regs 2).val ≠ 0 ∧ (s.regs 1).val = 0 then
      ((s.readMemNat (L+i.val)).val ^^^ (if c < (s.readMemNat i.val).val then 1 else 0)) % 2^W
    else (s.readMemNat (L+i.val)).val := by
  have hm : M % 2^W = M := Nat.mod_eq_of_lt (by omega)
  have ho : 1 % 2^W = 1 := Nat.mod_eq_of_lt (by omega)
  have hf := fun t : St D W => flips_spec (s := t) (L := L) (c := c) (by omega) M hd hl
    (L+i.val) (by omega)
  by_cases hp : M < (s.regs 0).val
  · by_cases h2 : (s.regs 2).val = 0 <;> by_cases h1 : (s.regs 1).val = 0 <;>
      simp [finish, lit, execSRamInstr, hm, hp, h2, h1, ho, hf]
  · simp [finish, lit, execSRamInstr, hm, hp]

variable {w : ℕ}

/-- A stage constant. Bounds it by N before loading it into the controller.
Denominator zero yields the identically false comparison. -/
def cut (N : ℕ) (a d : BitWord w) : ℕ :=
  if wordToNat d = 0 then N else
    min N (wordToNat a * wordToNat a / (65536 * (wordToNat d * wordToNat d)))

lemma cut_le (N : ℕ) (a d : BitWord w) : cut N a d ≤ N := by
  unfold cut; split
  · exact le_rfl
  · exact min_le_left _ _

lemma cut_lt (a d : BitWord w) {m : ℕ} (hm : m ≤ N) :
    cut N a d < m ↔ wordToNat a * wordToNat a <
      65536 * m * (wordToNat d * wordToNat d) := by
  unfold cut
  split
  · rename_i h; simp [h, Nat.not_lt.mpr hm]
  · rename_i h
    rw [min_lt_iff, or_iff_right (Nat.not_lt.mpr hm), Nat.div_lt_iff_lt_mul (by
      have : 0 < wordToNat d := Nat.pos_of_ne_zero h
      positivity)]
    ring_nf

lemma xor_flip {x : Bool} {m c : ℕ} (h : 1 < 2^W) :
    (x.toNat ^^^ (if c < m then 1 else 0)) % 2^W =
      (if c < m then !x else x).toNat := by
  have ho : 1 % 2^W = 1 := Nat.mod_eq_of_lt h
  cases x <;> by_cases hc : c < m <;> simp [hc, ho]

lemma decoded {b : BankBits M P} (hs : stream cs r = bankToList M P b)
    (hv : isValidRunCode M P N b = true) (i : Fin M) :
    (keepBankDecode M P N b i).val = cs[i.val]'(by
      have := ((valid_iff hs).mp hv).1; omega) := by
  obtain ⟨c, hsum, hc, rfl⟩ := (isValidRunCode_iff b).mp hv
  rw [bankToList_runEncodeVec c hsum, runEncodeList, ← stream_padded] at hs
  have eq := congrArg parse hs
  rw [parse_stream, parse_stream, Prod.mk.injEq] at eq
  have hcs := eq.1
  subst cs
  simp [keepBankDecode, hv, runReadoutCount, runDecodeVec_runEncodeVec c hsum, hc]
  unfold padded
  rw [List.getElem_append_left (by simp), List.getElem_map, List.getElem_finRange]
  rfl

end KeepScan
open KeepScan

/-- Scan the bank at address zero. The next M words hold signs, updated in place. -/
def sramKeepPost (M P N W w : ℕ) (num den : BitWord w) : SRamProg 16 (M+P+M) W :=
  .seq (scan M N (M+P)) (finish M (M+P) (cut N num den))

theorem sramKeepPost_spec {M P N W w : ℕ} (num den : BitWord w) (σ : PeelingSigns M)
    (b : BankBits M P) (s : SRamState 16 (M+P+M) W) (hw : 17 ≤ w) (hn : N < 2^w)
    (h : M+P+M+M+N+2 < 2^W)
    (hb : ∀ i : Fin (M+P), (s.readMemNat i.val).val = (b i).toNat)
    (hs : ∀ i : Fin M, (s.readMemNat (M+P+i.val)).val = (σ i).toNat) (i : Fin M) :
    ((sramFinalState (sramKeepPost M P N W w num den) (fun _ => false) s).readMemNat
      (M+P+i.val)).val = ((ramKeepPeelingUpdate M w σ num den
        (fun j => natToWord w (keepBankDecode M P N b j).val)).val i).toNat := by
  obtain ⟨cs,r,he,hi⟩ := scan_spec b s h (by omega) hb (M+P) le_rfl
  rw [List.take_of_length_le (by rw [bankToList_length])] at he
  have hc := stream_bounds cs r
  rw [he, bankToList_length] at hc
  have hcut := cut_le N num den
  have hm : (keepBankDecode M P N b i).val ≤ N := Nat.le_of_lt_succ (keepBankDecode M P N b i).isLt
  change ((run (sramKeepPost M P N W w num den) s).readMemNat _).val = _
  rw [sramKeepPost, run_seq, finish_spec (by omega) le_rfl (by omega), hi.ptr, hi.cnt, hi.future _ (by omega) (by omega), hs, ramKeepPeelingUpdate_val _ _ _ _ _ _ hw,
    wordToNat_natToWord_of_lt (lt_of_le_of_lt hm hn)]
  simp only [← cut_lt num den hm]
  have iffV : (M < cs.length ∧ ((run (scan M N (M+P)) s).regs 2).val ≠ 0 ∧ r = 0) ↔
      isValidRunCode M P N b = true := by rw [hi.ok, valid_iff he]
  by_cases hv : isValidRunCode M P N b = true
  · rw [ite_eq_left (iffV.mpr hv), hi.past i.val (by have := ((valid_iff he).mp hv).1; omega),
      ← decoded he hv i, xor_flip (by omega)]
  · rw [ite_eq_right (mt iffV.mp hv)]
    simp [hv, keepBankDecode]

theorem sramKeepPost_worst (M P N W w : ℕ) (num den : BitWord w) :
    sramWorstBitOps (sramKeepPost M P N W w num den) ≤
      (M+P+M+1) * (64 * (sramAluCost W + sramMemOpCost (M+P+M) W)) := by
  let A := 64 * (sramAluCost W + sramMemOpCost (M+P+M) W)
  have hcost : sramAluCost W = 4 * sramWordWidth W := rfl
  have hscan (k : ℕ) :
      sramWorstBitOps (scan M N k : Prog (M+P+M) W) ≤ k * A + 3 * sramAluCost W := by
    induction k with
    | zero => simp [scan, lit, sramWorstBitOps, sramInstrCost]; omega
    | succ k ih =>
      rw [scan, sramWorstBitOps, Nat.succ_mul]
      suffices h : sramWorstBitOps (step M N k : Prog (M+P+M) W) ≤ A by omega
      simp only [step, closeRun, checkRun, inc, lit, sramWorstBitOps, sramInstrCost, A]
      omega
  have hf (k : ℕ) :
      sramWorstBitOps (flips (M+P) (cut N num den) k : Prog (M+P+M) W) ≤ k*A := by
    induction k with
    | zero => simp [flips, sramWorstBitOps]
    | succ k ih =>
      rw [flips, sramWorstBitOps, Nat.succ_mul]
      apply Nat.add_le_add ih
      simp only [flipOne, lit, sramWorstBitOps, sramInstrCost, A]
      omega
  change _ ≤ (M+P+M+1)*A
  rw [Nat.succ_mul, Nat.add_mul, sramKeepPost, sramWorstBitOps]
  have h0 := hscan (M+P)
  have h1 := hf M
  have ha : A = 64 * (sramAluCost W + sramMemOpCost (M+P+M) W) := rfl
  simp only [finish, lit, sramWorstBitOps, sramInstrCost]
  omega

theorem sramKeepPost_coins (M P N W w : ℕ) (num den : BitWord w) :
    sramMaxCoins (sramKeepPost M P N W w num den) = 0 := by
  have hscan (k : ℕ) : sramMaxCoins (scan M N k : Prog (M+P+M) W) = 0 := by
    induction k <;> simp_all [scan, step, closeRun, checkRun, inc, lit, sramMaxCoins, sramInstrCoins]
  have hf (k : ℕ) : sramMaxCoins (flips (M+P) (cut N num den) k : Prog (M+P+M) W) = 0 := by
    induction k <;> simp_all [flips, flipOne, lit, sramMaxCoins, sramInstrCoins]
  simp [sramKeepPost, hscan, finish, lit, sramMaxCoins, sramInstrCoins, hf]

/-! A finite nonuniform decision tree. Its leaves are compiled from cleared
integer comparisons. The cost counts the worst executed path. -/
namespace KeepSeed
variable {T p W : ℕ}

def first (T p B : ℕ) (a : Fin T → Fin (2^p)) : Option (Fin T) :=
  let hit := fun j : Fin T => B * keepBetaDen T p (j.val+1) ≤ keepBetaNum T p a (j.val+1) j.isLt
  (List.finRange T).find? fun j => decide ((∀ k : Fin T, k.val < j.val → ¬ hit k) ∧ hit j)

lemma first_eq (B : ℕ) (c : Fin (2^(T*p))) :
    first T p B (gridTupleEquiv T p c) = keepCrossing T (B : ℝ) (gridVec T p c) := by
  have hh (j : Fin T) :
      B * keepBetaDen T p (j.val+1) ≤ keepBetaNum T p (gridTupleEquiv T p c) (j.val+1) j.isLt ↔
      (B : ℝ) ≤ keepBetaRaw T (gridVec T p c) j.succ := by
    have hp : (0 : ℝ) < keepBetaDen T p (j.val+1) := by exact_mod_cast keepBetaDen_pos T p (j.val+1)
    have he : j.succ = (⟨j.val+1, Nat.lt_succ_of_le j.isLt⟩ : Fin (T+1)) := rfl
    rw [he, keepBetaRaw_gridVec_eq_div T p c (j.val+1) j.isLt, le_div_iff₀ hp]
    norm_cast
  unfold first keepCrossing
  dsimp only
  congr 1
  funext j
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  simp only [keepActive, hh, not_le]

def triple (T p B : ℕ) (a : Fin T → Fin (2^p)) : ℕ × ℕ × ℕ :=
  match first T p B a with
  | none => (0,0,0)
  | some j => (j.val+1, keepBetaNum T p a (j.val+1) j.isLt, keepBetaDen T p (j.val+1))

def leaf (x : ℕ × ℕ × ℕ) : Prog 0 W :=
  .seq (lit 0 x.1) (.seq (lit 1 x.2.1) (lit 2 x.2.2))

def tree : (k : ℕ) → (BitWord k → ℕ × ℕ × ℕ) → Prog 0 W
  | 0, f => leaf (f Fin.elim0)
  | k+1, f => .seq (.instr (.drawCoin 3)) <|
      .ifNz 3 (tree k (fun t => f (Fin.cons true t))) (tree k (fun t => f (Fin.cons false t)))

def readTriple (s : St 0 W) : ℕ × ℕ × ℕ := ((s.regs 0).val, (s.regs 1).val, (s.regs 2).val)
def wrapTriple (W : ℕ) (x : ℕ × ℕ × ℕ) := (x.1 % 2^W, x.2.1 % 2^W, x.2.2 % 2^W)

lemma tree_spec (k : ℕ) (f : BitWord k → ℕ × ℕ × ℕ) (cs : ℕ → Bool) (s : St 0 W)
    (hw : 1 < 2^W) :
    readTriple (sramFinalState (tree k f) cs s) =
      wrapTriple W (f (fun i => cs (s.coinIdx + i.val))) := by
  induction k generalizing s with
  | zero =>
    have h : (fun i : Fin 0 => cs (s.coinIdx + i.val)) = Fin.elim0 := by funext i; exact i.elim0
    rw [h]; simp [tree, leaf, lit, sramFinalState, execSRam_seq, execSRamInstr, readTriple, wrapTriple]
  | succ k ih =>
    let t := execSRamInstr (.drawCoin 3) cs s
    have ht : t.coinIdx = s.coinIdx + 1 := rfl
    have he : (fun i : Fin (k+1) => cs (s.coinIdx + i.val)) =
        Fin.cons (cs s.coinIdx) (fun i : Fin k => cs (t.coinIdx + i.val)) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simp [ht, Nat.add_assoc, Nat.add_comm 1]
    rw [he, tree]
    change readTriple (sramFinalState (.ifNz 3 _ _) cs t) = _
    have ho := Nat.mod_eq_of_lt hw
    cases hh : cs s.coinIdx
    · have h0 : (t.regs 3).val = 0 := by simp [t, execSRamInstr, hh]
      simp only [sramFinalState, execSRam, h0, ne_eq, not_true_eq_false, ↓reduceIte]
      exact ih _ _
    · have h1 : (t.regs 3).val ≠ 0 := by simp [t, execSRamInstr, hh, ho]
      simp only [sramFinalState, execSRam]
      rw [ite_eq_left h1]
      exact ih _ _

lemma tree_cost (k : ℕ) (f : BitWord k → ℕ × ℕ × ℕ) :
    sramWorstBitOps (tree k f : Prog 0 W) = k * (1 + sramWordWidth W) + 3 * sramAluCost W ∧
    sramMaxCoins (tree k f : Prog 0 W) = k := by
  induction k with
  | zero =>
    simp [tree, leaf, lit, sramWorstBitOps, sramMaxCoins, sramInstrCost, sramInstrCoins]; omega
  | succ k ih =>
    simp only [tree, sramWorstBitOps, sramMaxCoins, sramInstrCost, sramInstrCoins,
      fun g => (ih g).1, fun g => (ih g).2, max_self, Nat.succ_mul]
    omega

end KeepSeed
open KeepSeed

noncomputable def sramKeepSeed (T p B W : ℕ) : SRamProg 16 0 W :=
  tree (T*p) fun cs => triple T p B (gridTupleEquiv T p (bitWordFinEquiv (T*p) cs))

theorem sramKeepSeed_cost (T p B W : ℕ) :
    sramWorstBitOps (sramKeepSeed T p B W) = (T*p)*(1+sramWordWidth W) + 3*sramAluCost W ∧
    sramMaxCoins (sramKeepSeed T p B W) = T*p := tree_cost _ _

theorem sramKeepSeed_spec {T p W : ℕ} (B : ℕ) (s : SRamState 16 0 W) (c : Fin (2^(T*p)))
    (hW : 12*T + 2*T*(p+1)+1 ≤ W) :
    readTriple (sramFinalState (sramKeepSeed T p B W)
      (sramCoinStream s.coinIdx (T*p) ((bitWordFinEquiv (T*p)).symm c)) s) =
    match keepCrossing T (B : ℝ) (gridVec T p c) with
    | none => (0,0,0)
    | some j => (j.val+1, keepBetaNum T p (gridTupleEquiv T p c) (j.val+1) j.isLt,
        keepBetaDen T p (j.val+1)) := by
  have hw : W < 2^W := Nat.lt_two_pow_self
  have hc : (fun i : Fin (T*p) => sramCoinStream s.coinIdx (T*p)
      ((bitWordFinEquiv (T*p)).symm c) (s.coinIdx+i.val)) = (bitWordFinEquiv (T*p)).symm c := by
    funext i
    simp [sramCoinStream, i.isLt]
  rw [sramKeepSeed, tree_spec _ _ _ _ (by omega), hc, Equiv.apply_symm_apply, triple, first_eq]
  cases keepCrossing T (B : ℝ) (gridVec T p c) with
  | none => simp [wrapTriple]
  | some j =>
    have hm := Nat.pow_le_pow_right (by decide : 0 < 2) hW
    have h1 := (keepBetaNum_lt_pow T p (gridTupleEquiv T p c) (j.val+1) j.isLt).trans_le hm
    have h2 := (keepBetaDen_lt_pow T p (j.val+1) j.isLt).trans_le hm
    have h3 : j.val + 1 < 2^W := by omega
    simp [wrapTriple, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h3]

end WUP.GeneralTomography
