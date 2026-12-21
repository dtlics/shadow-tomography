import WUP.Foundations.SKTraceCtrl

/-!
A wire address or a reference to an immutable elementary gate costs q+1 units
(up to constant factors). The matrices in gates are shared. A permutation step
reads two bits and prepends at most two gates. The middle word is copied once
and the permutation is traversed for reversal and concatenation. The final
list append copies the head and shares its tail.
-/

namespace WUP.Foundations.SKTrace

variable {q B B_cut w : ℕ}

def tTwoLevelPermAuxC (t : Fin q) (a b : Fin q → Qubit) :
    List (Fin q) → Calc (List (FPElemGate q))
  | [] => Calc.pure []
  | j :: rest =>
      (tTwoLevelPermAuxC t a b rest).bind fun wr =>
      let wc : List (FPElemGate q) :=
        if h : j ≠ t then (if a j = b j then [] else [.cnot t j h.symm]) else []
      let wx : List (FPElemGate q) := if a j = 0 then [.pauliX j] else []
      Calc.atom ⟨wx ++ wc ++ wr, 4⟩ (8 * (q + 1))

@[simp] lemma tTwoLevelPermAuxC_raw (t : Fin q) (a b : Fin q → Qubit) (l : List (Fin q)) :
    (tTwoLevelPermAuxC t a b l).raw = fpTwoLevelPermAuxC t a b l := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [tTwoLevelPermAuxC, fpTwoLevelPermAuxC, Calc.bind_raw, ih, Calc.atom_raw]

lemma tTwoLevelPermAuxC_bound (t : Fin q) (a b : Fin q → Qubit) (l : List (Fin q)) :
    (tTwoLevelPermAuxC t a b l).price = 1 + l.length * (8 * (q + 1) + 2) ∧
    (fpTwoLevelPermAuxC t a b l).val.length ≤ 2 * l.length ∧
    ∀ g ∈ (fpTwoLevelPermAuxC t a b l).val, EFit w g := by
  induction l with
  | nil => simp [tTwoLevelPermAuxC, fpTwoLevelPermAuxC]
  | cons j l ih =>
    obtain ⟨hp, hn, he⟩ := ih
    simp only [tTwoLevelPermAuxC, fpTwoLevelPermAuxC, Calc.bind_price, Calc.atom_price,
      SynthComp.bind_val, List.length_cons, List.length_append, hp, Nat.succ_mul]
    refine ⟨by omega, ?_, ?_⟩
    · split_ifs <;> simp only [List.length_nil, List.length_cons] <;> omega
    · intro g hg
      simp only [List.mem_append] at hg
      rcases hg with (hx | hc) | hr
      · split_ifs at hx <;> simp at hx
        subst g
        trivial
      · split_ifs at hc <;> simp at hc
        subst g
        trivial
      · exact he g hr

private def surround (B B_cut : ℕ) (t : Fin q) (a b : Fin q → Qubit)
    (ctrls : List (Fin q)) (V : Matrix Qubit Qubit FPC) : Calc (List (FPElemGate q)) :=
  (tTwoLevelPermAuxC t a b ctrls).bind fun wp =>
  (tCtrlKC B B_cut ctrls t V).bind fun wc =>
    Calc.atom ⟨wp.reverse ++ wc ++ wp, 4 * q + 1⟩
      ((3 * wp.length + wc.length) * (q + 1))

/-- Two scans of finRange for find and filter, including address and bit reads. -/
def tTwoLevelToElemC (B B_cut : ℕ) (a b : Fin q → Qubit)
    (V : Matrix Qubit Qubit FPC) : Calc (List (FPElemGate q)) :=
  Calc.tick (8 * (q + 1)^2) <|
  match (List.finRange q).find? (fun j => decide (a j ≠ b j)) with
  | none => Calc.pure []
  | some t =>
      let ctrls := (List.finRange q).filter (fun j => decide (j ≠ t))
      if a t = 0 then surround B B_cut t a b ctrls V
      else (tMat2ConjXC B V).bind (surround B B_cut t b a ctrls)

@[simp] lemma tTwoLevelToElemC_raw (B B_cut : ℕ) (a b : Fin q → Qubit)
    (V : Matrix Qubit Qubit FPC) :
    (tTwoLevelToElemC B B_cut a b V).raw = fpTwoLevelToElemC B B_cut a b V := by
  unfold tTwoLevelToElemC fpTwoLevelToElemC
  rw [Calc.tick_raw]
  cases (List.finRange q).find? (fun j => decide (a j ≠ b j))
  · rfl
  · dsimp only
    split <;> simp only [surround, Calc.bind_raw, tTwoLevelPermAuxC_raw, tCtrlKC_raw,
      tMat2ConjXC_raw, Calc.atom_raw]

private def surroundCost (q : ℕ) : ℕ :=
  1 + q * (8 * (q + 1) + 2) + (3 * (2 * q) + 6 * 3 ^ q) * (q + 1) + 3

private lemma surround_bound {t : Fin q} {a b : Fin q → Qubit}
    {ctrls : List (Fin q)} {V : Matrix Qubit Qubit FPC}
    (hw : B < w) (hcut : B_cut < w) (hc : ctrls.length ≤ q) (hv : MFit w V) :
    (surround B B_cut t a b ctrls V).price ≤ surroundCost q + kCtrlK q q * w ∧
    ∀ g ∈ (surround B B_cut t a b ctrls V).raw.val, EFit (kCtrlK q q * w) g := by
  obtain ⟨hp, hn, he⟩ := tTwoLevelPermAuxC_bound (w := kCtrlK q q * w) t a b ctrls
  obtain ⟨hd, hf⟩ := tCtrlKC_bound (ctrls := ctrls) (tgt := t) hw hcut hv
  have hm := Nat.mul_le_mul_right w (kCtrlK_mono q hc)
  have hl : (fpCtrlKC B B_cut ctrls t V).val.length ≤ 6 * 3 ^ q := by
    have h := (fpCtrlKC_len_steps B B_cut ctrls t V).1
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 3) hc
    have h1 : 0 < 3 ^ q := by positivity
    split at h <;> omega
  simp only [surround, Calc.bind_price, Calc.bind_raw, Calc.atom_price, Calc.atom_raw,
    tTwoLevelPermAuxC_raw, tCtrlKC_raw, SynthComp.bind_val, List.mem_append,
    List.mem_reverse, hp]
  constructor
  · have hc1 := Nat.mul_le_mul_right (8 * (q + 1) + 2) hc
    have hc2 := Nat.mul_le_mul_right (q + 1)
      (Nat.add_le_add (Nat.mul_le_mul_left 3 (hn.trans (Nat.mul_le_mul_left 2 hc))) hl)
    unfold surroundCost
    omega
  · rintro g ((hg | hg) | hg)
    · exact he g hg
    · exact (hf g hg).mono hm
    · exact he g hg

def kTwoLevelToElem (q : ℕ) : ℕ :=
  surroundCost q + kCtrlK q q * kMat2ConjX + kMat2ConjX + 8 * (q + 1)^2 + 3

lemma kTwoLevelToElem_pos (q : ℕ) : 0 < kTwoLevelToElem q := by
  unfold kTwoLevelToElem
  omega

lemma tTwoLevelToElemC_bound {a b : Fin q → Qubit} {V : Matrix Qubit Qubit FPC}
    (hw : B < w) (hcut : B_cut < w) (hv : MFit w V) :
    (tTwoLevelToElemC B B_cut a b V).price ≤ kTwoLevelToElem q * w ∧
    ∀ g ∈ (fpTwoLevelToElemC B B_cut a b V).val, EFit (kTwoLevelToElem q * w) g := by
  rw [← tTwoLevelToElemC_raw]
  have hm : w ≤ kMat2ConjX * w := Nat.le_mul_of_pos_left _ kMat2ConjX_pos
  have hh : surroundCost q + kCtrlK q q * (kMat2ConjX * w) +
      kMat2ConjX * w + 8 * (q + 1)^2 + 3 ≤ kTwoLevelToElem q * w := by
    unfold kTwoLevelToElem
    simp only [Nat.add_mul, Nat.mul_assoc]
    have hw' : 0 < w := by omega
    have hs := Nat.le_mul_of_pos_right (surroundCost q) hw'
    have ht := Nat.le_mul_of_pos_right (8 * (q + 1)^2) hw'
    rw [Nat.mul_assoc] at ht
    omega
  have hm' : kCtrlK q q * (kMat2ConjX * w) ≤ kTwoLevelToElem q * w := by omega
  simp only [tTwoLevelToElemC, Calc.tick_price, Calc.tick_raw]
  split
  · simp only [Calc.pure_price, Calc.pure_raw, SynthComp.pure_val]
    exact ⟨by omega, by simp⟩
  · rename_i t _
    let ctrls := (List.finRange q).filter (fun j => decide (j ≠ t))
    have hc : ctrls.length ≤ q := (List.length_filter_le _ _).trans_eq List.length_finRange
    split
    · obtain ⟨hp, he⟩ := surround_bound (a := a) (b := b) (t := t)
        (hw.trans_le hm) (hcut.trans_le hm) hc (hv.mono hm)
      unfold ctrls at hp
      exact ⟨by omega, fun g hg => (he g hg).mono hm'⟩
    · obtain ⟨hx, hv'⟩ := tMat2ConjXC_bound hw hv
      obtain ⟨hp, he⟩ := surround_bound (a := b) (b := a) (t := t)
        (hw.trans_le hm) (hcut.trans_le hm) hc hv'
      simp only [Calc.bind_price, Calc.bind_raw, SynthComp.bind_val, tMat2ConjXC_raw]
      unfold ctrls at hp
      exact ⟨by omega, fun g hg => (he g hg).mono hm'⟩

/-- Decode the pair of basis indices by q repeated low-bit reads and shifts
on at most q bits each. The first tick also pays for access to the input cell. -/
def tTwoLevelListToElemC (q B B_cut : ℕ) :
    List (FPTwoLevel (2 ^ q)) → Calc (List (FPElemGate q))
  | [] => Calc.pure []
  | tl :: rest =>
      Calc.tick (4 * (q + 1)^2) <|
      (tTwoLevelToElemC B B_cut (finQubitEquiv q tl.a) (finQubitEquiv q tl.b) tl.V_hat).bind fun hd =>
      (tTwoLevelListToElemC q B B_cut rest).bind fun tail =>
      Calc.atom ⟨hd ++ tail, hd.length + 1⟩ (hd.length * (q + 1))

@[simp] lemma tTwoLevelListToElemC_raw (q B B_cut : ℕ) (l : List (FPTwoLevel (2 ^ q))) :
    (tTwoLevelListToElemC q B B_cut l).raw = fpTwoLevelListToElemC q B B_cut l := by
  induction l with
  | nil => rfl
  | cons tl rest ih =>
    simp only [tTwoLevelListToElemC, fpTwoLevelListToElemC, Calc.tick_raw,
      Calc.bind_raw, tTwoLevelToElemC_raw, ih, Calc.atom_raw]

lemma tTwoLevelListToElemC_length {l : List (FPTwoLevel (2 ^ q))} (hq : 1 ≤ q) :
    (fpTwoLevelListToElemC q B B_cut l).val.length ≤ l.length * (10 * 3 ^ q) := by
  induction l with
  | nil => simp [fpTwoLevelListToElemC]
  | cons tl rest ih =>
    have h := (fpTwoLevelToElemC_len_steps hq B B_cut
      (finQubitEquiv q tl.a) (finQubitEquiv q tl.b) tl.V_hat).1
    simp only [fpTwoLevelListToElemC, SynthComp.bind_val, List.length_append,
      List.length_cons]
    rw [Nat.succ_mul rest.length]
    omega

def kTwoLevelListToElem (q n : ℕ) : ℕ :=
  1 + n * (kTwoLevelToElem q + (10 * 3 ^ q) * (q + 1) + 4 * (q + 1)^2 + 4)

lemma kTwoLevelListToElem_pos (q n : ℕ) : 0 < kTwoLevelListToElem q n := by
  unfold kTwoLevelListToElem
  omega

lemma kTwoLevelListToElem_mono (q : ℕ) : Monotone (kTwoLevelListToElem q) := by
  intro a b hab
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hab) _

lemma tTwoLevelListToElemC_bound {l : List (FPTwoLevel (2 ^ q))} (hq : 1 ≤ q)
    (hw : B < w) (hcut : B_cut < w) (hl : ∀ g ∈ l, TFit w g) :
    (tTwoLevelListToElemC q B B_cut l).price ≤ kTwoLevelListToElem q l.length * w ∧
    ∀ g ∈ (fpTwoLevelListToElemC q B B_cut l).val, EFit (kTwoLevelListToElem q l.length * w) g := by
  induction l with
  | nil =>
    simp only [tTwoLevelListToElemC, fpTwoLevelListToElemC, Calc.pure_price,
      SynthComp.pure_val, List.length_nil, kTwoLevelListToElem, Nat.zero_mul,
      Nat.add_zero, Nat.one_mul]
    exact ⟨by omega, by simp⟩
  | cons tl rest ih =>
    obtain ⟨hp, he⟩ := ih (fun g hg => hl g (List.mem_cons_of_mem _ hg))
    have hv : MFit w tl.V_hat := hl tl (List.mem_cons_self ..)
    obtain ⟨hd, hf⟩ := tTwoLevelToElemC_bound (a := finQubitEquiv q tl.a)
      (b := finQubitEquiv q tl.b) hw hcut hv
    have hn := Nat.mul_le_mul_right (q + 1) (fpTwoLevelToElemC_len_steps hq B B_cut
      (finQubitEquiv q tl.a) (finQubitEquiv q tl.b) tl.V_hat).1
    have ht : kTwoLevelListToElem q (rest.length + 1) * w =
        kTwoLevelListToElem q rest.length * w + kTwoLevelToElem q * w +
        ((10 * 3 ^ q) * (q + 1) + 4 * (q + 1)^2 + 4) * w := by
      unfold kTwoLevelListToElem
      rw [Nat.succ_mul]
      ring
    have hw' : 0 < w := by omega
    have hc := Nat.le_mul_of_pos_right ((10 * 3 ^ q) * (q + 1) + 4 * (q + 1)^2 + 4) hw'
    simp only [tTwoLevelListToElemC, fpTwoLevelListToElemC, Calc.tick_price,
      Calc.bind_price, Calc.atom_price, tTwoLevelToElemC_raw, SynthComp.bind_val,
      List.length_cons, List.mem_append]
    refine ⟨by omega, ?_⟩
    rintro g (hg | hg)
    · exact (hf g hg).mono (by omega)
    · exact (he g hg).mono (by omega)

end WUP.Foundations.SKTrace

