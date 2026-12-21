import WUP.Foundations.StructuralCostModel
import WUP.Foundations.ProbInfo

/-! Columnwise rank selection on common-scale words for the odd-run wrapper. -/
namespace WUP.Foundations
namespace MedianRows
variable {R N W k M base : ℕ}

private lemma rank (v : Fin (2*k+1) → ℝ) (x : ℝ) :
    (Finset.univ.filter (fun i => x < v i)).card ≤ k ↔ realMedian v ≤ x := by
  classical
  let a := Finset.univ.filter (fun i => x < v i)
  let b := Finset.univ.filter (fun i => ¬ x < v i)
  have hab : a.card + b.card = 2*k+1 := by
    simpa [a,b] using Finset.card_filter_add_card_filter_not
      (s := Finset.univ) (fun i : Fin (2*k+1) => x < v i)
  change a.card ≤ k ↔ _
  constructor
  · intro h
    have hb : b.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨j,_,hj⟩ := Finset.exists_min_image b v hb
    apply (median_mem_Icc_of_strict_majority v (a := v j) (b := x) _).2
    refine le_trans (show k+1 ≤ b.card by omega) (Finset.card_le_card ?_)
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj i hi,
      le_of_not_gt (Finset.mem_filter.mp hi).2⟩
  · intro h
    by_contra! hn
    have ha : a.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image a v ha
    obtain ⟨l,_,hmax⟩ := Finset.exists_max_image a v ha
    apply (not_lt.mpr h)
    refine lt_of_lt_of_le (show x < v j from (Finset.mem_filter.mp hj).2)
      (median_mem_Icc_of_strict_majority v (b := v l) ?_).1
    refine le_trans hn (Finset.card_le_card ?_)
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmin i hi, hmax i hi⟩

private lemma attained (xs : Fin (2*k+1) → ℝ) :
    ∃ r, realMedian xs = xs r := by
  have hlen : k < ((List.ofFn xs).mergeSort (fun a b => decide (a ≤ b))).length := by
    rw [List.length_mergeSort, List.length_ofFn]; omega
  unfold realMedian
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]
  have hmem : ((List.ofFn xs).mergeSort (fun a b => decide (a ≤ b)))[k] ∈ List.ofFn xs :=
    (List.mergeSort_perm (List.ofFn xs) _).subset (List.getElem_mem hlen)
  rcases List.mem_ofFn.mp hmem with ⟨r, hr⟩
  exact ⟨r, hr.symm⟩

private lemma countFn {n : ℕ} (f : Fin n → ℕ) (p : ℕ → Bool) :
    (List.ofFn f).countP p = (Finset.univ.filter (fun i : Fin n => p (f i) = true)).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.countP_cons, ih (fun i => f i.succ)]
    simp only [Finset.card_filter, Fin.sum_univ_succ]
    cases p (f 0) <;> simp [Nat.add_comm]

def reg (h : 8 ≤ R) (i : Fin 8) : Fin R := ⟨i.val, lt_of_lt_of_le i.isLt h⟩
variable (h : 8 ≤ R)
local notation "r" => reg h
def tick (a : ℕ) : SRamProg R N W :=
  .seq (.instr (.loadConst (r 0) (sramWrap W a))) <|
  .seq (.instr (.loadMem (r 1) (r 0))) <|
  .seq (.instr (.cmpLt (r 2) (r 3) (r 1))) (.instr (.addMod (r 4) (r 4) (r 2)))

def loop {α : Type} (p : α → SRamProg R N W) : List α → SRamProg R N W
  | [] => .nop
  | a :: l => .seq (loop p l) (p a)

def start (a : ℕ) : SRamProg R N W :=
  .seq (.instr (.loadConst (r 0) (sramWrap W a))) <|
  .seq (.instr (.loadMem (r 3) (r 0))) (.instr (.loadConst (r 4) (sramZero W)))

def finish (k : ℕ) : SRamProg R N W :=
  .seq (.instr (.loadConst (r 0) (sramWrap W k))) <|
  .seq (.instr (.cmpLt (r 1) (r 0) (r 4))) <|
  .seq (.instr (.cmpLt (r 2) (r 3) (r 5))) <|
  .ifNz (r 1) .nop (.ifNz (r 2) (.instr (.mov (r 5) (r 3))) .nop)

def trial (k : ℕ) (l : List ℕ) (a : ℕ) : SRamProg R N W :=
  .seq (start h a) (.seq (loop (tick h) l) (finish h k))

def addr (k M base i : ℕ) (j : Fin (2*k+1)) := base + j.val*M + i

def col (k M base i : ℕ) : SRamProg R N W :=
  let l := List.ofFn (addr k M base i)
  .seq (.instr (.loadConst (r 5) (sramWrap W (2^W-1)))) <|
  .seq (loop (trial h k l) l) <|
  .seq (.instr (.loadConst (r 0) (sramWrap W (base+i)))) (.instr (.storeMem (r 0) (r 5)))

end MedianRows
open MedianRows
variable {R N W k M base : ℕ}
/-- Keep the least candidate with at most `k` strictly larger entries.
Each column uses only scratch registers until the final store to row zero. -/
def sramMedianRows (k M base : ℕ) (hR : 8 ≤ R) : SRamProg R N W :=
  loop (col hR k M base) (List.range M)
namespace MedianRows


variable (h : 8 ≤ R) (c : ℕ → Bool) (s : SRamState R N W)
local notation "rr" => reg h


private lemma seq_run (p q : SRamProg R N W) :
    sramFinalState (.seq p q) c s = sramFinalState q c (sramFinalState p c s) := rfl

@[simp] private lemma reg_eq (i j : Fin 8) : reg h i = reg h j ↔ i = j := by
  simp [reg, Fin.ext_iff]

def gt (s : SRamState R N W) (x : Fin (2^W)) (a : ℕ) :=
  decide (x.val < (s.readMemNat a).val)

private lemma read_eq {u : SRamState R N W} (hu : u.mem = s.mem) :
    u.readMemNat = s.readMemNat := by
  funext a
  simp [SRamState.readMemNat,hu]

private lemma tick_ok (a : ℕ) (ha : a < 2^W)
    (hb : (s.regs (rr 4)).val + 1 < 2^W) :
    let u := sramFinalState (tick h a) c s
    u.mem = s.mem ∧ u.regs (rr 3) = s.regs (rr 3) ∧ u.regs (rr 5) = s.regs (rr 5) ∧
    (u.regs (rr 4)).val = (s.regs (rr 4)).val + if gt s (s.regs (rr 3)) a then 1 else 0 := by
  simp [tick,sramFinalState,execSRam,execSRamInstr,SRamState.setReg,
    SRamState.readMemNat,gt,Nat.mod_eq_of_lt ha]
  split_ifs <;> simp_all only [Nat.add_zero,
    Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (s.regs (rr 4)).isLt]

private lemma count_ok (l : List ℕ) (ha : ∀ a ∈ l, a < 2^W)
    (hl : l.length < 2^W) (hz : (s.regs (rr 4)).val = 0) :
    let u := sramFinalState (loop (tick h) l) c s
    u.mem = s.mem ∧ u.regs (rr 3) = s.regs (rr 3) ∧ u.regs (rr 5) = s.regs (rr 5) ∧
    (u.regs (rr 4)).val = l.countP (gt s (s.regs (rr 3))) := by
  induction l with
  | nil => exact ⟨rfl,rfl,rfl,hz⟩
  | cons a l ih =>
    simp only [List.length_cons] at hl
    obtain ⟨hm,hx,hy,hb⟩ := ih (fun b h => ha b (by simp [h])) (by omega)
    let u := sramFinalState (loop (tick h) l) c s
    have ht : (u.regs (rr 4)).val + 1 < 2^W := by
      dsimp [u]
      rw [hb]
      exact lt_of_le_of_lt (Nat.succ_le_succ List.countP_le_length) hl
    obtain ⟨hm',hx',hy',hb'⟩ := tick_ok h c u a (ha a (by simp)) ht
    refine ⟨hm'.trans hm,hx'.trans hx,hy'.trans hy,?_⟩
    change (sramFinalState (tick h a) c u |>.regs (rr 4)).val = _
    have hg : gt u (u.regs (rr 3)) a = gt s (s.regs (rr 3)) a := by
      unfold gt
      rw [read_eq s (u := u) hm, show u.regs (rr 3) = _ from hx]
    rw [hb',hg,show (u.regs (rr 4)).val = _ from hb,List.countP_cons]



private lemma finish_ok (hk : k < 2^W) (hw : 1 < 2^W) :
    let u := sramFinalState (finish h k) c s
    u.mem = s.mem ∧ u.regs (rr 5) =
      if (s.regs (rr 4)).val ≤ k ∧ (s.regs (rr 3)).val < (s.regs (rr 5)).val
      then s.regs (rr 3) else s.regs (rr 5) := by
  by_cases h₁ : k < (s.regs (rr 4)).val <;>
    by_cases h₂ : (s.regs (rr 3)).val < (s.regs (rr 5)).val <;>
      simp [finish,sramFinalState,execSRam,execSRamInstr,SRamState.setReg,
        Nat.mod_eq_of_lt hk,Nat.mod_eq_of_lt hw,
        h₁,h₂,← not_lt (a := k)]

private lemma trial_ok (l : List ℕ) (a : ℕ) (ha : a < 2^W)
    (hl : ∀ b ∈ l, b < 2^W) (hlen : l.length < 2^W) (hk : k < 2^W) (hw : 1 < 2^W) :
    let u := sramFinalState (trial h k l a) c s
    u.mem = s.mem ∧ u.regs (rr 5) =
      if l.countP (gt s (s.readMemNat a)) ≤ k ∧ (s.readMemNat a).val < (s.regs (rr 5)).val
      then s.readMemNat a else s.regs (rr 5) := by
  let t := sramFinalState (start h a) c s
  have ht : t.mem = s.mem ∧ t.regs (rr 3) = s.readMemNat a ∧ t.regs (rr 5) = s.regs (rr 5) ∧
      (t.regs (rr 4)).val = 0 := by
    simp [t,start,sramFinalState,execSRam,execSRamInstr,SRamState.setReg,
      SRamState.readMemNat,Nat.mod_eq_of_lt ha]
  obtain ⟨hm,hx,hy,hz⟩ := ht
  obtain ⟨hm',hx',hy',hb⟩ := count_ok h c t l hl hlen hz
  have hg : gt t = gt s := by
    funext x b
    unfold gt
    rw [read_eq s hm]
  let w := sramFinalState (loop (tick h) l) c t
  obtain ⟨hm'',hout⟩ := finish_ok h c w hk hw
  refine ⟨hm''.trans (hm'.trans hm),hout.trans ?_⟩
  dsimp only [w]
  rw [hx',hy',hb,hg,hx,hy]


private lemma pick_ok (l : List ℕ) (z : Fin (2^W))
    (hl : ∀ b ∈ l, b < 2^W) (hlen : l.length < 2^W) (hk : k < 2^W) (hw : 1 < 2^W)
    (hr : ∀ x, l.countP (gt s x) ≤ k ↔ z.val ≤ x.val)
    (hs : z.val ≤ (s.regs (rr 5)).val) (t : List ℕ) (ht : t ⊆ l) :
    let u := sramFinalState (loop (trial h k l) t) c s
    u.mem = s.mem ∧ z.val ≤ (u.regs (rr 5)).val ∧
      (∀ a ∈ t, s.readMemNat a = z → (u.regs (rr 5)).val = z.val) := by
  induction t with
  | nil => exact ⟨rfl,hs,by simp⟩
  | cons a t ih =>
    obtain ⟨hm,hb,he⟩ := ih (fun _ hb => ht (List.mem_cons_of_mem _ hb))
    let v := sramFinalState (loop (trial h k l) t) c s
    obtain ⟨hm',ho⟩ := trial_ok h c v l a (hl a (ht (by simp))) hl hlen hk hw
    have hg : gt v = gt s := by
      funext x b
      unfold gt
      rw [read_eq s (u := v) hm]
    rw [hg, read_eq s (u := v) hm] at ho
    simp only [hr] at ho
    refine ⟨hm'.trans hm,?_⟩
    simp only [loop,seq_run]
    change z.val ≤ (sramFinalState (trial h k l a) c v |>.regs (rr 5)).val ∧
      (∀ b ∈ a :: t, s.readMemNat b = z →
        (sramFinalState (trial h k l a) c v |>.regs (rr 5)).val = z.val)
    rw [ho]
    change z.val ≤ (v.regs (rr 5)).val at hb
    change ∀ b ∈ t, s.readMemNat b = z → (v.regs (rr 5)).val = z.val at he
    constructor
    · split <;> omega
    · intro b hbt hz
      rcases List.mem_cons.mp hbt with rfl | ht'
      · rw [hz]
        split <;> omega
      · have := he b ht' hz
        split <;> omega



private lemma addr_lt (hmem : base + (2*k+1)*M ≤ N) {i : ℕ} (hi : i < M)
    (j : Fin (2*k+1)) : addr k M base i j < N := by
  have := Nat.mul_le_mul_right M j.isLt
  rw [Nat.succ_mul] at this
  unfold addr
  omega

private lemma col_ok (hmem : base + (2*k+1)*M ≤ N) (hN : N ≤ 2^W)
    (hw : 2*k+1 < 2^W) (f : Fin (2^W) → ℝ) (hf : StrictMono f)
    {i : ℕ} (hi : i < M) {j : ℕ} (hj : j < N) :
    f ((sramFinalState (col h k M base i) c s).readMemNat j) =
      if j = base+i then realMedian (fun r => f (s.readMemNat (addr k M base i r)))
      else f (s.readMemNat j) := by
  let g := addr k M base i
  let l := List.ofFn g
  obtain ⟨r,hr⟩ := attained (fun r => f (s.readMemNat (g r)))
  let z := s.readMemNat (g r)
  let t := s.setReg (rr 5) (sramWrap W (2^W-1))
  have ht : t.readMemNat = s.readMemNat := read_eq s rfl
  have hl : ∀ b ∈ l, b < 2^W := by
    intro b hb
    obtain ⟨u,rfl⟩ := List.mem_ofFn.mp hb
    exact lt_of_lt_of_le (addr_lt hmem hi u) hN
  have hlen : l.length < 2^W := by simpa [l] using hw
  have hrank : ∀ x, l.countP (gt t x) ≤ k ↔ z.val ≤ x.val := by
    intro x
    rw [show l = List.ofFn g from rfl, countFn]
    have H := rank (fun u => f (s.readMemNat (g u))) (f x)
    rw [hr] at H
    simpa only [gt, ht, decide_eq_true_eq, hf.lt_iff_lt, hf.le_iff_le, Fin.lt_def, Fin.le_def,z] using H
  have hs : z.val ≤ (t.regs (rr 5)).val := by
    simp [t,SRamState.setReg,Nat.mod_eq_of_lt (show 2^W-1 < 2^W by omega)]
    omega
  obtain ⟨hm,_,he⟩ := pick_ok h c t l z hl hlen (by omega) (by omega) hrank hs l
    (List.Subset.refl _)
  let u := sramFinalState (loop (trial h k l) l) c t
  have heq : u.regs (rr 5) = z := Fin.ext (he (g r) (List.mem_ofFn.mpr ⟨r,rfl⟩)
    (by rw [ht]))
  have hiN : base+i < N := by simpa [addr] using addr_lt hmem hi 0
  have hpos : 0 < N := by omega
  change f (((u.setReg (rr 0) (sramWrap W (base+i))).writeMemNat
    ((u.setReg (rr 0) (sramWrap W (base+i))).regs (rr 0)).val
    ((u.setReg (rr 0) (sramWrap W (base+i))).regs (rr 5))).readMemNat j) = _
  have hum : u.mem = s.mem := hm
  change realMedian (fun r => f (s.readMemNat (addr k M base i r))) = f z at hr
  rw [hr]
  simp [SRamState.setReg,SRamState.writeMemNat,SRamState.readMemNat,SRamState.setMem,
    heq,hum,hpos,Nat.mod_eq_of_lt hiN,Nat.mod_eq_of_lt hj,
    Nat.mod_eq_of_lt (lt_of_lt_of_le hiN hN),Function.update_apply]
  split_ifs <;> simp_all [Fin.ext_iff]



private lemma all_ok (hmem : base + (2*k+1)*M ≤ N) (hN : N ≤ 2^W)
    (hw : 2*k+1 < 2^W) (f : Fin (2^W) → ℝ) (hf : StrictMono f)
    (l : List ℕ) (hl : ∀ a ∈ l, a < M) (hd : l.Nodup)
    (i : Fin M) (j : Fin (2*k+1)) :
    f ((sramFinalState (loop (col h k M base) l) c s).readMemNat (addr k M base i j)) =
      if i.val ∈ l ∧ j.val = 0 then realMedian (fun r => f (s.readMemNat (addr k M base i r)))
      else f (s.readMemNat (addr k M base i j)) := by
  induction l generalizing i j with
  | nil => simp [loop,sramFinalState]
  | cons a l ih =>
    obtain ⟨hna,hnd⟩ := List.nodup_cons.mp hd
    specialize ih (fun b hb => hl b (List.mem_cons_of_mem _ hb)) hnd
    have ha := hl a (by simp)
    have he : addr k M base i j = base+a ↔ i.val = a ∧ j.val = 0 := by
      unfold addr
      by_cases hj : j.val = 0
      · simp [hj]
      · have := Nat.mul_le_mul_right M (show 1 ≤ j.val by omega)
        rw [one_mul] at this
        omega
    rw [loop,seq_run,col_ok h c _ hmem hN hw f hf ha (addr_lt hmem i.isLt j),ih]
    simp only [he,List.mem_cons]
    by_cases hi : i.val = a
    · subst a
      simp only [hna,false_and,ite_false,true_and,true_or]
      split
      · congr 1
        funext r
        simpa [hna] using ih i r
      · rfl
    · simp [hi]
end MedianRows

theorem sramMedianRows_correct (hR : 8 ≤ R)
    (hmem : base + (2*k+1)*M ≤ N) (hN : N ≤ 2^W)
    (hw : 2*k+1 < 2^W) (coins : ℕ → Bool) (st : SRamState R N W)
    (f : Fin (2^W) → ℝ) (hf : StrictMono f) (i : Fin M) :
    f ((sramFinalState (sramMedianRows k M base hR) coins st).readMemNat (base+i.val)) =
      realMedian (fun r : Fin (2*k+1) => f (st.readMemNat (base+r.val*M+i.val))) := by
  simpa [sramMedianRows,addr,i.isLt] using all_ok hR coins st hmem hN hw f hf (List.range M)
    (fun _ h => List.mem_range.mp h) List.nodup_range i 0




private lemma loop_cost {p : ℕ → SRamProg R N W} {C : ℕ}
    (hp : ∀ a, sramWorstBitOps (p a) = C) (l : List ℕ) :
    sramWorstBitOps (loop p l) = l.length*C := by
  induction l with
  | nil => simp [loop,sramWorstBitOps]
  | cons a l ih => simp [loop,sramWorstBitOps,ih,hp,Nat.add_mul]

private lemma loop_coins {p : ℕ → SRamProg R N W}
    (hp : ∀ a, sramMaxCoins (p a) = 0) (l : List ℕ) :
    sramMaxCoins (loop p l) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [loop,sramMaxCoins,ih,hp]

theorem sramMedianRows_maxCoins (hR : 8 ≤ R) :
    sramMaxCoins (sramMedianRows (N := N) (W := W) k M base hR) = 0 := by
  have ht : ∀ a, sramMaxCoins (tick (N := N) (W := W) hR a) = 0 := by
    intro a
    rfl
  have hu (l : List ℕ) : ∀ a, sramMaxCoins (trial (N := N) (W := W) hR k l a) = 0 := by
    intro a
    simp [trial,start,finish,sramMaxCoins,sramInstrCoins,loop_coins ht]
  apply loop_coins
  intro a
  simp [col,sramMaxCoins,sramInstrCoins,loop_coins (hu _)]

theorem sramMedianRows_cost (hR : 8 ≤ R) :
    sramWorstBitOps (sramMedianRows (N := N) (W := W) k M base hR) ≤
      M*(2*k+1)^2*(64*sramMemOpCost N W) := by
  let m := sramMemOpCost N W
  let w := sramWordWidth W
  let t := 12*w+m
  have ht : ∀ a, sramWorstBitOps (tick (N := N) (W := W) hR a) = t := by
    intro a
    simp [tick,sramWorstBitOps,sramInstrCost,sramAluCost,t,w,m]
    ring
  let u := fun n => 26*w + m + n*t
  have hu (l : List ℕ) : ∀ a, sramWorstBitOps (trial (N := N) (W := W) hR k l a) = u l.length := by
    intro a
    simp [trial,start,finish,sramWorstBitOps,sramInstrCost,sramAluCost,loop_cost ht,u,m,w]
    ring
  have hv : ∀ a, sramWorstBitOps (col (N := N) (W := W) hR k M base a) =
      8*w+m+(2*k+1)*u (2*k+1) := by
    intro a
    simp [col,sramWorstBitOps,sramInstrCost,sramAluCost,loop_cost (hu _),w,m]
    ring
  rw [sramMedianRows,loop_cost hv,List.length_range,mul_assoc]
  apply Nat.mul_le_mul_left
  dsimp [u,t,w,m,sramMemOpCost]
  ring_nf
  omega

end WUP.Foundations




