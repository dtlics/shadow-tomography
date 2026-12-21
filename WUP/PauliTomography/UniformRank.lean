import WUP.PauliTomography.UniformCommMatrix
import WUP.PauliTomography.UniformNatProgramCompiler
import WUP.PauliTomography.UniformAssignments
import WUP.Foundations.BitCost

namespace WUP.PauliTomography.UniformRank
open WUP.Foundations NatProgram


variable {M N H b : ℕ} {s : ℕ → ℕ}
abbrev Mat (M : ℕ) := Fin M → Fin M → Bool

structure Good (s : ℕ → ℕ) (N H : ℕ) (e : NatExpr) (v : ℕ) : Prop where
  val : e.eval s = v
  peak : e.peak s ≤ H
  span : e.span ≤ N

namespace Good
variable {x y z : NatExpr} {u v w : ℕ}

lemma lit (hu : u ≤ H) : Good s N H (.const u) u :=
  ⟨rfl,hu,Nat.zero_le _⟩

lemma get {j : ℕ} (hj : j < N) (h : s j = v) (hv : v ≤ H) : Good s N H (.load j) v :=
  ⟨h,h.trans_le hv,hj⟩

lemma mux (hx : Good s N H x u) (hy : Good s N H y v) (hz : Good s N H z w) :
    Good s N H (.mux x y z) (if u ≠ 0 then v else w) := by
  refine ⟨by simp only [NatExpr.eval,hx.val,hy.val,hz.val],?_,?_⟩
  · have ht := (NatExpr.eval_le_peak y s).trans hy.peak
    have he := (NatExpr.eval_le_peak z s).trans hz.peak
    rw [NatExpr.peak, NatExpr.eval]
    exact max_le (max_le (max_le hx.peak hy.peak) hz.peak) (by split <;> assumption)
  · exact max_le (max_le hx.span hy.span) hz.span


lemma eq (hx : Good s N H x u) (hy : Good s N H y v) (h : 1 ≤ H) :
    Good s N H (.eq x y) (if u = v then 1 else 0) := by
  refine ⟨by simp only [NatExpr.eval,hx.val,hy.val],?_,max_le hx.span hy.span⟩
  rw [NatExpr.peak,NatExpr.eval]
  exact max_le (max_le hx.peak hy.peak) (by split <;> omega)

lemma le (hx : Good s N H x u) (hy : Good s N H y v) (h : 1 ≤ H) :
    Good s N H (.le x y) (if u ≤ v then 1 else 0) := by
  refine ⟨by simp only [NatExpr.eval,hx.val,hy.val],?_,max_le hx.span hy.span⟩
  rw [NatExpr.peak,NatExpr.eval]
  exact max_le (max_le hx.peak hy.peak) (by split <;> omega)

lemma muxEq (hx : Good s N H x u) (hy : Good s N H y v) (h : 1 ≤ H)
    {e f : NatExpr} {a d : ℕ} (he : Good s N H e a) (hf : Good s N H f d) :
    Good s N H (.mux (.eq x y) e f) (if u = v then a else d) := by
  simpa using (hx.eq hy h).mux he hf

end Good

def addr (b : ℕ) (i j : Fin M) := b+(i.val*M+j.val)
def next (M b : ℕ) := b+(M*M+1)

lemma idx_lt (i j : Fin M) : i.val*M+j.val < M*M := by
  have h := Nat.mul_le_mul_right M (show i.val+1 ≤ M from i.isLt)
  rw [Nat.succ_mul] at h
  omega

structure State (s : ℕ → ℕ) (N H b : ℕ) (A : Mat M) (r : ℕ) : Prop where
  hN : next M b ≤ N
  hH : M+1 ≤ H
  hr : r ≤ M
  mat : ∀ i j, s (addr b i j) = (A i j).toNat
  rank : s (b+M*M) = r


variable {A : Mat M} {r : ℕ}

def count (M b : ℕ) := NatExpr.load (b+M*M)

lemma State.count (hs : State s N H b A r) : Good s N H (count M b) r := by
  have hn := hs.hN
  unfold next at hn
  exact Good.get (by omega) hs.rank (hs.hr.trans (Nat.le_of_succ_le hs.hH))

lemma State.cell (hs : State s N H b A r) (i j : Fin M) :
    Good s N H (.load (addr b i j)) (A i j).toNat := by
  have hn := hs.hN
  have hh := hs.hH
  unfold next at hn
  exact Good.get (by unfold addr; have := idx_lt i j; omega) (hs.mat i j)
    (by cases A i j <;> simp; omega)

/-- Search from the top of column c for the first usable row. Return M if none. -/
def scan (M b : ℕ) (c : Fin M) : (k : ℕ) → k ≤ M → NatExpr → NatExpr
  | 0, _, e => e
  | k+1, h, e =>
      let i : Fin M := ⟨k,h⟩
      scan M b c k (by omega)
        (.mux (.mux (.le (count M b) (.const k)) (.load (addr b i c)) (.const 0))
          (.const k) e)

def pivot (M b : ℕ) (c : Fin M) := scan M b c M le_rfl (.const M)

def asIndex (p : Option (Fin M)) (v : ℕ) := match p with
  | some i => i.val
  | none => v


lemma scan_step (A : Mat M) (r : ℕ) (c i : Fin M) (v : ℕ) (p : Option (Fin M)) :
    asIndex (bitFindPivotStep M A r c i p).val v =
      asIndex p (if (if (if r ≤ i.val then 1 else 0 : ℕ) ≠ 0 then
        (A i c).toNat else 0) ≠ 0 then i.val else v) := by
  cases p with
  | some p => rfl
  | none =>
    by_cases h : r ≤ i.val <;> cases he : A i c <;>
      simp [bitFindPivotStep,BitComp.map_val,bAnd,h,he,asIndex]

lemma scan_good (hs : State s N H b A r) (c : Fin M) (k : ℕ) (h : k ≤ M)
    {e : NatExpr} {v : ℕ} (he : Good s N H e v) :
    Good s N H (scan M b c k h e)
      (asIndex (BitComp.iter k none (fun i => bitFindPivotStep M A r c
        ⟨i.val,by omega⟩)).val v) := by
  induction k generalizing e v with
  | zero => exact he
  | succ k ih =>
    have hh := hs.hH
    let i : Fin M := ⟨k,h⟩
    have hk : Good s N H (.const k) k := Good.lit (by omega)
    have ht := ((hs.count.le hk (by omega)).mux (hs.cell i c)
      (Good.lit (Nat.zero_le _))).mux hk he
    simp only [BitComp.iter,BitComp.bind_val,scan_step,Fin.val_castSucc,scan]
    exact ih (by omega) ht

lemma pivot_good (hs : State s N H b A r) (c : Fin M) :
    Good s N H (pivot M b c) (asIndex (bitFindPivotRow M A r c).val M) :=
  scan_good hs c M le_rfl (Good.lit (Nat.le_of_succ_le hs.hH))


/-- Static-address row read. The sentinel M reads zero. -/
def selectRow (M b : ℕ) (j : Fin M) (key : NatExpr) : (k : ℕ) → k ≤ M → NatExpr
  | 0, _ => .const 0
  | k+1, h => .mux (.eq key (.const k)) (.load (addr b ⟨k,h⟩ j))
    (selectRow M b j key k (by omega))

def rowVal (A : Mat M) (j : Fin M) (v : ℕ) :=
  if h : v < M then (A ⟨v,h⟩ j).toNat else 0

lemma selectRow_good (hs : State s N H b A r) (j : Fin M) {key : NatExpr} {v : ℕ}
    (hk : Good s N H key v) (k : ℕ) (h : k ≤ M) :
    Good s N H (selectRow M b j key k h) (if v < k then rowVal A j v else 0) := by
  induction k with
  | zero => simpa [selectRow] using (Good.lit (N := N) (s := s) (Nat.zero_le H))
  | succ k ih =>
    have hh := hs.hH
    have ht := hk.muxEq (Good.lit (show k ≤ H by omega)) (by omega)
      (hs.cell ⟨k,h⟩ j) (ih (by omega))
    rw [selectRow]
    by_cases hv : v = k
    · subst v
      simpa [rowVal,h,show k < M from h] using ht
    · rw [ite_eq_right hv] at ht
      simpa only [show v < k+1 ↔ v < k by omega] using ht


def row (M b : ℕ) (j : Fin M) (key : NatExpr) := selectRow M b j key M le_rfl

lemma row_good (hs : State s N H b A r) (j : Fin M) {key : NatExpr} {v : ℕ}
    (hk : Good s N H key v) : Good s N H (row M b j key) (rowVal A j v) := by
  have h := selectRow_good hs j hk M le_rfl
  by_cases hv : v < M
  · rwa [ite_eq_left hv] at h
  · simpa [rowVal,hv,row] using h

def swapKey (i : Fin M) (rank p : NatExpr) : NatExpr :=
  .mux (.eq (.const i.val) rank) p (.mux (.eq (.const i.val) p) rank (.const i.val))

def swapped (i : Fin M) (r p : ℕ) :=
  if i.val = r then p else if i.val = p then r else i.val

lemma swap_good (hs : State s N H b A r) (i : Fin M) {p : NatExpr} {u : ℕ}
    (hp : Good s N H p u) :
    Good s N H (swapKey i (count M b) p) (swapped i r u) := by
  have hh := hs.hH
  have hi : Good s N H (.const i.val) i.val := Good.lit (by omega)
  exact hi.muxEq hs.count (by omega) hp (hi.muxEq hp (by omega) hs.count hi)

lemma swapped_val (i r p : Fin M) :
    swapped i r.val p.val = (Equiv.swap r p i).val := by
  by_cases hi : i = r
  · subst i
    simp [swapped]
  by_cases hip : i = p
  · subst i
    simp [swapped,show p.val ≠ r.val from mt Fin.ext hi]
  simp [swapped,Equiv.swap_apply_of_ne_of_ne hi hip,
    show i.val ≠ r.val from mt Fin.ext hi,show i.val ≠ p.val from mt Fin.ext hip]


def elimExpr (M b : ℕ) (i j c : Fin M) (p : NatExpr) : NatExpr :=
  let d := swapKey i (count M b) p
  let u := row M b j d
  let v := row M b c d
  let w := row M b j p
  .mux (.eq (.const i.val) (count M b)) w
    (.mux (.eq u (.mux v w (.const 0))) (.const 0) (.const 1))

def elimVal (A : Mat M) (r : ℕ) (i j c : Fin M) (p : ℕ) :=
  let d := swapped i r p
  let u := rowVal A j d
  let v := rowVal A c d
  let w := rowVal A j p
  if i.val = r then w else if u = (if v ≠ 0 then w else 0) then 0 else 1

lemma elim_good (hs : State s N H b A r) (i j c : Fin M) {p : NatExpr} {u : ℕ}
    (hp : Good s N H p u) :
    Good s N H (elimExpr M b i j c p) (elimVal A r i j c u) := by
  have hh := hs.hH
  have h : 1 ≤ H := by omega
  have hi : Good s N H (.const i.val) i.val := Good.lit (by omega)
  have hd := swap_good hs i hp
  have hw := row_good hs j hp
  have hv := (row_good hs c hd).mux hw (Good.lit (Nat.zero_le H))
  exact hi.muxEq hs.count h hw
    ((row_good hs j hd).muxEq hv h (Good.lit (Nat.zero_le _)) (Good.lit h))

lemma xor_val (x y z : Bool) :
    (if x.toNat = (if y.toNat ≠ 0 then z.toNat else 0) then 0 else 1) =
      (xor x (y && z)).toNat := by
  cases x <;> cases y <;> cases z <;> rfl


lemma rowVal_fin (A : Mat M) (j i : Fin M) : rowVal A j i.val = (A i j).toNat := by
  simp [rowVal,i.isLt]

lemma elim_val (A : Mat M) (r i j c p : Fin M) :
    elimVal A r.val i j c p.val = ((bitElimCol M (bitRowSwap A r p) r c).val i j).toNat := by
  rw [bitElimCol_val_eq]
  simp only [elimVal,swapped_val,rowVal_fin,bitRowSwap,Equiv.swap_apply_left]
  by_cases hi : i = r
  · simp [hi]
  · rw [ite_eq_right (show i.val ≠ r.val from mt Fin.ext hi), ite_eq_right hi, xor_val]

def stepExpr (M b : ℕ) (i j c : Fin M) : NatExpr :=
  let p := pivot M b c
  .mux (.eq p (.const M)) (.load (addr b i j)) (elimExpr M b i j c p)

def stepCount (M b : ℕ) (c : Fin M) : NatExpr :=
  .mux (.eq (pivot M b c) (.const M)) (count M b) (.add (count M b) (.const 1))


lemma step_good (hs : State s N H b A r) (c : Fin M) :
    let t := (bitGF2ColStep M c (A,r)).val
    (∀ i j, Good s N H (stepExpr M b i j c) (t.1 i j).toNat) ∧
    Good s N H (stepCount M b c) t.2 ∧ t.2 ≤ M := by
  have hh := hs.hH
  have h1 : 1 ≤ H := by omega
  have hp := pivot_good hs c
  have hm : Good s N H (.const M) M := Good.lit (by omega)
  have hi : Good s N H (.add (count M b) (.const 1)) (r+1) := by
    refine ⟨by simp [NatExpr.eval,hs.count.val],?_,max_le hs.count.span (Nat.zero_le _)⟩
    simp only [NatExpr.peak,NatExpr.eval,hs.count.val]
    exact max_le (max_le hs.count.peak h1) (Nat.succ_le_succ hs.hr |>.trans hh)
  have hmat := fun i j => hp.muxEq hm h1 (hs.cell i j) (elim_good hs i j c hp)
  have hc := hp.muxEq hm h1 hs.count hi
  have hfind := bitFindPivotRow_spec M A r c
  dsimp only [bitGF2ColStep,BitComp.bind_val]
  cases he : (bitFindPivotRow M A r c).val with
  | none =>
    simp only [he,asIndex,ite_true] at hc hmat
    exact ⟨hmat,hc,hs.hr⟩
  | some p =>
    rw [he] at hfind
    have hlt : r < M := lt_of_le_of_lt hfind.1 p.isLt
    simp only [he,asIndex,ite_eq_right (ne_of_lt p.isLt)] at hc hmat
    simp only [dite_eq_left hlt, BitComp.map_val]
    refine ⟨fun i j => ?_,hc,hlt⟩
    rw [← elim_val]
    exact hmat i j


lemma scan_size (c : Fin M) (k : ℕ) (hk : k ≤ M) (e : NatExpr) :
    (scan M b c k hk e).size = 8*k+e.size := by
  induction k generalizing e with
  | zero => simp [scan]
  | succ k ih =>
    rw [scan, ih]
    simp only [count, NatExpr.size]
    ring

lemma selectRow_size (j : Fin M) (key : NatExpr) (k : ℕ) (hk : k ≤ M) :
    (selectRow M b j key k hk).size = k*(key.size+4)+1 := by
  induction k with
  | zero => simp [selectRow,NatExpr.size]
  | succ k ih =>
    simp only [selectRow,NatExpr.size,ih]
    ring

lemma stepExpr_size (i j c : Fin M) :
    (stepExpr M b i j c).size + 1 ≤ 128*(M+1)^2 := by
  simp only [stepExpr,elimExpr,swapKey,row,pivot,selectRow_size,scan_size,count,NatExpr.size]
  ring_nf
  omega

lemma stepCount_size (c : Fin M) :
    (stepCount M b c).size + 1 ≤ 128*(M+1)^2 := by
  simp only [stepCount,pivot,scan_size,count,NatExpr.size]
  ring_nf
  omega


def matrixExpr (M b : ℕ) (c : Fin M) (k : Fin (M*M)) :=
  let ij : Fin M × Fin M := finProdFinEquiv.symm k
  stepExpr M b ij.1 ij.2 c

def matrixWrites (M b : ℕ) (c : Fin M) : NatProgram :=
  writes (List.finRange (M*M)) (fun k => next M b+k.val) (matrixExpr M b c)

def column (M b : ℕ) (c : Fin M) : NatProgram :=
  matrixWrites M b c ++ [(next M b+M*M, stepCount M b c)]

lemma column_cost (M b : ℕ) (c : Fin M) :
    cost (column M b c) ≤ (M*M+1)*(128*(M+1)^2) := by
  have h := writes_cost (List.finRange (M*M)) (fun k => next M b+k.val)
    (matrixExpr M b c) (K := 128*(M+1)^2) (fun _ => stepExpr_size _ _ _)
  rw [List.length_finRange] at h
  rw [column,cost_append, Nat.succ_mul]
  simp only [cost,Nat.add_zero]
  exact Nat.add_le_add h (stepCount_size c)


lemma State.agree (hs : State s N H b A r) {t : ℕ → ℕ}
    (h : ∀ k < next M b, t k = s k) : State t N H b A r := by
  refine ⟨hs.hN,hs.hH,hs.hr,fun i j => ?_,?_⟩
  · exact (h _ (by unfold next addr; have := idx_lt i j; omega)).trans (hs.mat i j)
  · exact (h _ (by unfold next; omega)).trans hs.rank

theorem column_spec (hs : State s N H b A r) (c : Fin M)
    (hN : next M (next M b) ≤ N) :
    let p := column M b c
    let u := (bitGF2ColStep M c (A,r)).val
    Fits N H p s ∧ (∀ j < next M b, run p s j = s j) ∧
      State (run p s) N H (next M b) u.1 u.2 := by
  let u := (bitGF2ColStep M c (A,r)).val
  let out := next M b
  let v (k : Fin (M*M)) :=
    let ij : Fin M × Fin M := finProdFinEquiv.symm k
    (u.1 ij.1 ij.2).toNat
  have hbound : out+M*M < N := by
    change out+(M*M+1) ≤ N at hN
    omega
  have he (k : Fin (M*M)) (t : ℕ → ℕ) (h : ∀ j < out, t j = s j) :
      (matrixExpr M b c k).eval t = v k ∧
      (matrixExpr M b c k).peak t ≤ H ∧ (matrixExpr M b c k).span ≤ N := by
    let ij : Fin M × Fin M := finProdFinEquiv.symm k
    have hcell := (step_good (hs.agree h) c).1 ij.1 ij.2
    exact ⟨hcell.val,hcell.peak,hcell.span⟩

  obtain ⟨hf,hu,hv⟩ := writes_spec (List.finRange (M*M)) (fun k => out+k.val)
    (matrixExpr M b c) v (List.nodup_finRange _)
    (fun _ _ h => Fin.ext (Nat.add_left_cancel h)) (fun k => by omega) he
  let t := run (matrixWrites M b c) s
  have ht (j : ℕ) (hj : j < out) : t j = s j := hu j (fun k _ => by omega)
  obtain ⟨hc,hr⟩ := (step_good (hs.agree ht) c).2
  dsimp only [column]
  rw [fits_append, run_append]
  refine ⟨⟨hf,⟨hbound,hc.span,hc.peak,True.intro⟩⟩,?_,⟨hN,hs.hH,hr,?_,?_⟩⟩
  · intro j hj
    exact (Function.update_of_ne (show j ≠ out+M*M by change j < out at hj; omega)
      ((stepCount M b c).eval t) t).trans (ht _ hj)
  · intro i j
    have h := hv (finProdFinEquiv (i,j)) (by simp)
    have heq : (finProdFinEquiv (i,j)).val = i.val*M+j.val := by
      simp [finProdFinEquiv,Nat.mul_comm,Nat.add_comm]
    simp only [v,Equiv.symm_apply_apply,heq] at h
    exact (Function.update_of_ne (show addr out i j ≠ out+M*M by
      unfold addr; have := idx_lt i j; omega) ((stepCount M b c).eval t) t).trans h
  · exact (Function.update_self _ _ _).trans hc.val


def block (M b k : ℕ) := b+k*(M*M+1)

@[simp] lemma block_zero : block M b 0 = b := by simp [block]

lemma block_succ (k : ℕ) : block M b (k+1) = next M (block M b k) := by
  simp only [block,next,Nat.succ_mul,Nat.add_assoc]

def columns (M b : ℕ) : (k : ℕ) → k ≤ M → NatProgram
  | 0, _ => []
  | k+1, h => columns M b k (by omega) ++ column M (block M b k) ⟨k,h⟩

lemma columns_cost (k : ℕ) (h : k ≤ M) :
    cost (columns M b k h) ≤ k*((M*M+1)*(128*(M+1)^2)) := by
  induction k with
  | zero => simp [columns,cost]
  | succ k ih =>
    rw [columns,cost_append,Nat.succ_mul k]
    exact Nat.add_le_add (ih (by omega)) (column_cost _ _ _)


theorem columns_spec (hs : State s N H b A r) (k : ℕ) (h : k ≤ M)
    (hN : next M (block M b k) ≤ N) :
    let p := columns M b k h
    let u := (BitComp.iter k (A,r) (fun i => bitGF2ColStep M ⟨i.val,by omega⟩)).val
    Fits N H p s ∧ (∀ j < b, run p s j = s j) ∧
      State (run p s) N H (block M b k) u.1 u.2 := by
  induction k with
  | zero =>
    simp only [block_zero]
    exact ⟨True.intro,fun _ _ => rfl,hs⟩
  | succ k ih =>
    rw [block_succ] at hN
    have hprev : next M (block M b k) ≤ N := by unfold next at *; omega
    obtain ⟨hf,hkeep,hstate⟩ := ih (by omega) hprev
    obtain ⟨hcf,hck,hcs⟩ := column_spec hstate ⟨k,h⟩ hN
    simp only [columns,BitComp.iter,BitComp.bind_val,Fin.val_castSucc,Fin.val_last,
      block_succ, run_append, fits_append]
    refine ⟨⟨hf,hcf⟩,fun j hj => ?_,hcs⟩
    exact (hck j (by unfold next block; omega)).trans (hkeep j hj)

def rankOutput (M b : ℕ) := block M b (M+1)

lemma output_pos : rankOutput M b = block M b M + M*M + 1 := by
  simp only [rankOutput,block_succ,next,Nat.add_assoc]

/-- Reserve one block per elimination pass and copy the final rank and
half-rank into adjacent output cells. -/
def finish (M b : ℕ) : NatProgram :=
  let x := count M (block M b M)
  (rankOutput M b, x) :: (rankOutput M b+1, .div x (.const 2)) :: []


lemma finish_spec (hs : State s N H (block M b M) A r)
    (hN : rankOutput M b+2 ≤ N) (hH : 2 ≤ H) :
    let p := finish M b
    Fits N H p s ∧ (∀ j < rankOutput M b, run p s j = s j) ∧
      run p s (rankOutput M b) = r ∧ run p s (rankOutput M b+1) = r/2 := by
  let x := count M (block M b M)
  let t := Function.update s (rankOutput M b) (x.eval s)
  have hkeep (j : ℕ) (hj : j < rankOutput M b) : t j = s j :=
    Function.update_of_ne (ne_of_lt hj) _ _
  have hr : Good t N H x r :=
    (hs.agree (fun j hj => hkeep j (by rw [rankOutput,block_succ]; exact hj))).count
  have hd : Good t N H (.div x (.const 2)) (r/2) := by
    refine ⟨by simp only [NatExpr.eval,hr.val],?_,max_le hr.span (Nat.zero_le _)⟩
    rw [NatExpr.peak,NatExpr.eval,hr.val]
    exact max_le (max_le hr.peak hH)
      ((Nat.div_le_self _ _).trans (hs.hr.trans (Nat.le_of_succ_le hs.hH)))
  have hlt : rankOutput M b < N := by omega
  refine ⟨⟨hlt,hs.count.span,hs.count.peak,by omega,hd.span,hd.peak,True.intro⟩,
    fun j hj => ?_,?_,(Function.update_self _ _ _).trans hd.val⟩
  · exact (Function.update_of_ne (show j ≠ rankOutput M b+1 by omega) _ _).trans (hkeep j hj)
  · exact (Function.update_of_ne (show rankOutput M b ≠ rankOutput M b+1 by omega) _ _).trans
      ((Function.update_self _ _ _).trans hs.count.val)


def fromMatrix (M b : ℕ) : NatProgram :=
  [(b+M*M,.const 0)] ++ columns M b M le_rfl ++ finish M b

lemma fromMatrix_cost :
    cost (fromMatrix M b) ≤ 2 + M*((M*M+1)*(128*(M+1)^2)) + 6 := by
  rw [fromMatrix,cost_append,cost_append]
  exact Nat.add_le_add (Nat.add_le_add le_rfl (columns_cost _ _)) le_rfl

theorem fromMatrix_spec (A : Mat M)
    (hm : ∀ i j, s (addr b i j) = (A i j).toNat)
    (hN : rankOutput M b+2 ≤ N) (hH : max 2 (M+1) ≤ H) :
    let p := fromMatrix M b
    Fits N H p s ∧ (∀ j < b, run p s j = s j) ∧
      run p s (rankOutput M b) = (boolMatToZMod2 A).rank ∧
      run p s (rankOutput M b+1) = (boolMatToZMod2 A).rank / 2 := by
  have htop : next M (block M b M) ≤ N := by
    rw [rankOutput,block_succ] at hN
    omega
  have hbase : b+M*M < N := by unfold next block at htop; omega
  let t := Function.update s (b+M*M) 0
  have hs : State t N H b A 0 := by
    refine ⟨by unfold next; omega, by omega, Nat.zero_le _,?_, Function.update_self _ _ _⟩
    intro i j
    exact (Function.update_of_ne (show addr b i j ≠ b+M*M by
      unfold addr; have := idx_lt i j; omega) _ _).trans (hm i j)

  obtain ⟨hf,hu,hstate⟩ := columns_spec hs M le_rfl htop
  obtain ⟨hg,hv,hc,hd⟩ := finish_spec hstate hN (by omega)
  simp only [fromMatrix, fits_append, run_append]
  rw [← bitGF2Rank_eq_rank]
  refine ⟨⟨⟨⟨hbase,Nat.zero_le _,Nat.zero_le _,True.intro⟩,hf⟩,hg⟩,?_,hc,hd⟩
  intro j hj
  exact (hv j (by unfold rankOutput block; omega)).trans ((hu j hj).trans
    (Function.update_of_ne (show j ≠ b+M*M by omega) _ _))

end WUP.PauliTomography.UniformRank
namespace WUP.PauliTomography
open WUP.Foundations NatProgram UniformRank

/-- The program depends only on array sizes and addresses. It consumes a
packed Pauli list in its original order, including repetitions and identities. -/
def uniformPauliRank (n M base out : ℕ) : NatProgram :=
  commMatrixProg n M base out ++ fromMatrix M out

def rankBudget (n M : ℕ) := M*M*(20*n+2) + (2 + M*((M*M+1)*(128*(M+1)^2)) + 6)

theorem uniformPauliRank_cost (n M base out : ℕ) :
    cost (uniformPauliRank n M base out) ≤ rankBudget n M := by
  rw [uniformPauliRank,cost_append]
  exact Nat.add_le_add (commMatrixProg_cost _ _ _ _) fromMatrix_cost

variable {n M N H base out : ℕ} {P : Fin M → PauliString n} {m : ℕ → ℕ}

theorem uniformPauliRank_spec (hp : pauliMemSpec P base m) (hb : base + M*n ≤ out)
    (hn : out+(M+1)*(M*M+1)+2 ≤ N) (hh : max 4 (M+1) ≤ H) :
    let p := uniformPauliRank n M base out
    let dst := out+(M+1)*(M*M+1)
    Fits N H p m ∧ (∀ k < out, run p m k = m k) ∧
    run p m dst = (pauliCommMatrix P).rank ∧
    run p m (dst+1) = (pauliCommMatrix P).rank / 2 := by
  have hmem : out+M*M ≤ N := by
    rw [Nat.succ_mul] at hn
    omega
  obtain ⟨hf,hkeep,hm⟩ := commMatrixProg_spec hp hb hmem (by omega : 4 ≤ H)
  obtain ⟨hg,hpres,hr,hd⟩ := fromMatrix_spec (b := out)
    (s := run (commMatrixProg n M base out) m) (bitBuildCommMat n M P).val hm hn
    (show max 2 (M+1) ≤ H by omega)
  have heq : boolMatToZMod2 (bitBuildCommMat n M P).val = pauliCommMatrix P := by
    ext i j
    exact bitBuildCommMat_val n M P i j
  rw [heq] at hr hd
  simp only [uniformPauliRank,fits_append,run_append]
  exact ⟨⟨hf,hg⟩,fun k hk => (hpres k hk).trans (hkeep k hk),hr,hd⟩

def rankMem (n M : ℕ) := M*n+(M+1)*(M*M+1)+2
def rankWidth (n M : ℕ) := NatProgram.width (rankMem n M) (max 4 (M+1))

/-- Compilation uses only the two dimensions, not the list entries. -/
def sramUniformPauliRank (n M : ℕ) :
    SRamProg (rankBudget n M+1) (rankMem n M) (rankWidth n M) :=
  NatProgram.compile (rankBudget n M) (rankMem n M) (rankWidth n M)
    (uniformPauliRank n M 0 (M*n))

/-- For every public list, the same compiled program derives the exact
commutation rank and the half-rank used in the schedule. It preserves the
list, uses no coins, and has polynomial program size and worst-case work. -/
theorem sramUniformPauliRank_spec
    (st : SRamState (rankBudget n M+1) (rankMem n M) (rankWidth n M))
    (hp : pauliMemSpec P 0 (fun j => (st.readMemNat j).val)) (cs : ℕ → Bool) :
    let p := sramUniformPauliRank n M
    let dst := M*n+(M+1)*(M*M+1)
    let t := sramFinalState p cs st
    (t.readMemNat dst).val = (pauliCommMatrix P).rank ∧
    (t.readMemNat (dst+1)).val = (pauliCommMatrix P).rank / 2 ∧
    (∀ j < M*n, t.readMemNat j = st.readMemNat j) ∧
    sramMaxCoins p = 0 ∧ NatExpr.syntaxNodes p ≤ 7*rankBudget n M + 1 ∧
    sramWorstBitOps p ≤ rankBudget n M * (40*(sramAddrWidth (rankMem n M) + rankWidth n M + 1)^2) := by
  let N := rankMem n M
  let W := rankWidth n M
  let R := rankBudget n M
  let q := uniformPauliRank n M 0 (M*n)
  obtain ⟨hf,hkeep,hr,hd⟩ := uniformPauliRank_spec hp (by simp : 0+M*n ≤ M*n)
    (le_refl (rankMem n M)) (le_refl (max 4 (M+1)))
  have hc := uniformPauliRank_cost n M 0 (M*n)
  obtain ⟨hn,hh⟩ := width_spec N (max 4 (M+1))
  have hout := compile_spec q _ cs st (fun _ _ => rfl) hf hc hn hh
  obtain ⟨hzero,hcost⟩ := compile_cost q R N W
  refine ⟨(hout _ (by unfold rankMem; omega)).trans hr,
    (hout _ (by unfold rankMem; omega)).trans hd,?_,hzero,
    (compile_nodes q R N W).trans (by gcongr),?_⟩
  · intro j hj
    exact Fin.ext ((hout _ (by unfold rankMem; omega)).trans (hkeep j hj))
  · exact hcost.trans (Nat.mul_le_mul hc (NatExpr.unitCost_le N W))

end WUP.PauliTomography
