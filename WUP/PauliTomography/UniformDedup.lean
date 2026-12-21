import WUP.PauliTomography.UniformNatProgramCompiler
import WUP.PauliTomography.PauliOrder
import WUP.PauliTomography.UniformPauliInput
import WUP.PauliTomography.Core

namespace WUP.PauliTomography.UniformDedup
open WUP.Foundations

variable {n M : ℕ} (P : Fin M → PauliString n)

/-- Keep the first occurrence of each nonidentity Pauli. -/
def reps : Finset (Fin M) :=
  Finset.univ.filter fun i => P i ≠ pauliId n ∧ ∀ j, j < i → P j ≠ P i

@[simp] theorem mem_reps (i : Fin M) :
    i ∈ reps P ↔ P i ≠ pauliId n ∧ ∀ j, j < i → P j ≠ P i := by simp [reps]

theorem unique {i j : Fin M} (hi : i ∈ reps P) (hj : j ∈ reps P) (h : P i = P j) :
    i = j := by
  rcases lt_trichotomy i j with a|a|a
  · exact False.elim (((mem_reps P j).mp hj).2 i a h)
  · exact a
  · exact False.elim (((mem_reps P i).mp hi).2 j a h.symm)

theorem exists_rep (i : Fin M) (hi : P i ≠ pauliId n) :
    ∃ j ∈ reps P, P j = P i := by
  let s := Finset.univ.filter fun j => P j = P i
  have hs : s.Nonempty := ⟨i, by simp [s]⟩
  have h : P (s.min' hs) = P i := (Finset.mem_filter.mp (s.min'_mem hs)).2
  refine ⟨s.min' hs, (mem_reps P _).mpr ⟨fun e => hi (h.symm.trans e), ?_⟩, h⟩
  intro j hj he
  exact (not_le_of_gt hj) (s.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.trans h⟩))

def key (p : PauliString n) := List.ofFn fun j => pauliDigit (p j)

theorem key_injective : Function.Injective (key (n := n)) := by
  intro p q h
  funext j
  exact pauliDigit_injective (congrFun (List.ofFn_injective h) j)

def pos (i : Fin M) := ((reps P).filter (fun j => key (P j) < key (P i))).card

theorem pos_strict {i j : Fin M} (hi : i ∈ reps P) (h : key (P i) < key (P j)) : pos P i < pos P j := by
  apply Finset.card_lt_card
  refine ⟨fun _ hk => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).1,
    lt_trans (Finset.mem_filter.mp hk).2 h⟩, fun hs => ?_⟩
  exact (lt_irrefl (key (P i))) (Finset.mem_filter.mp (hs (Finset.mem_filter.mpr ⟨hi,h⟩))).2

theorem pos_lt {i : Fin M} (hi : i ∈ reps P) : pos P i < (reps P).card := by
  apply Finset.card_lt_card
  refine ⟨Finset.filter_subset _ _, fun hs => ?_⟩
  exact (lt_irrefl (key (P i))) (Finset.mem_filter.mp (hs hi)).2

theorem pos_inj {i j : Fin M} (hi : i ∈ reps P) (hj : j ∈ reps P)
    (h : pos P i = pos P j) : i = j := by
  rcases lt_trichotomy (key (P i)) (key (P j)) with a|a|a
  · exact False.elim ((pos_strict P hi a).ne h)
  · exact unique P hi hj (key_injective a)
  · exact False.elim ((pos_strict P hj a).ne h.symm)

theorem pos_surj (a : Fin (reps P).card) :
    ((reps P).filter fun i => pos P i = a.val).Nonempty := by
  let f : ↥(reps P) → Fin (reps P).card := fun i => ⟨pos P i.val, pos_lt P i.property⟩
  have hf : Function.Injective f := fun i j he =>
    Subtype.ext (pos_inj P i.property j.property (congrArg Fin.val he))
  have hb : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, by rw [Fintype.card_coe, Fintype.card_fin]⟩
  obtain ⟨i,hi⟩ := hb.2 a
  exact ⟨i.val,Finset.mem_filter.mpr ⟨i.property,congrArg Fin.val hi⟩⟩

def row (a : Fin (reps P).card) : Fin M := Finset.min' _ (pos_surj P a)

theorem row_spec (a : Fin (reps P).card) : row P a ∈ reps P ∧ pos P (row P a) = a.val :=
  Finset.mem_filter.mp (Finset.min'_mem _ (pos_surj P a))

def labels (a : Fin (reps P).card) := P (row P a)

theorem nonid (a : Fin (reps P).card) : labels P a ≠ pauliId n :=
  ((mem_reps P _).mp (row_spec P a).1).1

theorem injective : Function.Injective (labels P) := by
  intro a b h
  have e := unique P (row_spec P a).1 (row_spec P b).1 h
  exact Fin.ext ((row_spec P a).2.symm.trans ((congrArg (pos P) e).trans (row_spec P b).2))

theorem covers (i : Fin M) (hi : P i ≠ pauliId n) :
    ∃ a, labels P a = P i := by
  obtain ⟨j,hj,he⟩ := exists_rep P i hi
  let a : Fin (reps P).card := ⟨pos P j,pos_lt P hj⟩
  have e := pos_inj P (row_spec P a).1 hj (show pos P (row P a) = pos P j from (row_spec P a).2)
  exact ⟨a, (congrArg P e).trans he⟩

theorem cardinal : (reps P).card = ((Finset.univ.image P).erase (pauliId n)).card := by
  have h : (reps P).image P = (Finset.univ.image P).erase (pauliId n) := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_erase.mpr ⟨((mem_reps P _).mp hi).1,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    · intro hx
      obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hm
      exact Finset.mem_image.mpr (exists_rep P i hne)
  rw [← h, Finset.card_image_iff.mpr (fun _ hi _ hj => unique P hi hj)]

private theorem rank_sub {L : ℕ} (Q : Fin L → PauliString n)
    (h : ∀ a, ∃ i, Q a = P i) : (pauliCommMatrix Q).rank ≤ (pauliCommMatrix P).rank := by
  choose f hf using h
  have he : Q = P ∘ f := funext hf
  rw [he]
  exact Matrix.rank_submatrix_le (pauliCommMatrix P) f f

theorem rank_eq : (pauliCommMatrix P).rank = (pauliCommMatrix (labels P)).rank := by
  obtain ⟨_,hn,_,_,hm,hs,hr,hr'⟩ := ramPauliDedupMapAndRank_spec n M P
  apply le_antisymm
  · rw [← hr,hr']
    apply rank_sub
    intro a
    obtain ⟨i,hi⟩ := hs a
    have he := hm i a hi
    obtain ⟨b,hb⟩ := covers P i (fun h => hn a (he.trans h))
    exact ⟨b,he.trans hb.symm⟩
  · exact rank_sub P _ (fun a => ⟨row P a,rfl⟩)

end WUP.PauliTomography.UniformDedup

namespace WUP.PauliTomography.UniformDedup
open WUP.Foundations

variable {n M : ℕ} (P : Fin M → PauliString n)

/-- Zero means the identity. Positive codes are one-based compact indices. -/
def code (i : Fin M) : ℕ := ∑ j ∈ reps P, if P j = P i then pos P j + 1 else 0

theorem code_id {i : Fin M} (h : P i = pauliId n) : code P i = 0 := by
  exact Finset.sum_eq_zero fun j hj => ite_eq_right (fun e => ((mem_reps P j).mp hj).1 (e.trans h))

theorem code_label {i : Fin M} {a : Fin (reps P).card} (h : labels P a = P i) :
    code P i = a.val + 1 := by
  unfold code
  rw [Finset.sum_eq_single (row P a)]
  · rw [ite_eq_left (show P (row P a) = P i from h), (row_spec P a).2]
  · intro j hj hj'
    exact ite_eq_right (fun e => hj' (unique P hj (row_spec P a).1 (e.trans h.symm)))
  · exact fun hn => False.elim (hn (row_spec P a).1)

def revMap (i : Fin M) : Option (Fin (reps P).card) :=
  if h : code P i ≠ 0 ∧ code P i - 1 < (reps P).card then some ⟨_,h.2⟩ else none

theorem revMap_id {i : Fin M} (h : P i = pauliId n) : revMap P i = none := by
  simp [revMap,code_id P h]

theorem revMap_label {i : Fin M} {a : Fin (reps P).card} (h : labels P a = P i) :
    revMap P i = some a := by
  unfold revMap
  rw [dite_eq_left (by rw [code_label P h]; exact ⟨Nat.succ_ne_zero _,a.isLt⟩)]
  exact congrArg some (Fin.ext (by simp [code_label P h]))

def restore (x : Fin (reps P).card → ℝ) (i : Fin M) : ℝ :=
  ((revMap P i).map x).getD 1

theorem restore_correct (ρ : MState (QubitVec n)) (x : Fin (reps P).card → ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) (hx : ∀ a, |x a - ρ.exp_val (pauliHerm (labels P a))| ≤ ε) :
    ∀ i, |restore P x i - ρ.exp_val (pauliHerm (P i))| ≤ ε := by
  intro i
  by_cases h : P i = pauliId n
  · simpa [restore,revMap_id P h,h,pauliHerm_pauliId_exp_val] using hε
  obtain ⟨a,ha⟩ := covers P i h
  simpa [restore,revMap_label P ha,ha] using hx a

end WUP.PauliTomography.UniformDedup


namespace WUP.PauliTomography.UniformDedup
open WUP.Foundations
variable {n M base : ℕ} {mem : ℕ → ℕ} {P : Fin M → PauliString n}

def total : (m : ℕ) → (Fin m → NatExpr) → NatExpr
  | 0, _ => .const 0
  | m+1, f => .add (total m (fun j => f j.castSucc)) (f (Fin.last m))

theorem eval_total (m : ℕ) (f : Fin m → NatExpr) :
    (total m f).eval mem = ∑ j, (f j).eval mem := by
  induction m with
  | zero => simp [total,NatExpr.eval]
  | succ m ih => rw [total,NatExpr.eval,ih,Fin.sum_univ_castSucc]

def digitE (base : ℕ) (i : Fin M) (j : Fin n) : NatExpr := .load (base + (i.val*n+j.val))

def matchE (base n : ℕ) (i : Fin M) (ref : Fin n → NatExpr) : NatExpr :=
  .eq (total n (fun j => .eq (.eq (digitE base i j) (ref j)) (.const 0))) (.const 0)

theorem eval_match (hp : pauliMemSpec P base mem) (i : Fin M) (ref : Fin n → NatExpr)
    (p : PauliString n) (hr : ∀ j, (ref j).eval mem = pauliDigit (p j)) :
    (matchE base n i ref).eval mem = if P i = p then 1 else 0 := by
  simp only [matchE,NatExpr.eval,eval_total,digitE,hp i,hr]
  congr 1
  simp [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _),
    pauliDigit_injective.eq_iff, funext_iff]

def keepE (base n : ℕ) (i : Fin M) : NatExpr :=
  .eq (.add (matchE base n i (fun _ => .const 0))
    (total M (fun j => if j < i then matchE base n j (digitE base i) else .const 0))) (.const 0)

theorem eval_keep (hp : pauliMemSpec P base mem) (i : Fin M) :
    (keepE base n i).eval mem = if i ∈ reps P then 1 else 0 := by
  have he (j : Fin M) :
      NatExpr.eval mem (if j < i then matchE base n j (digitE base i) else .const 0) =
        if j < i ∧ P j = P i then 1 else 0 := by
    by_cases h : j < i
    · simp [h,eval_match hp j (digitE base i) (P i) (hp i)]
    · simp [h,NatExpr.eval]
  simp only [keepE,NatExpr.eval,eval_total,he,
    eval_match hp i (fun _ => .const 0) (pauliId n) (fun _ => rfl)]
  simp [mem_reps]

def sizeE (base n M : ℕ) := total M (keepE base n)

def lexE : (m : ℕ) → (Fin m → NatExpr) → (Fin m → NatExpr) → NatExpr
  | 0, _, _ => .const 0
  | m+1, x, y => .mux (.eq (x 0) (y 0))
      (lexE m (fun j => x j.succ) (fun j => y j.succ)) (.le (x 0) (y 0))

theorem eval_lex (m : ℕ) (x y : Fin m → NatExpr) :
    (lexE m x y).eval mem =
      if List.ofFn (fun j => (x j).eval mem) < List.ofFn (fun j => (y j).eval mem) then 1 else 0 := by
  induction m with
  | zero => simp [lexE,NatExpr.eval]
  | succ m ih =>
    rw [lexE,NatExpr.eval,ih,List.ofFn_succ,List.ofFn_succ]
    simp only [NatExpr.eval,List.cons_lt_cons_iff]
    by_cases h : (x 0).eval mem = (y 0).eval mem
    · simp [h]
    · simp [h,lt_iff_le_and_ne]

def posE (base n : ℕ) (i : Fin M) :=
  total M (fun j => .mux (lexE n (digitE base j) (digitE base i)) (keepE base n j) (.const 0))

def codeE (base n : ℕ) (i : Fin M) :=
  total M (fun j => .mux (keepE base n j)
    (.mux (matchE base n j (digitE base i)) (.add (posE base n j) (.const 1)) (.const 0)) (.const 0))

def labelE (base M a : ℕ) (k : Fin n) :=
  total M (fun j => .mux (keepE base n j)
    (.mux (.eq (posE base n j) (.const a)) (digitE base j k) (.const 0)) (.const 0))

theorem eval_size (hp : pauliMemSpec P base mem) :
    (sizeE base n M).eval mem = (reps P).card := by
  simp only [sizeE, eval_total, eval_keep hp, ← Finset.sum_filter]
  simp [reps]

theorem eval_pos (hp : pauliMemSpec P base mem) (i : Fin M) :
    (posE base n i).eval mem = pos P i := by
  unfold posE pos
  have he (j : Fin M) :
      NatExpr.eval mem (.mux (lexE n (digitE base j) (digitE base i)) (keepE base n j) (.const 0)) =
        if j ∈ (reps P).filter (fun j => key (P j) < key (P i)) then 1 else 0 := by
    by_cases h : key (P j) < key (P i)
    · have he : (j ∈ (reps P).filter (fun j => key (P j) < key (P i))) ↔ j ∈ reps P :=
        ⟨fun h => (Finset.mem_filter.mp h).1,fun hr => Finset.mem_filter.mpr ⟨hr,h⟩⟩
      rw [if_congr he rfl rfl]
      unfold key at h
      simp [NatExpr.eval,eval_lex,eval_keep hp,digitE,hp j,hp i,h]
    · have he : j ∉ (reps P).filter (fun j => key (P j) < key (P i)) :=
        fun hj => h (Finset.mem_filter.mp hj).2
      rw [ite_eq_right he]
      unfold key at h
      simp [NatExpr.eval,eval_lex,digitE,hp j,hp i,h]
  simp only [eval_total,he,← Finset.sum_filter]
  rw [show Finset.univ.filter (fun j => j ∈ (reps P).filter (fun j => key (P j) < key (P i))) =
    (reps P).filter (fun j => key (P j) < key (P i)) by ext; simp]
  simp



theorem eval_code (hp : pauliMemSpec P base mem) (i : Fin M) :
    (codeE base n i).eval mem = code P i := by
  have h : Finset.univ.filter (fun j => j ∈ reps P) = reps P := by ext; simp
  unfold codeE code
  rw [eval_total,← h,Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [NatExpr.eval,eval_keep hp,eval_pos hp,eval_match hp j (digitE base i) (P i) (hp i)]
  split_ifs <;> simp_all

theorem eval_label (hp : pauliMemSpec P base mem) (a : Fin (reps P).card) (k : Fin n) :
    (labelE base M a.val k).eval mem = pauliDigit (labels P a k) := by
  unfold labelE
  rw [eval_total,Finset.sum_eq_single (row P a)]
  · simp only [NatExpr.eval,eval_keep hp,eval_pos hp,digitE,hp (row P a),(row_spec P a).1,
      (row_spec P a).2,labels]
    simp
  · intro j _ hj
    by_cases hr : j ∈ reps P
    · have h : pos P j ≠ a.val := fun e =>
        hj (pos_inj P hr (row_spec P a).1 (e.trans (row_spec P a).2.symm))
      simp only [NatExpr.eval,eval_keep hp,eval_pos hp,hr,h,↓reduceIte]
      simp
    · simp only [NatExpr.eval,eval_keep hp,hr,↓reduceIte]
      simp
  · simp

end WUP.PauliTomography.UniformDedup

namespace WUP.PauliTomography.UniformDedup
open WUP.Foundations

/-- Common bounds for syntax, literals and all intermediate register values. -/
structure Fits (mem : ℕ → ℕ) (R b : ℕ) (e : NatExpr) : Prop where
  size : e.size ≤ b
  span : e.span ≤ R
  literal : e.literal ≤ b
  peak : e.peak mem ≤ b

namespace Fits
variable {mem : ℕ → ℕ} {R b c d : ℕ} {x y z : NatExpr}

theorem mono (h : Fits mem R b x) (hbc : b ≤ c) : Fits mem R c x :=
  ⟨h.size.trans hbc,h.span,h.literal.trans hbc,h.peak.trans hbc⟩

theorem const (u : ℕ) : Fits mem R (u+1) (.const u) := by
  constructor <;> simp [NatExpr.size,NatExpr.span,NatExpr.literal,NatExpr.peak]

theorem add (a : Fits mem R b x) (h : Fits mem R c y) : Fits mem R (b+c+1) (.add x y) := by
  have ax := (x.eval_le_peak mem).trans a.peak
  have ay := (y.eval_le_peak mem).trans h.peak
  obtain ⟨s,t,u,v⟩ := a
  obtain ⟨w,q,r,p⟩ := h
  constructor <;> simp only [NatExpr.size,NatExpr.span,NatExpr.literal,NatExpr.peak,NatExpr.eval] <;> omega

theorem eq (a : Fits mem R b x) (h : Fits mem R c y) : Fits mem R (b+c+1) (.eq x y) := by
  obtain ⟨s,t,u,v⟩ := a
  obtain ⟨w,q,r,p⟩ := h
  constructor <;> simp only [NatExpr.size,NatExpr.span,NatExpr.literal,NatExpr.peak,NatExpr.eval] <;>
    (try split) <;> omega

theorem mux (a : Fits mem R b x) (h : Fits mem R c y) (k : Fits mem R d z) :
    Fits mem R (b+c+d+1) (.mux x y z) := by
  have ay := (y.eval_le_peak mem).trans h.peak
  have az := (z.eval_le_peak mem).trans k.peak
  obtain ⟨s,t,u,v⟩ := a
  obtain ⟨w,q,r,p⟩ := h
  obtain ⟨s',t',u',v'⟩ := k
  constructor <;> simp only [NatExpr.size,NatExpr.span,NatExpr.literal,NatExpr.peak,NatExpr.eval] <;>
    (try split) <;> omega

theorem sum {m : ℕ} {f : Fin m → NatExpr} (h : ∀ j, Fits mem R b (f j)) :
    Fits mem R (1 + m*(b+1)) (total m f) := by
  induction m with
  | zero => simpa [total] using (const (mem := mem) (R := R) 0)
  | succ m ih =>
    rw [total,Nat.succ_mul]
    exact ((ih (f := fun j => f j.castSucc) (fun j => h _)).add (h _)).mono (by omega)

end Fits


variable {n M base : ℕ} {mem : ℕ → ℕ} {P : Fin M → PauliString n}

def matchBudget (n : ℕ) := 1 + n * (3+3+1+1+1+1) + 1 + 1
def keepBudget (n M : ℕ) := matchBudget n + (1 + M*(matchBudget n+1)) + 1 + 1 + 1
def sizeBudget (n M : ℕ) := 1 + M*(keepBudget n M+1)
def posBudget (n M : ℕ) := 1 + M*((1+n*15)+keepBudget n M+1+1+1)
def codeBudget (n M : ℕ) :=
  1 + M*(keepBudget n M + (matchBudget n + (posBudget n M + 2 + 1) + 1 + 1) + 1 + 1 + 1)
def labelBudget (n M : ℕ) :=
  1 + M*(keepBudget n M + (posBudget n M + (M+1) + 1 + 3 + 1 + 1) + 1 + 1 + 1)

theorem digit_fits (hp : pauliMemSpec P base mem) (i : Fin M) (j : Fin n) :
    Fits mem (base + M*n) 3 (digitE base i j) := by
  have h : (i.val+1)*n ≤ M*n := Nat.mul_le_mul_right n i.isLt
  rw [Nat.succ_mul] at h
  constructor
  · exact Nat.le_succ_of_le (Nat.le_succ _)
  · simp only [digitE,NatExpr.span]; omega
  · exact Nat.zero_le _
  · exact (hp i j).trans_le (Nat.le_of_lt_succ (pauliDigit_lt _))

theorem match_fits (hp : pauliMemSpec P base mem) (i : Fin M) (ref : Fin n → NatExpr)
    (hr : ∀ j, Fits mem (base + M*n) 3 (ref j)) :
    Fits mem (base + M*n) (matchBudget n) (matchE base n i ref) :=
  (Fits.sum (m := n) (f := fun j => .eq (.eq (digitE base i j) (ref j)) (.const 0))
    (fun j => ((digit_fits hp i j).eq (hr j)).eq (Fits.const 0))).eq (Fits.const 0)

theorem keep_fits (hp : pauliMemSpec P base mem) (i : Fin M) :
    Fits mem (base + M*n) (keepBudget n M) (keepE base n i) := by
  unfold keepE keepBudget
  apply Fits.eq _ (Fits.const 0)
  apply Fits.add (match_fits hp _ _ (fun _ => (Fits.const 0).mono (by decide)))
  apply Fits.sum
  intro j
  split
  · exact match_fits hp j _ (digit_fits hp i)
  · exact (Fits.const 0).mono (by unfold matchBudget; omega)

theorem size_fits (hp : pauliMemSpec P base mem) :
    Fits mem (base + M*n) (sizeBudget n M) (sizeE base n M) :=
  Fits.sum (f := keepE base n) (keep_fits hp)

theorem lex_fits {m R : ℕ} (x y : Fin m → NatExpr)
    (hx : ∀ i, Fits mem R 3 (x i)) (hy : ∀ i, Fits mem R 3 (y i)) :
    Fits mem R (1+m*15) (lexE m x y) := by
  induction m with
  | zero => simpa [lexE] using (Fits.const (R := R) (mem := mem) 0)
  | succ m ih =>
    have h : Fits mem R 7 (.le (x 0) (y 0)) := by
      obtain ⟨s,t,u,v⟩ := hx 0
      obtain ⟨s',t',u',v'⟩ := hy 0
      constructor <;> simp only [NatExpr.size,NatExpr.span,NatExpr.literal,NatExpr.peak,NatExpr.eval] <;>
        (try split) <;> omega
    rw [lexE,Nat.succ_mul]
    exact (((hx 0).eq (hy 0)).mux (ih (fun j => x j.succ) (fun j => y j.succ)
      (fun j => hx _) (fun j => hy _)) h).mono (by omega)

theorem pos_fits (hp : pauliMemSpec P base mem) (i : Fin M) :
    Fits mem (base + M*n) (posBudget n M) (posE base n i) := by
  unfold posE posBudget
  apply Fits.sum
  intro j
  exact (lex_fits _ _ (digit_fits hp j) (digit_fits hp i)).mux (keep_fits hp j) (Fits.const 0)

theorem code_fits (hp : pauliMemSpec P base mem) (i : Fin M) :
    Fits mem (base + M*n) (codeBudget n M) (codeE base n i) := by
  unfold codeE codeBudget
  apply Fits.sum
  intro j
  exact (keep_fits hp j).mux ((match_fits hp j _ (digit_fits hp i)).mux
    ((pos_fits hp j).add (Fits.const 1)) (Fits.const 0)) (Fits.const 0)

theorem label_fits (hp : pauliMemSpec P base mem) (a : ℕ) (ha : a ≤ M) (k : Fin n) :
    Fits mem (base + M*n) (labelBudget n M) (labelE base M a k) := by
  unfold labelE labelBudget
  apply Fits.sum
  intro j
  exact (keep_fits hp j).mux (((pos_fits hp j).eq ((Fits.const a).mono
    (Nat.succ_le_succ ha))).mux (digit_fits hp j k) (Fits.const 0)) (Fits.const 0)

end WUP.PauliTomography.UniformDedup




namespace WUP.PauliTomography.UniformDedup
open WUP.Foundations
variable {n M base : ℕ} {mem : ℕ → ℕ} {P : Fin M → PauliString n}

def routeE (base n answersBase D : ℕ) (i : Fin M) : NatExpr :=
  .mux (codeE base n i) (total M (fun j => .mux (.eq (codeE base n i) (.const (j.val+1)))
    (.load (answersBase+j.val)) (.const 0))) (.const (2*D))

theorem eval_route_id (hp : pauliMemSpec P base mem) {i : Fin M}
    (h : P i = pauliId n) (answersBase D : ℕ) :
    (routeE base n answersBase D i).eval mem = 2*D := by
  simp [routeE,NatExpr.eval,eval_code hp,code_id P h]

theorem count_le (P : Fin M → PauliString n) : (reps P).card ≤ M := by
  simpa using Finset.card_le_univ (reps P)

theorem eval_route_label (hp : pauliMemSpec P base mem) {i : Fin M} {a : Fin (reps P).card}
    (h : labels P a = P i) (answersBase D : ℕ) :
    (routeE base n answersBase D i).eval mem = mem (answersBase+a.val) := by
  let j : Fin M := ⟨a.val,a.isLt.trans_le (count_le P)⟩
  unfold routeE
  rw [NatExpr.eval,eval_code hp,code_label P h,ite_eq_left (Nat.succ_ne_zero _),
    eval_total, Finset.sum_eq_single j]
  · simp [NatExpr.eval,eval_code hp,code_label P h,j]
  · intro k _ hk
    have hne : a.val ≠ k.val := fun e => hk (Fin.ext e.symm)
    simp [NatExpr.eval,eval_code hp,code_label P h,hne]
  · simp

def routeBudget (n M D : ℕ) :=
  codeBudget n M + (1 + M*(codeBudget n M + (M+1) + 1 + (2*D+1) + 1 + 1 + 1)) + (2*D+1) + 1

theorem route_fits (hp : pauliMemSpec P base mem) (answersBase D : ℕ) (i : Fin M)
    (ha : ∀ j : Fin M, mem (answersBase+j.val) ≤ 2*D) :
    Fits mem (max (base+M*n) (answersBase+M)) (routeBudget n M D) (routeE base n answersBase D i) := by
  have hc := code_fits hp i
  have h : Fits mem (max (base+M*n) (answersBase+M)) (codeBudget n M) (codeE base n i) :=
    ⟨hc.size,hc.span.trans (le_max_left _ _),hc.literal,hc.peak⟩
  unfold routeE routeBudget
  apply Fits.mux h _ (Fits.const _)
  apply Fits.sum
  intro j
  have hj : Fits mem (max (base+M*n) (answersBase+M)) (2*D+1) (.load (answersBase+j.val)) := by
    constructor <;> simp only [NatExpr.size,NatExpr.span,NatExpr.literal,NatExpr.peak] <;>
      have := ha j <;> omega
  exact (h.eq ((Fits.const _).mono (Nat.succ_le_succ j.isLt))).mux hj (Fits.const 0)

end WUP.PauliTomography.UniformDedup

namespace WUP.PauliTomography.UniformDedup
open WUP.Foundations
variable {n M : ℕ} (P : Fin M → PauliString n)

theorem labels_strict : StrictMono (fun a => key (labels P a)) := by
  intro a b hab
  rcases lt_trichotomy (key (labels P a)) (key (labels P b)) with h|h|h
  · exact h
  · exact False.elim (hab.ne (injective P (key_injective h)))
  · have he := pos_strict P (row_spec P b).1 (j := row P a) h
    rw [(row_spec P b).2,(row_spec P a).2] at he
    exact False.elim (not_lt_of_ge hab.le he)

theorem labels_pauliLabelOrder (a : Fin (reps P).card) :
    labels P a = (((Finset.univ.image P).erase (pauliId n)).pauliLabelOrder.symm
      (Fin.cast (cardinal P) a)).val := by
  let s := (Finset.univ.image P).erase (pauliId n)
  let _ : LinearOrder (PauliString n) := LinearOrder.lift' key key_injective
  have h₁ : ∀ b, labels P b ∈ s := fun b =>
    Finset.mem_erase.mpr ⟨nonid P b, Finset.mem_image.mpr ⟨row P b,Finset.mem_univ _,rfl⟩⟩
  let g := fun b => (s.pauliLabelOrder.symm (Fin.cast (cardinal P) b)).val
  have h₂ : StrictMono g := by
    intro b c hbc
    have h := Finset.pauliLabelOrder_strictMono s (Fin.cast (cardinal P) b)
      (Fin.cast (cardinal P) c) hbc
    have he : Finset.pauliDigit = pauliDigit := by funext p; cases p <;> rfl
    rw [he] at h
    exact h
  have e₁ := Finset.orderEmbOfFin_unique (cardinal P).symm h₁
    (show StrictMono (labels P) from labels_strict P)
  have e₂ := Finset.orderEmbOfFin_unique (cardinal P).symm (f := g)
    (fun b => (s.pauliLabelOrder.symm (Fin.cast (cardinal P) b)).property) h₂
  exact congrFun (e₁.trans e₂.symm) a

end WUP.PauliTomography.UniformDedup

namespace WUP.PauliTomography.UniformDedup
open WUP.Foundations

/-- Count, reverse codes, then space for M rows of n letters. -/
abbrev Field (n M : ℕ) := Fin 1 ⊕ (Fin M ⊕ (Fin M × Fin n))
def width (n M : ℕ) := 1 + (M + M*n)
def budget (n M : ℕ) := sizeBudget n M + codeBudget n M + labelBudget n M

def layout (n M : ℕ) : Field n M ≃ Fin (width n M) :=
  (Equiv.sumCongr (Equiv.refl _) ((Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans
    finSumFinEquiv)).trans finSumFinEquiv

variable {n M base out : ℕ} {mem : ℕ → ℕ} {P : Fin M → PauliString n}

def fieldE (base : ℕ) : Field n M → NatExpr
  | .inl _ => sizeE base n M
  | .inr (.inl i) => codeE base n i
  | .inr (.inr (a,k)) => labelE base M a.val k

theorem field_fits (hp : pauliMemSpec P base mem) (i : Field n M) :
    Fits mem (base+M*n) (budget n M) (fieldE base i) := by
  unfold budget
  rcases i with _ | i | ⟨a,k⟩
  · exact (size_fits hp).mono (by omega)
  · exact (code_fits hp i).mono (by omega)
  · exact (label_fits hp a.val a.isLt.le k).mono (by omega)

def program (base out n M : ℕ) : NatProgram :=
  NatProgram.writes (List.finRange (width n M)) (fun i => out+i.val)
    (fun i => fieldE base ((layout n M).symm i))

theorem program_cost (hp : pauliMemSpec P base mem) (out : ℕ) :
    NatProgram.cost (program base out n M) ≤ width n M * (budget n M + 1) := by
  unfold program
  simpa only [List.length_finRange] using
    NatProgram.writes_cost (List.finRange (width n M)) (fun i => out+i.val)
      (fun i => fieldE base ((layout n M).symm i))
      (fun i => Nat.succ_le_succ (field_fits hp ((layout n M).symm i)).size)


theorem program_spec (hp : pauliMemSpec P base mem) (ho : base+M*n ≤ out) :
    let p := program base out n M
    NatProgram.Fits (out + width n M) (budget n M) p mem ∧
    (∀ j < out, NatProgram.run p mem j = mem j) ∧
    ∀ a : Field n M, NatProgram.run p mem (out + (layout n M a).val) =
      (fieldE base a).eval mem := by
  let E := fun i => fieldE base ((layout n M).symm i)
  have he : ∀ i, ∀ s : ℕ → ℕ, (∀ j < out, s j = mem j) →
      (E i).eval s = (E i).eval mem ∧ (E i).peak s ≤ budget n M ∧ (E i).span ≤ out + width n M := by
    intro i s hs
    have hp' : pauliMemSpec P base s := by
      intro a k
      have h := Nat.mul_le_mul_right n (show a.val+1 ≤ M from a.isLt)
      rw [Nat.succ_mul] at h
      exact (hs (base + (a.val*n + k.val)) (by omega)).trans (hp a k)
    have b := field_fits hp' ((layout n M).symm i)
    refine ⟨?_,b.peak,b.span.trans (by omega)⟩
    unfold E
    generalize (layout n M).symm i = f
    rcases f with _ | a | ⟨a,k⟩
    · exact (eval_size hp').trans (eval_size hp).symm
    · exact (eval_code hp' a).trans (eval_code hp a).symm
    · simp only [fieldE,labelE,eval_total,NatExpr.eval,eval_keep hp',eval_keep hp,
        eval_pos hp',eval_pos hp,digitE]
      exact Finset.sum_congr rfl fun j _ => by rw [hp' j k,hp j k]
  obtain ⟨hf,hu,hv⟩ := NatProgram.writes_spec (List.finRange (width n M))
    (fun i => out+i.val) E (fun i => (E i).eval mem) (List.nodup_finRange _)
    (fun i j h => Fin.ext (Nat.add_left_cancel h)) (fun i => ⟨by omega,by omega⟩) he
  refine ⟨hf,fun j hj => hu j (fun i _ => by omega),fun a => ?_⟩
  simpa only [program,E,Equiv.symm_apply_apply] using hv (layout n M a) (by simp)

end WUP.PauliTomography.UniformDedup



namespace WUP.PauliTomography.UniformDedup
open WUP.Foundations

def cells (out n M : ℕ) := out + width n M
def bits (out n M : ℕ) := NatProgram.width (cells out n M) (budget n M)
def work (n M : ℕ) := width n M * (budget n M + 1)

def compiled (base out n M : ℕ) :=
  NatProgram.compile (program base out n M).cost (cells out n M) (bits out n M)
    (program base out n M)

variable {n M base out : ℕ} {mem : ℕ → ℕ} {P : Fin M → PauliString n}

theorem compiled_spec (hp : pauliMemSpec P base mem) (ho : base+M*n ≤ out)
    (cs : ℕ → Bool)
    (st : SRamState ((program base out n M).cost + 1) (cells out n M) (bits out n M))
    (hx : ∀ k, k < cells out n M → (st.readMemNat k).val = mem k) :
    let pr := compiled base out n M
    let final := fun k => ((sramFinalState pr cs st).readMemNat k).val
    (∀ j < out, final j = mem j) ∧
    final out = (reps P).card ∧
    (∀ i : Fin M, final (out + (1 + i.val)) = code P i) ∧
    (∀ (a : Fin (reps P).card) (k : Fin n),
      final (out + (1 + (M + (a.val*n + k.val)))) = pauliDigit (labels P a k)) ∧
    sramMaxCoins pr = 0 ∧ NatExpr.syntaxNodes pr ≤ 7 * work n M + 1 ∧
    sramBitOps pr cs st ≤ work n M * (40 * (sramAddrWidth (cells out n M) + bits out n M + 1)^2) := by
  obtain ⟨hf,hu,hv⟩ := program_spec hp ho
  obtain ⟨ha,hb,hc,hd⟩ := NatProgram.run_compiled (cells out n M) (budget n M)
    (program base out n M) mem cs st hx hf
  have ht : (program base out n M).cost ≤ work n M := program_cost hp out
  have he (a : Field n M) := (ha (out + (layout n M a).val)
    (Nat.add_lt_add_left (layout n M a).isLt _)).trans (hv a)
  refine ⟨fun j hj => (ha j (hj.trans_le (Nat.le_add_right _ _))).trans (hu j hj),
    ?_,?_,?_,hb,hc.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ ht) _),
    hd.trans (Nat.mul_le_mul_right _ ht)⟩
  · exact (he (.inl 0)).trans (eval_size hp)
  · intro i
    exact (he (.inr (.inl i))).trans (eval_code hp i)
  · intro a k
    let i : Fin M := ⟨a.val,a.isLt.trans_le (count_le P)⟩
    have ha : (layout n M (.inr (.inr (i,k)))).val = 1 + (M + (a.val*n + k.val)) := by
      change 1 + (M + (k.val + n * a.val)) = _
      rw [Nat.mul_comm n, Nat.add_comm k.val]
    rw [← ha]
    exact (he (.inr (.inr (i,k)))).trans (eval_label hp a k)

end WUP.PauliTomography.UniformDedup

