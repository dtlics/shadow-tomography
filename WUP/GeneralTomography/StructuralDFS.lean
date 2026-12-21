import WUP.GeneralTomography.CompiledSubroutines

/-! Exact, pre-synthesis cost model. A node emits one controlled two-dimensional
unitary, then visits each child between two signed Toffolis on the same flag.
Leaf calls are charged separately. -/
noncomputable section
namespace WUP.GeneralTomography.DFS

open Matrix WUP.Foundations WUP.BlockEncoding
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}

inductive Plan (ι : Type) [Fintype ι] [DecidableEq ι] : ℕ → Type
| leaf (call : Option (unitaryGroup ι ℂ)) : Plan ι 0
| node {n : ℕ} (rot : unitaryGroup Qubit ℂ) (l r : Plan ι n) : Plan ι (n+1)

abbrev Data (ι : Type) (n : ℕ) := QubitVec n → ι → ℂ
abbrev Wave (ι : Type) (n : ℕ) := (Fin n → Bool) → Data ι n

def clean (ψ : Data ι n) : Wave ι n :=
  fun f => if f = (fun _ => false) then ψ else 0

def toss (a : Bool) (b x : Qubit) (t : Bool) :=
  if a = true ∧ x = b then !t else t

lemma toss_twice (a : Bool) (b x : Qubit) (t : Bool) :
    toss a b x (toss a b x t) = t := by
  unfold toss
  split <;> simp

/-- The child cannot write its enable bit. Pull the output flag back through
the erasing Toffoli, run the child on that slice, then pull its input back
through the computing Toffoli. -/
def visit (a : Bool) (b : Qubit) (child : Bool → Wave ι n → Wave ι n)
    (ψ : Wave ι (n+1)) : Wave ι (n+1) :=
  fun f x =>
    let t := toss a b (x 0) (f 0)
    child t (fun g y => ψ (Fin.cons (toss a b (x 0) t) g) (Fin.cons (x 0) y))
      (Fin.tail f) (Fin.tail x)

def rotate (U : unitaryGroup Qubit ℂ) (ψ : Data ι (n+1)) : Data ι (n+1) :=
  fun x i => ∑ b : Qubit, U.val (x 0) b * ψ (Fin.cons b (Fin.tail x)) i

def callOn (U : Option (unitaryGroup ι ℂ)) (ψ : Data ι 0) : Data ι 0 :=
  match U with
  | none => ψ
  | some V => fun x => V.val.mulVec (ψ x)

def run : {n : ℕ} → Plan ι n → Bool → Wave ι n → Wave ι n
  | _, .leaf U, a, ψ => fun f => if a then callOn U (ψ f) else ψ f
  | _, .node U l r, a, ψ =>
    visit a 1 (run r) (visit a 0 (run l) (fun f => if a then rotate U (ψ f) else ψ f))

def ideal : {n : ℕ} → Plan ι n → Data ι n → Data ι n
  | _, .leaf U, ψ => callOn U ψ
  | _, .node U l r, ψ => fun x =>
    let φ := fun y => rotate U ψ (Fin.cons (x 0) y)
    if x 0 = 0 then ideal l φ (Fin.tail x) else ideal r φ (Fin.tail x)

lemma ideal_zero (p : Plan ι n) : ideal p 0 = 0 := by
  induction p with
  | leaf U => cases U <;> simp [ideal, callOn, funext_iff]
  | @node n U l r hl hr =>
    have h : rotate (ι := ι) (n := n) U (0 : Data ι (n+1)) = 0 := by
      funext x i
      simp [rotate]
    simp only [ideal, h]
    funext x
    split
    · exact congrFun hl (Fin.tail x)
    · exact congrFun hr (Fin.tail x)

def step (a : Bool) (b : Qubit) (p : Data ι n → Data ι n) (ψ : Data ι (n+1)) : Data ι (n+1) :=
  fun x => if a = true ∧ x 0 = b then
    p (fun y => ψ (Fin.cons (x 0) y)) (Fin.tail x) else ψ x

omit [Fintype ι] [DecidableEq ι] in
lemma clean_cons (ψ : Data ι (n+1)) (t : Bool) (b : Qubit) :
    (fun g y => clean ψ (Fin.cons t g) (Fin.cons b y)) =
      clean (if t then (0 : Data ι n) else fun y => ψ (Fin.cons b y)) := by
  have hh (g : Fin n → Bool) :
      Fin.cons t g = (fun _ : Fin (n+1) => false) ↔ t = false ∧ g = (fun _ => false) := by
    constructor
    · intro h
      exact ⟨by simpa using congrFun h 0, funext fun i => by simpa using congrFun h i.succ⟩
    · rintro ⟨rfl,rfl⟩
      funext i
      cases i using Fin.cases <;> simp
  funext g y
  cases t <;> by_cases hg : g = (fun _ => false) <;> simp [clean, hh, hg]

omit [Fintype ι] [DecidableEq ι] in
lemma visit_clean (a : Bool) (b : Qubit) {child : Bool → Wave ι n → Wave ι n}
    {p : Data ι n → Data ι n} (hp : p 0 = 0)
    (ih : ∀ a ψ, child a (clean ψ) = clean (if a = true then p ψ else ψ))
    (ψ : Data ι (n+1)) :
    visit a b child (clean ψ) = clean (step a b p ψ) := by
  funext f x
  conv_rhs => rw [← Fin.cons_self_tail f, ← Fin.cons_self_tail x]
  unfold visit
  dsimp only
  rw [toss_twice, clean_cons, ih]
  have h := congrFun (congrFun (clean_cons (step a b p ψ) (f 0) (x 0)) (Fin.tail f)) (Fin.tail x)
  rw [h]
  by_cases ht : f 0 = true <;> by_cases ha : a = true ∧ x 0 = b <;>
    simp [ht, toss, ha, hp, clean, step]

lemma bits (b : Qubit) : b = 0 ∨ b = 1 := by fin_cases b <;> simp

theorem run_clean (p : Plan ι n) :
    ∀ a ψ, run p a (clean ψ) = clean (if a = true then ideal p ψ else ψ) := by
  induction p with
  | leaf U =>
    intro a ψ
    funext f
    cases a <;> cases U <;> simp [run, clean, ideal, callOn, funext_iff]
  | @node n U l r hl hr =>
    intro a ψ
    have H : (fun f => if a then rotate U (clean ψ f) else clean ψ f) =
        clean (if a then rotate U ψ else ψ) := by
      funext f x i
      cases a <;> by_cases hf : f = (fun _ => false) <;> simp [clean, hf, rotate]
    rw [run, H, visit_clean _ _ (ideal_zero l) hl, visit_clean _ _ (ideal_zero r) hr]
    congr 1
    funext x
    cases a <;> rcases bits (x 0) with hx | hx <;> simp [step, hx, ideal]

def gates : {n : ℕ} → Plan ι n → ℕ
  | _, .leaf _ => 0
  | _, .node _ l r => 5 + gates l + gates r

def calls : {n : ℕ} → Plan ι n → ℕ
  | _, .leaf U => if U.isSome then 1 else 0
  | _, .node _ l r => calls l + calls r

theorem gates_exact (p : Plan ι n) : gates p + 5 = 5 * 2^n := by
  induction p with
  | leaf => simp [gates]
  | node _ _ _ hl hr => rw [gates, pow_succ]; omega


variable {q k : ℕ}

def build (R : ∀ k, k < q → QubitVec k → unitaryGroup Qubit ℂ)
    (U : QubitVec q → Option (unitaryGroup ι ℂ)) :
    (n k : ℕ) → k + n = q → QubitVec k → Plan ι n
  | 0, k, h, p => .leaf (U (fun i => p (Fin.cast h.symm i)))
  | n+1, k, h, p =>
    .node (R k (by omega) p)
      (build R U n (k+1) (by omega) (Fin.snoc p 0))
      (build R U n (k+1) (by omega) (Fin.snoc p 1))

def Fits (h : k+n=q) (p : QubitVec k) (x : QubitVec n) (z : QubitVec q) : Prop :=
  (∀ i : Fin k, p i = z ⟨i.val, by omega⟩) ∧
  (∀ j : Fin n, x j = z ⟨k+j.val, by omega⟩)

lemma Fits.next {h : k+(n+1)=q} {p : QubitVec k} {x : QubitVec (n+1)} {z : QubitVec q}
    (hx : Fits h p x z) : Fits (k := k+1) (n := n) (q := q) (by omega)
      (Fin.snoc p (x 0)) (Fin.tail x) z := by
  constructor
  · intro i
    cases i using Fin.lastCases with
    | last => rw [Fin.snoc_last]; exact hx.2 0
    | cast j => rw [Fin.snoc_castSucc]; exact hx.1 j
  · intro j
    refine (hx.2 j.succ).trans ?_
    congr 1
    apply Fin.ext
    simp
    omega

lemma Fits.root (x : QubitVec q) : Fits (Nat.zero_add q) Fin.elim0 x x :=
  ⟨fun i => Fin.elim0 i, fun j => congrArg x (Fin.ext (by simp))⟩

def rot (α : QubitVec q → ℝ) (k : ℕ) (h : k < q) (p : QubitVec k) :
    unitaryGroup Qubit ℂ := ⟨_, treeBranchRot_mem_unitary α k h p⟩

lemma rot_null (α : QubitVec q → ℝ) (h : k < q) (p : QubitVec k)
    (hz : treeSubWeight α k h.le p = 0) : rot α k h p = 1 := by
  apply Subtype.ext
  simp [rot, treeBranchRot, hz]

def init (n : ℕ) (m : ℝ) (v : ι → ℂ) : Data ι n :=
  fun x i => if x = 0 then (m : ℂ) * v i else 0

omit [Fintype ι] [DecidableEq ι] in
lemma split_init (α : QubitVec q → ℝ) (h : k < q) (p : QubitVec k)
    (b : Qubit) (v : ι → ℂ) :
    (fun y : QubitVec n => rotate (rot α k h p)
      (init (n+1) (treeSubWeight α k h.le p) v) (Fin.cons b y)) =
      init n (treeSubWeight α (k+1) h (Fin.snoc p b)) v := by
  funext y i
  have hc (d : Qubit) : Fin.cons d y = (0 : QubitVec (n+1)) ↔ d = 0 ∧ y = 0 := by
    constructor
    · intro H
      exact ⟨by simpa using congrFun H 0, funext fun j => by simpa using congrFun H j.succ⟩
    · rintro ⟨rfl,rfl⟩
      funext j
      cases j using Fin.cases <;> simp
  by_cases hy : y = 0
  · simp only [rotate, Fin.cons_zero, Fin.tail_cons, init, hc]
    simp only [hy, and_true, ite_true]
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _) (by intro e _ he; simp [he])]
    simp only [↓reduceIte, rot]
    rw [← treeBranchRot_apply_zero α k h p b]
    ring
  · simp [rotate, init, hc, hy]

lemma prepared (α : QubitVec q → ℝ) (hnn : ∀ x, 0 ≤ α x) (v : ι → ℂ)
    (h : k+n=q) (p : QubitVec k) (x : QubitVec n) (z : QubitVec q) (hx : Fits h p x z) :
    ideal (build (rot α) (fun _ => none) n k h p)
      (init n (treeSubWeight α k (by omega) p) v) x = fun i => (α z : ℂ) * v i := by
  induction n generalizing k with
  | zero =>
    change k = q at h
    subst k
    have hp : p = z := funext hx.1
    subst p
    have h0 : x = 0 := Subsingleton.elim _ _
    funext i
    simp only [build, ideal, callOn, init, treeSubWeight_full α hnn, h0, ↓reduceIte]
  | succ n ih =>
    have H := ih (k := k+1) (by omega) _ _ hx.next
    rw [build, ideal]
    dsimp only
    rw [split_init]
    rcases bits (x 0) with he | he <;> simp [he] at H ⊢ <;> exact H

omit [Fintype ι] [DecidableEq ι] in
lemma rot_one (ψ : Data ι (n+1)) : rotate 1 ψ = ψ := by
  funext x i
  simp [rotate, Matrix.one_apply]

def act (U : Option (unitaryGroup ι ℂ)) (v : ι → ℂ) : ι → ℂ :=
  match U with
  | none => v
  | some V => V.val.mulVec v

lemma selected (U : QubitVec q → Option (unitaryGroup ι ℂ))
    (h : k+n=q) (p : QubitVec k) (x : QubitVec n) (z : QubitVec q) (hx : Fits h p x z)
    (ψ : Data ι n) :
    ideal (build (q := q) (fun _ _ _ => 1) U n k h p) ψ x =
      act (U z) (ψ x) := by
  induction n generalizing k with
  | zero =>
    change k = q at h
    subst k
    have hp : p = z := funext hx.1
    subst p
    change callOn (U z) ψ x = _
    cases U z <;> rfl
  | succ n ih =>
    have H := ih (k := k+1) (by omega) _ _ hx.next (fun y => ψ (Fin.cons (x 0) y))
    rw [Fin.cons_self_tail] at H
    rw [build, ideal, rot_one]
    rcases bits (x 0) with he | he <;> simp [he] at H ⊢ <;> exact H

lemma calls_build (R : ∀ k, k < q → QubitVec k → unitaryGroup Qubit ℂ)
    (U : QubitVec q → Option (unitaryGroup ι ℂ)) (b : Bool)
    (hu : ∀ z, (U z).isSome = b) (h : k+n=q) (p : QubitVec k) :
    calls (build R U n k h p) = if b then 2^n else 0 := by
  induction n generalizing k with
  | zero => simp [build, calls, hu]
  | succ n ih => cases b <;> simp [build, calls, ih, pow_succ, mul_two]

def halves (n : ℕ) : Qubit × QubitVec n ≃ QubitVec (n+1) where
  toFun u := Fin.cons u.1 u.2
  invFun x := (x 0, Fin.tail x)
  left_inv := by intro u; simp
  right_inv := by intro x; simp

lemma count_all (R : ∀ k, k < q → QubitVec k → unitaryGroup Qubit ℂ)
    (U : QubitVec q → Option (unitaryGroup ι ℂ)) (h : k+n=q) (p : QubitVec k)
    (z : QubitVec n → QubitVec q) (hz : ∀ x, Fits h p x (z x)) :
    calls (build R U n k h p) = ∑ x, if (U (z x)).isSome then 1 else 0 := by
  induction n generalizing k with
  | zero =>
    change k = q at h
    subst k
    have H : ∀ x, z x = p := fun x => (funext (hz x).1).symm
    simp [build, calls, H]
  | succ n ih =>
    have H (b : Qubit) := ih (k := k+1) (by omega) (Fin.snoc p b)
      (fun y => z (Fin.cons b y)) (fun y => by simpa using (hz (Fin.cons b y)).next)
    rw [build, calls, H, H, ← Equiv.sum_comp (halves n), Fintype.sum_prod_type]
    rw [Fin.sum_univ_two]
    rfl

/-- Reverse order and adjoint every local unitary. -/
def undo : {n : ℕ} → Plan ι n → Bool → Wave ι n → Wave ι n
  | _, .leaf U, a, ψ => fun f => if a then callOn (U.map Inv.inv) (ψ f) else ψ f
  | _, .node U l r, a, ψ =>
    let φ := visit a 0 (undo l) (visit a 1 (undo r) ψ)
    fun f => if a then rotate U⁻¹ (φ f) else φ f

def reverseIdeal : {n : ℕ} → Plan ι n → Data ι n → Data ι n
  | _, .leaf U, ψ => callOn (U.map Inv.inv) ψ
  | _, .node U l r, ψ => rotate U⁻¹ (fun x =>
    let φ := fun y => ψ (Fin.cons (x 0) y)
    if x 0 = 0 then reverseIdeal l φ (Fin.tail x) else reverseIdeal r φ (Fin.tail x))

lemma reverse_zero (p : Plan ι n) : reverseIdeal p 0 = 0 := by
  induction p with
  | leaf U => cases U <;> simp [reverseIdeal, callOn, funext_iff]
  | node U l r hl hr =>
    funext x i
    simp [reverseIdeal, rotate, show (fun _ : QubitVec _ => (0 : ι → ℂ)) = 0 from rfl, hl, hr]

theorem undo_clean (p : Plan ι n) :
    ∀ a ψ, undo p a (clean ψ) = clean (if a = true then reverseIdeal p ψ else ψ) := by
  induction p with
  | leaf U =>
    intro a ψ
    funext f
    cases a <;> cases U <;> simp [undo, clean, reverseIdeal, callOn, funext_iff]
  | @node n U l r hl hr =>
    intro a ψ
    have H (φ : Data ι (n+1)) : (fun f => if a then rotate U⁻¹ (clean φ f) else clean φ f) =
        clean (if a then rotate U⁻¹ φ else φ) := by
      funext f x i
      cases a <;> by_cases hf : f = (fun _ => false) <;> simp [clean, hf, rotate]
    rw [undo]
    rw [visit_clean _ _ (reverse_zero r) hr, visit_clean _ _ (reverse_zero l) hl, H]
    cases a
    · simp only [Bool.false_eq_true, ↓reduceIte]
      congr 1
    · simp only [reverseIdeal, ↓reduceIte]
      congr 2
      funext x
      rcases bits (x 0) with hx | hx <;> simp [step, hx]

lemma rot_adj (α : QubitVec q → ℝ) (h : k < q) (p : QubitVec k) (b : Qubit) :
    (treeSubWeight α k h.le p : ℂ) * ((rot α k h p)⁻¹).val 0 b =
      (treeSubWeight α (k+1) h (Fin.snoc p b) : ℂ) := by
  change _ * star (treeBranchRot α k h p b 0) = _
  simpa [mul_comm] using congrArg star (treeBranchRot_apply_zero α k h p b)

lemma reverse_row (α : QubitVec q → ℝ) (hnn : ∀ x, 0 ≤ α x)
    (h : k+n=q) (p : QubitVec k) (z : QubitVec n → QubitVec q) (hz : ∀ x, Fits h p x (z x))
    (ψ : Data ι n) (i : ι) :
    (treeSubWeight α k (by omega) p : ℂ) *
      reverseIdeal (build (rot α) (fun _ => none) n k h p) ψ 0 i =
      ∑ x, (α (z x) : ℂ) * ψ x i := by
  induction n generalizing k with
  | zero =>
    change k = q at h
    subst k
    have H : ∀ x, z x = p := fun x => (funext (hz x).1).symm
    simp [build, reverseIdeal, callOn, H, treeSubWeight_full α hnn]
    left
    exact congrArg (fun t => ψ t i) (Subsingleton.elim _ _)
  | succ n ih =>
    have H (b : Qubit) := ih (k := k+1) (by omega) (Fin.snoc p b)
      (fun y => z (Fin.cons b y)) (fun y => by simpa using (hz (Fin.cons b y)).next)
      (fun y => ψ (Fin.cons b y))
    rw [build, reverseIdeal, rotate, Finset.mul_sum, ← Equiv.sum_comp (halves n),
      Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro b _
    have ht : Fin.tail (0 : QubitVec (n+1)) = 0 := rfl
    simp only [Pi.zero_apply, ht, Fin.cons_zero, Fin.tail_cons, ← mul_assoc, rot_adj]
    rcases bits b with rfl | rfl
    · simpa [halves] using H 0
    · simpa [halves] using H 1

def prepare (ι : Type) [Fintype ι] [DecidableEq ι] (α : QubitVec q → ℝ) : Plan ι q :=
  build (rot α) (fun _ => none) q 0 (Nat.zero_add q) Fin.elim0

def select (U : QubitVec q → Option (unitaryGroup ι ℂ)) : Plan ι q :=
  build (fun _ _ _ => 1) U q 0 (Nat.zero_add q) Fin.elim0

theorem prepare_spec (α : QubitVec q → ℝ) (hnn : ∀ x, 0 ≤ α x)
    (hnorm : ∑ x, (α x)^2 = 1) (v : ι → ℂ) :
    run (prepare ι α) true (clean (init q 1 v)) = clean (fun x i => (α x : ℂ) * v i) := by
  rw [run_clean, ite_eq_left rfl]
  congr 1
  funext x
  simpa only [prepare, treeSubWeight_zero α hnorm] using
    prepared α hnn v _ _ x x (Fits.root x)

theorem select_spec (U : QubitVec q → Option (unitaryGroup ι ℂ)) (ψ : Data ι q) :
    run (select U) true (clean ψ) = clean (fun x => act (U x) (ψ x)) := by
  rw [run_clean, ite_eq_left rfl]
  congr 1
  funext x
  exact selected U _ _ x x (Fits.root x) ψ

lemma act_scalar (U : Option (unitaryGroup ι ℂ)) (c : ℂ) (v : ι → ℂ) :
    act U (fun i => c * v i) = fun i => c * act U v i := by
  cases U with
  | none => rfl
  | some V => exact Matrix.mulVec_smul V.val c v

/-- The entire output has clean flags. Its selector-zero row is the desired
weighted block, with no postselection assumed at intermediate nodes. -/
theorem average (w : QubitVec q → ℝ) (hnn : ∀ x, 0 ≤ w x) (hsum : ∑ x, w x = 1)
    (U : QubitVec q → Option (unitaryGroup ι ℂ)) (v : ι → ℂ) :
    let P := prepare ι (fun x => Real.sqrt (w x))
    ∃ ψ : Data ι q,
      undo P true (run (select U) true (run P true (clean (init q 1 v)))) = clean ψ ∧
      ∀ i, ψ 0 i = ∑ x, (w x : ℂ) * act (U x) v i := by
  let α := fun x => Real.sqrt (w x)
  have ha : ∀ x, 0 ≤ α x := fun x => Real.sqrt_nonneg _
  have hs : ∑ x, (α x)^2 = 1 := by simpa [α, Real.sq_sqrt (hnn _)] using hsum
  dsimp only
  rw [prepare_spec α ha hs, select_spec, undo_clean, ite_eq_left rfl]
  refine ⟨_, rfl, fun i => ?_⟩
  have H := reverse_row α ha (Nat.zero_add q) Fin.elim0 id Fits.root
    (fun x => act (U x) (fun j => (α x : ℂ) * v j)) i
  rw [treeSubWeight_zero α hs, Complex.ofReal_one, one_mul] at H
  refine H.trans ?_
  apply Finset.sum_congr rfl
  intro x _
  rw [id_eq, act_scalar, ← mul_assoc, ← sq, ← Complex.ofReal_pow]
  simp [α, Real.sq_sqrt (hnn _)]

def active (U : QubitVec q → Option (unitaryGroup ι ℂ)) :=
  Finset.univ.filter (fun x => (U x).isSome = true)

/-- For d active leaves, choose q = ceil(log₂ d). The Wave type has exactly
q scratch flags besides the unchanged external enable. The optional calls
may be absent at any subset of addresses, including the entire padding. -/
theorem resources (α : QubitVec q → ℝ) (U : QubitVec q → Option (unitaryGroup ι ℂ))
    (d : ℕ) (hd : 0 < d) (hq : q = Nat.clog 2 d) (hu : (active U).card = d) :
    calls (prepare ι α) = 0 ∧ calls (select U) = d ∧
    2 * gates (prepare ι α) + gates (select U) ≤ 30*d ∧
    Fintype.card (Fin q) = Nat.clog 2 d := by
  refine ⟨calls_build _ _ false (fun _ => rfl) _ _, ?_, ?_, by simp [hq]⟩
  · unfold select
    rw [count_all _ _ _ _ id Fits.root]
    simpa [active, ← Finset.sum_filter] using hu
  · have h : 2^q ≤ 2*d := by
      by_cases hz : q = 0
      · rw [hz, pow_zero]; omega
      have hp : 2^(q-1) < d := (Nat.lt_clog_iff_pow_lt one_lt_two).mp (by omega)
      calc
        2^q = 2^(q-1)*2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        _ ≤ _ := by omega
    have hp := gates_exact (prepare ι α)
    have hs := gates_exact (select U)
    omega

/-- A padded implementation for an arbitrary finite family, including d=1.
Inactive leaves receive zero weight and no controlled call. -/
theorem finite_average {d : ℕ} (hd : 0 < d) (w : Fin d → ℝ)
    (hnn : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1) (U : Fin d → unitaryGroup ι ℂ) :
    ∃ P S : Plan ι (Nat.clog 2 d), calls P = 0 ∧ calls S = d ∧
      2 * gates P + gates S ≤ 30*d ∧
      ∀ v : ι → ℂ, ∃ ψ : Data ι (Nat.clog 2 d),
        undo P true (run S true (run P true (clean (init _ 1 v)))) = clean ψ ∧
        ∀ i, ψ 0 i = ∑ j, (w j : ℂ) * (U j).val.mulVec v i := by
  classical
  let m := Nat.clog 2 d
  have hc : Fintype.card (Fin d) ≤ Fintype.card (QubitVec m) := by
    rw [Fintype.card_fin, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin]
    exact Nat.le_pow_clog one_lt_two d
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  let W := Function.extend e w (fun _ => 0)
  let V := Function.extend e (fun j => some (U j)) (fun _ => none)
  have W_in (j : Fin d) : W (e j) = w j := e.injective.extend_apply _ _ _
  have V_in (j : Fin d) : V (e j) = some (U j) := e.injective.extend_apply _ _ _
  let s := Finset.univ.image e
  have W_out (x) (hx : x ∉ s) : W x = 0 := by
    have h : ¬ ∃ j, e j = x := by simpa [s] using hx
    simp [W, h]
  have V_out (x) (hx : x ∉ s) : V x = none := by
    have h : ¬ ∃ j, e j = x := by simpa [s] using hx
    simp [V, h]
  have ha : active V = s := by
    ext x
    by_cases hx : x ∈ s
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      simp [active, V_in, hx]
    · simp [active, V_out x hx, hx]
  have hw : ∀ x, 0 ≤ W x := by
    intro x
    by_cases hx : x ∈ s
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      rw [W_in]; exact hnn _
    · rw [W_out x hx]
  have hsum : ∑ x, W x = 1 := by
    rw [← Finset.sum_subset (Finset.subset_univ s) (fun x _ hx => W_out x hx)]
    unfold s
    rw [Finset.sum_image e.injective.injOn]
    simpa only [W_in] using hs
  let α := fun x => Real.sqrt (W x)
  obtain ⟨hp, hv, hg, _⟩ := resources α V d hd rfl
    (by rw [ha, Finset.card_image_of_injective _ e.injective]; simp)
  refine ⟨prepare ι α, select V, hp, hv, hg, fun v => ?_⟩
  obtain ⟨ψ, hψ, hrow⟩ := average W hw hsum V v
  refine ⟨ψ, hψ, fun i => ?_⟩
  rw [hrow, ← Finset.sum_subset (Finset.subset_univ s)
    (fun x _ hx => by simp [W_out x hx])]
  unfold s
  rw [Finset.sum_image e.injective.injOn]
  simp [W_in, V_in, act]

end WUP.GeneralTomography.DFS

