import WUP.GeneralTomography.CompiledSubroutines
import WUP.GeneralTomography.StructuralGateSource

/-! A fixed binary-tape evaluator for all one-wire Pauli gates.
The forward scan remembers the three entry selectors and erases the column cell.
The return scan uses that blank to delimit the unary precision. -/
namespace WUP.ADAPTGradients.L1.PauliTape
open WUP.Foundations WUP.BlockEncoding WUP.GeneralTomography
open GateMachine
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

inductive State where
  | start
  | component
  | row (i : Bool)
  | col (i x : Bool)
  | scan (i x y : Bool)
  | first (i x y : Bool)
  | second (i x y a : Bool)
  | sign (s m : Bool)
  | rewind (s : Bool)
  | back (s : Bool)
  | skip (s : Bool)
  | zeros (s : Bool)
  | halt

def enc : State → Fin 64
  | .start => 0
  | .component => 1
  | .row i => ⟨2 + i.toNat, by cases i <;> decide⟩
  | .col i x => ⟨4 + i.toNat + 2*x.toNat, by cases i <;> cases x <;> decide⟩
  | .scan i x y => ⟨8 + i.toNat + 2*x.toNat + 4*y.toNat, by
      cases i <;> cases x <;> cases y <;> decide⟩
  | .first i x y => ⟨16 + i.toNat + 2*x.toNat + 4*y.toNat, by
      cases i <;> cases x <;> cases y <;> decide⟩
  | .second i x y a => ⟨32 + i.toNat + 2*x.toNat + 4*y.toNat + 8*a.toNat, by
      cases i <;> cases x <;> cases y <;> cases a <;> decide⟩
  | .back s => ⟨48 + s.toNat, by cases s <;> decide⟩
  | .skip s => ⟨50 + s.toNat, by cases s <;> decide⟩
  | .zeros s => ⟨52 + s.toNat, by cases s <;> decide⟩
  | .sign s m => ⟨56 + s.toNat + 2*m.toNat, by cases s <;> cases m <;> decide⟩
  | .rewind s => ⟨60 + s.toNat, by cases s <;> decide⟩
  | .halt => 54

def dec (q : Fin 64) : State :=
  let b := q.val.testBit
  if q.val < 1 then .start
  else if q.val < 2 then .component
  else if q.val < 4 then .row (b 0)
  else if q.val < 8 then .col (b 0) (b 1)
  else if q.val < 16 then .scan (b 0) (b 1) (b 2)
  else if q.val < 32 then .first (b 0) (b 1) (b 2)
  else if q.val < 48 then .second (b 0) (b 1) (b 2) (b 3)
  else if q.val < 50 then .back (b 0)
  else if q.val < 52 then .skip (b 0)
  else if q.val < 54 then .zeros (b 0)
  else if q.val < 56 then .halt
  else if q.val < 60 then .sign (b 0) (b 1)
  else .rewind (b 0)

lemma dec_enc (q : State) : dec (enc q) = q := by
  cases q <;> repeat' (first | rfl | cases ‹Bool›)

/-- The code bits are the X and Z exponents. The Y phase gives a minus
sign precisely on the upper off-diagonal entry. -/
def mag (i x y a d : Bool) := (i == (a && d)) && ((x != y) == a)
def neg (x a d : Bool) := d && (x != a)

def move : State → Option Bool → Option (Fin 64 × Option Bool × Bool × Option Bool)
  | .start, _ => some (enc .component, none, true, none)
  | .component, some i => some (enc (.row i), none, true, none)
  | .row i, some x => some (enc (.col i x), none, true, none)
  | .col i x, some y => some (enc (.scan i x y), none, true, none)
  | .scan i x y, some true => some (enc (.scan i x y), some true, true, none)
  | .scan i x y, some false => some (enc (.first i x y), none, true, none)
  | .first i x y, some a => some (enc (.second i x y a), none, true, none)
  | .second i x y a, some d =>
      some (enc (.sign (neg x a d) (mag i x y a d)), none, true, none)
  | .sign s m, some f => some (enc (.rewind (s != f)), none, false, some m)
  | .rewind s, _ => some (enc (.back s), none, false, none)
  | .back s, _ => some (enc (.skip s), none, false, none)
  | .skip s, _ => some (enc (.zeros s), none, false, none)
  | .zeros s, some true => some (enc (.zeros s), none, false, some false)
  | .zeros s, none => some (enc .halt, none, true, some s)
  | _, _ => none

def machine : GateMachine := ⟨63, 1, 1, fun q => move (dec q)⟩

abbrev Tape := List (Option Bool)
def cfg (q : State) (l r : Tape) (o : List Bool) : machine.Config := ⟨enc q,l,r,o⟩

lemma one (q : State) (l r : Tape) (o : List Bool) :
    machine.tick (cfg q l r o) =
    match move q (r.headD none) with
    | none => cfg q l r o
    | some (q',x,d,b) =>
      let out := match b with | none => o | some v => v :: o
      if d then (⟨q',x :: l,r.tail,out⟩ : machine.Config)
      else ⟨q',l.tail,l.headD none :: x :: r.tail,out⟩ := by
  unfold tick cfg machine
  dsimp only
  rw [dec_enc]
  cases move q (r.headD none) with
  | none => rfl
  | some z => obtain ⟨_,_,_,_⟩ := z; rfl

def unary (b : ℕ) (t : Tape) := List.replicate b (some true) ++ t

lemma unary_succ (b : ℕ) (t : Tape) : unary (b+1) t = some true :: unary b t := by
  simp [unary, List.replicate_succ]

lemma unary_push (b : ℕ) (t : Tape) : unary b (some true :: t) = unary (b+1) t := by
  induction b with
  | zero => rfl
  | succ b ih => rw [unary_succ, ih, unary_succ (b+1)]

lemma forward (i x y : Bool) (b : ℕ) (l r : Tape) :
    machine.tick^[b] (cfg (.scan i x y) l (unary b r) []) =
      cfg (.scan i x y) (unary b l) r [] := by
  induction b generalizing l with
  | zero => rfl
  | succ b ih =>
    rw [unary_succ, Function.iterate_succ_apply, one]
    change machine.tick^[b] (cfg (.scan i x y) (some true :: l) (unary b r) []) = _
    rw [ih, unary_push]

lemma stopped (k : ℕ) (l r : Tape) (o : List Bool) :
    (machine.tick^[k] (cfg .halt l r o)).out = o := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, one]
    exact ih

lemma reverse_run (s : Bool) (b k : ℕ) (l r : Tape) (o : List Bool) :
    let u := unary b (none :: l)
    (machine.tick^[b+1+k] (cfg (.zeros s) u.tail (u.headD none :: r) o)).out =
      s :: (List.replicate b false ++ o) := by
  induction b generalizing r o with
  | zero =>
    dsimp only
    rw [show 0+1+k = k+1 by omega, Function.iterate_succ_apply, one]
    exact stopped k (none :: l) r (s :: o)
  | succ b ih =>
    dsimp only
    rw [unary_succ, show b+1+1+k = b+1+k+1 by omega, Function.iterate_succ_apply, one]
    change (machine.tick^[b+1+k] (cfg (.zeros s) (unary b (none :: l)).tail
      ((unary b (none :: l)).headD none :: none :: r) (false :: o))).out = _
    have h := ih (none :: r) (false :: o)
    dsimp only at h
    rw [h]
    have hp (j : ℕ) : List.replicate j false ++ (false :: o) =
        List.replicate (j+1) false ++ o := by
      induction j with
      | zero => rfl
      | succ j hj =>
        rw [List.replicate_succ, List.cons_append, hj]
        exact (List.cons_append).symm.trans (congrArg (· ++ o) List.replicate_succ.symm)
    rw [hp]

lemma read_header (i x y : Bool) (t : Tape) :
    machine.tick^[4] (cfg .start [] (some false :: some i :: some x :: some y :: t) []) =
    cfg (.scan i x y) [none,none,none,none] t [] := by
  rw [Function.iterate_succ_apply, one]
  change machine.tick^[3] (cfg .component [none] (some i :: some x :: some y :: t) []) = _
  rw [Function.iterate_succ_apply, one]
  change machine.tick^[2] (cfg (.row i) [none,none] (some x :: some y :: t) []) = _
  rw [Function.iterate_succ_apply, one]
  change machine.tick (cfg (.col i x) [none,none,none] (some y :: t) []) = _
  rw [one]
  rfl

lemma read_payload (i x y a d f : Bool) (l : Tape) :
    machine.tick^[7] (cfg (.scan i x y) l [some false,some a,some d,some f] []) =
    cfg (.zeros (neg x a d != f)) l.tail (l.headD none :: [none,none,none,none])
      [mag i x y a d] := by
  rw [Function.iterate_succ_apply, one]
  change machine.tick^[6] (cfg (.first i x y) (none :: l) [some a,some d,some f] []) = _
  rw [Function.iterate_succ_apply, one]
  change machine.tick^[5] (cfg (.second i x y a) (none :: none :: l) [some d,some f] []) = _
  rw [Function.iterate_succ_apply, one]
  let m := mag i x y a d
  let s := neg x a d
  change machine.tick^[4] (cfg (.sign s m) (none :: none :: none :: l) [some f] []) = _
  rw [Function.iterate_succ_apply, one]
  change machine.tick^[3] (cfg (.rewind (s != f)) (none :: none :: l) [none,none] [m]) = _
  rw [Function.iterate_succ_apply, one]
  change machine.tick^[2] (cfg (.back (s != f)) (none :: l) [none,none,none] [m]) = _
  rw [Function.iterate_succ_apply, one]
  change machine.tick (cfg (.skip (s != f)) l [none,none,none,none] [m]) = _
  rw [one]
  rfl

lemma answer_query (i a d f : Bool) (x y : QubitVec 1) (b : ℕ) :
    let X := decide (x 0 = 1)
    let Y := decide (y 0 = 1)
    machine.answer (query [a,d,f] b x y i) =
      (neg X a d != f) :: (List.replicate b false ++ [mag i X Y a d]) := by
  intro X Y
  unfold answer
  have hc : machine.clock (query [a,d,f] b x y i).length = b+1+6+7+b+4 := by
    rw [query_length]
    simp only [clock, machine, pow_one, List.length_cons, List.length_nil]
    omega
  have hi : machine.initial (query [a,d,f] b x y i) =
      cfg .start [] (some false :: some i :: some X :: some Y ::
        unary b [some false,some a,some d,some f]) [] := by
    simp [initial, cfg, query, List.ofFn_succ, X, Y, unary, enc]
    rfl
  rw [hc, hi, Function.iterate_add_apply, read_header, Function.iterate_add_apply,
    forward, Function.iterate_add_apply, read_payload]
  exact reverse_run _ b 6 [none,none,none] [none,none,none,none] _

def code (s : Bool) : Pauli1 → List Bool
  | .I => [false,false,s]
  | .X => [true,false,s]
  | .Y => [true,true,s]
  | .Z => [false,true,s]

lemma code_length (s : Bool) (p : Pauli1) : (code s p).length = 3 := by
  cases p <;> rfl

lemma shifted (b : ℕ) (m : Bool) :
    unsigned (List.replicate b false ++ [m]) = 2^b * m.toNat := by
  induction b with
  | zero => simp [unsigned]
  | succ b ih =>
    rw [List.replicate_succ, List.cons_append, unsigned, ih, pow_succ']
    simp [mul_assoc]

lemma round_int (b : ℕ) (z : ℤ) : roundNearestReal b z = z * 2^b := by
  unfold roundNearestReal
  apply Int.floor_eq_iff.mpr
  push_cast
  constructor <;> linarith

lemma entries_eq (s : Bool) (p : Pauli1) : machine.entries 1 (code s p) =
    (fun b => roundNearestMat b (mat1OfQubit (if s then -pauli1Mat p else pauli1Mat p))) := by
  funext b x y
  have hz : roundNearestReal b 0 = 0 := by simpa using round_int b 0
  have hp : roundNearestReal b 1 = 2^b := by simpa using round_int b 1
  have hn : roundNearestReal b (-1) = -(2^b) := by simpa using round_int b (-1)
  cases p <;> simp only [entries, code, answer_query, signed, shifted,
    roundNearestMat, roundNearestComplex, mat1OfQubit] <;>
    generalize x 0 = u <;> generalize y 0 = v <;>
    cases s <;> fin_cases u <;> fin_cases v <;>
    norm_num [pauli1Mat, Qubit.X, Qubit.Y, Qubit.Z, mag, neg, hz, hp, hn, Matrix.one_apply]

end WUP.ADAPTGradients.L1.PauliTape

