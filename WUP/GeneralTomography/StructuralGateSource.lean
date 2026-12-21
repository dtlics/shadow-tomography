
import WUP.GeneralTomography.StructuralSynthesisBudget

/-! # Uniform input promise for the empirical sampler

The machine and its polynomial clock are fixed across all queries. Each query names
one entry and one Cartesian component, so all phase information is retained. A gate's
finite description contains only the tape payload, arity and wire indices. -/
namespace WUP.GeneralTomography
open WUP.Foundations WUP.BlockEncoding SynthesisWork
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

structure GateMachine where
  states : ℕ
  factor : ℕ
  degree : ℕ
  step : Fin (states+1) → Option Bool →
    Option (Fin (states+1) × Option Bool × Bool × Option Bool)

namespace GateMachine

/-- A single two-way tape with blank symbol none, and a write-only binary output. -/
structure Config (P : GateMachine) where
  state : Fin (P.states+1)
  left : List (Option Bool)
  right : List (Option Bool)
  out : List Bool

def initial (P : GateMachine) (bits : List Bool) : P.Config :=
  ⟨0, [], bits.map some, []⟩

def tick (P : GateMachine) (s : P.Config) : P.Config :=
  match P.step s.state (s.right.headD none) with
  | none => s
  | some (q,x,dir,b) =>
    let out := match b with | none => s.out | some v => v :: s.out
    if dir then ⟨q,x :: s.left,s.right.tail,out⟩
    else ⟨q,s.left.tail,s.left.headD none :: x :: s.right.tail,out⟩

def clock (P : GateMachine) (n : ℕ) := (P.factor+1)*(n+1)^P.degree

def answer (P : GateMachine) (bits : List Bool) : List Bool :=
  (P.tick^[P.clock bits.length] (P.initial bits)).out

/-- Signed binary, least significant bit first after the sign bit. -/
def unsigned : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * unsigned bs

def signed : List Bool → ℤ
  | [] => 0
  | b :: bs => if b then -(unsigned bs : ℤ) else (unsigned bs : ℤ)

def query {q : ℕ} (payload : List Bool) (b : ℕ) (x y : QubitVec q) (imag : Bool) : List Bool :=
  decide (q = 2) :: imag ::
    (List.ofFn (fun i => decide (x i = 1)) ++ List.ofFn (fun i => decide (y i = 1)) ++
      List.replicate b true ++ (false :: payload))

def entries (P : GateMachine) (q : ℕ) (payload : List Bool) (b : ℕ) : DyadicMat q := fun x y =>
  (signed (P.answer (query payload b x y false)), signed (P.answer (query payload b x y true)))

lemma query_length {q : ℕ} (payload : List Bool) (b : ℕ) (x y : QubitVec q) (im : Bool) :
    (query payload b x y im).length = payload.length + b + 2*q + 3 := by
  simp [query]
  omega

lemma tick_out (P : GateMachine) (s : P.Config) :
    (P.tick s).out.length ≤ s.out.length + 1 := by
  unfold tick
  split
  · omega
  · rename_i q x d o h
    cases o <;> cases d <;> simp

lemma answer_length (P : GateMachine) (bits : List Bool) :
    (P.answer bits).length ≤ P.clock bits.length := by
  have h (n : ℕ) : (P.tick^[n] (P.initial bits)).out.length ≤ n := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (P.tick_out _).trans (Nat.succ_le_succ ih)
  exact h _

lemma unsigned_lt (bs : List Bool) : unsigned bs < 2^bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    rw [unsigned, List.length_cons, pow_succ]
    cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega

lemma signed_lt (bs : List Bool) : (signed bs).natAbs < 2^bs.length := by
  cases bs with
  | nil => decide
  | cons b bs =>
    have := unsigned_lt bs
    cases b <;> simp [signed, pow_succ] <;> omega

lemma clock_mono (P : GateMachine) {m n : ℕ} (h : m ≤ n) : P.clock m ≤ P.clock n := by
  unfold clock
  gcongr

lemma entry_width (P : GateMachine) {q : ℕ} (payload : List Bool) (b : ℕ)
    (x y : QubitVec q) (im : Bool) :
    (signed (P.answer (query payload b x y im))).natAbs <
      2^(P.clock (payload.length + b + 2*q + 3)) := by
  refine (signed_lt _).trans_le (Nat.pow_le_pow_right (by decide) ?_)
  simpa only [query_length] using P.answer_length (query payload b x y im)

end GateMachine

inductive GateRecipe (N : ℕ)
  | one (i : Fin N) (code : List Bool)
  | two (i j : Fin N) (hne : i ≠ j) (code : List Bool)

namespace GateRecipe

variable {N N' : ℕ}

def rewire (e : Fin N ↪ Fin N') : GateRecipe N → GateRecipe N'
  | .one i code => .one (e i) code
  | .two i j h code => .two (e i) (e j) (e.injective.ne h) code

def bits : GateRecipe N → ℕ
  | .one _ code => 1 + Nat.clog 2 N + code.length
  | .two _ _ _ code => 1 + 2*Nat.clog 2 N + code.length

/-- The entry-machine promise, including the bound on the supplied descriptions.
No oracle evaluation is part of the finite recipe. -/
inductive Supplies (P : GateMachine) (L : ℕ) : GateRecipe N → LocalGate N → Prop
  | one {i code U hU ha} (h : (GateRecipe.one i code).bits ≤ L) :
      Supplies P L (.one i code) (.one i U hU (P.entries 1 code) ha)
  | two {i j hne code U hU ha} (h : (GateRecipe.two i j hne code).bits ≤ L) :
      Supplies P L (.two i j hne code) (.two i j hne U hU (P.entries 2 code) ha)

def queries (p : ℕ) : GateRecipe N → List (List Bool)
  | .one _ code =>
    (List.finRange 2).flatMap fun x => (List.finRange 2).flatMap fun y =>
      [false,true].map fun im =>
        GateMachine.query code (finiteEntryBits 3 p) ((qubitVecEquivFin 1).symm x)
          ((qubitVecEquivFin 1).symm y) im
  | .two _ _ _ code =>
    (List.finRange 4).flatMap fun x => (List.finRange 4).flatMap fun y =>
      [false,true].map fun im =>
        GateMachine.query code (finiteEntryBits 4 p) ((qubitVecEquivFin 2).symm x)
          ((qubitVecEquivFin 2).symm y) im

lemma queries_length (p : ℕ) (r : GateRecipe N) : (r.queries p).length ≤ 32 := by
  cases r <;> simp [queries, List.length_flatMap, List.map_const']

lemma queries_size (p : ℕ) (r : GateRecipe N) {x : List Bool} (hx : x ∈ r.queries p) :
    x.length ≤ r.bits + p + 71 := by
  cases r <;> simp only [queries,List.mem_flatMap,List.mem_map] at hx
  all_goals
    obtain ⟨a,_,b,_,i,_,rfl⟩ := hx
    rw [GateMachine.query_length]
    simp only [bits,finiteEntryBits]
    omega

lemma queried {q : ℕ} (code : List Bool) (b : ℕ) (x y : QubitVec q) (im : Bool) :
    GateMachine.query code b x y im ∈
      (List.finRange (2^q)).flatMap fun i => (List.finRange (2^q)).flatMap fun j =>
        [false,true].map fun t =>
          GateMachine.query code b ((qubitVecEquivFin q).symm i)
            ((qubitVecEquivFin q).symm j) t := by
  simp only [List.mem_flatMap,List.mem_map]
  refine ⟨qubitVecEquivFin q x, by simp, qubitVecEquivFin q y, by simp, im, ?_, ?_⟩
  · cases im <;> simp
  · simp

end GateRecipe

structure SourceCircuit (a n S : ℕ) where
  gates : List (GateRecipe (a+n))
  hlen : gates.length ≤ S
  haS : a ≤ S

def SourceCircuit.Supplies {a n S : ℕ} (P : GateMachine) (L : ℕ)
    (c : SourceCircuit a n S) (C : LocalGateCircuitDesc a n S) : Prop :=
  List.Forall₂ (GateRecipe.Supplies P L) c.gates C.gates

namespace GateMachine

def queryCost (P : GateMachine) (x : List Bool) :=
  x.length + P.clock x.length + (P.answer x).length + 1

def queryBound (P : GateMachine) (u : ℕ) := u + 2*P.clock u + 1

lemma queryCost_le (P : GateMachine) (x : List Bool) {u : ℕ} (h : x.length ≤ u) :
    P.queryCost x ≤ P.queryBound u := by
  unfold queryCost queryBound
  have := P.clock_mono h
  have := P.answer_length x
  omega

lemma sum_le_count {α : Type} (f : α → ℕ) (xs : List α) (u : ℕ)
    (h : ∀ x ∈ xs, f x ≤ u) : (xs.map f).sum ≤ xs.length * u := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add (ih fun y hy => h y (by simp [hy])) (h x (by simp))

def gateCost {N : ℕ} (P : GateMachine) (p : ℕ) (r : GateRecipe N) :=
  r.bits + ((r.queries p).map P.queryCost).sum

def gateBound (P : GateMachine) (L p : ℕ) :=
  L + 32 * P.queryBound (L + p + 71)

lemma gateCost_le {N : ℕ} (P : GateMachine) {L p t : ℕ} {r : GateRecipe N} {g : LocalGate N}
    (h : r.Supplies P L g) (hp : p ≤ t) : P.gateCost p r ≤ P.gateBound L t := by
  have hr : r.bits ≤ L := by cases h <;> assumption
  unfold gateCost gateBound
  refine Nat.add_le_add hr (le_trans (sum_le_count _ _ _ ?_) (Nat.mul_le_mul_right _ (r.queries_length p)))
  intro x hx
  apply P.queryCost_le
  have := GateRecipe.queries_size p r hx
  omega

def sourceCost {a n S : ℕ} (P : GateMachine) (p : ℕ) (c : SourceCircuit a n S) :=
  (c.gates.map (P.gateCost p)).sum

lemma sourceCost_le {a n S L p t : ℕ} {P : GateMachine}
    {c : SourceCircuit a n S} {C : LocalGateCircuitDesc a n S}
    (h : c.Supplies P L C) (hp : p ≤ t) :
    P.sourceCost p c ≤ S * P.gateBound L t := by
  refine (sum_le_count _ _ _ ?_).trans (Nat.mul_le_mul_right _ c.hlen)
  unfold SourceCircuit.Supplies at h
  generalize c.gates = xs, C.gates = ys at h ⊢
  induction h with
  | nil => simp
  | cons hg _ ih =>
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact P.gateCost_le hg hp
    · exact ih r hr

end GateMachine
end WUP.GeneralTomography
