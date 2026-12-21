import WUP.GeneralTomography.StructuralGateCompiler

namespace WUP.GeneralTomography
open WUP.Foundations WUP.BlockEncoding SynthesisWork
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

namespace GateMachine

abbrev Table := List (List Bool × List Bool)

def table (P : GateMachine) (qs : List (List Bool)) : Table :=
  qs.map fun q => (q,P.answer q)

def fetch (x : List Bool) : Table → List Bool
  | [] => []
  | (y,v) :: qs => if x = y then v else fetch x qs

lemma fetch_table (P : GateMachine) {x : List Bool} {qs : List (List Bool)}
    (hx : x ∈ qs) : fetch x (P.table qs) = P.answer x := by
  induction qs with
  | nil => simp at hx
  | cons y qs ih =>
    change fetch x ((y, P.answer y) :: P.table qs) = _
    rw [fetch]
    split
    · subst y; rfl
    · exact ih (by simp_all)

def tableStorage (t : Table) : ℕ := (t.map fun z => z.1.length + z.2.length + 1).sum

lemma tableStorage_le (P : GateMachine) (qs : List (List Bool)) :
    tableStorage (P.table qs) + (qs.map fun q => P.clock q.length).sum =
      (qs.map P.queryCost).sum := by
  induction qs with
  | nil => rfl
  | cons y ys ih =>
    simp only [tableStorage,table,List.map_cons,List.sum_cons,queryCost] at *
    omega

def cached (t : Table) (q : ℕ) (payload : List Bool) (b : ℕ) : DyadicMat q := fun x y =>
  (signed (fetch (query payload b x y false) t), signed (fetch (query payload b x y true) t))

end GateMachine


open GateMachine

def GateRecipe.decode {d : ℕ} (t : Table) (p : ℕ) : GateRecipe d → GateResponse d
  | .one i code => .one i (cached t 1 code (finiteEntryBits 3 p))
  | .two i j h code => .two i j h (cached t 2 code (finiteEntryBits 4 p))

theorem GateRecipe.decode_answers {d : ℕ} (P : GateMachine) (p : ℕ) (r : GateRecipe d) :
    r.decode (P.table (r.queries p)) p = r.read P p ∧
    r.bits + tableStorage (P.table (r.queries p)) +
      ((r.queries p).map fun q => P.clock q.length).sum = P.gateCost p r := by
  refine ⟨?_,by rw [add_assoc,tableStorage_le]; rfl⟩
  cases r <;> simp only [decode, read, queries]
  all_goals
    congr 1
    funext x y
    unfold cached entries
    exact Prod.ext (congrArg signed (fetch_table P (queried _ _ x y false)))
      (congrArg signed (fetch_table P (queried _ _ x y true)))


open scoped Matrix.Norms.L2Operator

/-- From the stored finite answers, the controlled word has the advertised
controlled target (including the original phase), error and synthesis cost. -/
theorem GateRecipe.Supplies.correct {d N L : ℕ} {P : GateMachine} {r : GateRecipe d}
    {g : LocalGate d} (h : r.Supplies P L g) {p : ℕ} (hp : 1 ≤ p)
    (c1 c2 : Fin N) (emb : Fin d ↪ Fin N)
    (hc12 : c1 ≠ c2) (hc1 : ∀ r, c1 ≠ emb r) (hc2 : ∀ r, c2 ≠ emb r) :
    let response := r.decode (P.table (r.queries p)) p
    let w := response.word p c1 c2 emb hc12 hc1 hc2
    w.length ≤ ctrl2LocalGateCount unconditionalFiniteSynthSpec p ∧
    response.steps p ≤ ctrl2LocalBitOps unconditionalFiniteSynthSpec p ∧
    ∃ φ : ℝ, ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w -
      ctrl2EmbeddedMat c1 c2 emb (evalLocalGate g)‖ ≤ (2 : ℝ) ^ (-(p : ℝ)) := by
  dsimp only
  obtain ⟨hw,hs⟩ := h.compile p c1 c2 emb hc12 hc1 hc2
  rw [(r.decode_answers P p).1,hw,hs]
  exact evalCliffordTWord_compiledCtrl2LocalGate unconditionalFiniteSynthSpec p hp
    c1 c2 emb hc12 hc1 hc2 g

end WUP.GeneralTomography
