import WUP.PauliTomography.UniformSignVote
import WUP.PauliTomography.UniformNatProgramCompiler

/-! # Integer majority, abstentions, and the common denominator output -/
namespace WUP.PauliTomography.UniformPilot
open WUP.Foundations

/-- Each round writes an array of presence bits followed by positive sign bits.
    An absent vote contributes zero for either value of its sign bit. -/
def VoteRows {T M : ℕ} (mem : ℕ → ℕ) (base : ℕ) (votes : Fin T → Fin M → Option Bool) :=
  ∀ t i, mem (base+t.val*(2*M)+i.val) = (votes t i).isSome.toNat ∧
    ∃ b : Bool, mem (base+t.val*(2*M)+M+i.val) = b.toNat ∧
      ((votes t i).isSome = true → votes t i = some b)

def countVotes (T M base i : ℕ) (b : Bool) : NatExpr :=
  total fun t : Fin T =>
    .mul (.load (base+t.val*(2*M)+i))
      (.eq (.load (base+t.val*(2*M)+M+i)) (.const b.toNat))

def majority (T M base i : ℕ) : NatExpr :=
  .le (countVotes T M base i false) (countVotes T M base i true)

lemma countVotes_eval {T M base : ℕ} {mem : ℕ → ℕ} {votes : Fin T → Fin M → Option Bool}
    (h : VoteRows mem base votes) (i : Fin M) (b : Bool) :
    (countVotes T M base i.val b).eval mem =
      (Finset.univ.filter fun t => votes t i = some b).card := by
  have hc : (∑ t : Fin T, if votes t i = some b then (1:ℕ) else 0) =
      (Finset.univ.filter fun t => votes t i = some b).card := by
    rw [Finset.sum_boole]; simp
  rw [countVotes, total_eval, ← hc]
  refine Finset.sum_congr rfl fun t _ => ?_
  obtain ⟨hp,b',hb,hv⟩ := h t i
  simp only [NatExpr.eval, hp, hb]
  cases ht : votes t i with
  | none => simp
  | some v =>
    have := hv (by simp [ht])
    rw [ht] at this
    cases Option.some.inj this
    cases b' <;> cases b <;> rfl

lemma countVotes_size (T M base i : ℕ) (b : Bool) :
    (countVotes T M base i b).size ≤ 1 + T * (5+1) :=
  total_size _ (fun _ => le_rfl)

lemma countVotes_bound {T M base : ℕ} {mem : ℕ → ℕ} {votes : Fin T → Fin M → Option Bool}
    (h : VoteRows mem base votes) (i : Fin M) (b : Bool) :
    let e := countVotes T M base i.val b
    e.peak mem ≤ T ∧ e.span ≤ base+T*(2*M) := by
  refine And.imp (fun h => le_trans h (Nat.mul_one T).le) id (total_bound _ mem ?_)
  intro t
  obtain ⟨hp,b',hb,_⟩ := h t i
  have ht := Nat.mul_le_mul_right (2*M) t.isLt
  rw [Nat.succ_mul] at ht
  constructor
  · simp only [NatExpr.peak, NatExpr.eval, hp,hb]
    cases b <;> cases b' <;> cases (votes t i).isSome <;> decide
  · simp only [NatExpr.span, max_le_iff]; omega

def answer (T M pilot votesBase D i : ℕ) : NatExpr :=
  let mag := NatExpr.load (pilot + (2*M+i))
  .mux (.load (pilot+i))
    (.mux (majority T M votesBase i) (.add (.const D) mag) (.sub (.const D) mag))
    (.const D)

def answerVal {T M : ℕ} (D : ℕ) (a : Bool) (mag : ℕ)
    (votes : Fin T → Fin M → Option Bool) (i : Fin M) : ℕ :=
  if a = false then D else
    if (Finset.univ.filter fun t => votes t i = some false).card ≤
       (Finset.univ.filter fun t => votes t i = some true).card
    then D + mag else D - mag

lemma answer_eval {T M pilot votesBase : ℕ} {mem : ℕ → ℕ} {votes : Fin T → Fin M → Option Bool}
    (h : VoteRows mem votesBase votes) (D : ℕ) (i : Fin M) {a : Bool} {mag : ℕ}
    (ha : mem (pilot+i.val) = a.toNat) (hm : mem (pilot+(2*M+i.val)) = mag) :
    (answer T M pilot votesBase D i.val).eval mem = answerVal D a mag votes i := by
  cases a <;> simp only [answer, NatExpr.eval, ha, hm, majority, countVotes_eval h,
    answerVal, Bool.toNat, ↓reduceIte] <;> split_ifs <;> simp_all

lemma answer_size (T M pilot votesBase D i : ℕ) :
    (answer T M pilot votesBase D i).size ≤ 13 + 12*T := by
  have hp := countVotes_size T M votesBase i true
  have hn := countVotes_size T M votesBase i false
  simp only [answer, majority, NatExpr.size]; omega

lemma answer_bound {T M pilot votesBase : ℕ} {mem : ℕ → ℕ} {votes : Fin T → Fin M → Option Bool}
    (h : VoteRows mem votesBase votes) (D : ℕ) (i : Fin M) {a : Bool} {mag : ℕ}
    (ha : mem (pilot+i.val) = a.toNat) (hm : mem (pilot+(2*M+i.val)) = mag) (hmag : mag ≤ D) :
    let e := answer T M pilot votesBase D i.val
    e.peak mem ≤ T+2*D+1 ∧ e.span ≤ max (pilot+3*M) (votesBase+T*(2*M)) := by
  obtain ⟨pp,ps⟩ := countVotes_bound h i true
  obtain ⟨np,ns⟩ := countVotes_bound h i false
  have hab : a.toNat ≤ 1 := by cases a <;> decide
  constructor
  · simp only [answer, NatExpr.peak, NatExpr.eval, majority, ha,hm,max_le_iff]
    split_ifs <;> omega
  · simp only [answer, NatExpr.span, majority,max_le_iff]; omega

end WUP.PauliTomography.UniformPilot
