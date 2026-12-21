import WUP.PauliTomography.UniformTransitionTape
import WUP.PauliTomography.UniformPulseInputs

/-! Bell comparison controller. The previous pilot occupies three words.
The next n words contain the Pauli label and the rest are fresh Bell bits. -/
namespace WUP.PauliTomography.UniformKernel
open WUP.Foundations FeedbackRecord
variable {n V : ℕ}

def bellTape (P : PauliString n) (p : RatPair) (ys : Fin V → Fin n → Qubit × Qubit) :=
  push p fun j => if hj : j < n then pauliDigit (P ⟨j,hj⟩) else bellBlock ys (j-n)

theorem bellRows (P : PauliString n) (p : RatPair) (ys : Fin V → Fin n → Qubit × Qubit) :
    PauliRow (bellTape P p ys) 3 P ∧ BellRows (bellTape P p ys) (3+n) ys := by
  constructor
  · intro i
    rw [Nat.add_comm 3]
    simp [bellTape,push,i.isLt]
  · apply bellBlock_rows
    intro j _
    rw [Nat.add_assoc, Nat.add_comm 3]
    simp [bellTape,push]

def bellCells (n V : ℕ) := 3+n+V*(2*n)
def bellSize (n V : ℕ) := 4*(3+rowTallySize n V)+24
def bellBits (b V : ℕ) := b+4*V+4
def tally (n V : ℕ) := rowTallyExpr n 3 V (3+n)
def flag (n V : ℕ) := RatExpr.ofNat (rowPassCore (fraction 0) (tally n V))
def update (P : PauliString n) (p : RatPair) (ys : Fin V → Fin n → Qubit × Qubit) : RatPair × Bool :=
  let mem := bellTape P p ys
  (readFraction (tally n V) mem, decide ((readFraction (flag n V) mem).num = 1))

private lemma dyn_literal (n addr V base : ℕ) : (dynCount n addr V base).literal ≤ 2 := by
  have hr (x z : ℕ) : (dynRow n addr x z).literal ≤ 2 := by
    induction n generalizing x z addr with
    | zero => simp [dynRow, NatExpr.literal]
    | succ n ih =>
      rw [dynRow, NatExpr.literal]
      exact max_le (by simp [dynLocal, bellLocalPlus, NatExpr.literal]) (ih _ _ _)
  induction V generalizing base with
  | zero => simp [dynCount, NatExpr.literal]
  | succ V ih =>
    rw [dynCount, NatExpr.literal]
    exact max_le (hr _ _) (ih _)


theorem bellValid (P : PauliString n) (p : RatPair) (ys : Fin V → Fin n → Qubit × Qubit)
    (hV : 0 < V) (b : ℕ) :
    let q := bellTallyRat hV P ys
    let pass := (p.mul ⟨1,2,by decide⟩).leCheck q.abs
    RatExpr.Valid (bellTape P p ys) (bellCells n V) (bellBits b V) (bellSize n V) (tally n V) q ∧
    RatExpr.Valid (bellTape P p ys) (bellCells n V) (bellBits b V) (bellSize n V) (flag n V)
      (RatPair.ofNat pass.toNat) := by
  intro q pass
  obtain ⟨hl,hy⟩ := bellRows P p ys
  have hz : (tally n V).Rep (bellTape P p ys) q := (rowTallyExpr_spec hl hV hy).1
  have hp : (fraction 0).Rep (bellTape P p ys) p := push_rep p _
  have hf : (rowPassCore (fraction 0) (tally n V)).eval (bellTape P p ys) = pass.toNat := by
    simp [rowPassCore, NatExpr.eval, hp.1, hp.2, hz.1, hz.2, RatPair.mul, RatPair.leCheck,
      RatPair.abs, Bool.toNat, pass]
  have hflag : (flag n V).Rep (bellTape P p ys) (RatPair.ofNat pass.toNat) := by
    simp [flag, RatExpr.Rep, RatExpr.ofNat, RatExpr.ofInt, RatPair.ofNat, NatExpr.eval, hf]
  have hs := rowTallyExpr_bound n 3 V (3+n)
  have lit : (tally n V).literal ≤ 2 + 4*V := by
    have := dyn_literal n 3 V (3+n)
    simp only [tally,rowTallyExpr,RatExpr.literal,IntExpr.literal,NatExpr.literal]
    omega
  have hlim : 2+4*V < 2 ^ bellBits b V := by
    exact lt_trans (by unfold bellBits; omega : 2+4*V < bellBits b V) Nat.lt_two_pow_self
  have hspan : (tally n V).span ≤ bellCells n V :=
    hs.2.trans (by unfold rowTallySpan bellCells; omega)
  refine ⟨⟨hz,hspan,lit.trans_lt hlim,hs.1.trans (by unfold bellSize; omega)⟩, hflag, ?_, ?_, ?_⟩
  · simp only [flag, RatExpr.ofNat, RatExpr.ofInt, fraction, rowPassCore, IntExpr.le, IntExpr.scale,
      IntExpr.ofNat, IntExpr.natAbs, RatExpr.span, IntExpr.span, NatExpr.span, max_le_iff,
      bellCells] at hspan ⊢
    omega
  · simp only [flag, RatExpr.ofNat, RatExpr.ofInt, fraction, rowPassCore, IntExpr.le, IntExpr.scale,
      IntExpr.ofNat, IntExpr.natAbs, RatExpr.literal, IntExpr.literal, NatExpr.literal, max_le_iff] at lit ⊢
    omega
  · have hs' : (tally n V).size ≤ rowTallySize n V := hs.1
    simp only [flag, RatExpr.ofNat, RatExpr.ofInt, fraction, rowPassCore, IntExpr.le, IntExpr.scale,
      IntExpr.ofNat, IntExpr.natAbs, RatExpr.size, IntExpr.size, NatExpr.size, bellSize] at hs' ⊢
    omega

theorem update_eq (P : PauliString n) (p : RatPair) (ys : Fin V → Fin n → Qubit × Qubit)
    (hV : 0 < V) :
    update P p ys = (bellTallyRat hV P ys, (p.mul ⟨1,2,by decide⟩).leCheck (bellTallyRat hV P ys).abs) := by
  have h := bellValid P p ys hV 0
  dsimp only [update]
  rw [readFraction_eq h.1.rep,readFraction_eq h.2.rep]
  cases (p.mul ⟨1,2,by decide⟩).leCheck (bellTallyRat hV P ys).abs <;> rfl

end WUP.PauliTomography.UniformKernel

