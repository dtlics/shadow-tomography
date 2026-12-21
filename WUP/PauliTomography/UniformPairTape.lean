import WUP.PauliTomography.UniformPairVerifier
import WUP.PauliTomography.UniformBellMemory

namespace WUP.PauliTomography.UniformPair
open WUP.Foundations WUP.InfoGain WUP.FeedbackInfo FeedbackRecord UniformPath

def Small (U : ℕ) (r : RatPair) := r.num.natAbs ≤ 4*U ∧ r.den ≤ 4*U

def capacity (r B : ℕ) := 256*r*B+B
def stride (r B : ℕ) := 2*capacity r B
def block (r B : ℕ) := 6 + (2*(256*r)+1)*stride r B
def memory (m r B : ℕ) := m*block r B
def position (r B i : ℕ) := i*block r B
def addr (r B i k : ℕ) := position r B i + (6 + k*stride r B)
def inputBits (U : ℕ) := bits U U (capacity U U) 1 U
def predBound (U : ℕ) := predSize U 2 0 0 (capacity U U) 1
def syntaxBound (U : ℕ) :=
  let S := predBound U
  S + (4*S+103) + (12*RatExpr.sumSize U (4*S+7) + 469)
def fieldBits (U : ℕ) := U + 8 + inputBits U * syntaxBound U
def Fits (U : ℕ) (r : RatPair) := r.num.natAbs < 2^(fieldBits U) ∧ r.den < 2^(fieldBits U)

lemma fieldBits_ge (U : ℕ) : U+8 ≤ fieldBits U := Nat.le_add_right ..

end WUP.PauliTomography.UniformPair
