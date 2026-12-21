import WUP.PauliTomography.UniformSchedulePublic

/-! Integer public parameters for a paired run. The training and verification
bounds use twice the padded label count, so every half-count is integral. -/
namespace WUP.PauliTomography
namespace Schedule.Public
variable (p : Public)

def pairCap := (16*p.J / 2^p.h) * (18*(p.s * batch p.Λ p.a)*(2^p.h)^3)
def pairC := max 1 p.pairCap
def pairA := 2*p.pairC * 2^(8*p.J)
def pairMax := 4*p.s * 2^p.t
def pairVerif := 64*p.m*p.s * 2^p.t
def pairD := max (p.m * (4 + 16*p.pairMax^2 + 16*p.pairMax) + p.M) (p.pairVerif + p.M)
def pairR := trotter p.pairD p.pairA
def pairSk := max 1 (Nat.clog 2 (2*(p.pairR*(6*p.m))*p.pairA))
def pairCoin := p.s + p.m * 2^p.t + p.pairVerif + p.M
def pairBits := max 1 (Nat.clog 2 (2*p.pairC*(p.pairCoin+1)*2^(8*p.J)))

end Schedule.Public

end WUP.PauliTomography
