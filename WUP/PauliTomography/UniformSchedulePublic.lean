import WUP.PauliTomography.UniformScheduleScan

/-! Public schedule consisting entirely of natural-number operations. -/
namespace WUP.PauliTomography.Schedule

def jExp (M : ℕ) := Nat.clog 4 (Nat.clog 2 (2 * max 2 M + 2))
def hExp (d : ℕ) := Nat.clog 4 (max 16 (Nat.clog 2 (1+d)))
def bins (n : ℕ) := 2 ^ (Nat.clog 2 (n+1) - 3)

def radius (a : ℕ) := max 1 (2 ^ 18 * (2 ^ a) ^ 2)
def steps (a : ℕ) := 256 * radius a
def batch (Λ a : ℕ) := max 1 (Λ * steps a)
def shots (a E : ℕ) := max 1 (4096 * E * (65536 * (2 ^ a)^2)^2)
def direct (a J : ℕ) := max 1 (40 * J * (2^a)^2)

def capSize (Λ a J h : ℕ) :=
  (16 * J / 2^h) * (11 * (steps a * batch Λ a) * (2^h)^3)

def slotExp (m k a : ℕ) := if k = 0 then 0 else
  (Nat.clog 2 ((m * 2 ^ 6195 + k - 1) / k) + 1) / 2 - (16+a)
def strength (m h a : ℕ) := max (16 + a + (2^h)^2) (16 + (Nat.clog 2 m + 1) / 2)
def simWeight (m s l t : ℕ) := 64*m*s*2^l*2^t + 2*m
def inverseStep (C L J : ℕ) := 2*C*L*2^(8*J)
def trotter (D A : ℕ) := max 1 (D^2*A)
def synthBits (R m A : ℕ) := max 1 (Nat.clog 2 (2*R*(2*m)*A))
def coinBits (C s D L m J : ℕ) :=
  max 1 (Nat.clog 2 (2*C*(s+D+2*L*m+1)*2^(8*J)))
def repetitions (J δExp : ℕ) := 2 * (((1+δExp) / J) / 2 + 1) + 1

/-- All six arguments are public integers. The second argument counts unique
nonidentity labels, padded to at least two. The third is half the symplectic rank. -/
structure Public where
  n : ℕ
  M : ℕ
  d : ℕ
  εExp : ℕ
  δExp : ℕ
  Λ : ℕ

namespace Public
variable (p : Public)
def a := p.εExp + 2
def h := hExp p.d
def J := 4 ^ jExp p.M
def k := bins p.n
def m := 2*p.M
def ℓ := slotExp p.m p.k p.a
def L := 4^p.ℓ
def t := strength p.m p.h p.a
def s := steps p.a
def D := simWeight p.m p.s p.ℓ p.t
def cap := capSize p.Λ p.a p.J p.h
def C := max 1 p.cap
def A := inverseStep p.C p.L p.J
def R := trotter p.D p.A
def sk := synthBits p.R p.m p.A
def bits := coinBits p.C p.s p.D p.L p.m p.J
def small : Bool := decide (p.M ≤ (2^p.a)^2)
def repeats := repetitions p.J p.δExp
end Public

end WUP.PauliTomography.Schedule
