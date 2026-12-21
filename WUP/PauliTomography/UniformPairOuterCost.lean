import WUP.PauliTomography.UniformEndpointCosts
import WUP.PauliTomography.UniformRunCost
import WUP.PauliTomography.UniformRetryCost
import WUP.PauliTomography.UniformPairPolyBase

/-! # Cost of the paired voting loop and median -/
namespace WUP.PauliTomography.UniformPair
open WUP.Foundations

structure OuterShape where
  U : ℕ
  n : ℕ
  M : ℕ
  L : ℕ
  e : ℕ
  V : ℕ
  T : ℕ
  K : ℕ
  R : ℕ
  k : ℕ
  D : ℕ
  hn : n ≤ U
  hM : M ≤ U
  hL : L ≤ U
  he : 2^e ≤ U
  hV : V ≤ U
  hT : T ≤ U
  hK : K ≤ U
  hR : 2^R ≤ U
  hk : k ≤ U + 2
  hD : D ≤ U

namespace OuterShape

def endpoints (s : OuterShape) :=
  UniformPublic.ownCost s.n s.M s.L s.e s.V s.T s.K

def voting (s : OuterShape) :=
  UniformRetry.controllerBudget s.L s.R s.T

def med (s : OuterShape) := UniformMedian.overhead s.k s.M s.D

def roundWork (s : OuterShape) (cold init pick transition : ℕ) :=
  s.U*cold + s.U*(init+init) + pick + 8^s.R*transition

def charge (cold init pick transition : ℕ → ℕ) (s : OuterShape) :=
  (2*s.k+1) * (s.endpoints + s.voting +
    s.T * s.roundWork (cold s.U) (init s.U) (pick s.U) (transition s.U)) + s.med

lemma endpoints_poly : FitsPoly U endpoints := by
  obtain ⟨a,d,h⟩ := UniformPublic.ownCost_poly
  exact ⟨a,d,fun s => h _ _ _ _ _ _ _ _ s.hn s.hM s.hL s.he s.hV s.hT s.hK⟩

lemma voting_poly : FitsPoly U voting := by
  obtain ⟨a,d,h⟩ := UniformRetry.controller_poly
  exact ⟨a,d,fun s => h _ _ _ _ s.hL s.hR s.hT⟩

lemma k_poly : FitsPoly U k :=
  ((FitsPoly.self U).add (FitsPoly.const U 2)).mono hk

lemma med_poly : FitsPoly U med :=
  UniformMedian.overhead_poly k_poly ((FitsPoly.self U).mono hM) ((FitsPoly.self U).mono hD)

lemma calls_le (s : OuterShape) : 8^s.R ≤ s.U^3 := by
  calc
    8^s.R = (2^s.R)^3 := by rw [← pow_mul,mul_comm,pow_mul]; rfl
    _ ≤ _ := Nat.pow_le_pow_left s.hR 3

lemma liftPoly {f : ℕ → ℕ} (hf : Poly f) : FitsPoly U (fun s => f s.U) := by
  obtain ⟨a,d,h⟩ := hf
  exact ⟨a,d,fun s => h s.U⟩

theorem charge_poly {cold init pick transition : ℕ → ℕ}
    (hc : Poly cold) (hi : Poly init) (hp : Poly pick) (ht : Poly transition) :
    FitsPoly U (charge cold init pick transition) := by
  have su := FitsPoly.self U
  have calls := (su.pow 3).mono calls_le
  have r := (((su.mul (liftPoly hc)).add
    (su.mul ((liftPoly hi).add (liftPoly hi)))).add (liftPoly hp)).add
      (calls.mul (liftPoly ht))
  exact ((((FitsPoly.const U 2).mul k_poly).add (FitsPoly.const U 1)).mul
    ((endpoints_poly.add voting_poly).add ((su.mono hT).mul r))).add med_poly

end OuterShape
end WUP.PauliTomography.UniformPair
