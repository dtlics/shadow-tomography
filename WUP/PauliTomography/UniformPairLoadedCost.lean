import WUP.PauliTomography.UniformPairOuterCost
import WUP.PauliTomography.UniformPairPublicCost
import WUP.PauliTomography.UniformPairPolynomial
import WUP.PauliTomography.UniformPairRun
import WUP.PauliTomography.UniformRunWords

/-! Controller resources as functions of the actual packed memory. -/
noncomputable section
namespace WUP.PauliTomography.UniformPair
open WUP.Foundations WUP.InfoGain WUP.WeakMeasurement WUP.FeedbackInfo UniformPublic
variable {n M E F U : ℕ} {P : Fin M → PauliString n} {m : ℕ → ℕ}
set_option maxHeartbeats 2400000

def loadedWork (cold init pick tr : ℕ → ℕ) (n M E F U : ℕ) (m : ℕ → ℕ) :=
  let z := fun i => m (schedAt n M + i)
  let L := m (M*n)
  let k := repeatFromMemory n M m / 2
  let endpoints := ownCost n M L (z 0) (z 22) (z 14) (z 21)
  let voting := UniformRetry.controllerBudget L (z 3) (z 14)
  let r := U*cold U + U*(init U+init U) + pick U + 8^(z 3)*tr U
  overhead n M E F (Nat.ceil pairLambda) +
    ((2*k+1)*(endpoints + voting + z 14*r) + UniformMedian.overhead k M (wordDen n M m))

structure PackedShape extends OuterShape where
  E : ℕ
  F : ℕ
  hE : E ≤ U
  hF : F ≤ U

theorem packed_poly {cold init pick tr : ℕ → ℕ}
    (hc : Poly cold) (hi : Poly init) (hp : Poly pick) (ht : Poly tr) :
    FitsPoly (fun s : PackedShape => s.U) (fun s =>
      overhead s.n s.M s.E s.F (Nat.ceil pairLambda) +
        OuterShape.charge cold init pick tr s.toOuterShape) := by
  let S := fun s : PackedShape => s.U
  have self := FitsPoly.self S
  have h : FitsPoly S (fun s => overhead s.n s.M s.E s.F (Nat.ceil pairLambda)) :=
    overhead_poly _ (self.mono (fun s => s.hn)) (self.mono (fun s => s.hM))
      (self.mono (fun s => s.hE)) (self.mono (fun s => s.hF))
  apply h.add
  obtain ⟨a,d,k⟩ := OuterShape.charge_poly hc hi hp ht
  exact ⟨a,d,fun s => k s.toOuterShape⟩

theorem loadedWork_poly {cold init pick tr : ℕ → ℕ}
    (hc : Poly cold) (hi : Poly init) (hp : Poly pick) (ht : Poly tr) :
    ∃ A d : ℕ, ∀ {n M E F U : ℕ} {P : Fin M → PauliString n} {m : ℕ → ℕ},
      1 ≤ E → Ready P E F (Nat.ceil pairLambda) m →
      ∀ prm : PairNoCapParams (max 2 (labelSet P).card) ((pauliCommMatrix P).rank/2)
        (min (dy E) (1/2)), PairFits U n M E F prm →
      loadedWork cold init pick tr n M E F U m ≤ A*(U+1)^d := by
  obtain ⟨a,d,hh⟩ := packed_poly hc hi hp ht
  refine ⟨a,d,?_⟩
  intro n M E F U P m he hr prm fit
  let p := UniformPair.ofInput P E F
  let z := fun i => m (schedAt n M + i)
  have hM' : 2 ≤ p.M := le_max_left 2 _
  obtain ⟨ha,hR,hj,hν,_⟩ := Schedule.canonical p he prm
  have hs := schedule_exact p hM' rfl he prm
  simp only [Prod.mk.injEq] at hs
  obtain ⟨_,_,_,hK,hV,_⟩ := hs
  have he' : 2^z 0 ≤ U := by
    rw [show z 0 = p.a from hr.values 0,ha]
    exact fit.ha
  have hR' : 2^z 3 ≤ U := by
    rw [show z 3 = p.h from hr.values 3,hR]
    exact fit.hnu
  have hT' : z 14 ≤ U := by
    rw [show z 14 = 16*p.J/2^p.h from hr.values 14,hν,hj]
    exact fit.hT
  have hK' : z 21 ≤ U := by
    rw [show z 21 = Schedule.direct p.a p.J from hr.values 21,← hK]
    exact fit.hdir
  have hV' : z 22 ≤ U := by
    rw [show z 22 = Schedule.shots p.a p.J from hr.values 22,← hV]
    exact fit.hV
  have hD' : wordDen n M m ≤ U := by
    unfold wordDen
    dsimp only
    split
    · exact hK'
    · exact he'
  have hk : repeatFromMemory n M m / 2 ≤ U + 2 := by
    rw [show repeatFromMemory n M m = Schedule.repetitions p.J F from hr.values 20]
    unfold Schedule.repetitions
    have := Nat.div_le_self (1+F) p.J
    have := fit.hF
    omega
  have hL : m (M*n) ≤ U := by
    rw [hr.count]
    have := fit.hm
    omega
  exact hh ⟨⟨U,n,M,m (M*n),z 0,z 22,z 14,z 21,z 3,repeatFromMemory n M m / 2,
    wordDen n M m,fit.hn,fit.hM,hL,he',hV',hT',hK',hR',hk,hD'⟩,E,F,fit.hE,fit.hF⟩

end WUP.PauliTomography.UniformPair
