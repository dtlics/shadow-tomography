import WUP.FermionicPool.Table3ExplicitLaw

noncomputable section
namespace WUP.FermionicPool.Dedicated
open BigOperators Matrix WUP.Foundations
open scoped ComplexOrder Kronecker RealInnerProductSpace Matrix.Norms.L2Operator

abbrev PairEstimates (n : ℕ) :=
  (Finset (Fin (2*n)) → ℝ) × (Finset (Fin (2*n)) → ℝ)

def pairsSelIndexSched {n : ℕ} (hn1 : 1 ≤ n)
    (H : FermionicObjective n) (i : Fin (2 * n)) (ε L δ : ℝ) :
    Table3Schedule H ((Finset (Fin (2 * n)) → ℝ) × (Finset (Fin (2 * n)) → ℝ)) 2 :=
  if hact : 1 / 32 < H.commonWeight i / ε ∧ 0 < ε ∧ 1 ≤ L ∧ L < (n : ℝ) ∧ 0 < δ ∧ δ < 1 ∧
      H.commonWeight i / ε ≤ L then
    have hui : 0 < H.commonWeight i := by have := (lt_div_iff₀ hact.2.1).mp hact.1; linarith
    let ηi := ε / (32 * H.commonWeight i)
    let li := H.commonWeight i / ε
    let pi := (1 / 100000 : ℝ) * δ * (li / (n : ℝ)) ^ 4
    let h := L ^ 4 / (n : ℝ)
    let mBell := Nat.ceil (32 * ηi ^ (-4 : ℤ) * Real.log (2 / pi))
    let r_i := Nat.ceil (2 * ηi ^ (-2 : ℤ) * Real.log (2 / pi))
    let singCap := Nat.floor (4 / ηi ^ 2) + min (Nat.floor h) (2 * n)
    let Tcap := Nat.ceil (50000 * L ^ 2 * ((r_i : ℝ) * Real.log 2 + 3 * Real.log (2 * (n : ℝ)) + 1))
    let allSupps := singletonsAt n i ∪ (triplesAt n i).image (insert i)
    let eAll : Fin allSupps.card ≃ allSupps := (Fintype.equivFinOfCardEq (Fintype.card_coe allSupps)).symm
    let Lbell : Fin allSupps.card → Finset (Fin (2 * n)) := fun r => (eAll r).1
    let Sbell : Table3Schedule H (Finset (Fin (2 * n)) → ℝ) 2 :=
      Table3Schedule.schedMap
        (fun outcomes T =>
          if hT : T ∈ allSupps then
            (mBell : ℝ)⁻¹ * ∑ t : Fin mBell, shiftedBellSample H i Lbell (eAll.symm ⟨T, hT⟩) (outcomes t)
          else 0)
        (8 * (2 * n) ^ 3 * (mBell + 1))
        (Table3Schedule.schedSeqBellSteps H i hui Lbell mBell)
    Table3Schedule.schedBind Sbell fun bEst =>
      let Ssing := (singletonsAt n i).filter (fun T => ηi ^ 2 / 2 < bEst T)
      let Strip := (triplesAt n i).filter (fun e => ηi ^ 2 / 2 < bEst (insert i e))
      let pick := pickHeavyExplicit hn1 (triplesAt n i) Strip
      if Ssing.card ≤ singCap ∧
          ∀ e ∈ Strip, r_i ≤ (Finset.univ.filter (fun s : Fin Tcap => e ∈ halvingGroup pick s.val)).card then
        Table3Schedule.schedMap (fun est => (bEst, est)) (8 * (2 * n) ^ 3)
          (explicitStage2Sched hn1 H i hui Ssing Strip (Finset.filter_subset _ _) r_i Tcap)
      else
        .halt (bEst, fun _ => 0) 0
  else
    .halt (fun _ => 0, fun _ => 0) 0

def pairsSelIndexCopies {n : ℕ}
    (H : FermionicObjective n) (i : Fin (2 * n)) (ε L δ : ℝ) : ℕ :=
  if 1 / 32 < H.commonWeight i / ε ∧ 0 < ε ∧ 1 ≤ L ∧ L < (n : ℝ) ∧ 0 < δ ∧ δ < 1 ∧
      H.commonWeight i / ε ≤ L then
    let ηi := ε / (32 * H.commonWeight i)
    let li := H.commonWeight i / ε
    let pi := (1 / 100000 : ℝ) * δ * (li / (n : ℝ)) ^ 4
    let h := L ^ 4 / (n : ℝ)
    let mBell := Nat.ceil (32 * ηi ^ (-4 : ℤ) * Real.log (2 / pi))
    let r_i := Nat.ceil (2 * ηi ^ (-2 : ℤ) * Real.log (2 / pi))
    let singCap := Nat.floor (4 / ηi ^ 2) + min (Nat.floor h) (2 * n)
    let Tcap := Nat.ceil (50000 * L ^ 2 * ((r_i : ℝ) * Real.log 2 + 3 * Real.log (2 * (n : ℝ)) + 1))
    2 * mBell + (singCap * r_i + Tcap)
  else 0


def reliable {n : ℕ} {isOcc : Fin n → Bool} (H : FermionicObjective n)
    (ρ : MState (QubitVec n)) (copt : ExcitationCandidate n isOcc)
    (ε : ℝ) (out : Fin (2*n) → PairEstimates n) : Prop :=
  |copt.estGrad H (fun i => (out i).2) - copt.grad H ρ| ≤ ε / 4 ∧
    ((Finset.univ : Finset (ExcitationCandidate n isOcc)).filter
      (fun c => ε / 4 < |c.estGrad H (fun i => (out i).2) - c.grad H ρ|)).card ≤
        Nat.floor ((H.lambdaH / ε) ^ 4 / (n : ℝ))

end WUP.FermionicPool.Dedicated
