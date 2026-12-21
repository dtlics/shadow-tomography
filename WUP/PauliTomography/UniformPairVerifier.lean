import WUP.PauliTomography.UniformPathMachine

/-! The paired verification step writes its scalar offset and all physical
pulse coefficients, in that order. Every path value is recomputed from
the measurement records, including for the scalar term. -/

namespace WUP.PauliTomography
open WUP.InfoGain WUP.FeedbackInfo WUP.Foundations

def verifTermsExpr {m : ℕ} (u : ℕ) (c : Fin m → RatExpr) (idx : Fin (2*m)) : RatExpr :=
  let p := finProdFinEquiv.symm idx
  match p.1 with
  | ⟨0, _⟩ => uniformFieldExpr u (c p.2)
  | ⟨1, _⟩ => (RatExpr.dyadic u).divSafe (RatExpr.ofNat (.const 2))

def verifSize (m S : ℕ) := 12*RatExpr.sumSize m (4*S+7) + 469 + (4*S+103)

theorem verifExpr_valid {m M b S u : ℕ} {mem : ℕ → ℕ}
    {c : Fin m → RatExpr} {q : Fin m → RatPair} (hb : 5 ≤ b) (hu : u < b)
    (hm : 4*m < 2^b) (hc : ∀ i, RatExpr.Valid mem M b S (c i) (q i))
    (idx : Fin (2*m+1)) :
    RatExpr.Valid mem M b (verifSize m S)
      ((Fin.cons (verifConstantExpr u c) (verifTermsExpr u c) : Fin (2*m+1) → RatExpr) idx)
      ((Fin.cons (pairVerifC0Rat u q) (detPairVerifCoeff u (fun i => fieldCoeffRat u (q i))) : Fin (2*m+1) → RatPair) idx) := by
  unfold verifSize
  refine Fin.cases ?_ (fun k => ?_) idx
  · simp only [Fin.cons_zero]
    exact (verifConstantExpr_valid hb hu hm hc).mono (by omega)
  · simp only [Fin.cons_succ]
    unfold verifTermsExpr detPairVerifCoeff
    generalize finProdFinEquiv.symm k = p
    rcases p with ⟨l,i⟩
    fin_cases l
    · exact (uniformFieldExpr_valid hb hu (hc i)).mono (by omega)
    · have h2 : 2 < (2:ℕ)^b := lt_of_lt_of_le (by decide : 2 < (2:ℕ)^5)
        (Nat.pow_le_pow_right (by decide) hb)
      exact ((RatExpr.valid_dyadic u hu).divSafe
        (RatExpr.valid_nat 2 (by omega) h2) (by omega)).mono (by omega)

namespace UniformPath
open RatArray

variable {m n G M V H U J E uExp : ℕ} {α : ℝ} {db : DetPairSavedBundle n m G}
  {p z : Fin m → RatPair} {A : Fin m → Layout} {mem : ℕ → ℕ}
  {j : Fin (2*rotStep (pauliR α) 1+1)}
  {pref : DepPrefix (pairTransitionStepV α ((2:ℝ)^(-(uExp : ℤ))) db.toIdeal) j.val}

theorem PairRecord.exec_verifier (h : PairRecord mem A J E M V H U α uExp db p z j pref)
    (hl : 4*m < 2^(bits (pauliR α) V H 1 U)) (cs : ℕ → Bool) :
    let r := pauliR α
    let K := verifSize m (predSize r 2 n V H 1)
    let b := bits r V H 1 U
    let N := cells M (2*m+1)
    let R := regs (2*m+1) K
    let W := width M (2*m+1) b K
    let c := fun i => pairUpdate n J E (A i) r (pairB α) db.tExp uExp (pairIndex j)
    let e : Fin (2*m+1) → RatExpr := Fin.cons (verifConstantExpr uExp c) (verifTermsExpr uExp c)
    let q := detPairPred (pairExt α uExp db p z j pref) j
    let code := machine M b K e
    ∀ s : SRamState (R+1) N W, (∀ i < N, (s.readMemNat i).val = mem i) →
      (∀ i < M, mem i < 2^b) →
      let out := fun i => ((sramFinalState code cs s).readMemNat i).val
      Stored M out (Fin.cons (pairVerifC0Rat uExp q) (detPairVerifCoeff uExp (fun i => fieldCoeffRat uExp (q i)))) ∧
      (∀ i < M, out i = mem i) ∧ sramMaxCoins code = 0 ∧
      NatExpr.syntaxNodes code ≤ 7*R + 1 ∧ sramBitOps code cs s ≤ R * (40*(N+W+2)^2) := by
  intro r K b N R W c e q code s hs hm
  exact machine_spec (verifExpr_valid (by unfold bits; omega) (by have := h.ule; unfold bits; omega) hl h.pred) (by unfold bits; omega) hm cs s hs


end UniformPath
end WUP.PauliTomography
