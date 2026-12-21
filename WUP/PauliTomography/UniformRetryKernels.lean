import WUP.PauliTomography.UniformTransitionWork
import WUP.PauliTomography.UniformKernelWork
import WUP.PauliTomography.UniformSignTyped

/-! # Cost of the cold and final calls around the retry transition -/
namespace WUP.PauliTomography.UniformRetry
open WUP.Foundations WUP.WeakMeasurement WUP.InfoGain UniformKernel UniformPilot UniformPair

def coldBudget (U child : ℕ) := U*child + U*(2*bellBudget U)

def signBudget (U : ℕ) :=
  let W := slotWidth U U U (4*U)
  let M := slotCells U U U
  let K := slotNodes U U
  (M+K+1)*W + 7*K + K*(40*(M+W+2)^2)

def finalBudget (U child : ℕ) := U*child + U*signBudget U

lemma coldBudget_poly {f : ℕ → ℕ} (h : UniformPair.Poly f) :
    UniformPair.Poly (fun u => coldBudget u (f u)) := by
  exact (UniformPair.Poly.id.mul h).add
    (UniformPair.Poly.id.mul ((UniformPair.Poly.const 2).mul bellBudget_poly))

lemma finalBudget_poly {f : ℕ → ℕ} (h : UniformPair.Poly f) :
    UniformPair.Poly (fun u => finalBudget u (f u)) := by
  have hW : UniformPair.Poly (fun u => slotWidth u u u (4*u)) := by
    unfold slotWidth slotCells
    pair_poly
  have hM : UniformPair.Poly (fun u => slotCells u u u) := by
    unfold slotCells
    pair_poly
  have hK : UniformPair.Poly (fun u => slotNodes u u) := by
    unfold slotNodes
    pair_poly
  have hSign : UniformPair.Poly signBudget :=
    ((((hM.add hK).add (UniformPair.Poly.const 1)).mul hW).add
      ((UniformPair.Poly.const 7).mul hK)).add
      (hK.mul ((UniformPair.Poly.const 40).mul
        (((hM.add hW).add (UniformPair.Poly.const 2)).pow 2)))
  exact (UniformPair.Poly.id.mul h).add (UniformPair.Poly.id.mul hSign)

def chargeFraction (M b K : ℕ) (e : RatExpr) :=
  let W := RatExpr.width M b K
  let A := e.compile K M W
  (2*M+K+1)*W + NatExpr.syntaxNodes A + sramWorstBitOps A

theorem fraction_le {M b K : ℕ} {mem : ℕ → ℕ} {q : RatPair} {e : RatExpr}
    (h : RatExpr.Valid mem M b K e q) :
    chargeFraction M b K e ≤ arithBudget M b K :=
  Nat.add_le_add (Nat.add_le_add_left h.resources.2.2 _) h.resources.2.1

def updateOps (n V b : ℕ) :=
  chargeFraction (bellCells n V) (bellBits b V) (bellSize n V) (tally n V) +
    chargeFraction (bellCells n V) (bellBits b V) (bellSize n V) (flag n V)

variable {n m V U child : ℕ}

noncomputable def coldOps (C : DetPauliSavedCircuit n m) (R q b w V U : ℕ) :=
  V * compareCost C R q b w + m * updateOps n V U

theorem coldOps_le (C : DetPauliSavedCircuit n m) (R q b w : ℕ)
    (p : Fin m → RatPair) (ys : Fin V → Fin n → Qubit × Qubit)
    (hn : n ≤ U) (hm : m ≤ U) (hV : 0 < V) (hv : V ≤ U)
    (hp : ∀ i, PulseFits U (p i)) (hc : compareCost C R q b w ≤ child) :
    coldOps C R q b w V U ≤ coldBudget U child ∧
    ∀ i, let mem := bellTape (C.P_pos i) (p i) ys
         let o := UniformKernel.update (C.P_pos i) (p i) ys
         UniformKernel.Exec (tally n V) mem (bellCells n V) (bellBits U V) (bellSize n V) o.1 ∧
         UniformKernel.Exec (flag n V) mem (bellCells n V) (bellBits U V) (bellSize n V)
           (RatPair.ofNat o.2.toNat) := by
  refine ⟨?_, fun i => bell_exec _ _ _ hV (hp i)⟩
  unfold coldOps coldBudget
  refine Nat.add_le_add (Nat.mul_le_mul hv hc) ?_
  by_cases hm0 : m = 0
  · simp [hm0]
  let i : Fin m := ⟨0,by omega⟩
  have h := bellValid (C.P_pos i) (p i) ys hV U
  have hh : arithBudget (bellCells n V) (bellBits U V) (bellSize n V) ≤ bellBudget U := by
    apply arithBudget_mono
    · unfold bellCells; gcongr
    · unfold bellBits; gcongr
    · unfold bellSize rowTallySize; gcongr
  rw [two_mul]
  exact Nat.mul_le_mul hm (Nat.add_le_add ((fraction_le h.1).trans hh) ((fraction_le h.2).trans hh))

def signOps (m V L E q : ℕ) :=
  let p := slotMachine m V L E q
  (slotCells m V L + slotNodes V L + 1)*slotWidth m V L E +
    NatExpr.syntaxNodes p + sramWorstBitOps p

lemma signOps_le {L E : ℕ} (hm : m ≤ U) (hv : V ≤ U) (hL : L ≤ U)
    (he : E ≤ U) (q : ℕ) : signOps m V L (4*E) q ≤ signBudget U := by
  obtain ⟨_,hc,hb⟩ := slotMachine_cost m V L (4*E) q
  dsimp only [signOps,signBudget]
  refine Nat.add_le_add (Nat.add_le_add ?_ (hc.trans ?_)) (hb.trans ?_) <;>
    dsimp only [slotWidth,slotCells,slotNodes] <;> gcongr

noncomputable def finalOps (C : DetPauliSavedCircuit n m) (R q b w V E : ℕ) :=
  V * readoutCost C R q b w + ∑ i : Fin m, signOps m V C.L (4*E) i.val

theorem finalOps_le {E : ℕ} (C : DetPauliSavedCircuit n m) (R q b w : ℕ)
    (P : Fin m → PauliString n) (p : Fin m → RatPair) (ys : Fin E → Fin n → Qubit × Qubit)
    (reads : Fin V → Fin C.L → SlotOutcome m C.k)
    (hm : m ≤ U) (hL : C.L ≤ U) (hv : V ≤ U) (hE : 0 < E) (he : E ≤ U)
    (hc : readoutCost C R q b w ≤ child) :
    finalOps C R q b w V E ≤ finalBudget U child ∧
    ∀ i, runSign (UniformKernel.update (P i) (p i) ys).1 reads i =
      runSignAt (bellTallyRat hE (P i) ys) reads i (4*E) := by
  constructor
  · refine Nat.add_le_add (Nat.mul_le_mul hv hc) ?_
    have h := Finset.sum_le_sum (s:=Finset.univ) fun i : Fin m => fun _ =>
      signOps_le hm hv hL he i.val
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
    exact h.trans (Nat.mul_le_mul_right _ hm)
  · intro i
    rw [UniformKernel.update_eq _ _ _ hE]
    exact runSign_bell _ _ hE _ _

end WUP.PauliTomography.UniformRetry
