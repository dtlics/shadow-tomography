import WUP.ADAPTGradients.StructuralTrialPullback
import WUP.Foundations.StructuralResetSemantics

/-! Realization of the randomized unflagged shift on a whole adaptive tree. -/
namespace WUP.ADAPTGradients.Trial
noncomputable section
open BigOperators Matrix WUP.Foundations WUP.PauliTomography
open scoped ComplexOrder Kronecker RealInnerProductSpace Matrix.Norms.L2Operator

set_option maxHeartbeats 1200000
variable {n B k a T c : ℕ}

def flat (k n : ℕ) : (Fin k → QubitVec n) ≃ QubitVec (k*n) where
  toFun x := batchAncEquiv k n 0 (x,0)
  invFun y := ((batchAncEquiv k n 0).symm y).1
  left_inv x := congrArg Prod.fst ((batchAncEquiv k n 0).symm_apply_apply (x,0))
  right_inv y := by
    let e := batchAncEquiv k n 0
    exact (congrArg e (show ((e.symm y).1, (0 : QubitVec 0)) = e.symm y from
      Prod.ext rfl (Subsingleton.elim _ _))).trans (e.apply_symm_apply y)

lemma flat_wires (k n : ℕ) : Wires (flat k n) := batchFlat_wires _ (fun _ _ _ => rfl)

lemma flat_layout (k n a : ℕ) :
    ResetLayout (flat k n) (Equiv.refl _) (batchAncEquiv k n a) := by
  refine ⟨finSumFinEquiv, ?_, ?_⟩
  · intro x z i
    simp only [flat, Equiv.coe_fn_mk, batchAncEquiv]
    simp [i.isLt]
  · intro x z i
    change batchAncEquiv k n a (x,z) ⟨k*n+i.val, by omega⟩ = z i
    simp [batchAncEquiv]

lemma staticCert (s : RealizedQuantumStep n B) :
    ResetCert (flat s.k n) s.stepPOVM s.stepGateCount s.stepLiveQubits s.stepLiveQubits := by
  let w := s.k * n + s.q_anc
  let pack : QubitVec w × QubitVec 0 ≃ QubitVec w :=
    { toFun := Prod.fst
      invFun := fun x => (x,0)
      left_inv := fun x => Prod.ext rfl (Subsingleton.elim _ _)
      right_inv := fun _ => rfl }
  have lay : ResetLayout (Equiv.refl _) (Equiv.refl _) pack := by
    let σ : Fin w ⊕ Fin 0 ≃ Fin w :=
      { toFun := Sum.elim id Fin.elim0
        invFun := Sum.inl
        left_inv := fun t => by cases t with
          | inl i => rfl
          | inr i => exact i.elim0
        right_inv := fun _ => rfl }
    exact ⟨σ,fun _ _ _ => rfl,fun _ _ i => i.elim0⟩
  let E := fun y => ((stdBasisPOVM (QubitVec w)).mats y).mat
  have readout : ResetEffects (Equiv.refl _) E 0 w w := by
    refine .readout _ _ id ?_
    intro y x z
    change (MState.pure (stdBasisKet (QubitVec w) y)).m x z = _
    simp only [MState.pure_apply, stdBasisKet_apply, id_eq]
    split_ifs <;> simp_all; grind
  unfold ResetCert
  refine (ResetEffects.pullback (batchAncEquiv s.k n s.q_anc) pack (Equiv.refl _) (Equiv.refl _)
    rfl (flat_layout _ _ _) lay s.circuit (fun _ => E) (fun _ => readout) ?_).mono
      (by exact le_rfl) (max_le le_rfl le_rfl) (by exact Nat.zero_add w |>.le)
  intro y
  have hK : resetKraus (batchAncEquiv s.k n s.q_anc) pack s.circuit (0 : QubitVec 0) =
      evalCliffordTWord s.circuit * batchAncEmbed s.k n s.q_anc := by
    ext x z
    rw [Matrix.mul_apply, ← Equiv.sum_comp (batchAncEquiv s.k n s.q_anc)]
    simp [batchAncEmbed, resetKraus, pack]
    rfl
  rw [Fintype.sum_unique]
  change _ = (resetKraus _ pack s.circuit (0 : QubitVec 0))ᴴ * E y *
    resetKraus _ pack s.circuit (0 : QubitVec 0)
  rw [hK]
  rfl

def staticAsReset (s : RealizedQuantumStep n B) : RealizedResetStep n B where
  k := s.k
  hk := s.hk
  stepBits := s.stepLiveQubits
  stepPOVM := s.stepPOVM
  stepGateCount := s.stepGateCount
  stepLiveQubits := s.stepLiveQubits
  stepBitOps := s.stepLiveQubits
  layout := flat s.k n
  wires := flat_wires _ _
  cert := staticCert s

section Pullback

variable (words : Fin T → List (CliffordTGate n)) (hw : ∀ i, (words i).length ≤ 8*n+2)
    (p : ProbDistribution (Fin T))
    (hf : ∃ f : BitWord c → Fin T, probMap f (ramUnifBitWordDist c) = p)

lemma unitary (i : Fin T) : (evalCliffordTWord (words i))ᴴ * evalCliffordTWord (words i) = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using
    (Matrix.mem_unitaryGroup_iff').mp (evalCliffordTWord_mem_unitary (words i))

def shiftStep (s : RealizedResetStep n 2) : RealizedResetStep n 2 where
  k := s.k
  hk := s.hk
  stepBits := s.stepBits
  stepPOVM := pullbackPOVM p (fun i => evalCliffordTWord (words i)) (unitary words) s.stepPOVM
  stepGateCount := s.k*(8*n+2) + s.stepGateCount
  stepLiveQubits := s.stepLiveQubits
  stepBitOps := s.k*c + s.stepBitOps
  layout := s.layout
  wires := s.wires
  cert := pullbackCert s.cert s.wires s.hk s.stepLiveQubits_ge_data words hw p hf (unitary words)

variable {Out : Type}

def shiftTree : ResetFreshTree n 2 Out → ResetFreshTree n 2 Out
  | .halt x => .halt x
  | .coin q next => .coin q (fun y => shiftTree (next y))
  | .measure s next => .reset (shiftStep words hw p hf (staticAsReset s)) (fun y => shiftTree (next y))
  | .reset s next => .reset (shiftStep words hw p hf s) (fun y => shiftTree (next y))

lemma shiftTree_expect (t : ResetFreshTree n 2 Out) (ρ : MState (QubitVec n)) (g : Out → ℝ) :
    (shiftTree words hw p hf t).expect ρ g =
      t.expect (isoMixtureState p (fun i => evalCliffordTWord (words i)) (unitary words) ρ) g := by
  induction t with
  | halt x => rfl
  | coin q next ih => simp only [shiftTree, ResetFreshTree.expect, ih]
  | reset s next ih => simp only [shiftTree, ResetFreshTree.expect, shiftStep, pullbackPOVM_measure, ih]
  | measure s next ih =>
    simp only [shiftTree, ResetFreshTree.expect, shiftStep, staticAsReset, ih]
    exact congrArg (fun μ => probExpect μ (fun y => (next y).expect
      (isoMixtureState p (fun i => evalCliffordTWord (words i)) (unitary words) ρ) g))
      (pullbackPOVM_measure p _ (unitary words) s.stepPOVM ρ)

lemma shiftTree_bounds (t : ResetFreshTree n 2 Out) {C G Q D : ℕ} (ht : t.Bounds C G Q D) :
    (shiftTree words hw p hf t).Bounds C (C*(8*n+2)+G) Q (C*c + 2*D) := by
  induction t generalizing C G D with
  | halt x => trivial
  | coin q next ih =>
    obtain ⟨hd,hn⟩ := ht
    rw [shiftTree, ResetFreshTree.Bounds]
    exact ⟨by omega, fun y => (ih y (hn y)).mono le_rfl le_rfl le_rfl (by omega)⟩
  | reset s next ih =>
    obtain ⟨hc,hg,hq,hd,hn⟩ := ht
    simp only [shiftTree, ResetFreshTree.Bounds, shiftStep]
    have h1 := Nat.mul_le_mul_right (8*n+2) hc
    have h2 := Nat.mul_le_mul_right c hc
    refine ⟨hc,by omega,hq,by omega,fun y => ?_⟩
    exact (ih y (hn y)).mono le_rfl (by rw [Nat.sub_mul]; omega) le_rfl (by rw [Nat.sub_mul]; omega)
  | measure s next ih =>
    obtain ⟨hc,hg,hq,hd,hn⟩ := ht
    simp only [shiftTree, ResetFreshTree.Bounds, shiftStep, staticAsReset]
    have h1 := Nat.mul_le_mul_right (8*n+2) hc
    have h2 := Nat.mul_le_mul_right c hc
    refine ⟨hc,by omega,hq,by omega,fun y => ?_⟩
    exact (ih y (hn y)).mono le_rfl (by rw [Nat.sub_mul]; omega) le_rfl (by rw [Nat.sub_mul]; omega)

end Pullback
end
end WUP.ADAPTGradients.Trial
