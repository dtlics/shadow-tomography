import WUP.GeneralTomography.StructuralRetainedLayout
import WUP.GeneralTomography.StructuralRetainedCost
import WUP.Foundations.StructuralResetModel

open WUP.Foundations WUP.WeakMeasurement WUP.BlockEncoding
open scoped BigOperators Matrix Kronecker
namespace WUP.GeneralTomography
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

variable {X X' Y W A : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']
  [Fintype Y] [Fintype W] [DecidableEq W] [Zero W] [Fintype A] [DecidableEq A]
  {M P N d m a k G Q Dops : ℕ}

private lemma retained_basis (U : Matrix (X × A) (X × A) ℂ)
    (hU : U ∈ Matrix.unitaryGroup _ ℂ) (ψ : Ket A) (b : A)
    (hb : ∀ z, ψ.vec z = if z = b then 1 else 0)
    (Λ : POVM Y (X × A)) (y : Y) (x z : X) :
    ((ancillaUnitaryPullbackPOVM U hU ψ Λ).mats y).mat x z =
      (Uᴴ * (Λ.mats y).mat * U) (x,b) (z,b) := by
  let K : Matrix (X × A) X ℂ := Matrix.of fun p t => if p.1 = t then ψ.vec p.2 else 0
  change ((U * K)ᴴ * (Λ.mats y).mat * (U * K)) x z = _
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc Kᴴ Uᴴ, ← Matrix.mul_assoc, Matrix.mul_assoc Kᴴ]
  generalize Uᴴ * (Λ.mats y).mat * U = L
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, K, hb, Fintype.sum_prod_type,
    ite_mul, apply_ite]

private def retiredOrder (X W A : Type) :
    ((W × A) × (X × A)) ≃ (X × (A × A)) × W where
  toFun p := ((p.2.1,p.1.2,p.2.2),p.1.1)
  invFun p := ((p.2,p.1.2.1),p.1.1,p.1.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

private lemma retained_step_matrix (V : Matrix (W × (X × (BankBits M P × BankBits M P)))
    (W × (X × (BankBits M P × BankBits M P))) ℂ) (hV : V ∈ Matrix.unitaryGroup _ ℂ)
    (Λ : POVM Y (X × BankBits M P)) (y : Y) :
    ((cleanTwoBankStepPOVM (zeroBankKet M P) V hV Λ).mats y).mat =
      ∑ o : W × BankBits M P,
        let K : Matrix (X × BankBits M P) (X × BankBits M P) ℂ :=
          Matrix.of fun x z => V (o.1,x.1,o.2,x.2) (0,z.1,z.2,zeroBankVec M P)
        Kᴴ * (Λ.mats y).mat * K := by
  ext x z
  unfold cleanTwoBankStepPOVM appendActivePullbackPOVM
  rw [retained_basis _ _ _ (zeroBankVec M P) (fun _ => rfl), Matrix.conjTranspose_one,
    Matrix.one_mul, Matrix.mul_one]
  change ((cleanSimPOVM V hV (liftPOVMRetiring Λ)).mats y).mat
    (x.1,x.2,zeroBankVec M P) (z.1,z.2,zeroBankVec M P) = _
  unfold cleanSimPOVM
  rw [retained_basis _ _ _ (0 : W) (fun w => by simp [Ket.basis, eq_comm])]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Matrix.sum_apply, Finset.sum_mul]
  let e := retiredOrder X W (BankBits M P)
  rw [← Equiv.sum_comp e]
  simp only [Fintype.sum_prod_type (α₁ := W × BankBits M P) (α₂ := X × BankBits M P)]
  refine Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun t _ => ?_
  rw [← Equiv.sum_comp e]
  simp only [Fintype.sum_prod_type (α₁ := W × BankBits M P) (α₂ := X × BankBits M P)]
  rw [Finset.sum_eq_single o]
  · refine Finset.sum_congr rfl fun u _ => ?_
    simp [e, retiredOrder, pullbackPOVM_equiv, liftPOVMLeft, liftPOVMRetiring,
      Matrix.kroneckerMap_apply, Matrix.one_apply]
  · intro p _ hp
    refine Finset.sum_eq_zero fun u _ => ?_
    have hn : p.1 ≠ o.1 ∨ p.2 ≠ o.2 := by
      by_contra! h
      exact hp (Prod.ext h.1 h.2)
    rcases hn with hn | hn <;>
      simp [e, retiredOrder, pullbackPOVM_equiv, liftPOVMLeft, liftPOVMRetiring,
        Matrix.kroneckerMap_apply, Matrix.one_apply, hn]
  · simp

private def withBank {R : Type} {s : ℕ} (e : R ≃ QubitVec s) (M P : ℕ) :
    R × BankBits M P ≃ QubitVec (s + (M + P)) :=
  (Equiv.prodCongr e (retainedBankEquiv M P)).trans (splitAddEquiv s _)

private def orderFactors (X W A : Type) (flip : Bool) :
    ((X × A) × (W × A)) ≃ W × (X × (A × A)) where
  toFun p := (p.2.1,p.1.1,if flip then (p.2.2,p.1.2) else (p.1.2,p.2.2))
  invFun p := if flip then ((p.2.1,p.2.2.2),p.1,p.2.2.1)
              else ((p.2.1,p.2.2.1),p.1,p.2.2.2)
  left_inv _ := by cases flip <;> rfl
  right_inv _ := by cases flip <;> rfl

private def orderWires (X W A : Type) (flip : Bool) :
    ((X ⊕ A) ⊕ (W ⊕ A)) ≃ W ⊕ (X ⊕ (A ⊕ A)) where
  toFun
    | .inl (.inl i) => .inr (.inl i)
    | .inl (.inr i) => .inr (.inr (if flip then .inr i else .inl i))
    | .inr (.inl i) => .inl i
    | .inr (.inr i) => .inr (.inr (if flip then .inl i else .inr i))
  invFun
    | .inl i => .inr (.inl i)
    | .inr (.inl i) => .inl (.inl i)
    | .inr (.inr (.inl i)) => if flip then .inr (.inr i) else .inl (.inr i)
    | .inr (.inr (.inr i)) => if flip then .inl (.inr i) else .inr (.inr i)
  left_inv i := by rcases i with ((i|i)|(i|i)) <;> cases flip <;> rfl
  right_inv i := by rcases i with (i|i|i|i) <;> cases flip <;> rfl

private lemma split_inl {u v : ℕ} (p : QubitVec u × QubitVec v) (i : Fin u) :
    splitAddEquiv u v p (finSumFinEquiv (.inl i)) = p.1 i := by
  change splitAddEquiv u v p (Fin.castAdd v i) = _
  simp [splitAddEquiv, i.isLt]

private lemma split_inr {u v : ℕ} (p : QubitVec u × QubitVec v) (i : Fin v) :
    splitAddEquiv u v p (finSumFinEquiv (.inr i)) = p.2 i := by
  change splitAddEquiv u v p (Fin.natAdd u i) = _
  simp [splitAddEquiv]

private def pulsePack (e : X ≃ QubitVec d) (M P m a : ℕ) (flip : Bool) :=
  (orderFactors X (QubitVec (h7AncCount m a)) (BankBits M P) flip).trans
    (retainedSimEquiv (retainedDataEquiv e M P) m a)

omit [Fintype X] [DecidableEq X] in
private lemma pulseLayout (e : X ≃ QubitVec d) (M P m a : ℕ) (flip : Bool) :
    ResetLayout (withBank e M P) (withBank (Equiv.refl _) M P) (pulsePack e M P m a flip) := by
  let s := h7AncCount m a
  let b := M + P
  let σ := ((Equiv.sumCongr (finSumFinEquiv (m := d) (n := b)).symm
    (finSumFinEquiv (m := s) (n := b)).symm).trans
    (orderWires (Fin d) (Fin s) (Fin b) flip)).trans
    ((Equiv.sumCongr (Equiv.refl (Fin s))
      ((Equiv.sumCongr (Equiv.refl (Fin d))
        (finSumFinEquiv (m := b) (n := b))).trans finSumFinEquiv)).trans
      (h7FullWireEquiv m a (d + (b+b))))
  refine ⟨σ, ?_, ?_⟩
  all_goals
    intro x z i
    obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective i
    cases j <;> cases flip <;>
      simp only [pulsePack, withBank, σ, s, b, Equiv.trans_apply, Equiv.sumCongr_apply,
        Sum.map_inl, Sum.map_inr, Equiv.symm_apply_apply, orderWires, orderFactors,
        Equiv.coe_fn_mk, retainedSimEquiv, retainedDataEquiv, Equiv.prodCongr_apply, Prod.map,
        Equiv.refl_apply, h7FullVecEquiv, Bool.false_eq_true, ↓reduceIte, split_inl, split_inr]

private lemma pulseCert (e : X ≃ QubitVec d)
    (words : Fin k → List (CliffordTGate (h7Total m a (d + ((M+P)+(M+P))))))
    (phase : Fin k → ℝ) (j : Fin k)
    (Λ : POVM Y (X × BankBits M P))
    (h : ResetCert (withBank e M P) Λ G Q Dops) :
    ResetCert (withBank e M P)
      (cleanTwoBankStepPOVM (zeroBankKet M P)
        (retainedSimEval (retainedDataEquiv e M P) words phase j)
        (retainedSimEval_unitary _ _ _ _) Λ)
      ((words j).length + G) (max (h7Total m a (d + ((M+P)+(M+P)))) Q)
      ((h7AncCount m a + (M+P)) + Dops) := by
  let _ : Zero (BankBits M P) := ⟨zeroBankVec M P⟩
  let anc := withBank (Equiv.refl (QubitVec (h7AncCount m a))) M P
  have hz : anc 0 = 0 := by
    funext i
    obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
    cases i <;> simp only [anc, withBank, Equiv.trans_apply, split_inl, split_inr] <;> rfl
  refine ResetEffects.pullback (pulsePack e M P m a false) (pulsePack e M P m a true)
    anc anc hz (pulseLayout _ _ _ _ _ _) (pulseLayout _ _ _ _ _ _)
    (words j) (fun _ y => (Λ.mats y).mat) (fun _ => h) ?_
  intro y
  rw [retained_step_matrix]
  refine Finset.sum_congr rfl fun o _ => ?_
  let K := resetKraus (pulsePack e M P m a false) (pulsePack e M P m a true) (words j) o
  let c := Complex.exp (Complex.I * (phase j : ℂ))
  change (c • K)ᴴ * (Λ.mats y).mat * (c • K) = Kᴴ * (Λ.mats y).mat * K
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hc : star c * c = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.norm_exp_I_mul_ofReal, one_pow, Complex.ofReal_one]
  rw [hc, one_smul]

private lemma seqCert (e : X ≃ QubitVec d)
    (words : Fin k → List (CliffordTGate (h7Total m a (d + ((M+P)+(M+P))))))
    (phase : Fin k → ℝ) (hg : ∀ j, (words j).length ≤ G)
    (Λ : POVM Y (X × BankBits M P))
    (h : ResetCert (withBank e M P) Λ Q (h7Total m a (d + ((M+P)+(M+P)))) Dops) :
    ResetCert (withBank e M P)
      (cleanTwoBankSeqPOVM (zeroBankKet M P) k
        (retainedSimEval (retainedDataEquiv e M P) words phase)
        (retainedSimEval_unitary _ _ _) Λ)
      (k * G + Q) (h7Total m a (d + ((M+P)+(M+P)))) (k * (h7AncCount m a + (M+P)) + Dops) := by
  induction k generalizing Λ Q Dops with
  | zero => simpa [cleanTwoBankSeqPOVM] using h
  | succ k ih =>
    have hlast := pulseCert e words phase (Fin.last k) Λ h
    rw [max_self] at hlast
    have hprev := ih (fun i => words i.castSucc) (fun i => phase i.castSucc)
      (fun i => hg i.castSucc) _ hlast
    rw [cleanTwoBankSeqPOVM]
    refine ResetEffects.mono hprev ?_ le_rfl ?_
    · rw [Nat.succ_mul]; have := hg (Fin.last k); omega
    · rw [Nat.succ_mul]; omega

def retainedDecode (M P N : ℕ) (b : BankBits M P) : Fin M → Fin (N + 1) :=
  fun i => if h : isValidRunCode M P N b ∧ runReadoutCount M P b i ≤ N then
    ⟨runReadoutCount M P b i, Nat.lt_succ_of_le h.2⟩ else 0

private lemma readCert (e : X ≃ QubitVec d) (M P N : ℕ) :
    ResetCert (withBank e M P) (compBankReadoutPOVM M P N) 0 (d+(M+P)) (d+(M+P)) := by
  refine ResetEffects.readout _ _ (fun p => retainedDecode M P N p.2) ?_
  rintro y ⟨x,b⟩ ⟨z,t⟩
  change ((1 : Matrix X X ℂ) ⊗ₖ compBankReadoutProj (P := P) y) (x,b) (z,t) = _
  by_cases hx : x = z <;> by_cases hb : b = t <;>
    simp [Matrix.kroneckerMap_apply, hx, hb, compBankReadoutProj]
  rfl

private def dropUnit (R : Type) : R × Unit ≃ R where
  toFun p := p.1
  invFun p := (p,())
  left_inv _ := rfl
  right_inv _ := rfl

private def noWires : Unit ≃ QubitVec 0 where
  toFun _ := 0
  invFun _ := ()
  left_inv _ := rfl
  right_inv _ := Subsingleton.elim _ _

private lemma initCert (f : X' ≃ X) (e : X' ≃ QubitVec d) (Λ : POVM Y (X × BankBits M P))
    (h : ResetCert (withBank (f.symm.trans e) M P) Λ G Q Dops) (hq : d + (M+P) ≤ Q) :
    ResetCert e (pullbackPOVM_equiv f
      (ancillaUnitaryPullbackPOVM 1 (one_mem _) (zeroBankKet M P) Λ)) G Q Dops := by
  let _ : Zero (BankBits M P) := ⟨zeroBankVec M P⟩
  let input := withBank e M P
  let live := withBank (f.symm.trans e) M P
  let output := (dropUnit _).trans live
  have hi : ResetLayout e (retainedBankEquiv M P) input :=
    ⟨finSumFinEquiv, fun x z i => split_inl _ _, fun x z i => split_inr _ _⟩
  have ho : ResetLayout live noWires output := by
    refine ⟨finSumFinEquiv, ?_, fun _ _ i => Fin.elim0 i⟩
    intro x z i
    have he : finSumFinEquiv (Sum.inl i : Fin (d + (M+P)) ⊕ Fin 0) = i := Fin.ext rfl
    rw [he]
    rfl
  have hid : ∀ (p : X × BankBits M P) (x : X'),
      resetKraus input output [] () p x = if p = (f x,zeroBankVec M P) then 1 else 0 := by
    intro p x
    have he : input (x,0) = live (f x,zeroBankVec M P) := by
      simp only [input, live, withBank, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map,
        Equiv.symm_apply_apply]
      rfl
    change (1 : Matrix (QubitVec (d+(M+P))) _ ℂ) (live p) (input (x,0)) = _
    simp only [he, Matrix.one_apply, live.injective.eq_iff]
  refine ResetEffects.mono (ResetEffects.pullback input output (retainedBankEquiv M P)
    noWires rfl hi ho [] (fun _ y => (Λ.mats y).mat) (fun _ => h) ?_)
    (by simp) (max_le hq le_rfl) (by simp)
  intro y
  ext x z
  change ((ancillaUnitaryPullbackPOVM 1 (one_mem _) (zeroBankKet M P) Λ).mats y).mat
    (f x) (f z) = _
  rw [retained_basis _ _ _ (zeroBankVec M P) (fun _ => rfl), Matrix.conjTranspose_one,
    Matrix.one_mul, Matrix.mul_one]
  simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, hid,
    ite_mul, apply_ite]

/-- A retained stage uses one word at a time, reusing the workspace and the retiring
bank. The readout depth includes every discarded bit and the final live register. -/
theorem retainedMeasure_cert (M P N : ℕ) (f : X' ≃ X) (e : X' ≃ QubitVec d)
    (words : Fin k → List (CliffordTGate (h7Total m a (d + ((M+P)+(M+P))))))
    (phase : Fin k → ℝ) (hg : ∀ j, (words j).length ≤ G) :
    ResetCert e (pullbackPOVM_equiv f
      (ancillaUnitaryPullbackPOVM 1 (one_mem _) (zeroBankKet M P)
        (cleanTwoBankSeqPOVM (zeroBankKet M P) k
          (retainedSimEval (retainedDataEquiv (f.symm.trans e) M P) words phase)
          (retainedSimEval_unitary _ _ _)
          (compBankReadoutPOVM M P N))))
      (k * G) (h7Total m a (d + ((M+P)+(M+P))))
      (k * (h7AncCount m a + (M+P)) + (d + (M+P))) := by
  have hq : d + (M+P) ≤ h7Total m a (d + ((M+P)+(M+P))) := by
    rw [h7Total_eq]; omega
  have hr := ResetEffects.mono (readCert (f.symm.trans e) M P N) le_rfl hq le_rfl
  have hs := seqCert (f.symm.trans e) words phase hg (compBankReadoutPOVM M P N) hr
  exact initCert f e _ hs hq

end
end WUP.GeneralTomography
