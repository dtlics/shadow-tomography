import WUP.ADAPTGradients.PaperClaimsClosure
import WUP.Foundations.StructuralResetCoins
import WUP.Foundations.StructuralResetTrees
import WUP.Foundations.StructuralResetLift
import WUP.FermionicPool.Table3CliffordCore

/-! Ancilla-free prepending of independent term shifts to a one- or two-copy
    measurement. The original measurement may use recycled scratch qubits. -/
namespace WUP.ADAPTGradients.Trial
noncomputable section
open BigOperators Matrix WUP.Foundations WUP.PauliTomography WUP.FermionicPool
open scoped ComplexOrder Kronecker RealInnerProductSpace Matrix.Norms.L2Operator

set_option maxHeartbeats 1000000

variable {n k G Q D T c : ℕ} {Y : Type} [Fintype Y]
    {e : (Fin k → QubitVec n) ≃ QubitVec (k*n)}
    {P : Y → Matrix (Fin k → QubitVec n) (Fin k → QubitVec n) ℂ}

def Wires {w : ℕ} (u : (Fin k → QubitVec n) ≃ QubitVec w) :=
  ∃ σ : Fin k × Fin n ≃ Fin w, ∀ x i j, u x (σ (i,j)) = x i j

lemma wordBefore (hp : ResetEffects e P G Q D) (he : Wires e)
    {w : ℕ} (u : (Fin k → QubitVec n) ≃ QubitVec w) (hu : Wires u)
    (hw : w ≤ Q) (L : List (CliffordTGate w))
    (U : Matrix (Fin k → QubitVec n) (Fin k → QubitVec n) ℂ)
    (hU : ∀ x y, evalCliffordTWord L (u x) (u y) = U x y) :
    ResetEffects e (fun y => Uᴴ * P y * U) (L.length + G) Q D := by
  let pack : (Fin k → QubitVec n) × QubitVec 0 ≃ QubitVec w :=
    { toFun := fun p => u p.1
      invFun := fun z => (u.symm z, 0)
      left_inv := fun p => Prod.ext (u.symm_apply_apply _) (Subsingleton.elim _ _)
      right_inv := fun z => u.apply_symm_apply z }
  obtain ⟨σ,hσ⟩ := he
  obtain ⟨τ,hτ⟩ := hu
  have hl : ResetLayout e (Equiv.refl _) pack := by
    let π := σ.symm.trans τ
    let s : Fin (k*n) ⊕ Fin 0 ≃ Fin w :=
      { toFun := Sum.elim π Fin.elim0
        invFun := fun i => .inl (π.symm i)
        left_inv := fun i => by
          cases i with
          | inl i => exact congrArg Sum.inl (π.symm_apply_apply i)
          | inr i => exact i.elim0
        right_inv := fun i => π.apply_symm_apply i }
    refine ⟨s, ?_, fun _ _ i => i.elim0⟩
    intro x z i
    obtain ⟨⟨a,b⟩,rfl⟩ := σ.surjective i
    change u x (τ (σ.symm (σ (a,b)))) = _
    rw [Equiv.symm_apply_apply, hτ, hσ]
  refine (ResetEffects.pullback (P := fun y => Uᴴ * P y * U) pack pack (Equiv.refl _) (Equiv.refl _)
    rfl hl hl L (fun _ => P) (fun _ => hp) ?_).mono le_rfl (max_le hw le_rfl) (by omega)
  intro y
  have h : resetKraus pack pack L (0 : QubitVec 0) = U := by
    ext x z
    exact hU x z
  rw [Fintype.sum_unique]
  change _ = (resetKraus pack pack L (0 : QubitVec 0))ᴴ * _ * resetKraus pack pack L (0 : QubitVec 0)
  rw [h]

lemma tensorBefore (hp : ResetEffects e P G Q D) (he : Wires e)
    (hk : k ≤ 2) (hQ : k*n ≤ Q) (words : Fin T → List (CliffordTGate n))
    (hw : ∀ i, (words i).length ≤ 8*n+2) (f : Fin k → Fin T) :
    let U := isoTensorMat (fun i => evalCliffordTWord (words i)) f
    ResetEffects e (fun y => Uᴴ * P y * U) (k*(8*n+2) + G) Q D := by
  interval_cases k
  · intro U
    have hU : U = 1 := by
      ext x y
      have hxy : x = y := Subsingleton.elim _ _
      simp [U, isoTensorMat, Matrix.one_apply, hxy]
    simp only [hU, Matrix.conjTranspose_one, one_mul, mul_one, zero_mul, zero_add]
    exact hp
  · intro U
    have h1 : Wires (fin1Equiv (QubitVec n)) := by
      let s : Fin 1 × Fin n ≃ Fin n :=
        { toFun := Prod.snd
          invFun := fun i => (0,i)
          left_inv := fun p => Prod.ext (Subsingleton.elim _ _) rfl
          right_inv := fun _ => rfl }
      refine ⟨s, fun x i j => ?_⟩
      fin_cases i
      rfl
    rw [one_mul] at hQ
    refine (wordBefore hp he _ h1 hQ (words (f 0)) U ?_).mono
      (by rw [one_mul]; exact Nat.add_le_add_right (hw _) _) le_rfl le_rfl
    intro x y
    simp [U, isoTensorMat, fin1Equiv]
  · intro U
    let u := (fin2Equiv (QubitVec n)).trans (splitTwoCopiesEquiv n).symm
    have hu : Wires u := by
      apply batchFlat_wires
      intro v i j
      fin_cases i
      · apply congrArg v
        apply Fin.ext
        change j.val = 0 * n + j.val
        simp
      · apply congrArg v
        apply Fin.ext
        change n + j.val = 1 * n + j.val
        simp
    refine (wordBefore hp he u hu hQ
      (leftCliffordTWord (words (f 0)) ++ rightCliffordTWord (words (f 1))) U ?_).mono
      ?_ le_rfl le_rfl
    · intro x y
      rw [tensorCliffordTWord_apply]
      simp [u, U, isoTensorMat, Fin.prod_univ_two, fin2Equiv]
    · rw [List.length_append, leftCliffordTWord, rightCliffordTWord,
        WUP.FermionicPool.embedCliffordTWord_length, WUP.FermionicPool.embedCliffordTWord_length]
      have := hw (f 0)
      have h := hw (f 1)
      omega

lemma independentCoins {A : Type} [Fintype A] [DecidableEq A] (p : ProbDistribution A)
    (hf : ∃ f : BitWord c → A, probMap f (ramUnifBitWordDist c) = p) (k : ℕ) :
    ∃ g : BitWord (k*c) → (Fin k → A), probMap g (ramUnifBitWordDist (k*c)) =
      probProdPi (fun _ : Fin k => p) := by
  obtain ⟨f,rfl⟩ := hf
  let E : BitWord (k*c) ≃ (Fin k → BitWord c) :=
    Fintype.equivOfCardEq (by simp [BitWord, pow_mul, mul_comm])
  refine ⟨fun cs i => f (E cs i), ?_⟩
  rw [pair_probProdPi_map (fun _ : Fin k => f) (fun _ => ramUnifBitWordDist c)]
  ext y
  rw [probMap_apply, probMap_apply, Finset.sum_filter, Finset.sum_filter, ← Equiv.sum_comp E]
  refine Finset.sum_congr rfl fun cs _ => ?_
  split_ifs
  · rw [probProdPi_apply]
    change (1:ℝ) / 2 ^ (k*c) = ∏ _i : Fin k, (1:ℝ) / 2 ^ c
    simp [pow_mul, mul_comm]
  · rfl


theorem pullbackCert {M : POVM Y (Fin k → QubitVec n)}
    (hp : ResetCert e M G Q D) (he : Wires e) (hk : k ≤ 2) (hQ : k*n ≤ Q)
    (words : Fin T → List (CliffordTGate n)) (hw : ∀ i, (words i).length ≤ 8*n+2)
    (p : ProbDistribution (Fin T))
    (hf : ∃ f : BitWord c → Fin T, probMap f (ramUnifBitWordDist c) = p)
    (hK : ∀ i, (evalCliffordTWord (words i))ᴴ * evalCliffordTWord (words i) = 1) :
    ResetCert e (pullbackPOVM p (fun i => evalCliffordTWord (words i)) hK M)
      (k*(8*n+2) + G) Q (k*c + D) := by
  let K := fun i => evalCliffordTWord (words i)
  let H := fun (f : Fin k → Fin T) (y : Y) =>
    (isoTensorMat K f)ᴴ * (M.mats y).mat * isoTensorMat K f
  let μ := probProdPi (fun _ : Fin k => p)
  have h := ResetEffects.convex μ (independentCoins p hf k) H
    (fun f => tensorBefore hp he hk hQ words hw f)
  have heq : (fun y => ((pullbackPOVM p K hK M).mats y).mat) =
      fun y => ∑ f, (μ f : ℝ) • H f y := by
    funext y
    change pullbackPOVMMat p K (M.mats y).mat = _
    unfold pullbackPOVMMat
    refine Finset.sum_congr rfl fun f _ => ?_
    ext i j
    simp [Complex.real_smul, H, μ]
  unfold ResetCert
  rw [heq]
  exact h

end
end WUP.ADAPTGradients.Trial
