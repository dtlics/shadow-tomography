import WUP.GeneralTomography.StructuralRetainedMean
import WUP.GeneralTomography.StructuralRetainedLayout
import WUP.GeneralTomography.StructuralRetainedLCU

noncomputable section
namespace WUP.GeneralTomography
open BigOperators Matrix WUP.Foundations WUP.WeakMeasurement WUP.BlockEncoding
open scoped Matrix.Norms.L2Operator Kronecker

private lemma retainedHalf {a G d : ℕ} {δ : ℝ}
    {A B : Matrix (QubitVec d) (QubitVec d) ℂ}
    (h : RetainedBE a G δ A) (k : RetainedBE a G δ B)
    (fsk : FiniteSynthSpec) (p : ℕ) (hp : 1 ≤ p) (ret : Bool) :
    RetainedBE ((1+a)+(1+a)+1) (retainedLCUCost fsk p G G) (retainedLCUErr p δ δ)
      ((2 : ℂ)⁻¹ • (A + if ret then B else 0)) := by
  cases ret
  · have hm := h.lcu h fsk p hp (3/4) (by norm_num) (by norm_num) 1 (-1) (by simp) (by simp)
    convert hm using 1
    ext x y
    simp
    ring
  · have hm := h.lcu k fsk p hp (1/2) (by norm_num) (by norm_num) 1 1 (by simp) (by simp)
    convert hm using 1
    ext x y
    simp
    ring

private lemma retainedIndexed_half {M q d a G : ℕ} {δ : ℝ} {X : Type}
    (e : X ≃ QubitVec d) (hq : M ≤ 2 ^ q)
    (A B : Fin M → Matrix X X ℂ)
    (h : RetainedBE a G δ (retainedIndexed q e hq A))
    (k : RetainedBE a G δ (retainedIndexed q e hq B))
    (fsk : FiniteSynthSpec) (p : ℕ) (hp : 1 ≤ p) (ret : Bool) :
    RetainedBE ((1+a)+(1+a)+1) (retainedLCUCost fsk p G G) (retainedLCUErr p δ δ)
      (retainedIndexed q e hq (fun i => (2 : ℂ)⁻¹ • (A i + if ret then B i else 0))) := by
  have hm := retainedHalf h k fsk p hp ret
  convert hm using 1
  ext x y
  obtain ⟨⟨i,s⟩,rfl⟩ := (splitAddEquiv q d).surjective x
  obtain ⟨⟨j,t⟩,rfl⟩ := (splitAddEquiv q d).surjective y
  cases ret <;> simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Matrix.smul_apply,
    Matrix.add_apply, retainedIndexed_apply] <;> split_ifs <;> simp [smul_eq_mul]

set_option maxHeartbeats 1600000 in
theorem retainedEncode {M P N B d q aA aD aZ GA GD GZ : ℕ}
    {X : Type} [Fintype X] [DecidableEq X]
    (fsk : FiniteSynthSpec) (p : ℕ) (hp : 1 ≤ p)
    (e : (Fin B → X) ≃ QubitVec d) (S : Fin M → HermitianMat X ℂ)
    (hq : M ≤ 2 ^ q) (hN : 0 < N) (ret : Bool)
    {β cA cD δA δD δZ : ℝ} (hβ : 0 < β) (ha : 0 < cA) (hd : 0 < cD)
    (hA : RetainedBE aA GA δA (retainedIndexed q e hq
      (fun i => (cA : ℂ) • (batchAvgA B S i).mat)))
    (hD : RetainedBE aD GD δD (retainedIndexed q e hq
      (fun i => (cD : ℂ) • (batchAvgD B S i).mat)))
    (hZ : RetainedBE aZ GZ δZ (retainedIndexed q (retainedBankEquiv M P) hq
      (fun i => ((2 * Real.sqrt (4096 * (N : ℝ)) : ℝ)⁻¹ : ℂ) • compZ M P N 4096 i)))
    (hY : RetainedBE aZ GZ δZ (retainedIndexed q (retainedBankEquiv M P) hq
      (fun i => ((2 * Real.sqrt (4096 * (N : ℝ)) : ℝ)⁻¹ : ℂ) • compY M P N 4096 i))) :
    RetainedBE (((1+(aA+((1+aZ)+(1+aZ)+1)))+(1+aD)+1)+q)
      (retainedLCUCost fsk p (GA + retainedLCUCost fsk p GZ GZ) GD + q + q)
      (retainedLCUErr p (δA + retainedLCUErr p δZ δZ) δD)
      (((((2^q : ℝ)*(4*β*Real.sqrt (4096 * (N : ℝ))/cA+β^2/cD))⁻¹ : ℝ) : ℂ) •
        reindexMat (retainedDataEquiv e M P).symm (twoBankPulseH B (P := P) (N := N) S ret β).mat) := by

  let eb := retainedBankEquiv M P
  let eb₂ := retainedPair eb eb
  let s := Real.sqrt (4096 * (N : ℝ))
  let u := 4 * β * s / cA
  let v := β ^ 2 / cD
  have hs : 0 < s := by unfold s; positivity
  have hu : 0 < u := by unfold u; positivity
  have hv : 0 < v := by unfold v; positivity
  have hz := RetainedBE.tensorRight eb hq _ eb hZ
  have hy := RetainedBE.tensorLeft eb hq _ eb hY
  have hc := retainedIndexed_half eb₂ hq _ _ hz hy fsk p hp ret
  have hc' := RetainedBE.tensorRight eb₂ hq _ e hc
  have ha' := RetainedBE.tensorLeft e hq _ eb₂ hA
  have hd' := RetainedBE.tensorLeft e hq _ eb₂ hD
  have hlin := ha'.mul hc'
  rw [retainedIndexed_mul] at hlin
  have hm := hlin.lcu hd' fsk p hp (u/(u+v)) (by positivity)
    (by rw [div_le_one (by positivity)]; linarith) 1 (-1) (by simp) (by simp)
  rw [retainedIndexed_lin] at hm
  have hsum := RetainedBE.meanIndexed (retainedPair e eb₂) hq _ hm
  convert hsum using 1
  ext x y
  have hpulse : (twoBankPulseH B (P := P) (N := N) S ret β).mat =
      ((β : ℂ) • ∑ i : Fin M,
        (batchAvgA B S i).mat ⊗ₖ
          (((1 : Matrix (BankBits M P) (BankBits M P) ℂ) ⊗ₖ compZ M P N 4096 i) +
            if ret then compY M P N 4096 i ⊗ₖ (1 : Matrix (BankBits M P) (BankBits M P) ℂ)
            else 0)) -
      (((β ^ 2 : ℝ) : ℂ) • ∑ i : Fin M,
        (batchAvgD B S i).mat ⊗ₖ
          (1 : Matrix (BankBits M P × BankBits M P) (BankBits M P × BankBits M P) ℂ)) := rfl
  rw [hpulse, show retainedDataEquiv e M P = retainedPair e eb₂ from rfl]
  simp only [Matrix.smul_apply, smul_eq_mul, reindexMat, Matrix.sub_apply,
    Matrix.sum_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul]
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have ha'' : (cA : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hd'' : (cD : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have huv : (u : ℂ) + v ≠ 0 := by exact_mod_cast (add_pos hu hv).ne'
  have hw : 1 - u / (u + v) = v / (u + v) := by
    field_simp
    ring
  rw [hw]

  have hu' : (u : ℂ) * (cA : ℂ) = 4 * β * s := by
    unfold u
    push_cast
    field_simp
  have hv' : (v : ℂ) * (cD : ℂ) = (β : ℂ) ^ 2 := by
    unfold v
    push_cast
    field_simp
  rw [show Real.sqrt (4096 * (N : ℝ)) = s from rfl,
    show 4 * β * s / cA = u from rfl, show β ^ 2 / cD = v from rfl]
  cases ret <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Matrix.kroneckerMap_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply, Complex.ofReal_inv,
      Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_pow,
      Complex.ofReal_ofNat] <;>
    generalize (u : ℂ) + v = r <;>
    unfold u v <;> push_cast <;> field_simp <;> ring

end WUP.GeneralTomography



