import WUP.GeneralTomography.StructuralFiniteRetainedMean
import WUP.GeneralTomography.StructuralRetainedLayout
import WUP.GeneralTomography.StructuralRetainedDuration
import WUP.GeneralTomography.StructuralRetainedFiniteLCU

noncomputable section
namespace WUP.GeneralTomography
open BigOperators Matrix WUP.Foundations WUP.WeakMeasurement WUP.BlockEncoding
open scoped Matrix.Norms.L2Operator Kronecker

private lemma retainedFiniteHalf {p w a G d : ℕ} {δ : ℝ}
    {A B : Matrix (QubitVec d) (QubitVec d) ℂ}
    (h : FiniteRetainedBE p w a G δ A) (k : FiniteRetainedBE p w a G δ B)
    (hp : 1 ≤ p) (hw : 4 < 2^w) (ret : Bool) :
    FiniteRetainedBE p w ((1+a)+(1+a)+1) (retainedLCUCost unconditionalFiniteSynthSpec p G G) (retainedLCUErr p δ δ)
      ((2 : ℂ)⁻¹ • (A + if ret then B else 0)) := by
  cases ret
  · have hm := h.lcu h hp 3 1 (by decide) hw .one .neg
    convert hm using 1
    ext x y
    norm_num [retainedRatio, RetainedPhase.val]
    ring
  · have hm := h.lcu k hp 1 1 (by decide) (by omega) .one .one
    convert hm using 1
    ext x y
    norm_num [retainedRatio, RetainedPhase.val]
    ring

private lemma retainedIndexed_finiteHalf {p w M q d a G : ℕ} {δ : ℝ} {X : Type}
    (e : X ≃ QubitVec d) (hq : M ≤ 2 ^ q)
    (A B : Fin M → Matrix X X ℂ)
    (h : FiniteRetainedBE p w a G δ (retainedIndexed q e hq A))
    (k : FiniteRetainedBE p w a G δ (retainedIndexed q e hq B))
    (hp : 1 ≤ p) (hw : 4 < 2^w) (ret : Bool) :
    FiniteRetainedBE p w ((1+a)+(1+a)+1) (retainedLCUCost unconditionalFiniteSynthSpec p G G) (retainedLCUErr p δ δ)
      (retainedIndexed q e hq (fun i => (2 : ℂ)⁻¹ • (A i + if ret then B i else 0))) := by
  have hm := retainedFiniteHalf h k hp hw ret
  convert hm using 1
  ext x y
  obtain ⟨⟨i,s⟩,rfl⟩ := (splitAddEquiv q d).surjective x
  obtain ⟨⟨j,t⟩,rfl⟩ := (splitAddEquiv q d).surjective y
  cases ret <;> simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Matrix.smul_apply,
    Matrix.add_apply, retainedIndexed_apply] <;> split_ifs <;> simp [smul_eq_mul]

set_option maxHeartbeats 1600000 in
theorem finiteRetainedEncode {p w h x y M P N B d q aA aD aZ GA GD GZ : ℕ}
    {X : Type} [Fintype X] [DecidableEq X]
    (hp : 1 ≤ p)
    (e : (Fin B → X) ≃ QubitVec d) (S : Fin M → HermitianMat X ℂ)
    (hq : M ≤ 2 ^ q) (_hN : 0 < N) (ret : Bool)
    {δA δD δZ : ℝ} (hB : 1 ≤ B) (hh : 1 ≤ h) (hx : 0 < x) (hy' : 0 < y)
    (hcap : h3Linear x y (retainedQ N) B h + h3Quadratic x B h < 2^w)
    (hA : FiniteRetainedBE p w aA GA δA (retainedIndexed q e hq
      (fun i => (h3CoeffA B h : ℂ) • (batchAvgA B S i).mat)))
    (hD : FiniteRetainedBE p w aD GD δD (retainedIndexed q e hq
      (fun i => (h3CoeffD B h : ℂ) • (batchAvgD B S i).mat)))
    (hZ : FiniteRetainedBE p w aZ GZ δZ (retainedIndexed q (retainedBankEquiv M P) hq
      (fun i => ((128 * (retainedQ N : ℝ) : ℝ)⁻¹ : ℂ) • compZ M P N 4096 i)))
    (hY : FiniteRetainedBE p w aZ GZ δZ (retainedIndexed q (retainedBankEquiv M P) hq
      (fun i => ((128 * (retainedQ N : ℝ) : ℝ)⁻¹ : ℂ) • compY M P N 4096 i))) :
    FiniteRetainedBE p w (((1+(aA+((1+aZ)+(1+aZ)+1)))+(1+aD)+1)+q)
      (retainedLCUCost unconditionalFiniteSynthSpec p (GA + retainedLCUCost unconditionalFiniteSynthSpec p GZ GZ) GD + q + q)
      (retainedLCUErr p (δA + retainedLCUErr p δZ δZ) δD)
      ((- (h3ExactAlpha q (retainedQ N) B h ((x:ℝ)/y) : ℂ)⁻¹) •
        reindexMat (retainedDataEquiv e M P).symm (twoBankPulseH B (P := P) (N := N) S ret ((x:ℝ)/y)).mat) := by

  let eb := retainedBankEquiv M P
  let eb₂ := retainedPair eb eb
  let β := (x:ℝ)/y
  let cA := h3CoeffA B h
  let cD := h3CoeffD B h
  let s := 64 * (retainedQ N:ℝ)
  have hβ : 0 < β := by unfold β; positivity
  obtain ⟨ha',hd'⟩ := h3Coeff_lower hB hh
  have ha : 0 < cA := by unfold cA; linarith
  have hd : 0 < cD := by unfold cD; linarith
  have hQ := retainedQ_pos N
  have hw : 4 < 2^w := by
    have h1 : 256 ≤ h3Linear x y (retainedQ N) B h := by
      unfold h3Linear
      have hb1 := Nat.two_pow_pos (Nat.clog 2 B)
      have hh1 := Nat.two_pow_pos (Nat.clog 2 h)
      exact le_trans (by norm_num : 256 ≤ 256*1*1*1*1*1*1) (by gcongr <;> omega)
    omega
  let u := 4 * β * s / cA
  let v := β ^ 2 / cD
  have hs : 0 < s := by unfold s; positivity
  have hu : 0 < u := by unfold u; positivity
  have hv : 0 < v := by unfold v; positivity
  have hz := FiniteRetainedBE.tensorRight eb hq _ eb hZ
  have hy := FiniteRetainedBE.tensorLeft eb hq _ eb hY
  have hc := retainedIndexed_finiteHalf eb₂ hq _ _ hz hy hp hw ret
  have hc' := FiniteRetainedBE.tensorRight eb₂ hq _ e hc
  have ha' := FiniteRetainedBE.tensorLeft e hq _ eb₂ hA
  have hd' := FiniteRetainedBE.tensorLeft e hq _ eb₂ hD
  have hlin := ha'.mul hc'
  rw [retainedIndexed_mul] at hlin
  have hpos : 0 < h3Linear x y (retainedQ N) B h + h3Quadratic x B h := by
    unfold h3Quadratic; positivity
  have hm := hlin.lcu hd' hp _ _ hpos hcap .neg .one
  have hratio : retainedRatio (h3Linear x y (retainedQ N) B h) (h3Quadratic x B h) =
      u / (u+v) := h3Choice_eq x (retainedQ N) hy' hB hh
  rw [hratio, retainedIndexed_lin] at hm
  have hsum := FiniteRetainedBE.meanIndexed (retainedPair e eb₂) hq _ hm
  convert hsum using 1
  ext X₁ X₂
  unfold h3ExactAlpha
  rw [show (x:ℝ)/y = β from rfl, show h3CoeffA B h = cA from rfl, show h3CoeffD B h = cD from rfl]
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
  rw [show 64 * (retainedQ N : ℝ) = s from rfl,
    show 128 * (retainedQ N : ℝ) = 2*s by unfold s; ring,
    show 4 * β * s / cA = u from rfl, show β ^ 2 / cD = v from rfl]
  cases ret <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Matrix.kroneckerMap_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply,
      Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_pow,
      Complex.ofReal_ofNat, RetainedPhase.val] <;>
    generalize (u : ℂ) + v = r <;>
    unfold u v <;> push_cast <;> field_simp <;> ring

end WUP.GeneralTomography








