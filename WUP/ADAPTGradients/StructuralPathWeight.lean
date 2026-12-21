import WUP.ADAPTGradients.StructuralPathRow
import WUP.ADAPTGradients.StructuralPathWord

namespace WUP.ADAPTGradients
open WUP.Foundations PathReg
set_option maxHeartbeats 900000

variable {n M : ℕ}

def pathBranchBits (p b : ℕ) (c s t : Fin M → ℤ) (i : Fin M) (d : Fin 4) :=
  threshold (width p) b (mass p (c i) (s i) (t i) d) (normReg p (c i) (s i) (t i))

def pathBranchCost (p b : ℕ) := 2*rowCost p + 2*charge (width p+b)

namespace PathReg

def advance (q : ℕ) (z : ℕ × ℕ) (x y : BitComp ℕ) : BitComp (ℕ × ℕ) :=
  (prod q (BitComp.pure z.1) x).bind fun u =>
    (prod q (BitComp.pure z.2) y).map fun v => (u,v)

def accum (p : ℕ) (c s t : Fin M → ℤ) (Q : Fin M → PauliString n) (j : Fin M) :
    (k : ℕ) → (j.val+1+k ≤ M) → (Fin k → Fin 4) → BitComp (ℕ × ℕ)
  | 0, _, _ => BitComp.pure (1,1)
  | k+1, hk, a =>
    let i : Fin M := ⟨j.val+1+k,by omega⟩
    let u := fun m => a (Fin.castSucc (n := k) m)
    (accum p c s t Q j k (by omega) u).bind fun z =>
      (pathPrefixBits Q j k (by omega) u).bind fun st =>
        (pauliStrSympBit n (Q i) st.1).bind fun anti =>
          if anti then advance ((k+1)*width p) z (normReg p (c i) (s i) (t i))
            (denom p (t i) (a (Fin.last k)))
          else BitComp.pure z

def accumCost (n k p : ℕ) :=
  k * (k*(100*n+20) + 4*n + 2*rowCost p + 2*charge (k*width p))

lemma charge_mono {q r : ℕ} (h : q ≤ r) : charge q ≤ charge r :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ h) _)

lemma accum_steps (p : ℕ) (c s t : Fin M → ℤ) (Q : Fin M → PauliString n) (j : Fin M)
    (k : ℕ) (hk : j.val+1+k ≤ M) (a : Fin k → Fin 4)
    (hprefix : ∀ (m : ℕ) (hm : j.val+1+m ≤ M) (u : Fin m → Fin 4),
       (pathPrefixBits Q j m hm u).steps ≤ m*(100*n+20)) :
    (accum p c s t Q j k hk a).steps ≤ accumCost n k p := by
  induction k with
  | zero => simp [accum, accumCost]
  | succ k ih =>
    let i : Fin M := ⟨j.val+1+k,by omega⟩
    let u := fun m : Fin k => a m.castSucc
    let z := (accum p c s t Q j k (by omega) u).val
    let x := normReg p (c i) (s i) (t i)
    let y := denom p (t i) (a (Fin.last k))
    have hA : (advance ((k+1)*width p) z x y).steps ≤
        2*rowCost p + 2*charge ((k+1)*width p) := by
      simp only [advance, BitComp.bind_steps, BitComp.map_steps]
      have h₁ := prod_steps ((k+1)*width p) (BitComp.pure z.1) x
      have h₂ := prod_steps ((k+1)*width p) (BitComp.pure z.2) y
      simp only [BitComp.pure_steps] at h₁ h₂
      have hx : x.steps ≤ rowCost p := norm_steps _ _ _ _
      have hy : y.steps ≤ rowCost p := denom_steps _ _ _
      omega
    have hB := hprefix k (by omega) u
    have hC := pauliStrSympBit_steps_le n (Q i) (pathPrefixBits Q j k (by omega) u).val.1
    have hD := ih (by omega) u
    have he : accumCost n k p + (k*(100*n+20) + 4*n + 2*rowCost p +
        2*charge ((k+1)*width p)) ≤ accumCost n (k+1) p := by
      unfold accumCost
      have hc := charge_mono (Nat.mul_le_mul_right (width p) (Nat.le_succ k))
      rw [Nat.succ_mul k (_ + 2*charge _)]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (by nlinarith)) (by nlinarith)
    rw [accum]
    simp only [BitComp.bind_steps]
    apply le_trans _ he
    apply Nat.add_le_add hD
    split
    · exact le_trans (Nat.add_le_add hB (Nat.add_le_add hC hA)) (by omega)
    · exact le_trans (Nat.add_le_add hB (Nat.add_le_add hC (le_refl _))) (by
        rw [BitComp.pure_steps]; omega)

structure Valid (q : ℕ) (z : ℕ × ℕ) (w : ℝ) : Prop where
  num : Fits q (BitComp.pure z.1)
  den : Fits q (BitComp.pure z.2)
  pos : 0 < (z.2:ℝ)
  val : (z.1:ℝ)/z.2 = w

lemma Valid.advance' {q r : ℕ} {z : ℕ × ℕ} {w : ℝ} (hz : Valid q z w)
    {x y : BitComp ℕ} (hx : Fits r x) (hy : Fits r y) (hp : 0 < (y.val:ℝ)) :
    Valid (q+r) (advance (q+r) z x y).val (w * ((x.val:ℝ)/y.val)) := by
  refine ⟨hz.num.prod' hx,hz.den.prod' hy,?_,?_⟩
  · simp only [advance, BitComp.bind_val, BitComp.map_val,
      prod_val (hz.den.mono (Nat.le_add_right q r)) (hy.mono (Nat.le_add_left r q)),
      BitComp.pure_val, Nat.cast_mul]
    exact mul_pos hz.pos hp
  · simp only [advance, BitComp.bind_val, BitComp.map_val,
      prod_val (hz.den.mono (Nat.le_add_right q r)) (hy.mono (Nat.le_add_left r q)),
      prod_val (hz.num.mono (Nat.le_add_right q r)) (hx.mono (Nat.le_add_left r q)),
      BitComp.pure_val, Nat.cast_mul]
    rw [← hz.val, div_mul_div_comm]

end PathReg

variable {Q : Fin M → PauliString n} {θ : Fin M → ℝ} {h : ℝ}
    {r : Fin M → ℝ} {δ_a : ℝ} (ap : FinitePathApprox Q θ h r δ_a)
    (hr_lo : ∀ i : Fin M, 1 ≤ r i) (hr_hi : ∀ i : Fin M, r i ≤ Real.exp 1)
    (p b : ℕ) (c s t : Fin M → ℤ)
    (hc : ∀ i, ap.c_hat i = (c i : ℝ)/2^p)
    (hs : ∀ i, ap.s_hat i = (s i : ℝ)/2^p)
    (ht : ∀ i, ap.r_hat i = (t i : ℝ)/2^p)
    (hcBound : ∀ i, |c i| ≤ 2^(p+2))
    (hsBound : ∀ i, |s i| ≤ 2^(p+2))
    (htBound : ∀ i, |t i| ≤ 2^(p+2))

include hr_lo hr_hi hc hs ht hcBound hsBound htBound
theorem pathBranchBits_spec (i : Fin M) (d : Fin 4) :
    (pathBranchBits p b c s t i d).val =
      Nat.floor ((finitePathWeights4 ap i d / ∑ e : Fin 4, finitePathWeights4 ap i e) *
        ((2^b:ℕ):ℝ)) ∧
    (pathBranchBits p b c s t i d).steps ≤ pathBranchCost p b := by
  obtain ⟨hn,hm,_,en,em,_⟩ := row_spec ap hr_lo hr_hi p c s t hc hs ht hcBound hsBound htBound i d
  have hp : 0 < finitePathPHat ap i := by linarith [(finitePathApprox_bounds ap hr_lo hr_hi i).2.2.2.2.2.1]
  unfold pathBranchBits
  constructor
  · rw [threshold_val hm hn (by rw [en]; positivity), em, en, finitePathWeights4_sum,
      mul_div_mul_right _ _ (by positivity)]
  · refine le_trans (threshold_steps _ _ _ _) ?_
    unfold pathBranchCost
    have hm' := mass_steps p (c i) (s i) (t i) d
    have hn' := norm_steps p (c i) (s i) (t i)
    omega

lemma pathAccum_valid (j : Fin M) (k : ℕ) (hk : j.val+1+k ≤ M) (a : Fin k → Fin 4) :
    Valid (k*width p) (accum p c s t Q j k hk a).val
      (finitePathEval4 ap hr_lo hr_hi b j k hk a).weight := by
  induction k with
  | zero =>
    simp only [accum, BitComp.pure_val, finitePathEval4, zero_mul]
    exact ⟨le_refl _,le_refl _,by norm_num,by norm_num⟩
  | succ k ih =>
    let i : Fin M := ⟨j.val+1+k,by omega⟩
    let u := fun m : Fin k => a m.castSucc
    let d := a (Fin.last k)
    let st := finitePathEval4 ap hr_lo hr_hi b j k (by omega) u
    have hz := ih (by omega) u
    have hword := (pathPrefixBits_spec ap hr_lo hr_hi b j k (by omega) u).1
    have hsym := pauliStrSympBit_val n (Q i) st.pauli
    rw [accum,finitePathEval4,Nat.succ_mul]
    simp only [BitComp.bind_val]
    rw [hword]
    change Valid _ (BitComp.val (if (pauliStrSympBit n (Q i) st.pauli).val then _ else _))
      (finitePathStep4 ap hr_lo hr_hi b i d st).weight
    cases he : (pauliStrSympBit n (Q i) st.pauli).val
    · rw [he] at hsym
      have hzero : pauliSymplectic (Q i) st.pauli = 0 := hsym.symm
      simp only [Bool.false_eq_true, ite_false, BitComp.pure_val, finitePathStep4, ite_eq_left hzero]
      exact ⟨hz.num.mono (Nat.le_add_right _ _), hz.den.mono (Nat.le_add_right _ _), hz.pos, hz.val⟩
    · rw [he] at hsym
      have hone : pauliSymplectic (Q i) st.pauli = 1 := hsym.symm
      have hne : pauliSymplectic (Q i) st.pauli ≠ 0 := by rw [hone]; decide
      obtain ⟨hn,_,hd,en,_,ed⟩ := row_spec ap hr_lo hr_hi p c s t hc hs ht hcBound hsBound htBound i d
      have hp : 0 < ap.r_hat i := by linarith [(finitePathApprox_bounds ap hr_lo hr_hi i).2.1]
      have hnext := hz.advance' hn hd (by rw [ed]; split <;> positivity)
      rw [en, ed, mul_div_mul_right _ _ (by positivity)] at hnext
      simp only [ite_true]
      suffices (finitePathStep4 ap hr_lo hr_hi b i d st).weight =
          st.weight * (finitePathPHat ap i / (if d.val < 2 then 1 else ap.r_hat i)) by
        rw [this]
        exact hnext
      generalize d = e
      fin_cases e <;> simp [finitePathStep4,hne]


namespace PathReg

def terminal (q b : ℕ) (z : ℕ × ℕ) :=
  threshold (q+3+1) b
    (plus (q+3+1) (prod (q+3) (BitComp.pure z.2) (BitComp.pure 3)) (BitComp.pure z.1))
    (prod (q+3) (BitComp.pure z.2) (BitComp.pure 6))

def terminalCost (q b : ℕ) :=
  2*charge (q+3) + charge (q+3+1) + 2*charge (q+3+1+b)

omit hr_lo hr_hi hc hs ht hcBound hsBound htBound in
lemma terminal_steps (q b : ℕ) (z : ℕ × ℕ) :
    (terminal q b z).steps ≤ terminalCost q b := by
  unfold terminal terminalCost
  refine le_trans (threshold_steps _ _ _ _) ?_
  have h₁ := prod_steps (q+3) (BitComp.pure z.2) (BitComp.pure 3)
  have h₂ := prod_steps (q+3) (BitComp.pure z.2) (BitComp.pure 6)
  have h₃ := plus_steps (q+3+1)
    (prod (q+3) (BitComp.pure z.2) (BitComp.pure 3)) (BitComp.pure z.1)
  simp only [BitComp.pure_steps] at h₁ h₂ h₃
  omega

omit hr_lo hr_hi hc hs ht hcBound hsBound htBound in
lemma terminal_val {q : ℕ} {z : ℕ × ℕ} {w : ℝ} (hz : Valid q z w) (b : ℕ) :
    (terminal q b z).val = Nat.floor (((1+w/3)/2)*((2^b:ℕ):ℝ)) := by
  have h₃ : Fits 3 (BitComp.pure 3) := by norm_num [Fits]
  have h₆ : Fits 3 (BitComp.pure 6) := by norm_num [Fits]
  have hn := (hz.den.prod' h₃).plus' (hz.num.mono (Nat.le_add_right q 3))
  have hd := (hz.den.prod' h₆).mono (Nat.le_succ (q+3))
  have e₃ := prod_val (hz.den.mono (Nat.le_add_right q 3)) (h₃.mono (Nat.le_add_left 3 q))
  have e₆ := prod_val (hz.den.mono (Nat.le_add_right q 3)) (h₆.mono (Nat.le_add_left 3 q))
  have hp := hz.pos
  rw [terminal, threshold_val hn hd (by rw [e₆]; simp only [BitComp.pure_val, Nat.cast_mul]; positivity),
      plus_val (hz.den.prod' h₃) (hz.num.mono (Nat.le_add_right q 3)), e₃, e₆,
      ← hz.val]
  simp only [BitComp.pure_val, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  congr 2
  field_simp
  ring

end PathReg

def pathSignBits (p b : ℕ) (c s t : Fin M → ℤ) (Q : Fin M → PauliString n)
    (j : Fin M) (k : ℕ) (hk : j.val+1+k ≤ M) (a : Fin k → Fin 4) :=
  (accum p c s t Q j k hk a).bind (terminal (k*width p) b)

def pathSignCost (n k p b : ℕ) :=
  accumCost n k p + terminalCost (k*width p) b

theorem pathSignBits_spec (j : Fin M) (k : ℕ) (hk : j.val+1+k ≤ M) (a : Fin k → Fin 4) :
    (pathSignBits p b c s t Q j k hk a).val =
      Nat.floor (((1+(finitePathEval4 ap hr_lo hr_hi b j k hk a).weight/3)/2)*((2^b:ℕ):ℝ)) ∧
    (pathSignBits p b c s t Q j k hk a).steps ≤ pathSignCost n k p b := by
  have hz := pathAccum_valid ap hr_lo hr_hi p b c s t hc hs ht hcBound hsBound htBound j k hk a
  simp only [pathSignBits, BitComp.bind_val, BitComp.bind_steps, pathSignCost]
  exact ⟨terminal_val hz b, Nat.add_le_add
    (accum_steps p c s t Q j k hk a (fun m hm u => (pathPrefixBits_spec ap hr_lo hr_hi b j m hm u).2.2))
    (terminal_steps (k*width p) b (accum p c s t Q j k hk a).val)⟩

end WUP.ADAPTGradients
