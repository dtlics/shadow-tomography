import WUP.ADAPTGradients.StructuralPathWeight

/-! Conditional SRAM draws from integer table words. Products of probabilities
are the semantics of fresh draws, never computed by the controller. -/
namespace WUP.ADAPTGradients
noncomputable section
open WUP.Foundations PathReg WUP.PauliTomography
set_option maxHeartbeats 1200000

namespace PathKernel

def sub (w x y : ℕ) : BitComp ℕ :=
  (rippleSub w (natToWord w x) (natToWord w y) false).bind fun z =>
    (wordMux w z.2 (zeroWord w) z.1).map wordToNat

lemma sub_steps (w x y : ℕ) : (sub w x y).steps ≤ 9*w := by
  simp only [sub, BitComp.bind_steps, BitComp.map_steps, wordMux_steps]
  have := rippleSub_steps_le w (natToWord w x) (natToWord w y) false
  omega

lemma sub_val {w x y : ℕ} (hx : x < 2^w) (hy : y < 2^w) :
    (sub w x y).val = x-y := by
  have h := rippleSub_spec w (natToWord w x) (natToWord w y) false
  rw [wordToNat_natToWord_of_lt hx, wordToNat_natToWord_of_lt hy] at h
  simp only [sub, BitComp.bind_val, BitComp.map_val, wordMux_val]
  have hl := wordToNat_lt (rippleSub w (natToWord w x) (natToWord w y) false).val.1
  cases hb : (rippleSub w (natToWord w x) (natToWord w y) false).val.2 <;>
    rw [hb] at h <;> simp [wordToNat_zeroWord] at h ⊢ <;> omega

def rows (w b : ℕ) (x y z : BitComp ℕ) : BitComp (Fin 4 → ℕ) :=
  x.bind fun a => y.bind fun d => z.bind fun e =>
    (sub w (2^b) a).bind fun u =>
    (sub w u d).bind fun v =>
    (sub w v e).map fun r => ![a,d,e,r]

lemma rows_val {w b : ℕ} {x y z : BitComp ℕ}
    (hb : b < w) (hx : x.val < 2^w) (hy : y.val < 2^w) (hz : z.val < 2^w) :
    (rows w b x y z).val = ![x.val,y.val,z.val,2^b-(x.val+y.val+z.val)] := by
  have ht : 2^b < 2^w := Nat.pow_lt_pow_right (by decide) hb
  simp only [rows, BitComp.bind_val, BitComp.map_val]
  rw [sub_val ht hx, sub_val (by omega : 2^b-x.val < 2^w) hy,
    sub_val (by omega : 2^b-x.val-y.val < 2^w) hz, Nat.sub_sub, Nat.sub_sub, Nat.add_assoc]

lemma rows_steps (w b : ℕ) (x y z : BitComp ℕ) :
    (rows w b x y z).steps ≤ x.steps+y.steps+z.steps+27*w := by
  let u := (sub w (2^b) x.val).val
  have h₁ := sub_steps w (2^b) x.val
  have h₂ := sub_steps w u y.val
  have h₃ := sub_steps w (sub w u y.val).val z.val
  unfold u at *
  simp only [rows, BitComp.bind_steps, BitComp.map_steps]
  omega

def signs (w b : ℕ) (x : BitComp ℕ) : BitComp (Fin 4 → ℕ) :=
  x.bind fun a =>
    (sub w (2^b) a).bind fun r =>
    (sub w (2^b) r).map fun k => ![k,0,0,r]

lemma signs_val {w b : ℕ} {x : BitComp ℕ} (hb : b < w) (hx : x.val < 2^w) :
    (signs w b x).val = ![min x.val (2^b),0,0,2^b-min x.val (2^b)] := by
  have ht : 2^b < 2^w := Nat.pow_lt_pow_right (by decide) hb
  simp only [signs, BitComp.bind_val, BitComp.map_val]
  rw [sub_val ht hx, sub_val ht (by omega : 2^b-x.val < 2^w)]
  rcases le_total x.val (2^b) with h|h
  · rw [min_eq_left h, Nat.sub_sub_self h]
  · rw [min_eq_right h, Nat.sub_eq_zero_of_le h, Nat.sub_zero, Nat.sub_self]

lemma signs_steps (w b : ℕ) (x : BitComp ℕ) :
    (signs w b x).steps ≤ x.steps + 18*w := by
  have h₁ := sub_steps w (2^b) x.val
  have h₂ := sub_steps w (2^b) (sub w (2^b) x.val).val
  simp only [signs, BitComp.bind_steps, BitComp.map_steps]
  omega

def draw (b : ℕ) (v : Fin 4 → ℕ) : ProbDistribution (Fin 4) :=
  sramOutDistWith b (pathRamCode b) (pathDrawState b v)
    (fun s => ⟨(s.regs 7).val % 4, by omega⟩)

lemma sign_draw (b k : ℕ) (hk : k ≤ 2^b) :
    (draw b ![k,0,0,2^b-k] 0 : ℝ) = pathRamSignProb b k hk := by
  have h : ((2 ^ b : ℕ) : ℝ) ≠ 0 := by positivity
  unfold pathRamSignProb pathRamKernel
  simp only [dyadicRound4NatWeights, Fin.sum_univ_four, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, add_zero, add_sub_cancel, div_mul_cancel₀ _ h,
    Nat.floor_natCast, zero_div, zero_mul, Nat.floor_zero]
  rfl

variable {n M : ℕ} (p b : ℕ) (c s t : Fin M → ℤ) (Q : Fin M → PauliString n) (j : Fin M)

def branches (i : Fin M) :=
  let x := pathBranchBits p b c s t i
  rows (width p+b+1) b (x 0) (x 1) (x 2)

def active (k : ℕ) (hk : j.val+1+k ≤ M) (a : Fin k → Fin 4) (i : Fin M) :=
  (pathPrefixBits Q j k hk a).bind fun z => pauliStrSympBit n (Q i) z.1

def terminalRows (k : ℕ) (hk : j.val+1+k ≤ M) (a : Fin k → Fin 4) :=
  signs (k*width p+3+1+b+1) b (pathSignBits p b c s t Q j k hk a)

def likelihood : (k : ℕ) → (j.val+1+k ≤ M) → (Fin k → Fin 4) → ℝ
  | 0, _, _ => 1
  | k+1, hk, a =>
    let i : Fin M := ⟨j.val+1+k,by omega⟩
    let u := fun m : Fin k => a m.castSucc
    let d := a (Fin.last k)
    let q := likelihood k (by omega) u
    if (active Q j k (by omega) u i).val then
      q * draw b (branches p b c s t i).val d
    else if d = 0 then q else 0

end PathKernel
open PathKernel

variable {n M : ℕ}
def pathKernelJoint (p b : ℕ) (c s t : Fin M → ℤ) (Q : Fin M → PauliString n)
    (j : Fin M) (a : Fin (M - 1 - j.val) → Fin 4) (u : Bool) : ℝ :=
  let k := M - 1 - j.val
  let q : ℝ := draw b (terminalRows p b c s t Q j k (by omega) a).val 0
  likelihood p b c s t Q j k (by omega) a * (if u then q else 1-q)


section Correct
variable {Q : Fin M → PauliString n} {θ : Fin M → ℝ} {h : ℝ}
    {r : Fin M → ℝ} {δ_a : ℝ} (ap : FinitePathApprox Q θ h r δ_a)
    (hr_lo : ∀ i : Fin M, 1 ≤ r i) (hr_hi : ∀ i : Fin M, r i ≤ Real.exp 1)
    (hr_prod : ∀ i : Fin M, ∏ ℓ ∈ pauliPathSucc Q i, pauliPathP θ h r ℓ ≤ r i)
    (p b : ℕ) (c s t : Fin M → ℤ)
    (hc : ∀ i, ap.c_hat i = (c i : ℝ)/2^p)
    (hs : ∀ i, ap.s_hat i = (s i : ℝ)/2^p)
    (ht : ∀ i, ap.r_hat i = (t i : ℝ)/2^p)
    (hcBound : ∀ i, |c i| ≤ 2^(p+2))
    (hsBound : ∀ i, |s i| ≤ 2^(p+2))
    (htBound : ∀ i, |t i| ≤ 2^(p+2))

include hr_lo hr_hi hc hs ht hcBound hsBound htBound

lemma pathBranch_draw (i : Fin M) (hS : 0 < ∑ d : Fin 4, finitePathWeights4 ap i d) :
    draw b (branches p b c s t i).val =
      pathRamKernel (finitePathWeights4 ap i) (finitePathWeights4_nonneg ap i) hS b := by
  have hf (d : Fin 4) : (pathBranchBits p b c s t i d).val < 2^(width p+b+1) :=
    wordToNat_lt _
  have he := pathBranchBits_spec ap hr_lo hr_hi p b c s t hc hs ht hcBound hsBound htBound i
  simp only [branches]
  rw [rows_val (by omega) (hf 0) (hf 1) (hf 2), (he 0).1, (he 1).1, (he 2).1]
  rfl

lemma pathLikelihood_eq (j : Fin M) (k : ℕ) (hk : j.val+1+k ≤ M) (a : Fin k → Fin 4) :
    likelihood p b c s t Q j k hk a = (pathRamEval ap hr_lo hr_hi b j k hk a).prob := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let i : Fin M := ⟨j.val+1+k,by omega⟩
    let u := fun m : Fin k => a m.castSucc
    have hS : 0 < ∑ d : Fin 4, finitePathWeights4 ap i d := by
      rw [finitePathWeights4_sum]
      linarith [(finitePathApprox_bounds ap hr_lo hr_hi i).2.2.2.2.2.1]
    have hd := pathBranch_draw ap hr_lo hr_hi p b c s t hc hs ht hcBound hsBound htBound i hS
    have hv := (pathPrefixBits_spec ap hr_lo hr_hi b j k (by omega) u).1
    rw [← pathRamEval_eq] at hv
    let st := pathRamEval ap hr_lo hr_hi b j k (by omega) u
    have ha := pauliStrSympBit_val n (Q i) st.pauli
    rw [likelihood, pathRamEval]
    change (if (active Q j k (by omega) u i).val then
        likelihood p b c s t Q j k (by omega) u * draw b (branches p b c s t i).val (a (Fin.last k))
      else if a (Fin.last k) = 0 then likelihood p b c s t Q j k (by omega) u else 0) =
        (pathRamStep ap hr_lo hr_hi b i (a (Fin.last k)) st).prob
    rw [ih, hd, active, BitComp.bind_val, hv]
    change (if (pauliStrSympBit n (Q i) st.pauli).val then st.prob *
        pathRamKernel (finitePathWeights4 ap i) (finitePathWeights4_nonneg ap i) hS b (a (Fin.last k))
      else if a (Fin.last k) = 0 then st.prob else 0) = _
    generalize a (Fin.last k) = d
    cases hh : (pauliStrSympBit n (Q i) st.pauli).val
    · rw [hh] at ha
      have hz : pauliSymplectic (Q i) st.pauli = 0 := ha.symm
      simp [pathRamStep, hz]
    · rw [hh] at ha
      have ho : pauliSymplectic (Q i) st.pauli = 1 := ha.symm
      have hn : pauliSymplectic (Q i) st.pauli ≠ 0 := by rw [ho]; decide
      fin_cases d <;> simp [pathRamStep, hn]

theorem pathKernelJoint_spec (j : Fin M) (a : Fin (M-1-j.val) → Fin 4) (u : Bool) :
    pathKernelJoint p b c s t Q j a u =
      (finitePathJointDist ap hr_lo hr_hi hr_prod b j (a,u) : ℝ) := by
  have hf : (pathSignBits p b c s t Q j (M-1-j.val) (by omega) a).val <
      2^((M-1-j.val)*width p+3+1+b+1) := wordToNat_lt _
  have he := (pathSignBits_spec ap hr_lo hr_hi p b c s t hc hs ht hcBound hsBound htBound
    j (M-1-j.val) (by omega) a).1
  rw [← pathRamEval_eq] at he
  simp only [pathKernelJoint, terminalRows, signs_val (b := b) (by omega) hf, he,
    sign_draw b _ (min_le_right _ _),
    pathLikelihood_eq ap hr_lo hr_hi p b c s t hc hs ht hcBound hsBound htBound]
  exact (pathRamJointLikelihood ap hr_lo hr_hi hr_prod b j a u).symm





/-- Upper bound charging a draw and row construction even at skipped slots. -/
def pathKernelWork (p b : ℕ) (c s t : Fin M → ℤ) (Q : Fin M → PauliString n)
    (j : Fin M) (k : ℕ) (hk : j.val+1+k ≤ M) (a : Fin k → Fin 4) : ℕ :=
  (∑ m : Fin k,
    let i : Fin M := ⟨j.val+1+m.val,by omega⟩
    (active Q j m.val (by omega) (fun l => a ⟨l.val,by omega⟩) i).steps +
      (branches p b c s t i).steps + sramWorstBitOps (pathRamCode b)) +
    (terminalRows p b c s t Q j k hk a).steps + sramWorstBitOps (pathRamCode b)

def pathKernelCost (n k p b : ℕ) : ℕ :=
  k * (k*(100*n+20)+4*n + (3*pathBranchCost p b + 27*(width p+b+1)) +
    sramWorstBitOps (pathRamCode b)) +
    (pathSignCost n k p b + 18*(k*width p+3+1+b+1)) + sramWorstBitOps (pathRamCode b)

theorem pathKernelWork_le (j : Fin M) (k : ℕ) (hk : j.val+1+k ≤ M) (a : Fin k → Fin 4) :
    pathKernelWork p b c s t Q j k hk a ≤ pathKernelCost n k p b := by
  have hr (i : Fin M) : (branches p b c s t i).steps ≤
      3*pathBranchCost p b + 27*(width p+b+1) := by
    have h₀ := pathBranchBits_spec ap hr_lo hr_hi p b c s t hc hs ht hcBound hsBound htBound i
    refine (rows_steps _ _ _ _ _).trans ?_
    have := (h₀ 0).2
    have := (h₀ 1).2
    have := (h₀ 2).2
    omega
  have ha (m : Fin k) (u : Fin m.val → Fin 4) (i : Fin M) :
      (active Q j m.val (by omega) u i).steps ≤ k*(100*n+20)+4*n := by
    rw [active, BitComp.bind_steps]
    exact Nat.add_le_add ((pathPrefixBits_spec ap hr_lo hr_hi b j m.val (by omega) u).2.2.trans
      (Nat.mul_le_mul_right _ m.isLt.le)) (pauliStrSympBit_steps_le _ _ _)
  unfold pathKernelWork pathKernelCost
  refine Nat.add_le_add_right (Nat.add_le_add ?_ ?_) _
  · have hsum (C : ℕ) : k*C = ∑ _ : Fin k, C := by simp
    rw [hsum]
    exact Finset.sum_le_sum fun m _ => Nat.add_le_add_right (Nat.add_le_add (ha m _ _) (hr _)) _
  · exact (signs_steps _ _ _).trans (Nat.add_le_add_right
      (pathSignBits_spec ap hr_lo hr_hi p b c s t hc hs ht hcBound hsBound htBound j k hk a).2 _)

end Correct
end
end WUP.ADAPTGradients





