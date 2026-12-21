import WUP.ADAPTGradients.StructuralL1Oracle

/-! # Precision zero and the integer part of L.1 inputs -/
namespace WUP.ADAPTGradients.L1Oracle
open WUP.Foundations
set_option maxHeartbeats 1600000

theorem width_covers {d w : ℕ} (hw : w ≤ d) (p : ℕ) : p + w + 1 < width d p := by
  have hd := (show d < 2^d from Nat.lt_two_pow_self).trans_le
    (Nat.pow_le_pow_left (show 2 ≤ p+2 by omega) d)
  unfold width
  rw [pow_succ]
  nlinarith

/-- All signed dyadic approximants at the promised accuracy fit the register
    format when the degree covers the input bit width. This includes p = 0. -/
theorem coefficient_fits {d w p : ℕ} {x : ℝ} {z : ℤ} (hw : w ≤ d)
    (hx : |x| ≤ (2:ℝ)^w) (hz : |(z:ℝ)/2^p - x| ≤ 1/(2:ℝ)^p) :
    z.natAbs < 2 ^ width d p := by
  have h : |(z:ℝ)/2^p| ≤ 1/(2:ℝ)^p + 2^w :=
    by simpa using (abs_add_le ((z:ℝ)/2^p - x) x).trans (add_le_add hz hx)
  rw [abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^p)] at h
  have h' := (div_le_iff₀ (by positivity : 0 < (2:ℝ)^p)).mp h
  rw [add_mul,div_mul_cancel₀ _ (by positivity),← pow_add] at h'
  have hl : |(z:ℝ)| ≤ (2:ℝ)^(p+w+1) := by
    rw [add_comm p w,pow_succ]
    linarith [one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n:=w+p)]
  have hu : z.natAbs ≤ 2^(p+w+1) := by
    apply (Nat.cast_le (α:=ℝ)).mp
    simpa using hl
  exact hu.trans_lt (Nat.pow_lt_pow_right (by decide) (width_covers hw p))

private def positiveWord (w a b : ℕ) : RatWord (w+1) :=
  ⟨natToWord (w+1) a, natToWord (w+1) b⟩

private lemma positiveWord_spec {w a b : ℕ} (ha : 0 < a) (ha' : a < 2^w)
    (hb : 0 < b) (hb' : b < 2^(w+1)) :
    0 < intWordToInt (positiveWord w a b).num ∧
    0 < wordToNat (positiveWord w a b).den ∧
    ratWordToReal (positiveWord w a b) = (a:ℝ) / b := by
  have hn : wordToNat (natToWord (w+1) a) = a := wordToNat_natToWord_of_lt
    (ha'.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)))
  have hi : intWordToInt (natToWord (w+1) a) = (a:ℤ) :=
    (intWordToInt_eq_nat_of_lt_half (w := w) _ (by rw [hn]; exact ha')).trans (by rw [hn])
  have hd : wordToNat (natToWord (w+1) b) = b := wordToNat_natToWord_of_lt hb'
  simp [positiveWord,ratWordToReal,hi,hd,ha,hb]

/-- One family realizes λ = 2^k and the tied row (-2^k,0), with no
    restriction on k. The sign is written by the program itself. -/
def largeSigned (k : ℕ) : Sources 2 1 (k+4) where
  T_w := positiveWord _ 1 1
  eps_w := positiveWord _ 1 4
  beta_w := positiveWord _ (2^k) 1
  kappa_w := positiveWord _ 1 1
  delta_w := positiveWord _ 1 4
  extraRegs := 0
  widthDegree := k
  clockDegree := 0
  lambdaCode := .shl 1 1 k
  rowCode := fun _ j => if j = 0 then .seq (.shl 1 1 k) (.const 2 1) else .const 1 0

private lemma singleStep {W : ℕ} (c : SRamProg 3 0 W) (tape : ℕ → Bool) (st : SRamState 3 0 W) :
    (execSRam (.repeatN 1 c) tape st).1 = (execSRam c tape st).1 := rfl

theorem largeSigned_words (k p : ℕ) :
    (largeSigned k).numLam p = 2^p * 2^k ∧
    ∀ b j, (largeSigned k).numBeta p b j = if j = 0 then -((2:ℤ)^p * 2^k) else 0 := by
  have hw := width_covers (le_refl k) p
  have hm : 2^p * 2^k < 2^width k p := by
    rw [← pow_add]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have h1 : 1 < 2^width k p := one_lt_pow₀ (by decide) (by omega)
  have hp : 2^p < 2^width k p := Nat.pow_lt_pow_right (by decide) (by omega)
  constructor
  · change magnitude k 0 p (R:=0) (.shl 1 1 k) = _
    simp only [magnitude,run,sramFinalState,program,Code.emit,pow_zero,
      execSRam_seq,singleStep,execSRam_instr,execSRamInstr,SRamState.setReg,Function.update_self,
      sramWrap_val_of_lt h1,min_eq_right (show p ≤ width k p by omega),one_mul,
      sramWrap_val_of_lt hp,min_eq_right (show k ≤ width k p by omega),sramWrap_val_of_lt hm]
  · intro b j
    simp only [Sources.numBeta,largeSigned]
    split <;> simp only [signed,magnitude,run,sramFinalState,program,Code.emit,pow_zero,
      execSRam_seq,singleStep,execSRam_instr,execSRamInstr,SRamState.setReg,Function.update_self,
      Function.update_of_ne (show (1:Fin 3) ≠ 2 by decide),
      sramWrap_val_of_lt h1,min_eq_right (show p ≤ width k p by omega),one_mul,
      sramWrap_val_of_lt hp,min_eq_right (show k ≤ width k p by omega),sramWrap_val_of_lt hm,
      sramWrap_val_of_lt (Nat.two_pow_pos (width k p)),Nat.cast_zero,neg_zero,ite_self,
      Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,one_ne_zero,↓reduceIte]

theorem largeSigned_represents (k : ℕ) :
    (largeSigned k).Represents ((2:ℝ)^k) (fun _ j => if j = 0 then -((2:ℝ)^k) else 0) := by
  have hw : 16 ≤ 2^(k+4) := Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 ≤ k+4 by omega)
  have hw' : 16 ≤ 2^(k+4+1) := hw.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  have ho := positiveWord_spec (a:=1) (b:=1) (w:=k+4) (by decide) (by omega) (by decide) (by omega)
  have he := positiveWord_spec (a:=1) (b:=4) (w:=k+4) (by decide) (by omega) (by decide) (by omega)
  have hb := positiveWord_spec (a:=2^k) (b:=1) (w:=k+4) (by positivity)
    (Nat.pow_lt_pow_right (by decide) (by omega)) (by decide) (by omega)
  have hβ : ratWordToReal (largeSigned k).beta_w = (2:ℝ)^k := by simpa [largeSigned] using hb.2.2
  have hδ : ratWordToReal (largeSigned k).delta_w = 1/4 := by simpa [largeSigned] using he.2.2
  refine ⟨by positivity, pow_le_pow_right₀ (by norm_num) (by omega),ho.1,ho.2.1,he.1,he.2.1,
    hb.1,hb.2.1,ho.1,ho.2.1,he.1,he.2.1,?_,?_,?_,?_,?_⟩
  · rw [hβ]; exact one_le_pow₀ (by norm_num)
  · rw [hδ]; norm_num
  · intro b
    simp [Fin.sum_univ_two,hβ,abs_of_pos (by positivity : 0 < (2:ℝ)^k)]
  · intro p
    rw [(largeSigned_words k p).1]
    push_cast
    rw [mul_comm,mul_div_cancel_right₀ _ (by positivity),sub_self,abs_zero]
    positivity
  · intro p b j
    rw [(largeSigned_words k p).2 b j]
    split
    · push_cast
      rw [neg_div,mul_comm,mul_div_cancel_right₀ _ (by positivity),sub_self,abs_zero]
      positivity
    · simp

end WUP.ADAPTGradients.L1Oracle
