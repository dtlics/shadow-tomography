import WUP.ADAPTGradients.StructuralPathPilot

/-! A straight-line unsigned integer machine for the path count. At width W
the tariff 128(W+2)^2 covers schoolbook arithmetic, ceiling division (add,
subtract and divide), and binary ceiling log (subtract one, scan bits).
The width is propagated from input words and is independent of the results. -/
namespace WUP.ADAPTGradients.PathCount
open WUP.Foundations L1
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000

structure Word where
  val : ℕ
  width : ℕ
  size : ℕ
  fits : val ≤ 2^width

def read (x : ℕ) := Word.mk x (Nat.clog 2 x) 1 (Nat.le_pow_clog one_lt_two x)
def shift (k : ℕ) := Word.mk (2^k) k 1 le_rfl

def Word.times (x y : Word) : Word :=
  ⟨x.val*y.val,x.width+y.width,x.size+y.size+1,by
    rw [pow_add]; exact Nat.mul_le_mul x.fits y.fits⟩

def Word.plus (x y : Word) : Word :=
  ⟨x.val+y.val,x.width+y.width+1,x.size+y.size+1,by
    rw [pow_succ]
    have hx := x.fits.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right x.width y.width))
    have hy := y.fits.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_left y.width x.width))
    omega⟩

def Word.up (x y : Word) : Word :=
  ⟨(x.val+y.val-1)/y.val,x.width+y.width+1,x.size+y.size+1,
    (Nat.div_le_self _ _).trans ((Nat.sub_le _ _).trans (x.plus y).fits)⟩

def Word.bits (x : Word) : Word :=
  ⟨Nat.clog 2 x.val,x.width,x.size+1,
    ((Nat.clog_le_iff_le_pow one_lt_two).mpr Nat.lt_two_pow_self.le).trans x.fits⟩

def Word.pos (x : Word) : Word :=
  ⟨max 1 x.val,x.width,x.size+1,max_le (Nat.two_pow_pos _) x.fits⟩

def Word.cost (x : Word) := x.size * (128*(x.width+2)^2)

def numerator {w} (a : GradApproxOracleInput 0 0 w) {m : ℕ} (d : BitWord (m+1)) : Word :=
  ((((read 4).times (read (approxInputUpperLamNum a))).times
    (read (wordToNat a.T_w.num))).times (read (wordToNat a.eps_w.den))).times (read (wordToNat d))

def denominator {w} (a : GradApproxOracleInput 0 0 w) (m : ℕ) : Word :=
  (((shift (approxInputLamPrec a)).times (read (wordToNat a.T_w.den))).times
    (read (wordToNat a.eps_w.num))).times (shift m)

def confidence {w} (a : GradApproxOracleInput 0 0 w) (M : ℕ) : Word :=
  ((((read 2).times (read M)).times (read (wordToNat a.delta_w.den))).up
    (read (wordToNat a.delta_w.num))).bits

def select {w} (a : GradApproxOracleInput 0 0 w) (M : ℕ) {m : ℕ} (d : BitWord (m+1)) : Word :=
  let v := denominator a m
  let u := v.plus (numerator a d)
  ((((read 2304).times (u.times u)).times (confidence a M)).up (v.times v)).pos

noncomputable section
variable {w : ℕ} {a : GradApproxOracleInput 0 0 w}

lemma ceilRatio (x y : ℕ) (hy : 0 < y) : Nat.ceil ((x:ℝ)/y) = (x+y-1)/y := by
  have hh : ∀ k : ℕ, Nat.ceil ((x:ℝ)/y) ≤ k ↔ (x+y-1)/y ≤ k := by
    intro k
    rw [Nat.ceil_le,div_le_iff₀ (by positivity : (0:ℝ) < y), ← Nat.cast_mul,
      Nat.cast_le, ← (show (x+y-1)/y < k+1 ↔ (x+y-1)/y ≤ k from Nat.lt_succ_iff), Nat.div_lt_iff_lt_mul hy, Nat.succ_mul]
    omega
  exact le_antisymm ((hh _).mpr le_rfl) ((hh _).mp le_rfl)

lemma num_eq {x : BitWord (w+1)} (h : 0 < intWordToInt x) :
    (intWordToInt x : ℝ) = (wordToNat x : ℝ) := by
  exact_mod_cast (wordToNat_eq_intWordToInt_of_nonneg x h.le).symm

lemma num_pos {x : BitWord (w+1)} (h : 0 < intWordToInt x) : 0 < wordToNat x := by
  have h' := wordToNat_eq_intWordToInt_of_nonneg x h.le
  omega

lemma confidence_eq (hv : a.Valid) (M : ℕ) {δ : ℝ} (hδ : a.delta = δ / 4) :
    (confidence a M).val = Nat.clog 2 (Nat.ceil (4*(M:ℝ)/(δ/2))) := by
  have e : 4*(M:ℝ)/(δ/2) =
      ((2*M*wordToNat a.delta_w.den : ℕ):ℝ)/wordToNat a.delta_w.num := by
    rw [show δ/2 = 2*a.delta by linarith,GradApproxOracleInput.delta,ratWordToReal,
      num_eq hv.delta_num_pos]
    push_cast
    have h := hv.delta_den_pos
    have h' := num_pos hv.delta_num_pos
    field_simp
    ring
  rw [e,ceilRatio _ _ (num_pos hv.delta_num_pos)]
  rfl

lemma scale_eq (hv : a.Valid) (d : Med a) :
    max 1 (1 + 2 * a.A * uMed a d / a.beta) =
      (((denominator a (sL1CalibBits (l1Finite a))).plus (numerator a d)).val:ℝ)/(denominator a (sL1CalibBits (l1Finite a))).val := by
  have h := hv.beta_pos
  have h' := hv.tau_pos
  have h₁ := hv.T_den_pos
  have h₂ := hv.eps_den_pos
  have h₃ := num_pos hv.eps_num_pos
  have h₄ := hv.T_pos
  have h₅ := hv.eps_pos
  have e : 2 * a.A * uMed a d / a.beta = 4 * a.upperLam * a.T * uMed a d / a.eps := by
    unfold GradApproxOracleInput.A GradApproxOracleInput.tau
    field_simp
    ring
  rw [e]
  have hl := hv.lam_pos.trans_le (approx_upperLam_bounds a hv).1
  have hu : 0 ≤ uMed a d := by unfold uMed; positivity
  rw [max_eq_right (le_add_of_nonneg_right (by positivity))]
  unfold GradApproxOracleInput.upperLam GradApproxOracleInput.T GradApproxOracleInput.eps
    ratWordToReal uMed
  rw [num_eq hv.T_num_pos,num_eq hv.eps_num_pos]
  simp only [denominator,numerator,Word.plus,Word.times,read,shift]
  push_cast
  field_simp

def target (M : ℕ) (δ y : ℝ) :=
  max 1 (Nat.ceil (2304*y^2*(Nat.clog 2 (Nat.ceil (4*(M:ℝ)/(δ/2))) : ℝ)))

lemma select_eq (hv : a.Valid) (M : ℕ) {δ : ℝ} (hδ : a.delta = δ / 4) (d : Med a) :
    (select a M d).val = target M δ (max 1 (1 + 2 * a.A * uMed a d / a.beta)) := by
  unfold target
  rw [scale_eq hv, ← confidence_eq hv M hδ]
  let v := denominator a (sL1CalibBits (l1Finite a))
  let u := v.plus (numerator a d)
  have hd : 0 < v.val := by
    have h := hv.T_den_pos
    have h' := num_pos hv.eps_num_pos
    simp only [v,denominator,Word.times,read,shift]
    positivity
  have e : 2304*((u.val:ℝ)/v.val)^2*(confidence a M).val =
      ((2304*(u.val*u.val)*(confidence a M).val:ℕ):ℝ)/(↑(v.val*v.val:ℕ)) := by
    push_cast
    ring
  rw [e,ceilRatio _ _ (Nat.mul_pos hd hd)]
  rfl

lemma inputWidth {k} (x : BitWord k) : Nat.clog 2 (wordToNat x) ≤ k :=
  (Nat.clog_le_iff_le_pow one_lt_two).mpr (wordToNat_lt x).le

lemma lamWidth (hv : a.Valid) :
    Nat.clog 2 (approxInputUpperLamNum a) ≤ w + approxInputLamPrec a + 2 := by
  let p := approxInputLamPrec a
  apply (Nat.clog_le_iff_le_pow one_lt_two).mpr
  have hp : 0 < (2:ℝ)^p := by positivity
  have h := (div_le_iff₀ hp).mp (sub_le_iff_le_add.mp (abs_le.mp (hv.lamApprox_err p)).2)
  rw [add_mul,div_mul_cancel₀ _ hp.ne'] at h
  have hh := mul_le_mul_of_nonneg_right hv.lam_le_pow hp.le
  have h' : (approxInputUpperLamNum a : ℝ) ≤ (2:ℝ)^(w+p+2) := by
    unfold approxInputUpperLamNum
    push_cast
    rw [pow_add,pow_add]
    have h₁ : 1 ≤ (2:ℝ)^w*2^p := by rw [← pow_add]; exact one_le_pow₀ (by norm_num)
    change (a.lamApprox p : ℝ) + 1 ≤ _
    linarith
  exact_mod_cast h'

def limit (w M m : ℕ) := 128*(w + Nat.clog 2 M + m + 1)

theorem select_cost (hv : a.Valid) (M : ℕ) {m : ℕ} (d : BitWord (m+1)) :
    (select a M d).cost ≤ 64 * (128 * (limit w M m + 2)^2) ∧
    (select a M d).val ≤ 2^(limit w M m) := by
  have h : (select a M d).width ≤ limit w M m := by
    have h₁ := lamWidth hv
    have h₂ := (approx_upperLam_bounds a hv).2.2.2
    have h₃ := inputWidth a.T_w.num
    have h₄ := inputWidth a.T_w.den
    have h₅ := inputWidth a.eps_w.num
    have h₆ := inputWidth a.eps_w.den
    have h₇ := inputWidth a.delta_w.num
    have h₈ := inputWidth a.delta_w.den
    have h₉ := inputWidth d
    have ha : Nat.clog 2 2304 ≤ 12 := (Nat.clog_le_iff_le_pow one_lt_two).mpr (by decide)
    have hb : Nat.clog 2 4 ≤ 2 := (Nat.clog_le_iff_le_pow one_lt_two).mpr (by decide)
    have hc : Nat.clog 2 2 ≤ 1 := (Nat.clog_le_iff_le_pow one_lt_two).mpr (by decide)
    simp only [select,limit,confidence,numerator,denominator,Word.pos,Word.bits,Word.up,
      Word.times,Word.plus,read,shift]
    omega
  refine ⟨?_, (select a M d).fits.trans (Nat.pow_le_pow_right (by decide) h)⟩
  have hs : (select a M d).size ≤ 64 := by
    simp only [select,confidence,numerator,denominator,Word.pos,Word.bits,Word.up,
      Word.times,Word.plus,read,shift]
    decide
  unfold Word.cost
  gcongr

end
end WUP.ADAPTGradients.PathCount
