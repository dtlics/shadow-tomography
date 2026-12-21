import WUP.Foundations.FiniteSolovayKitaev

/-!
A finite controlled preparation for the binned noisy-averages measurement.
Each count sector has a blank basis state disjoint from the output labels.
Reflection in the difference of the blank and the normalized target swaps
the two states. This avoids division by a possibly small amplitude.
-/

noncomputable section
namespace WUP.NoisyAverages

open WUP.Foundations Matrix
open scoped Matrix.Norms.L2Operator

variable {K A : Type} [Fintype K] [DecidableEq K] [Fintype A] [DecidableEq A]


/-- One blank and one coordinate per output, plus unused binary codes. -/
abbrev PrepLabel (A : Type) (d : ℕ) := Option A ⊕ Fin d

def difference {R : Type} [Ring R] {d : ℕ} (v : K → A → R) (k : K) : PrepLabel A d → R
  | .inl none => 1
  | .inl (some a) => -v k a
  | .inr _ => 0

def directions (d : ℕ) (v : K → A → ℝ) : Matrix (K × PrepLabel A d) K ℂ :=
  Matrix.of fun i k => if i.1 = k then (difference (R:=ℝ) v k i.2 : ℂ) else 0

omit [DecidableEq A] in
theorem directions_gram (d : ℕ) (v : K → A → ℝ)
    (hv : ∀ k, ∑ a, (v k a)^2 = 1) :
    (directions d v)ᴴ * directions d v = 1 + 1 := by
  ext k l
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hv' : (∑ a, (v k a : ℂ)^2) = 1 := by exact_mod_cast hv k
  rw [Finset.sum_eq_single k]
  · by_cases h : k = l
    · subst l
      simp [directions, Fintype.sum_sum_type, Fintype.sum_option, difference,
        ← sq, hv']
    · simp [directions, h]
  · intro j _ hj
    simp [directions, hj]
  · simp

/-- Direct sum of count-controlled reflections, fixing all padding states. -/
def prepare (d : ℕ) (v : K → A → ℝ) :
    Matrix (K × PrepLabel A d) (K × PrepLabel A d) ℂ :=
  1 - directions d v * (directions d v)ᴴ

theorem prepare_unitary (d : ℕ) (v : K → A → ℝ) (hv : ∀ k, ∑ a, (v k a)^2 = 1) :
    prepare d v ∈ Matrix.unitaryGroup (K × PrepLabel A d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  unfold prepare
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, sub_mul, one_mul, mul_sub, mul_one,
    Matrix.mul_assoc, ← Matrix.mul_assoc (directions d v)ᴴ, directions_gram d v hv,
    Matrix.add_mul, Matrix.one_mul, Matrix.mul_add]
  abel

omit [Fintype A] in
theorem prepare_entry (d : ℕ) (v : K → A → ℝ) (k l : K) (x y : PrepLabel A d) :
    prepare d v (k, x) (l, y) =
      if k = l then (((if x = y then (1 : ℝ) else 0) -
        difference v k x * difference v k y : ℝ) : ℂ) else 0 := by
  simp only [prepare, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_single k]
  · by_cases h : k = l
    · subst l
      by_cases hx : x = y <;> simp [directions, hx]
    · simp [directions, h, Ne.symm h]
  · intro j _ hj
    simp [directions, Ne.symm hj]
  · simp

omit [Fintype A] in
theorem prepare_blank (d : ℕ) (v : K → A → ℝ) (k l : K) (x : PrepLabel A d) :
    prepare d v (k,x) (l,.inl none) =
      match x with
      | .inl (some a) => if k = l then (v k a : ℂ) else 0
      | _ => 0 := by
  rw [prepare_entry]
  rcases x with (_ | a) | t <;> simp [difference]

def joinRegisters (w q : ℕ) : (QubitVec w × QubitVec q) ≃ QubitVec (w + q) where
  toFun p := Fin.append p.1 p.2
  invFun z := (fun j => z (Fin.castAdd q j), fun i => z (Fin.natAdd w i))
  left_inv := fun ⟨a,b⟩ => by ext j <;> simp [Fin.append]
  right_inv := fun z => by
    funext idx
    refine Fin.addCases ?_ ?_ idx <;> intro j <;> simp [Fin.append]

variable {d w q : ℕ}

def layout (w : ℕ) (e : PrepLabel A d ≃ QubitVec q) :
    (QubitVec w × PrepLabel A d) ≃ QubitVec (w+q) :=
  (Equiv.prodCongr (Equiv.refl _) e).trans (joinRegisters w q)

def binaryPrep (e : PrepLabel A d ≃ QubitVec q) (v : QubitVec w → A → ℝ) :=
  Matrix.reindex (layout w e) (layout w e) (prepare d v)

theorem binaryPrep_unitary (e : PrepLabel A d ≃ QubitVec q) (v : QubitVec w → A → ℝ)
    (hv : ∀ k, ∑ a, (v k a)^2 = 1) :
    binaryPrep e v ∈ Matrix.unitaryGroup (QubitVec (w+q)) ℂ := by
  have hu := Matrix.mem_unitaryGroup_iff.mp (prepare_unitary d v hv)
  rw [Matrix.star_eq_conjTranspose] at hu
  rw [binaryPrep, Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    Matrix.reindex_apply, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, hu]
  ext x y
  simp [Matrix.one_apply, (layout w e).symm.injective.eq_iff]

omit [Fintype A] in
theorem binaryPrep_blank (e : PrepLabel A d ≃ QubitVec q) (v : QubitVec w → A → ℝ)
    (k l : QubitVec w) (x : PrepLabel A d) :
    binaryPrep e v (Fin.append k (e x)) (Fin.append l (e (.inl none))) =
      match x with
      | .inl (some a) => if k = l then (v k a : ℂ) else 0
      | _ => 0 := by
  change binaryPrep e v (layout w e (k,x)) (layout w e (l,.inl none)) = _
  simp only [binaryPrep, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, prepare_blank]


/-- Form one matrix entry using rational arithmetic and one rounding operation. -/
def roundedEntry (b : ℕ) (u : K → A → ℚ) (i j : K × PrepLabel A d) : FPC :=
  let x : ℚ := if i.1 = j.1 then
      (if i.2 = j.2 then 1 else 0) - difference u i.1 i.2 * difference u i.1 j.2 else 0
  (⌊x * 2^b + 1/2⌋, 0)

private lemma rounded_error (b : ℕ) (x : ℚ) (y : ℝ)
    (h : |(x:ℝ) - y| ≤ (2:ℝ)^(-(b:ℝ)) / 2) :
    ‖decodeFiniteEntry b (⌊x * 2^b + 1/2⌋, 0) - (y:ℂ)‖ ≤ (2:ℝ)^(-(b:ℝ)) := by
  let z := ⌊x * 2^b + 1/2⌋
  have h₁ : (z:ℝ) ≤ (x:ℝ)*2^b + 1/2 := by
    have hh : ((z:ℚ):ℝ) ≤ ((x * 2^b + 1/2:ℚ):ℝ) := Rat.cast_le.mpr (Int.floor_le _)
    push_cast at hh
    exact hh
  have h₂ : (x:ℝ)*2^b + 1/2 - 1 < (z:ℝ) := by
    have hh : ((x * 2^b + 1/2 - 1:ℚ):ℝ) < ((z:ℚ):ℝ) := Rat.cast_lt.mpr (Int.sub_one_lt_floor _)
    push_cast at hh
    exact hh
  have h₃ : |(z:ℝ) - (x:ℝ)*2^b| ≤ 1/2 := by
    rw [abs_le]
    constructor <;> linarith
  have he : dyadic b z - (x:ℝ) = ((z:ℝ) - (x:ℝ)*2^b) * (2:ℝ)^(-(b:ℝ)) := by
    unfold dyadic
    linear_combination (x:ℝ) * two_rpow_neg_mul_two_pow b
  have h₄ : |dyadic b z - (x:ℝ)| ≤ (1/2) * (2:ℝ)^(-(b:ℝ)) := by
    rw [he, abs_mul, abs_of_pos (two_rpow_neg_pos b)]
    exact mul_le_mul_of_nonneg_right h₃ (two_rpow_neg_pos b).le
  have hz : decodeFiniteEntry b (z,0) = (dyadic b z : ℂ) := by
    apply Complex.ext
    · rfl
    · change dyadic b 0 = 0
      simp [dyadic]
  rw [hz, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  linarith [abs_sub_le (dyadic b z) (x:ℝ) y]

omit [Fintype K] [DecidableEq K] [DecidableEq A] in
private lemma diff_bounds (v : K → A → ℝ) (u : K → A → ℚ) (k : K) (x : PrepLabel A d)
    (hv : ∑ a, (v k a)^2 = 1) {δ : ℝ} (hδ : 0 ≤ δ)
    (hu : ∀ a, |(u k a:ℝ) - v k a| ≤ δ) :
    |difference v k x| ≤ 1 ∧ |(difference (R:=ℚ) u k x:ℝ) - difference v k x| ≤ δ := by
  rcases x with (_ | a) | t
  · simp [difference, hδ]
  · have ha : (v k a)^2 ≤ 1 := by
      rw [← hv]
      exact Finset.single_le_sum (f := fun i => (v k i)^2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ a)
    simp only [difference, Rat.cast_neg, abs_neg, neg_sub_neg, abs_sub_comm (v k a)]
    exact ⟨by nlinarith [sq_abs (v k a)], hu a⟩
  · simp [difference, hδ]

private lemma product_error {a b x y δ : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hx : |x - a| ≤ δ) (hy : |y - b| ≤ δ) (hδ : δ ≤ 1) :
    |x*y - a*b| ≤ 3*δ := by
  have hx' : |x| ≤ 2 := by linarith [abs_sub_abs_le_abs_sub x a]
  calc
    _ = |x*(y-b) + (x-a)*b| := by ring_nf
    _ ≤ |x| * |y-b| + |x-a| * |b| := by simpa only [abs_mul] using abs_add_le (x*(y-b)) ((x-a)*b)
    _ ≤ 2*δ + δ*1 := add_le_add
      (mul_le_mul hx' hy (abs_nonneg _) (by norm_num))
      (mul_le_mul hx hb (abs_nonneg _) ((abs_nonneg _).trans hx))
    _ = _ := by ring

theorem roundedEntry_spec (b : ℕ) (v : K → A → ℝ) (u : K → A → ℚ)
    (hv : ∀ k, ∑ a, (v k a)^2 = 1)
    (hu : ∀ k a, |(u k a:ℝ) - v k a| ≤ (2:ℝ)^(-((b+4:ℕ):ℝ)))
    (i j : K × PrepLabel A d) :
    ‖decodeFiniteEntry b (roundedEntry b u i j) - prepare d v i j‖ ≤ (2:ℝ)^(-(b:ℝ)) := by
  rcases i with ⟨k,x⟩
  rcases j with ⟨l,y⟩
  rw [prepare_entry]
  by_cases h : k = l
  · subst l
    simp only [roundedEntry, ↓reduceIte]
    apply rounded_error
    obtain ⟨ha,hx⟩ := diff_bounds v u k x (hv k) (two_rpow_neg_pos _).le (hu k)
    obtain ⟨hb,hy⟩ := diff_bounds v u k y (hv k) (two_rpow_neg_pos _).le (hu k)
    have he := product_error ha hb hx hy (two_rpow_neg_le_one _)
    have hp : (2:ℝ)^(-((b+4:ℕ):ℝ)) = (2:ℝ)^(-(b:ℝ)) / 16 := by
      rw [two_rpow_neg_eq_inv, two_rpow_neg_eq_inv, pow_add]
      ring
    rw [hp] at he
    have hcast : ((if x = y then 1 else 0 : ℚ) : ℝ) = (if x = y then 1 else 0 : ℝ) := by split <;> simp
    rw [Rat.cast_sub, Rat.cast_mul, hcast]
    rw [sub_sub_sub_cancel_left, abs_sub_comm]
    linarith [abs_nonneg ((difference (R:=ℚ) u k x:ℝ) * (difference (R:=ℚ) u k y:ℝ) -
      difference v k x * difference v k y)]
  · rw [ite_eq_right h, ← Complex.ofReal_zero]
    simp only [roundedEntry, ite_eq_right h]
    apply rounded_error
    simp only [Rat.cast_zero, sub_self, abs_zero]
    positivity


/-- Finite matrix supplied to the published synthesis algorithm. -/
def prepInput (b : ℕ) (e : PrepLabel A d ≃ QubitVec q) (u : QubitVec w → A → ℚ) :
    FiniteEntryMat (w+q) b :=
  Matrix.of fun i j => roundedEntry b u ((layout w e).symm i) ((layout w e).symm j)

/-- The controller uses the rational table only. The same word works for
every family of normalized real vectors satisfying the input tolerance. -/
theorem compilePrep (p : ℕ) (hp : 1 ≤ p) (e : PrepLabel A d ≃ QubitVec q)
    (v : QubitVec w → A → ℝ) (u : QubitVec w → A → ℚ)
    (hv : ∀ k, ∑ a, (v k a)^2 = 1)
    (hu : ∀ k a, |(u k a:ℝ) - v k a| ≤ (2:ℝ)^(-((finiteEntryBits (w+q) p + 4:ℕ):ℝ))) :
    let input := prepInput (finiteEntryBits (w+q) p) e u
    let word := finiteSynth (w+q) p input
    word.length ≤ finiteSynthSteps (w+q) p input ∧
    (finiteSynthSteps (w+q) p input : ℝ) ≤
      finiteConstC * ((2:ℝ)^(w+q))^finitePolyDeg * (p:ℝ)^finitePolyDeg ∧
    ∃ φ : ℝ, ‖Complex.exp (Complex.I * (φ:ℂ)) • evalCliffordTWord word -
      binaryPrep e v‖ ≤ (2:ℝ)^(-(p:ℝ)) := by
  let input := prepInput (finiteEntryBits (w+q) p) e u
  obtain ⟨_, hs, _, hl, ha⟩ := finiteSynth_uniform_spec (w+q) p hp input
  refine ⟨hl, le_trans (Nat.cast_le.mpr hs) (finiteBitOps_poly _ _ hp), ?_⟩
  apply ha _ (binaryPrep_unitary e v hv)
  intro i j
  exact roundedEntry_spec _ v u hv hu ((layout w e).symm i) ((layout w e).symm j)

def prepWidth (m : ℕ) := Nat.log 2 (m+1) + 1

def prepPadding (m : ℕ) := 2^(prepWidth m) - (m+1)

theorem prepWidth_spec (m : ℕ) :
    m+1 ≤ 2^(prepWidth m) ∧ 2^(prepWidth m) ≤ 2*(m+1) := by
  constructor
  · exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (m+1)).le
  · rw [prepWidth, pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 (by omega))

/-- Convert a label to its binary code, reserving code zero for the blank. -/
def prepEncoding {m : ℕ} (f : A ≃ Fin m) :
    PrepLabel A (prepPadding m) ≃ QubitVec (prepWidth m) :=
  let g : Option A ≃ Fin (m+1) := (Equiv.optionCongr f).trans (finSuccEquiv m).symm
  let h : m+1 + prepPadding m = 2^(prepWidth m) := Nat.add_sub_of_le (prepWidth_spec m).1
  (Equiv.sumCongr g (Equiv.refl _)).trans
    (finSumFinEquiv.trans ((finCongr h).trans (finQubitEquiv _)))

def binEncoding (n : ℕ) : PrepLabel (Fin n × Bool) (prepPadding (n*2)) ≃
    QubitVec (prepWidth (n*2)) :=
  prepEncoding ((Equiv.prodCongr (Equiv.refl _) finTwoEquiv.symm).trans finProdFinEquiv)

theorem prepDimension_bound (N n : ℕ) :
    2^(prepWidth N + prepWidth (n*2)) ≤ 4*(N+1)*(n*2+1) := by
  rw [pow_add]
  exact (Nat.mul_le_mul (prepWidth_spec N).2 (prepWidth_spec _).2).trans_eq (by ring)

private lemma finQubit_blank (q : ℕ) : finQubitEquiv q 0 = (0 : QubitVec q) := by
  induction q with
  | zero => funext i; exact Fin.elim0 i
  | succ q ih =>
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [finQubitEquiv]
    · simp [finQubitEquiv, ih]

omit [Fintype A] [DecidableEq A] in
theorem prepEncoding_blank {m : ℕ} (f : A ≃ Fin m) :
    prepEncoding f (.inl none) = (0 : QubitVec (prepWidth m)) := by
  unfold prepEncoding
  dsimp only [Equiv.trans_apply]
  rw [← finQubit_blank]
  congr 1

end WUP.NoisyAverages
