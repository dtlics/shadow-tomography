import WUP.Paper.PointerCompile

/-!
# Integer generation of the finite pointer matrix

The coordinates and both support endpoints are public. Each supported entry
uses two dyadic coefficients, a signed product, an exact half-unit offset and
arithmetic right shifts. The output agrees entry by entry with the rational
table supplied to the synthesis theorem, including ties and negative entries.
-/

namespace WUP.NoisyAverages

open WUP.Foundations Matrix

set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

/-- Precision of a numerator for a matrix entry with b fractional bits. -/
def inputBits (b : ℕ) := coeffBits (b+4)

def discardedBits (b : ℕ) := 3*b + 32

private lemma bits_balance (b : ℕ) : b + discardedBits b = inputBits b + inputBits b := by
  unfold discardedBits inputBits coeffBits
  omega

def shiftC (W : ℕ) : ℕ → ℤ → SynthComp ℤ
  | 0, x => .pure x
  | n+1, x => (shiftC W n x).bind (fpHalfC W)

theorem shiftC_val (W n : ℕ) (x : ℤ) :
    (shiftC W n x).val = x / (2:ℤ)^n := by
  induction n with
  | zero => simp [shiftC]
  | succ n ih =>
    rw [shiftC, SynthComp.bind_val, ih, pow_succ, ← Int.ediv_ediv_of_nonneg (by positivity)]
    rfl

theorem shiftC_steps (W n : ℕ) (x : ℤ) :
    (shiftC W n x).steps = n * (4 * (W+16)) := by
  induction n with
  | zero => simp [shiftC]
  | succ n ih =>
    simp only [shiftC, SynthComp.bind_steps, fpHalfC, ih, Nat.succ_mul]

def productBits (b : ℕ) := inputBits b + 3

def outerC (b : ℕ) (diag : Bool) (a c : ℤ) : SynthComp ℤ :=
  let W := 2 * productBits b
  let m := angleMul (inputBits b + 1) a c
  let prod := intWordToInt m.val
  (SynthComp.mk prod m.steps).bind fun z =>
  (fpSubC W (fpHalf (discardedBits b)) z).bind fun u =>
  (shiftC W (discardedBits b) u).bind fun t =>
  fpAddC W (if diag then fpOne b else 0) t

def outerBudget (b : ℕ) :=
  32 * productBits b ^ 2 + 32 * productBits b +
    (16 + 4 * discardedBits b) * (2 * productBits b + 16)

theorem outerC_steps (b : ℕ) (diag : Bool) (a c : ℤ) :
    (outerC b diag a c).steps ≤ outerBudget b := by
  simp only [outerC, SynthComp.bind_steps, fpSubC, fpAddC, shiftC_steps]
  refine (Nat.add_le_add_right (intMul_steps_le _ _ _) _).trans_eq ?_
  unfold outerBudget productBits
  rw [show inputBits b + 1 + 2 = inputBits b + 3 by omega]
  ring

private lemma rounded_identity (b : ℕ) (a c : ℤ) (diag : Bool) :
    (if diag then fpOne b else 0) +
      (fpHalf (discardedBits b) - a*c) / (2:ℤ)^discardedBits b =
    ⌊((if diag then 1 else 0 : ℚ) -
      ((a:ℚ) / 2^inputBits b) * ((c:ℚ) / 2^inputBits b)) * 2^b + 1/2⌋ := by
  let D := discardedBits b
  have hD : D-1+1 = D := by unfold D discardedBits; omega
  have he : ((if diag then 1 else 0 : ℚ) -
      ((a:ℚ) / 2^inputBits b) * ((c:ℚ) / 2^inputBits b)) * 2^b + 1/2 =
      (((if diag then fpOne b else 0 : ℤ) : ℚ)) +
      ((fpHalf D - a*c : ℤ) : ℚ) / ((2^D : ℕ) : ℚ) := by
    have hh : (2:ℚ)^(D-1) * 2 = 2^D := by rw [← pow_succ, hD]
    have hp : (2:ℚ)^b * 2^D = 2^inputBits b * 2^inputBits b := by
      rw [← pow_add, ← pow_add, bits_balance]
    have hc : ((if diag then fpOne b else 0 : ℤ) : ℚ) =
        (if diag then 1 else 0 : ℚ) * 2^b := by cases diag <;> simp [fpOne]
    rw [hc]
    unfold fpHalf
    push_cast
    rw [div_mul_div_comm, ← hp]
    field_simp
    linear_combination -hh
  rw [he, Int.floor_intCast_add, Int.floor_div_natCast, Int.floor_intCast]
  simp only [Nat.cast_pow, Nat.cast_ofNat, D]

theorem outerC_val (b : ℕ) (diag : Bool) (a c : ℤ)
    (ha : |a| ≤ (2:ℤ)^(inputBits b+1)) (hc : |c| ≤ (2:ℤ)^(inputBits b+1)) :
    (outerC b diag a c).val =
    ⌊((if diag then 1 else 0 : ℚ) -
      ((a:ℚ) / 2^inputBits b) * ((c:ℚ) / 2^inputBits b)) * 2^b + 1/2⌋ := by
  have h (z : ℤ) (hz : |z| ≤ (2:ℤ)^(inputBits b+1)) :
      intWordToInt (intToWord (inputBits b+1+2) z) = z := by
    have hpow : (2:ℤ)^(inputBits b+1) < (2:ℤ)^(inputBits b+1+1) := by
      rw [pow_succ _ (inputBits b+1)]
      linarith [show (0:ℤ) < 2^(inputBits b+1) by positivity]
    exact intWordToInt_intToWord (w := inputBits b+1+1)
      (by linarith [(abs_le.mp hz).1]) (by linarith [(abs_le.mp hz).2])
  simp only [outerC, SynthComp.bind_val, angleMul, intMul_spec, h a ha, h c hc,
    fpSubC_val, fpAddC_val, shiftC_val]
  exact rounded_identity b a c diag

/-- Aggregate of the verified Machin, angle-encoding, trigonometric and
fixed-point subroutines in PointerNumeric. -/
def coefficientC (B r : ℕ) (n : ℤ) (q : Bool) : SynthComp ℤ :=
  ⟨(finishAngleC B r n q).val, coefficientOps B r n q +
    angleEncodingOps B r n (4*r) + angleEncodingOps B r 1 (2*r)⟩

def coefficientBudget (B r : ℕ) : ℕ :=
  let L := angleBits B r
  210 * (13 + 2 * (B+3)) * (56 + 6 * (B+3))^2 +
    100000000 * L^3 + 160 * (B+16)^2 + 16 * (B+16) +
    128 * (L+2)^2 + 128 * (L+2)

/-- Support test and midpoint arithmetic. With bin number i and count k,
the supported bins satisfy k ≤ i < k + 2r. -/
def binC (W B r k i : ℕ) (q : Bool) : SynthComp ℤ :=
  (fpDoubleC W r).bind fun twoR =>
  (fpAddC W k twoR).bind fun stop =>
  (fpCmpLeC W k i).bind fun lower =>
  (fpCmpLeC W stop i).bind fun upper =>
  if lower && !upper then
    (fpSubC W i r).bind fun left =>
    (fpSubC W k left).bind fun gap =>
    (fpDoubleC W gap).bind fun twice =>
    (fpSubC W twice 1).bind fun num =>
    (coefficientC B r num q).bind (fpNegC W)
  else .pure 0

def vectorBudget (W B r : ℕ) := 64 * (W+16) + coefficientBudget B r

theorem binC_val (W b r k i : ℕ) (q : Bool) :
    (binC W (inputBits b) r k i q).val =
      -hatInt r k ((i:ℤ) - r) q (b+4) := by
  have he : (decide ((k:ℤ) ≤ i) && !decide ((k:ℤ) + 2*r ≤ i)) = true ↔
      (k:ℤ) - r ≤ (i:ℤ) - r ∧ (i:ℤ) - r + 1 ≤ (k:ℤ) + r := by
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
    omega
  simp only [binC, SynthComp.bind_val, fpDoubleC, fpAddC, fpCmpLeC, he, hatInt]
  split
  · simp only [SynthComp.bind_val, fpSubC, coefficientC, fpNegC, finishAngleC_val,
      inputBits]
  · simp

theorem binC_steps (W B r k i : ℕ) (q : Bool) (hr : 0 < r) :
    (binC W B r k i q).steps ≤ vectorBudget W B r := by
  simp only [binC, SynthComp.bind_steps, fpDoubleC, fpAddC, fpCmpLeC,
    Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
  unfold vectorBudget
  split
  · rename_i h
    have hn : |2*((k:ℤ) - ((i:ℤ)-r)) - 1| ≤ ((4*r : ℕ) : ℤ) := by rw [abs_le]; omega
    have hc : (coefficientC B r (2*((k:ℤ) - ((i:ℤ)-r)) - 1) q).steps ≤ coefficientBudget B r :=
      coefficient_total_bound _ _ _ _ hr hn
    simp only [SynthComp.bind_steps, fpSubC, fpNegC]
    omega
  · simp only [SynthComp.pure_steps]
    omega

abbrev PointerLabel (N r : ℕ) :=
  PrepLabel (Fin (N+2*r) × Bool) (prepPadding ((N+2*r)*2))

abbrev PointerIndex (N r : ℕ) := QubitVec (prepWidth N) × PointerLabel N r

def directionC (N r b k : ℕ) : PointerLabel N r → SynthComp ℤ
  | .inl none => .pure (fpOne (inputBits b))
  | .inl (some (i,q)) => binC (pointerBits N r + 3) (inputBits b) r k i.val q
  | .inr _ => .pure 0

theorem directionC_steps (N r b k : ℕ) (x : PointerLabel N r) (hr : 0 < r) :
    (directionC N r b k x).steps ≤ vectorBudget (pointerBits N r + 3) (inputBits b) r := by
  rcases x with (_ | ⟨i,q⟩) | t
  · exact Nat.zero_le _
  · exact binC_steps _ _ _ _ _ _ hr
  · exact Nat.zero_le _

abbrev entryPrecision (N r p : ℕ) := finiteEntryBits (pointerBits N r) p

theorem directionC_val (N r p : ℕ) (k : QubitVec (prepWidth N)) (x : PointerLabel N r) :
    let b := entryPrecision N r p
    ((directionC N r b (decodeCount N k).val x).val : ℚ) / 2^inputBits b =
      difference (finiteValues N r p) k x := by
  intro b
  rcases x with (_ | ⟨i,q⟩) | t
  · simp [directionC, fpOne, difference]
  · rw [directionC, binC_val, Int.cast_neg, neg_div]
    rfl
  · simp [directionC, difference]

theorem directionC_bound (N r p : ℕ) (k : QubitVec (prepWidth N)) (x : PointerLabel N r)
    (hr : 0 < r) :
    let b := entryPrecision N r p
    |(directionC N r b (decodeCount N k).val x).val| ≤ (2:ℤ)^(inputBits b+1) := by
  intro b
  have hd : |((difference (finiteValues N r p) k x : ℚ) : ℝ)| ≤ 2 := by
    rcases x with (_ | a) | t
    · norm_num [difference]
    · have hnorm := idealValues_norm N hr k
      have ha : (idealValues N r k a)^2 ≤ 1 := by
        rw [← hnorm]
        exact Finset.single_le_sum (f := fun i => (idealValues N r k i)^2)
          (fun i _ => sq_nonneg _) (Finset.mem_univ a)
      have hv : |idealValues N r k a| ≤ 1 := by nlinarith [sq_abs (idealValues N r k a)]
      have hu : |(finiteValues N r p k a:ℝ) - idealValues N r k a| ≤ 1 :=
        (hat_spec hr _ _ _ _).trans (two_rpow_neg_le_one _)
      simp only [difference, Rat.cast_neg, abs_neg]
      linarith [abs_sub_abs_le_abs_sub (finiteValues N r p k a:ℝ) (idealValues N r k a)]
    · norm_num [difference]
  rw [← directionC_val] at hd
  push_cast at hd
  rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^inputBits (entryPrecision N r p)),
    div_le_iff₀ (by positivity)] at hd
  rw [pow_succ']
  exact_mod_cast hd

/-- Executable integer computation for a public pair of coordinates.
The off-block entries are hardwired zero. -/
def entryC (N r b k : ℕ) (same : Bool) (x y : PointerLabel N r) : SynthComp ℤ :=
  if same then
    (directionC N r b k x).bind fun a =>
    (directionC N r b k y).bind fun c =>
    outerC b (decide (x = y)) a c
  else .pure 0

def entryBudget (N r b : ℕ) :=
  2 * vectorBudget (pointerBits N r + 3) (inputBits b) r + outerBudget b

theorem entryC_steps (N r b k : ℕ) (same : Bool) (x y : PointerLabel N r) (hr : 0 < r) :
    (entryC N r b k same x y).steps ≤ entryBudget N r b := by
  unfold entryC
  split
  · rw [SynthComp.bind_steps, SynthComp.bind_steps]
    refine (Nat.add_le_add (directionC_steps _ _ _ _ x hr)
      (Nat.add_le_add (directionC_steps _ _ _ _ y hr) (outerC_steps _ _ _ _))).trans_eq ?_
    unfold entryBudget
    ring
  · exact Nat.zero_le _

theorem entryC_val (N r p : ℕ) (hr : 0 < r) (k l : QubitVec (prepWidth N))
    (x y : PointerLabel N r) :
    let b := entryPrecision N r p
    ((entryC N r b (decodeCount N k).val (decide (k=l)) x y).val, (0:ℤ)) =
      roundedEntry b (finiteValues N r p) (k,x) (l,y) := by
  intro b
  by_cases h : k = l
  · simp only [entryC, decide_eq_true_eq, ite_eq_left h, SynthComp.bind_val]
    rw [outerC_val _ _ _ _ (directionC_bound N r p k x hr) (directionC_bound N r p k y hr)]
    rw [directionC_val, directionC_val]
    simp only [roundedEntry, b, h, decide_eq_true_eq, ↓reduceIte]
  · have hhalf : ⌊(2:ℚ)⁻¹⌋ = 0 := by rw [Int.floor_eq_iff]; norm_num
    simp [roundedEntry, entryC, h, hhalf]

/-- The public enumeration uses the same count and label ordering as the circuit. -/
def pointerLayout (N r : ℕ) : PointerIndex N r ≃ QubitVec (pointerBits N r) :=
  layout (prepWidth N) (binEncoding (N+2*r))

def tableCell (N r p : ℕ) (i j : QubitVec (pointerBits N r)) : SynthComp ℤ :=
  let x := (pointerLayout N r).symm i
  let y := (pointerLayout N r).symm j
  entryC N r (entryPrecision N r p) (decodeCount N x.1).val (decide (x.1 = y.1)) x.2 y.2

def entryTable (N r p : ℕ) : FiniteEntryMat (pointerBits N r) (entryPrecision N r p) :=
  Matrix.of fun i j => ((tableCell N r p i j).val, 0)

def entryTableSteps (N r p : ℕ) :=
  ∑ i : QubitVec (pointerBits N r), ∑ j : QubitVec (pointerBits N r),
    (tableCell N r p i j).steps

theorem entryTable_eq (N r p : ℕ) (hr : 0 < r) :
    entryTable N r p = pointerInput N r p := by
  apply Matrix.ext
  intro i j
  let x := (pointerLayout N r).symm i
  let y := (pointerLayout N r).symm j
  exact entryC_val N r p hr x.1 y.1 x.2 y.2

theorem pointerCard (N r : ℕ) :
    Fintype.card (QubitVec (pointerBits N r)) ≤ 4*(N+1)*((N+2*r)*2+1) := by
  rw [← Fintype.card_congr (finQubitEquiv (pointerBits N r)), Fintype.card_fin]
  exact prepDimension_bound N (N+2*r)

/-- Total cost over all pairs of public register indices. The bound includes
the support tests, both coefficient evaluations, the signed outer product
and rounding. The public labels use the fixed layout bijection. -/
theorem pointer_entries (N r p : ℕ) (hr : 0 < r) :
    let b := p + 8 * pointerBits N r + 32
    let D := 4*(N+1)*((N+2*r)*2+1)
    entryTable N r p = pointerInput N r p ∧
    Fintype.card (PointerIndex N r) ≤ D ∧
    entryTableSteps N r p ≤ D^2 * entryBudget N r b := by
  intro b D
  have hc := pointerCard N r
  refine ⟨entryTable_eq _ _ _ hr, (Fintype.card_congr (pointerLayout N r)).trans_le hc, ?_⟩
  let I := QubitVec (pointerBits N r)
  calc
    entryTableSteps N r p ≤ ∑ _i : I, ∑ _j : I, entryBudget N r b := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      exact entryC_steps _ _ _ _ _ _ _ hr
    _ = Fintype.card I ^ 2 * entryBudget N r b := by simp [sq, mul_assoc]
    _ ≤ D^2 * entryBudget N r b := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hc 2)

/-- The widths used for public support coordinates suffice for the stop
index, the shifted bin endpoint, and the doubled signed midpoint numerator. -/
theorem bin_index_width (N r : ℕ) (k : Fin (N+1)) (i : Fin (N+2*r)) :
    let W := pointerBits N r + 3
    (k.val:ℤ) + 2*r < 2^W ∧
    |(i.val:ℤ) - r| < 2^W ∧
    |2*((k.val:ℤ) - ((i.val:ℤ) - r)) - 1| < 2^W := by
  intro W
  have hw : N + 2*r < 2^pointerBits N r := by
    have h := (prepWidth_spec ((N+2*r)*2)).1
    have he : 2^pointerWidth N r ≤ 2^pointerBits N r :=
      Nat.pow_le_pow_right (by decide) (by unfold pointerBits; omega)
    change (N+2*r)*2+1 ≤ 2^pointerWidth N r at h
    omega
  have hw' : (N:ℤ) + 2*r < 2^pointerBits N r := by exact_mod_cast hw
  unfold W
  rw [pow_add, abs_lt, abs_lt]
  norm_num
  omega

end WUP.NoisyAverages
