import WUP.GeneralTomography.CompiledSpaceCore
import WUP.Foundations.BitCost

/-!
# Word-level feedback sufficient statistics

For each step and coordinate we accumulate two unsigned integers: the number
of positive signs and the sum of the cell indices. The circuit takes the
unpacked sign and cell words in coordinate order. Its layout depends only
on the public dimensions. The real-valued decoding formulas below specify
the meaning of the two words, and are not used by the circuit.
-/

namespace WUP.GeneralTomography.FeedbackWords
open WUP.Foundations WUP.InfoGain WUP.FeedbackInfo WUP.BlockEncoding

set_option maxHeartbeats 1000000

/-- Fixed-width ripple reduction, carrying the computed cost of each summand. -/
def reduce (w : ℕ) : (n : ℕ) → (Fin n → BitComp (BitWord w)) → BitComp (BitWord w)
  | 0, _ => BitComp.pure (zeroWord w)
  | n + 1, x =>
    (reduce w n fun i => x i.castSucc).bind fun a =>
      (x (Fin.last n)).bind fun b => (rippleAdd w a b false).map Prod.fst

lemma reduce_steps {w n c : ℕ} (x : Fin n → BitComp (BitWord w))
    (h : ∀ i, (x i).steps ≤ c) : (reduce w n x).steps ≤ n * (c + 5*w) := by
  induction n with
  | zero => simp [reduce]
  | succ n ih =>
    simp only [reduce, BitComp.bind_steps, BitComp.map_steps, rippleAdd_steps]
    rw [Nat.succ_mul n]
    exact Nat.add_le_add (ih (fun i => x i.castSucc) (fun i => h i.castSucc))
      (Nat.add_le_add_right (h _) _)

/-- The bound on the entire unsigned sum implies that every prefix addition
also fits the allocated register. -/
lemma reduce_val {w n : ℕ} (x : Fin n → BitComp (BitWord w))
    (h : ∑ i, wordToNat (x i).val < 2^w) :
    wordToNat (reduce w n x).val = ∑ i, wordToNat (x i).val := by
  induction n with
  | zero => simp [reduce, wordToNat_zeroWord]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc] at h ⊢
    let y := fun i : Fin n => x i.castSucc
    have hprev := ih y (by exact lt_of_le_of_lt (Nat.le_add_right _ _) h)
    have hs := rippleAdd_spec w (reduce w n y).val (x (Fin.last n)).val false
    rw [hprev] at hs
    simp only [Bool.toNat_false, Nat.add_zero] at hs
    change wordToNat (rippleAdd w (reduce w n y).val (x (Fin.last n)).val false).val.1 =
      ∑ i, wordToNat (y i).val + wordToNat (x (Fin.last n)).val
    cases hc : (rippleAdd w (reduce w n y).val (x (Fin.last n)).val false).val.2 <;>
      rw [hc] at hs <;> simp at hs
    · exact hs
    · unfold y at hs
      omega

def rectangle (w b l : ℕ) (x : Fin b → Fin l → BitComp (BitWord w)) :=
  reduce w b fun i => reduce w l (x i)

lemma rectangle_spec {w b l c v : ℕ} (x : Fin b → Fin l → BitComp (BitWord w))
    (hx : ∀ i j, wordToNat (x i j).val ≤ v) (hb : 1 ≤ b) (hw : b*(l*v) < 2^w)
    (hc : ∀ i j, (x i j).steps ≤ c) :
    wordToNat (rectangle w b l x).val = ∑ i, ∑ j, wordToNat (x i j).val ∧
    (rectangle w b l x).steps ≤ b * (l*(c+5*w) + 5*w) := by
  have hrow (i : Fin b) : ∑ j, wordToNat (x i j).val ≤ l*v := by
    simpa using (Finset.sum_le_sum (s:=Finset.univ) fun j _ => hx i j)
  have hrow' (i : Fin b) : wordToNat (reduce w l (x i)).val = ∑ j, wordToNat (x i j).val :=
    reduce_val _ ((hrow i).trans_lt ((Nat.le_mul_of_pos_left _ hb).trans_lt hw))
  unfold rectangle
  refine ⟨?_, reduce_steps _ (fun i => reduce_steps _ (hc i))⟩
  rw [reduce_val]
  · simp_rw [hrow']
  · simp_rw [hrow']
    exact lt_of_le_of_lt (by simpa using
      (Finset.sum_le_sum (s:=Finset.univ) fun i _ => hrow i)) hw

abbrev Totals (w : ℕ) := BitWord w × BitWord w

def count (w b l : ℕ) (x : Fin b → Fin l → Bool × BitWord w) : BitComp (Totals w) :=
  (rectangle w b l (fun i j => wordMux w (x i j).1 (natToWord w 1) (zeroWord w))).bind fun s =>
    (rectangle w b l (fun i j => BitComp.pure (x i j).2)).map (Prod.mk s)

def width (v : ℕ) := Nat.clog 2 (v^3 + 1)
lemma fits (v : ℕ) : v^3 < 2^width v := Nat.le_pow_clog (by norm_num) _
lemma fits_one {v : ℕ} (hv : 1 ≤ v) : v < 2^width v :=
  lt_of_le_of_lt (by simpa using (Nat.pow_le_pow_right hv (by decide : 1 ≤ 3))) (fits v)

theorem count_spec {v b l : ℕ} (x : Fin b → Fin l → Bool × BitWord (width v))
    (hb : 1 ≤ b) (hbv : b ≤ v) (hlv : l ≤ v) (hx : ∀ i j, wordToNat (x i j).2 ≤ v) :
    let a := count (width v) b l x
    wordToNat a.val.1 = ∑ i, ∑ j, (x i j).1.toNat ∧
    wordToNat a.val.2 = ∑ i, ∑ j, wordToNat (x i j).2 ∧
    a.steps ≤ b * (l * (11 * width v) + 10 * width v) := by
  intro a
  have hv := hb.trans hbv
  have hw : b * (l * v) < 2^width v := by
    refine lt_of_le_of_lt ?_ (fits v)
    rw [show v^3 = v*(v*v) by ring]
    gcongr
  let s := fun i j => wordMux (width v) (x i j).1 (natToWord (width v) 1) (zeroWord (width v))
  have hs (i j) : wordToNat (s i j).val = (x i j).1.toNat := by
    unfold s
    rw [wordMux_val]
    cases (x i j).1 <;> simp [wordToNat_zeroWord, wordToNat_natToWord_of_lt (hv.trans_lt (fits_one hv))]
  obtain ⟨hs1,hs2⟩ := rectangle_spec s (fun i j => by rw [hs]; cases (x i j).1 <;> simp [hv])
    hb hw (fun i j => (wordMux_steps _ _ _ _).le)
  obtain ⟨hc1,hc2⟩ := rectangle_spec (fun i j => BitComp.pure (x i j).2) hx hb hw
    (c:=0) (fun _ _ => le_rfl)
  simp_rw [hs] at hs1
  exact ⟨hs1, hc1, (Nat.add_le_add hs2 hc2).trans (by ring_nf; omega)⟩



/-- One fixed family for all arrays with these public dimensions. The input
values never control the iteration counts or the addressing. -/
def collect (t m v : ℕ) (b : Fin t → ℕ) (l : Fin t → Fin m → ℕ)
    (x : ∀ j i, Fin (b j) → Fin (l j i) → Bool × BitWord (width v)) :=
  BitComp.mapFin t fun j => BitComp.mapFin m fun i => count (width v) _ _ (x j i)

noncomputable section

variable {d : Type} [Fintype d] [DecidableEq d] {r g M B : ℕ} {γ : ℝ}
variable (S : StateIndepFeedbackSpec d r g M B γ)

structure Fits (v : ℕ) : Prop where
  positive : 1 ≤ v
  steps : g * rotStep r γ + 1 ≤ v
  coords : M ≤ v
  batches : ∀ j : Fin (g * rotStep r γ + 1), 1 ≤ S.B_nat j.val ∧ S.B_nat j.val ≤ v
  slots : ∀ j : Fin (g * rotStep r γ + 1), ∀ i, S.N_cnt j.val i ≤ v
  cells : ∀ j : Fin (g * rotStep r γ + 1), ∀ i, S.M_cell j.val i ≤ v

variable {t v : ℕ}

/-- Input encoding only, obtained by grouping the slot wires by coordinate
and zero-extending each cell index to the public register width. -/
def tape (v : ℕ) (h : DepPrefix S.StepOut t)
    (j : Fin t) (i : Fin M) (u : Fin (S.B_nat j.val)) (a : Fin (S.N_cnt j.val i)) :
    Bool × BitWord (width v) :=
  let z := depGet j.val j.isLt h u (S.shotEquiv j.val ⟨i,a⟩)
  (z.1, natToWord (width v) z.2.val)

def program (v : ℕ) (h : DepPrefix S.StepOut t) :=
  collect t M v (fun j => S.B_nat j.val) (fun j => S.N_cnt j.val) (tape S v h)

def positiveSum (h : DepPrefix S.StepOut t) (j : Fin t) (i : Fin M) :=
  ∑ u, ∑ a, (depGet j.val j.isLt h u (S.shotEquiv j.val ⟨i,a⟩)).1.toNat

def cellSum (h : DepPrefix S.StepOut t) (j : Fin t) (i : Fin M) :=
  ∑ u, ∑ a, (depGet j.val j.isLt h u (S.shotEquiv j.val ⟨i,a⟩)).2.val

theorem program_spec (hv : Fits S v) (ht : t ≤ g * rotStep r γ + 1) (h : DepPrefix S.StepOut t) :
    (program S v h).steps ≤ v * (v * (v * (v * (11 * width v) + 10 * width v))) ∧
    ∀ j i, wordToNat ((program S v h).val j i).1 = positiveSum S h j i ∧
      wordToNat ((program S v h).val j i).2 = cellSum S h j i := by
  have hword (j : Fin t) (i : Fin M) (u a) :
      wordToNat (tape S v h j i u a).2 =
        (depGet j.val j.isLt h u (S.shotEquiv j.val ⟨i,a⟩)).2.val ∧
      wordToNat (tape S v h j i u a).2 ≤ v := by
    let q := S.shotEquiv j.val ⟨i,a⟩
    have hu := (depGet j.val j.isLt h u q).2.isLt.trans_le
      (hv.cells ⟨j.val, j.isLt.trans_le ht⟩ (S.shotCoord j.val q))
    have he := wordToNat_natToWord_of_lt (hu.trans (fits_one hv.positive))
    exact ⟨he, he.trans_le hu.le⟩
  have hs (j : Fin t) (i : Fin M) :=
    count_spec (tape S v h j i) (hv.batches ⟨j.val,j.isLt.trans_le ht⟩).1
      (hv.batches ⟨j.val,j.isLt.trans_le ht⟩).2 (hv.slots ⟨j.val,j.isLt.trans_le ht⟩ i)
      (fun u a => (hword j i u a).2)
  unfold program collect
  constructor
  · refine le_trans (BitComp.mapFin_steps_le _ _ (v * (v * (v * (11 * width v) + 10 * width v))) ?_)
      (Nat.mul_le_mul_right _ (ht.trans hv.steps))
    intro j
    refine le_trans (BitComp.mapFin_steps_le _ _ (v * (v * (11 * width v) + 10 * width v)) ?_)
      (Nat.mul_le_mul_right _ hv.coords)
    intro i
    refine (hs j i).2.2.trans ?_
    have hb := (hv.batches ⟨j.val,j.isLt.trans_le ht⟩).2
    have hl := hv.slots ⟨j.val,j.isLt.trans_le ht⟩ i
    gcongr
  · intro j i
    rw [BitComp.mapFin_val, BitComp.mapFin_val]
    refine ⟨(hs j i).1, (hs j i).2.1.trans ?_⟩
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun a _ => (hword j i u a).1

private lemma group (k : ℕ) (i : Fin M) (f : Fin (S.S_shot k) → ℝ) :
    ∑ q ∈ Finset.univ.filter (fun q => S.shotCoord k q = i), f q =
    ∑ a : Fin (S.N_cnt k i), f (S.shotEquiv k ⟨i,a⟩) := by
  rw [Finset.sum_filter, ← Equiv.sum_comp (S.shotEquiv k), Fintype.sum_sigma]
  simp only [StateIndepFeedbackSpec.shotCoord, Equiv.symm_apply_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro i' _ hne
    simp [hne]
  · simp

def signTotal {w : ℕ} (b l : ℕ) (z : Totals w) : ℝ :=
  2 * (wordToNat z.1:ℝ) - (b:ℝ) * l

def ditherTotal {w : ℕ} (b l c : ℕ) (z : Totals w) : ℝ :=
  -(b:ℝ)*l + (2 * (wordToNat z.2:ℝ) + (b:ℝ)*l) / c

private lemma signs (hv : Fits S v) (ht : t ≤ g * rotStep r γ + 1)
    (h : DepPrefix S.StepOut t) (j : Fin t) (i : Fin M) :
    ∑ u, ∑ q ∈ Finset.univ.filter (fun q => S.shotCoord j.val q = i),
      signVal (depGet j.val j.isLt h u q).1 =
    signTotal (S.B_nat j.val) (S.N_cnt j.val i) ((program S v h).val j i) := by
  have hb (b : Bool) : signVal b = 2 * (b.toNat:ℝ) - 1 := by cases b <;> norm_num [signVal]
  unfold signTotal
  rw [((program_spec S hv ht h).2 j i).1]
  unfold positiveSum
  push_cast
  simp_rw [group S, hb, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp

private lemma cells (hv : Fits S v) (ht : t ≤ g * rotStep r γ + 1)
    (h : DepPrefix S.StepOut t) (j : Fin t) (i : Fin M) :
    ∑ u, ∑ q ∈ Finset.univ.filter (fun q => S.shotCoord j.val q = i),
      cellMidpoint (S.M_shot j.val q) (depGet j.val j.isLt h u q).2 =
    ditherTotal (S.B_nat j.val) (S.N_cnt j.val i) (S.M_cell j.val i) ((program S v h).val j i) := by
  unfold ditherTotal
  rw [((program_spec S hv ht h).2 j i).2]
  unfold cellSum
  push_cast
  have hh (a : Fin (S.N_cnt j.val i)) :
      S.M_shot j.val (S.shotEquiv j.val ⟨i,a⟩) = S.M_cell j.val i := by
    simp [StateIndepFeedbackSpec.M_shot, StateIndepFeedbackSpec.shotCoord]
  simp_rw [group S, cellMidpoint, hh, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp


def read (j : Fin (g*rotStep r γ+1)) (i : Fin M) {w : ℕ} (z : Totals w) : ℝ :=
  let b := S.B_nat j.val
  let l := S.N_cnt j.val i
  (S.d_mult j i / (2*S.u j*(b:ℝ))) *
    (1/Real.sqrt (l:ℝ) * (signTotal b l z + ditherTotal b l (S.M_cell j.val i) z))

theorem read_eq (hv : Fits S v) (ht : t ≤ g * rotStep r γ + 1) (h : DepPrefix S.StepOut t) :
    (fun (j : Fin t) i => read S ⟨j.val, j.isLt.trans_le ht⟩ i ((program S v h).val j i)) =
      S.yPastOfPrefix ht h := by
  funext j i
  unfold read StateIndepFeedbackSpec.yPastOfPrefix StateIndepFeedbackSpec.stepReadout
  simp only [← Finset.mul_sum, Finset.sum_add_distrib]
  rw [signs S hv ht h j i, cells S hv ht h j i]

def terminal (u : ℝ) {w : ℕ} (z : Fin (g*rotStep r γ+1) → Fin M → Totals w) (i : Fin M) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin (g * rotStep r γ + 1) => 0 < j.val),
    ((rotp r g γ j ⟨g, Nat.lt_succ_self g⟩ /
      rotP r g γ ⟨g * rotStep r γ, Nat.lt_succ_self _⟩ ⟨g, Nat.lt_succ_self g⟩) /
      (2 * u * (B : ℝ))) *
      (1 / Real.sqrt (S.N_cnt j.val i : ℝ) *
        signTotal (S.B_nat j.val) (S.N_cnt j.val i) (z j i))

theorem terminal_eq (hv : Fits S v) (u : ℝ) (h : DepPrefix S.StepOut (g*rotStep r γ+1)) :
    terminal S u (program S v h).val = S.hHat u h := by
  funext i
  unfold terminal StateIndepFeedbackSpec.hHat
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum, signs S hv le_rfl h j i]



/-- Public polynomial height bound. The actual counters use logarithmically
many wires even when a cell alphabet is large. -/
def cap (M q X : ℕ) := 1 + M + 2^185*q^2*X^3 + 2^56*M + 2^51*M*q*X^4

theorem hashed_fits {n K m q X : ℕ}
    (hm : 1 ≤ m) (hq : 2 ≤ q) (hX : 2^12*m^3 ≤ X) (j : Fin X)
    (R D : Fin m → HermitianMat (Fin K → QubitVec n) ℂ) (hD : ∀ i, R i ^ 2 ≤ D i) :
    let W : ℝ := (m:ℝ) / ((j.val+1:ℕ):ℝ)
    Fits (hashedFeedbackSpec (W:=W) hm hq hX R D hD) (cap m q X) := by
  intro W
  let hp := mkHashedParams n K m q X W
  have hW0 : 0 ≤ W := by unfold W; positivity
  have hWm : W ≤ (m:ℝ) := div_le_self (Nat.cast_nonneg _) (by exact_mod_cast Nat.succ_pos _)
  have hT := hashedTotalShots_bounds (n:=n) (K:=K) (W:=W) hm hq hX
  have hT1 : 1 ≤ (hp.g+1)*hp.s*hp.B := hT.1
  have hTv : (hp.g+1)*hp.s*hp.B ≤ 2^185*q^2*X^3 := by exact_mod_cast hT.2.2
  have hs : 1 ≤ hp.s := by
    by_contra! h
    rw [show hp.s = 0 by omega, mul_zero, zero_mul] at hT1
    omega
  have hb : 1 ≤ hp.B := by
    by_contra! h
    rw [show hp.B = 0 by omega, mul_zero] at hT1
    omega
  have hsteps : hp.g*hp.s + 1 ≤ cap m q X := by
    have h1 := Nat.le_mul_of_pos_right ((hp.g+1)*hp.s) hb
    rw [Nat.add_mul, one_mul] at h1 hTv
    unfold cap
    omega
  refine ⟨by unfold cap; omega, hsteps, by unfold cap; omega, ?_, ?_, ?_⟩
  · intro u
    change 1 ≤ (if u.val = 0 then hp.s*hp.B else hp.B) ∧ _ ≤ _
    have h1 := Nat.le_mul_of_pos_left (hp.s*hp.B) (show 1 ≤ hp.g+1 by omega)
    rw [Nat.mul_assoc] at hTv
    have h2 := Nat.le_mul_of_pos_left hp.B hs
    change _ ∧ (if u.val = 0 then hp.s*hp.B else hp.B) ≤ cap m q X
    unfold cap
    split_ifs <;> omega
  · intro u i
    have hl : hashedStepSlots n K m q X W u.val ≤ 2^56*m := by
      exact_mod_cast hashedStepSlots_le (n:=n) (K:=K) hm hq hX hW0 hWm u.val
    exact hl.trans (by unfold cap; omega)
  · intro u i
    have hc := hashedMCell_le (n:=n) (K:=K) hm hq hX j u
    refine le_trans (b:=2^51*m*q*X^4) ?_ (by unfold cap; omega)
    apply (Nat.cast_le (α:=ℝ)).mp
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_pow]
    change ((max 1 ⌈Real.sqrt ((m:ℝ) * (hashedStepSlots n K m q X W u.val : ℝ) /
      ((hashedStepU_nat n K m q X W u.val)^2 * W))⌉₊ : ℕ) : ℝ) ≤ _
    rw [Nat.cast_max, Nat.cast_one]
    exact hc





lemma width_le (v : ℕ) : width v ≤ v^3 + 1 :=
  Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le

end
end WUP.GeneralTomography.FeedbackWords
