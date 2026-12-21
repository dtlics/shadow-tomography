import WUP.GeneralTomography.StructuralSpaceReadout

/-!
# Finite arithmetic on adaptive branch data

There are three coefficients per earlier step and coordinate, multiplying
one, the positive sign count and the cell sum respectively. One set of
coefficient words serves *all* histories for the same public schedule.
-/
namespace WUP.GeneralTomography.FeedbackWords
open WUP.Foundations WUP.InfoGain WUP.FeedbackInfo WUP.BlockEncoding

set_option maxHeartbeats 1400000

variable {t M w p e : ℕ}

def feature (x : Totals w) : Fin 3 → BitWord w := ![natToWord w 1, x.1, x.2]

def signedPad (k : ℕ) (x : BitWord w) : BitWord (w+k+1) :=
  signExtendBy w k (snocBit x false)

lemma signedPad_val (k : ℕ) (x : BitWord w) :
    intWordToInt (signedPad k x) = (wordToNat x : ℤ) := by
  rw [signedPad, intWordToInt_signExtendBy, intWordToInt_eq_sub, wordToNat_snocBit]
  simp [snocBit]

abbrev Layout (t M : ℕ) (α : Type) := Fin t → Fin M → Fin 3 → α

def linear (p e : ℕ) (a : Layout t M (BitWord (w+(p+e)+1))) (x : Fin t → Fin M → Totals w) :=
  bitFeedbackLinearComb M (t*3) (w+(p+e)+1)
    (fun u i => a (finProdFinEquiv.symm u).1 i (finProdFinEquiv.symm u).2)
    (fun u i => signedPad (p+e) (feature (x (finProdFinEquiv.symm u).1 i) (finProdFinEquiv.symm u).2))

lemma linear_steps (p e : ℕ) (a : Layout t M (BitWord (w+(p+e)+1))) (x : Fin t → Fin M → Totals w) :
    (linear p e a x).steps ≤ 32*M*(t*3)*(w+(p+e)+1+t*3+1)^2 :=
  bitFeedbackLinearComb_steps_le _ _ _ _ _

lemma linear_val (p e : ℕ) (a : Layout t M (BitWord (w+(p+e)+1))) (x : Fin t → Fin M → Totals w)
    (i : Fin M) :
    intWordToInt ((linear p e a x).val i) =
    ∑ j, ∑ k, intWordToInt (a j i k) * (wordToNat (feature (x j i) k) : ℤ) := by
  rw [linear, bitFeedbackLinearComb_spec, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp [signedPad_val]

noncomputable section

def quantize (w p e : ℕ) (a : ℝ) := intToWord (w+(p+e)+1) ⌊a * (2:ℝ)^p⌋

lemma quantize_spec (w p e : ℕ) (a : ℝ) (ha : |a| < 2^e) :
    |(intWordToInt (quantize w p e a):ℝ) / 2^p - a| ≤ 1 / 2^p := by
  have h : |a * 2^p| < (2:ℝ)^(w+(p+e)) := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < (2:ℝ)^p)]
    calc
      _ < 2^e * (2:ℝ)^p := by gcongr
      _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ one_le_two (by omega)
  have hlo : -(2^(w+(p+e)):ℤ) ≤ ⌊a * (2:ℝ)^p⌋ := by
    apply Int.le_floor.mpr
    push_cast
    exact (abs_lt.mp h).1.le
  have hhi : ⌊a * (2:ℝ)^p⌋ < (2^(w+(p+e)):ℤ) := by
    apply Int.floor_lt.mpr
    push_cast
    exact (abs_lt.mp h).2
  rw [quantize, intWordToInt_intToWord hlo hhi, show (⌊a * (2:ℝ)^p⌋:ℝ) / 2^p - a =
    ((⌊a * (2:ℝ)^p⌋:ℝ) - a*2^p) / 2^p by field_simp,
    abs_div, abs_of_pos (by positivity : 0 < (2:ℝ)^p)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [abs_le]
  constructor <;> linarith [Int.floor_le (a * (2:ℝ)^p), Int.lt_floor_add_one (a * (2:ℝ)^p)]

def static (w p e : ℕ) (a : Layout t M ℝ) : Layout t M (BitWord (w+(p+e)+1)) :=
  fun j i k => quantize w p e (a j i k)

def affine (a : Layout t M ℝ) (x : Fin t → Fin M → Totals w) (i : Fin M) : ℝ :=
  ∑ j, ∑ k, a j i k * (wordToNat (feature (x j i) k):ℝ)

theorem linear_error (p e : ℕ) (a : Layout t M ℝ) (ha : ∀ j i k, |a j i k| < 2^e)
    (x : Fin t → Fin M → Totals w) (i : Fin M) :
    |(intWordToInt ((linear p e (static w p e a) x).val i):ℝ) / 2^p - affine a x i| ≤
      (t:ℝ)*3*2^w/2^p := by
  rw [linear_val, affine]
  push_cast
  simp_rw [Finset.sum_div, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j : Fin t, ∑ _k : Fin 3, (1/(2:ℝ)^p)*2^w := by
      refine Finset.sum_le_sum fun j _ => (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun k _ => ?_)
      rw [mul_div_right_comm, ← sub_mul, abs_mul, Nat.abs_cast]
      exact mul_le_mul (quantize_spec w p e _ (ha j i k))
        (by exact_mod_cast (wordToNat_lt (feature (x j i) k)).le) (by positivity) (by positivity)
    _ = _ := by simp; ring



variable {d : Type} [Fintype d] [DecidableEq d] {r g B v : ℕ} {γ : ℝ}
variable (S : StateIndepFeedbackSpec d r g M B γ)
local notation "T" => g*rotStep r γ + 1

def row (a b l c bias : ℝ) : Fin 3 → ℝ :=
  ![a * (-2*b*l + b*l/c) - bias, 2*a, 2*a/c]

lemma row_eval (a bias : ℝ) (b l c : ℕ) (z : Totals w) (hw : 1 < 2^w) :
    ∑ k, row a b l c bias k * (wordToNat (feature z k):ℝ) =
      a * (signTotal b l z + ditherTotal b l c z) - bias := by
  simp [Fin.sum_univ_succ, row, feature, wordToNat_natToWord_of_lt hw, signTotal, ditherTotal]
  ring

def gain (k : Fin T) (j : Fin k.val) (i : Fin M) : ℝ :=
  let m : Fin T := ⟨j.val,j.isLt.trans k.isLt⟩
  64*(S.u k)^2 * pathCoeff (rotp r g γ) k m *
    (S.d_mult m i / (2*S.u m*(S.B_nat j.val:ℝ))) * (1/Real.sqrt (S.N_cnt j.val i:ℝ))

def branchCoeffs (k : Fin T) : Layout k.val M ℝ := fun j i =>
  row (gain S k j i) (S.B_nat j.val) (S.N_cnt j.val i) (S.M_cell j.val i) (16*(S.u k)^2/k.val)

/-- The adaptive coefficient in the slot Hamiltonian before synthesis. -/
def weight (k : Fin T) (yp : Fin k.val → Fin M → ℝ) (i : Fin M) : ℝ :=
  if k.val = 0 then 0 else
    64*(S.u k)^2 * (pathPred (rotp r g γ)
      (fun j i => if hj : j.val < k.val then yp ⟨j.val,hj⟩ i else 0) k i - 1/4)

lemma path_sum (k : Fin T) (yp : Fin k.val → Fin M → ℝ) (i : Fin M) :
    pathPred (rotp r g γ) (fun j i => if hj : j.val < k.val then yp ⟨j.val,hj⟩ i else 0) k i =
    ∑ j : Fin k.val, pathCoeff (rotp r g γ) k ⟨j.val,j.isLt.trans k.isLt⟩ * yp j i := by
  symm
  unfold pathPred
  refine Finset.sum_bij (fun j _ => (⟨j.val,j.isLt.trans k.isLt⟩ : Fin T))
    (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
    (fun _ _ _ _ h => Fin.ext (by have := congrArg Fin.val h; exact this))
    (fun j hj => ⟨⟨j.val,(Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩) ?_
  intro j _
  simp [j.isLt]

theorem affine_weight (k : Fin T) (z : Fin k.val → Fin M → Totals w) (hw : 1 < 2^w) (i : Fin M) :
    affine (branchCoeffs S k) z i =
    weight S k (fun j i => read S ⟨j.val, j.isLt.trans k.isLt⟩ i (z j i)) i := by
  unfold affine branchCoeffs weight
  simp_rw [row_eval _ _ _ _ _ _ hw]
  by_cases hk : k.val = 0
  · rw [ite_eq_left hk]
    exact Finset.sum_eq_zero fun j _ => by have := j.isLt; omega
  rw [ite_eq_right hk, path_sum k (fun j i => read S ⟨j.val, j.isLt.trans k.isLt⟩ i (z j i)) i, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sub, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    unfold gain read
    dsimp only
    ring
  · have hk' : (k.val:ℝ) ≠ 0 := by exact_mod_cast hk
    field_simp
    ring

theorem weight_spec (hv : Fits S v) (k : Fin T) (p e : ℕ)
    (ha : ∀ j i l, |branchCoeffs S k j i l| < 2^e)
    (h : DepPrefix S.StepOut k.val) (i : Fin M) :
    let y := (program S v h).bind (linear p e (static (width v) p e (branchCoeffs S k)))
    |(intWordToInt (y.val i):ℝ) / 2^p - weight S k (S.yPastOfPrefix k.isLt.le h) i| ≤
      (k.val:ℝ)*3*2^(width v)/2^p ∧
    y.steps ≤ v*(v*(v*(v*(11*width v)+10*width v))) +
      32*M*(k.val*3)*(width v+(p+e)+1+k.val*3+1)^2 := by
  intro y
  refine ⟨?_, Nat.add_le_add (program_spec S hv k.isLt.le h).1 (linear_steps _ _ _ _)⟩
  have hh := linear_error p e _ ha (program S v h).val i
  rw [affine_weight S k _ (hv.positive.trans_lt (fits_one hv.positive)), read_eq S hv k.isLt.le h] at hh
  exact hh



lemma gain_bound (hv : Fits S v) (hg : 1 ≤ g) (hgr : g ≤ r) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hu : ∀ k, S.u k ≤ 1) (hi : ∀ k, (S.u k)⁻¹ ≤ v)
    (k : Fin T) (j : Fin k.val) (i : Fin M) :
    |gain S k j i| ≤ 256*(v:ℝ)^2 := by
  let m : Fin T := ⟨j.val, j.isLt.trans k.isLt⟩
  have hk : 0 < k.val := Nat.zero_lt_of_lt j.isLt
  have hs : rotStep r γ ≤ v := (Nat.le_mul_of_pos_left _ hg).trans
    ((Nat.le_succ _).trans hv.steps)
  have hp : |pathCoeff (rotp r g γ) k m| ≤ 2*(v:ℝ) := by
    have h := rotp_coeff_l1_bound hg hgr hγ0 hγ1 k hk
    refine (Finset.single_le_sum (s:=Finset.univ.filter (· < k)) (f:=fun m => |pathCoeff (rotp r g γ) k m|)
      (fun _ _ => abs_nonneg _) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, show m < k from j.isLt⟩)).trans
      (h.trans ?_)
    gcongr
  have hl : (1:ℝ) ≤ Real.sqrt (S.N_cnt j.val i:ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast S.hN_cnt j.val i)
  have hscale : |1/Real.sqrt (S.N_cnt j.val i:ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact div_le_self zero_le_one hl
  have hd : |S.d_mult m i / (2*S.u m*(S.B_nat j.val:ℝ))| ≤ 2*(v:ℝ) := by
    have hb : (1:ℝ) ≤ S.B_nat j.val := by exact_mod_cast (hv.batches m).1
    have hpos := S.hu_pos m
    rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ 2*S.u m*(S.B_nat j.val:ℝ))]
    calc
      _ ≤ 2 / S.u m := by
        apply div_le_div₀ (by norm_num) (S.hd_mult_bound _ _) hpos
        nlinarith
      _ ≤ _ := by rw [div_eq_mul_inv]; gcongr; exact hi m
  have hpow : |64*(S.u k)^2| ≤ 64 := by
    rw [abs_of_nonneg (by positivity)]
    nlinarith [S.hu_pos k, hu k]
  unfold gain
  dsimp only
  rw [abs_mul, abs_mul, abs_mul]
  calc
    _ ≤ 64 * (2*(v:ℝ)) * (2*v) * 1 := by gcongr
    _ = _ := by ring

lemma row_bound {a b l c bias V : ℝ} (hv : 1 ≤ V)
    (ha : |a| ≤ 256*V^2) (hb : 0 ≤ b) (hb' : b ≤ V)
    (hl : 0 ≤ l) (hl' : l ≤ V) (hc : 1 ≤ c) (hi : |bias| ≤ 16)
    (k : Fin 3) : |row a b l c bias k| ≤ 1024*V^4 := by
  have hv0 : 0 ≤ V := by linarith
  have hbl : b*l ≤ V^2 := by rw [sq]; gcongr
  have h2 : V^2 ≤ V^4 := pow_le_pow_right₀ hv (by norm_num)
  have h4 : 1 ≤ V^4 := one_le_pow₀ hv
  have ha' : |2*a| ≤ 1024*V^4 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith
  fin_cases k
  · change |a * (-2*b*l + b*l/c) - bias| ≤ _
    have hbnd : |-2*b*l + b*l/c| ≤ 3*V^2 := by
      have hdiv := div_le_self (mul_nonneg hb hl) hc
      have h0 : 0 ≤ b*l/c := by positivity
      rw [abs_le]
      constructor <;> linarith [mul_nonneg hb hl]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    calc
      _ ≤ 256*V^2 * (3*V^2) + 16 := by gcongr
      _ ≤ _ := by linarith
  · exact ha'
  · change |2*a/c| ≤ _
    rw [abs_div, abs_of_nonneg (by linarith : 0 ≤ c)]
    exact (div_le_self (abs_nonneg _) hc).trans ha'



def guard (v : ℕ) := 10 + width v * 4
def frac (v prec : ℕ) := prec + 2 + width v + width v

lemma coeff_bound (hv : Fits S v) (hg : 1 ≤ g) (hgr : g ≤ r) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hu : ∀ k, S.u k ≤ 1) (hi : ∀ k, (S.u k)⁻¹ ≤ v)
    (k : Fin T) (j : Fin k.val) (i : Fin M) (l : Fin 3) :
    |branchCoeffs S k j i l| < 2^guard v := by
  let m : Fin T := ⟨j.val,j.isLt.trans k.isLt⟩
  have hbias : |16*(S.u k)^2/k.val| ≤ 16 := by
    rw [abs_of_nonneg (by positivity)]
    have hk : 1 ≤ (k.val:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt j.isLt)
    exact (div_le_self (by positivity) hk).trans (by nlinarith [S.hu_pos k, hu k])
  have hv1 : (1:ℝ) ≤ v := by exact_mod_cast hv.positive
  have hb : (S.B_nat j.val:ℝ) ≤ v := by exact_mod_cast (hv.batches m).2
  have hl : (S.N_cnt j.val i:ℝ) ≤ v := by exact_mod_cast hv.slots m i
  have hc : (1:ℝ) ≤ S.M_cell j.val i := by exact_mod_cast S.hM_cell j.val i
  have hfit : (v:ℝ) < 2^width v := by exact_mod_cast fits_one hv.positive
  refine (row_bound hv1 (gain_bound S hv hg hgr hγ0 hγ1 hu hi k j i)
    (by positivity) hb (by positivity) hl hc hbias l).trans_lt ?_
  rw [guard, pow_add, pow_mul]
  norm_num
  gcongr

def work (v prec : ℕ) :=
  v*(v*(v*(v*(11*width v)+10*width v))) +
    32*v*(v*3)*(width v+(frac v prec+guard v)+1+v*3+1)^2

/-- The same compact layout handles every possible history.
Its input is the array of signs and cell words, the layout and coefficient
words are public and independent of those inputs. -/
def online (t m v prec : ℕ) (b : Fin t → ℕ) (l : Fin t → Fin m → ℕ)
    (a : Layout t m (BitWord (width v+(frac v prec+guard v)+1)))
    (x : ∀ j i, Fin (b j) → Fin (l j i) → Bool × BitWord (width v)) :=
  (collect t m v b l x).bind (linear (frac v prec) (guard v) a)

theorem online_spec (hv : Fits S v) (hg : 1 ≤ g) (hgr : g ≤ r) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hu : ∀ k, S.u k ≤ 1) (hi : ∀ k, (S.u k)⁻¹ ≤ v)
    (k : Fin T) (prec : ℕ) (h : DepPrefix S.StepOut k.val) :
    let a := static (width v) (frac v prec) (guard v) (branchCoeffs S k)
    let y := online k.val M v prec (fun j => S.B_nat j.val) (fun j => S.N_cnt j.val)
      a (tape S v h)
    y.steps ≤ work v prec ∧
      ∀ i, |(intWordToInt (y.val i):ℝ) / 2^frac v prec -
        weight S k (S.yPastOfPrefix k.isLt.le h) i| ≤ 1 / 2^prec := by
  intro a y
  have ht := k.isLt.le.trans hv.steps
  constructor
  · unfold y online work
    rw [BitComp.bind_steps]
    refine Nat.add_le_add (program_spec S hv k.isLt.le h).1 ((linear_steps _ _ _ _).trans ?_)
    have hm := hv.coords
    gcongr
  intro i
  refine (weight_spec S hv k _ _ (coeff_bound S hv hg hgr hγ0 hγ1 hu hi k) h i).1.trans ?_
  have hk : (k.val:ℝ) ≤ 2^width v := by exact_mod_cast (ht.trans (fits_one hv.positive).le)
  calc
    _ ≤ (2:ℝ)^width v * 4 * 2^width v / 2^frac v prec := by gcongr; norm_num
    _ = 1/2^prec := by unfold frac; rw [pow_add, pow_add, pow_add]; field_simp; ring


/-- Instantiation for the actual H.8 feedback branch. For fixed public
parameters, the signed coefficient words are chosen before the history.
The dynamic computation uses only the input bits and these words. -/
theorem hashed_online {n K m q X : ℕ}
    (hm : 1 ≤ m) (hq : 2 ≤ q) (hX : 2^12*m^3 ≤ X) (jt : Fin X)
    (R D : Fin m → HermitianMat (Fin K → QubitVec n) ℂ) (hD : ∀ i, R i ^ 2 ≤ D i) :
    let W : ℝ := (m:ℝ) / ((jt.val+1:ℕ):ℝ)
    let hp := mkHashedParams n K m q X W
    let S := hashedFeedbackSpec (W:=W) hm hq hX R D hD
    let v := cap m q X
    ∀ (k : Fin (hp.g*hp.s+1)) (prec : ℕ),
    ∃ a : Layout k.val m (BitWord (width v+(frac v prec+guard v)+1)),
    ∀ h : DepPrefix S.StepOut k.val,
    let y := online k.val m v prec (fun j => S.B_nat j.val) (fun j => S.N_cnt j.val)
      a (tape S v h)
    y.steps ≤ work v prec ∧
      ∀ i, |(intWordToInt (y.val i):ℝ) / 2^frac v prec -
        weight S k (S.yPastOfPrefix k.isLt.le h) i| ≤ 1 / 2^prec := by
  intro W hp U V k prec
  have hv := hashed_fits hm hq hX jt R D hD
  have hX2 : 2 ≤ X := by have : 1 ≤ m^3 := Nat.one_le_pow 3 m hm; omega
  have hg : 1 ≤ hp.g := Nat.clog_pos one_lt_two (by nlinarith)
  have hgr : hp.g ≤ hp.r := by
    dsimp only [hp, mkHashedParams]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have hu (j : Fin (hp.g*hp.s+1)) : U.u j ≤ 1 := by
    have hj := hashedStepU_le_uStar (n:=n) (K:=K) (W:=W) hm hq hX j.val
    have he : hashedStepU_nat n K m q X W j.val = U.u j := by
      unfold hashedStepU_nat
      rw [dite_eq_left j.isLt]
      rfl
    exact he ▸ hj.1.trans (hj.2.trans (by norm_num))
  have hi (j : Fin (hp.g*hp.s+1)) : (U.u j)⁻¹ ≤ V := by
    refine (hashedStepU_inv_le (n:=n) (K:=K) (W:=W) hm hq hX j).trans ?_
    have hq1 : 1 ≤ q := by omega
    have hq2 : q ≤ q^2 := by simpa using Nat.pow_le_pow_right hq1 (by decide : 1 ≤ 2)
    have h1 : 2^22*q*X^3 ≤ 2^185*q^2*X^3 := by gcongr; norm_num
    have h2 : 2^22*q*X^3 ≤ V := h1.trans (by unfold V cap; omega)
    exact_mod_cast h2
  exact ⟨static (width V) (frac V prec) (guard V) (branchCoeffs U k),
    fun h => online_spec U hv hg hgr (by norm_num) (by norm_num) hu hi k prec h⟩

end
end WUP.GeneralTomography.FeedbackWords
