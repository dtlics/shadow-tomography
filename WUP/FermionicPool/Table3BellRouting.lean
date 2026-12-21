import WUP.FermionicPool.Table3GroupRouting

/-! Bell screening uses an offset binary sum. Every shot contributes 0, 1 or 2
for sample −1, 0 or +1. Only the clipped threshold is supplied in advance.
The two term indices and sign wires are the measured data of the Bell shot. -/

namespace WUP.FermionicPool
open WUP.Foundations
noncomputable section
variable {n k m w : ℕ}

namespace BellRouting
open GroupRouting

abbrev Outcome (H : FermionicObjective n) (k : ℕ) :=
  Fin (Fintype.card ((H.ι × H.ι) × (Fin k → Bool)))

def code (w : ℕ) (H : FermionicObjective n) (i : Fin (2*n))
    (L : Fin k → Finset (Fin (2*n))) (r : Fin k) (out : Outcome H k) : BitComp (BitWord w) :=
  let y := (Fintype.equivFin ((H.ι × H.ι) × (Fin k → Bool))).symm out
  let hit := fun a => route i (supports H) (mask (L r)) (encode H a) true false
  (hit y.1.1).bind fun left =>
    (hit y.1.2).bind fun right =>
      (bAnd left right).bind fun ok =>
        (wordMux w (y.2 r) (natToWord w 2) (natToWord w 0)).bind fun signed =>
          wordMux w ok signed (natToWord w 1)

lemma code_steps (w : ℕ) (H : FermionicObjective n) (i : Fin (2*n))
    (L : Fin k → Finset (Fin (2*n))) (r : Fin k) (out : Outcome H k) :
    let D := Fintype.card H.ι
    (code w H i L r out).steps ≤ 2*(2*n*(D*(3*D+2)+8)+8)+1+2*w := by
  intro D
  let y := (Fintype.equivFin ((H.ι × H.ι) × (Fin k → Bool))).symm out
  have h1 := route_steps i (supports H) (mask (L r)) (encode H y.1.1) true false
  have h2 := route_steps i (supports H) (mask (L r)) (encode H y.1.2) true false
  simp only [code,BitComp.bind_steps,wordMux_steps,bAnd]
  unfold y at h1 h2
  unfold D
  omega

lemma code_val (hw : 2 < 2^w) (H : FermionicObjective n) (i : Fin (2*n))
    (L : Fin k → Finset (Fin (2*n))) (r : Fin k) (out : Outcome H k) :
    (wordToNat (code w H i L r out).val : ℝ) = 1 + shiftedBellSample H i L r out := by
  simp only [code, BitComp.bind_val, wordMux_val, route_spec, bAnd, shiftedBellSample]
  split_ifs <;> simp_all only [Bool.and_true, Bool.false_and, Bool.and_false,
    Bool.false_eq_true, wordToNat_natToWord_of_lt hw,
    wordToNat_natToWord_of_lt (show 1 < 2^w by omega),
    wordToNat_natToWord_of_lt (show 0 < 2^w by omega)] <;> norm_num <;> grind

def accum (f : Fin m → BitComp (BitWord w)) : BitComp (BitWord w) :=
  BitComp.iter m (zeroWord w) fun t a =>
    (f t).bind fun x => (rippleAdd w a x false).map Prod.fst

lemma accum_steps (f : Fin m → BitComp (BitWord w)) (C : ℕ) (h : ∀ t, (f t).steps ≤ C) :
    (accum f).steps ≤ m*(C+5*w) := by
  refine BitComp.iter_steps_le _ _ _ _ (fun i a => ?_)
  simp only [BitComp.bind_steps,BitComp.map_steps,rippleAdd_steps]
  exact Nat.add_le_add_right (h i) _

lemma accum_val (f : Fin m → BitComp (BitWord w))
    (h : ∑ t, wordToNat (f t).val < 2^w) :
    wordToNat (accum f).val = ∑ t, wordToNat (f t).val := by
  induction m with
  | zero => simp [accum, BitComp.iter, wordToNat_zeroWord]
  | succ m ih =>
    rw [Fin.sum_univ_castSucc] at h ⊢
    let g := fun t : Fin m => f t.castSucc
    have ih' := ih g (by unfold g; omega)
    have hs := rippleAdd_spec w (accum g).val (f (Fin.last m)).val false
    rw [ih'] at hs
    change wordToNat (rippleAdd w (accum g).val (f (Fin.last m)).val false).val.1 = _
    cases he : (rippleAdd w (accum g).val (f (Fin.last m)).val false).val.2 <;>
      rw [he] at hs <;> simp only [Bool.toNat_false,Bool.toNat_true, mul_zero,mul_one] at hs <;>
      unfold g at * <;> omega

end BellRouting
open BellRouting

/-- Index-independent cutoff, represented by 2m+2 bits. Clipping handles
thresholds outside the possible range without a promise on η. -/
def bellCut (m : ℕ) (η : ℝ) : ℕ :=
  min (2*m) ⌊(m:ℝ)*(1 + η^2/2)⌋₊

def bellFilter (H : FermionicObjective n) (i : Fin (2*n))
    (L : Fin k → Finset (Fin (2*n))) (r : Fin k)
    (out : Fin m → Outcome H k) (η : ℝ) : BitComp Bool :=
  let w := 2*m+2
  (accum fun t => code w H i L r (out t)).bind fun z =>
    bitLt w (natToWord w (bellCut m η)) z

def bellFilterSteps (n D m : ℕ) :=
  let w := 2*m+2
  m * (2*(2*n*(D*(3*D+2)+8)+8)+1+2*w+5*w) + 8*w

lemma bellFilterSteps_mono {n D m m' : ℕ} (h : m ≤ m') :
    bellFilterSteps n D m ≤ bellFilterSteps n D m' := by
  unfold bellFilterSteps
  dsimp only
  gcongr

lemma bellFilter_steps (H : FermionicObjective n) (i : Fin (2*n))
    (L : Fin k → Finset (Fin (2*n))) (r : Fin k)
    (out : Fin m → Outcome H k) (η : ℝ) :
    (bellFilter H i L r out η).steps ≤ bellFilterSteps n (Fintype.card H.ι) m := by
  simp only [bellFilter, BitComp.bind_steps]
  exact Nat.add_le_add (accum_steps _ _ (fun t => code_steps _ H i L r (out t))) (bitLt_steps_le _ _ _)

theorem bellFilter_spec (H : FermionicObjective n) (i : Fin (2*n))
    (L : Fin k → Finset (Fin (2*n))) (r : Fin k)
    (out : Fin m → Outcome H k) (η : ℝ) (hm : 0 < m) :
    (bellFilter H i L r out η).val = true ↔
      η^2 / 2 < (m:ℝ)⁻¹ * ∑ t, shiftedBellSample H i L r (out t) := by
  let w := 2*m+2
  let f := fun t => code w H i L r (out t)
  have hpow : 2*m+2 < 2^w := Nat.lt_two_pow_self
  have hv (t) : (wordToNat (f t).val : ℝ) = 1 + shiftedBellSample H i L r (out t) :=
    code_val (by omega) H i L r (out t)
  have hsum : ∑ t, wordToNat (f t).val ≤ 2*m := by
    calc _ ≤ ∑ _ : Fin m, 2 := by
           refine Finset.sum_le_sum fun t _ => ?_
           have hh : (wordToNat (f t).val : ℝ) ≤ 2 := by
             linarith [hv t, (shiftedBellSample_bounds H i L r (out t)).2]
           exact_mod_cast hh
         _ = _ := by simp [Nat.mul_comm]
  have hcut : bellCut m η < 2^w := lt_of_le_of_lt (min_le_left _ _) (by omega)
  change (bitLt w (natToWord w (bellCut m η)) (accum f).val).val = true ↔ _
  rw [bitLt_val, decide_eq_true_eq, wordToNat_natToWord_of_lt hcut,
      accum_val f (by omega), bellCut, min_lt_iff, or_iff_right (not_lt.mpr hsum),
      Nat.floor_lt (by positivity)]
  push_cast
  simp only [hv, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  rw [lt_inv_mul_iff₀ (by positivity : (0:ℝ) < m)]
  constructor <;> intro hh <;> linarith

end
end WUP.FermionicPool

