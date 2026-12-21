import WUP.PauliTomography.UniformTransitionTape

/-! The same finite circuit computes a feedback coefficient for a live prefix
or a saved mixture component. All measurements enter via loads. -/
set_option maxHeartbeats 2500000

namespace WUP.PauliTomography.UniformKernel
open WUP.Foundations WUP.InfoGain WUP.FeedbackInfo UniformPath

def fieldCells (r B t₀ t : ℕ) := address r B t₀ t (1*(256*r)+1)
def fieldSize (r B t₀ t : ℕ) := 4*predSize r 1 0 0 (capacity r B) (depth t₀ t) + 103
def fieldBits (r B t₀ t v u b : ℕ) :=
  bits r 0 (capacity r B) (depth t₀ t) (v+u+b)

def sampleExpr (r B t₀ t v u k : ℕ) :=
  readTransitionExpr (fraction 0) (fraction 3) (address r B t₀ t k) k
    (slots v u k) (slots t₀ t k) (rounds r B k)

def fieldExpr (r B t₀ t v u j : ℕ) : RatExpr :=
  if hj : j < 1*(256*r)+1 then
    uniformFieldExpr u (prediction r 1 ⟨j,hj⟩ fun k => sampleExpr r B t₀ t v u k.val)
  else .ofNat (.const 0)

private lemma read_literal (B u t : ℕ) :
    2+2*2^(t+u)+2^u+2*B*2^t*2^(t+u) < 2^(B+t+(t+u)+4) := by
  let r := 2^(B+t+(t+u))
  have h₁ : 2^u ≤ r := Nat.pow_le_pow_right (by decide) (by omega)
  have h₂ : 2^(t+u) ≤ r := Nat.pow_le_pow_right (by decide) (by omega)
  have h₃ : B*2^t*2^(t+u) ≤ r := by
    dsimp only [r]
    rw [pow_add 2 (B+t), pow_add 2 B]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le)
  have h₄ : 0 < r := by unfold r; positivity
  rw [pow_add _ _ 4, Nat.mul_assoc 2 B, Nat.mul_assoc 2 (B*2^t)]
  omega

theorem sampleValid (r B t₀ t v u b k : ℕ) (hk : k < 1*(256*r)+1)
    {mem : ℕ → ℕ} {q : RatPair} (h : (sampleExpr r B t₀ t v u k).Rep mem q) :
    RatExpr.Valid mem (fieldCells r B t₀ t) (fieldBits r B t₀ t v u b)
      (readingSize 0 0 (capacity r B) (depth t₀ t)) (sampleExpr r B t₀ t v u k) q := by
  have hl : 4 ^ slots t₀ t k ≤ depth t₀ t := by
    unfold slots depth
    split
    · exact Nat.le_add_right _ _
    · exact Nat.le_add_left _ _
  have hu : slots v u k ≤ v + u := by unfold slots; split <;> omega
  have hc : rounds r B k ≤ capacity r B := by unfold rounds capacity; split <;> omega
  have ht : slots t₀ t k ≤ depth t₀ t :=
    Nat.lt_two_pow_self.le.trans ((Nat.pow_le_pow_left (by decide : 2 ≤ 4) _).trans hl)
  obtain ⟨hs,ha,hb⟩ := readTransitionExpr_bound (fraction 0) (fraction 3) (address r B t₀ t k)
    k (slots v u k) (slots t₀ t k) (rounds r B k)
  refine ⟨h, ha.trans ?_, hb.trans_lt ?_, hs.trans ?_⟩
  · apply max_le
    · change 6 ≤ 6 + _
      exact Nat.le_add_right _ _
    · have hmul := Nat.mul_le_mul_right (stride r B t₀ t) hk
      rw [Nat.succ_mul] at hmul
      have hroom : 2 * (rounds r B k * 4^slots t₀ t k) ≤ stride r B t₀ t :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul hc hl)
      unfold fieldCells address
      omega
  · apply max_lt
    · change 1 < 2 ^ fieldBits r B t₀ t v u b
      exact lt_trans (by unfold fieldBits bits; omega : 1 < fieldBits r B t₀ t v u b) Nat.lt_two_pow_self
    · exact (read_literal _ _ _).trans_le
        (Nat.pow_le_pow_right (by decide) (by unfold fieldBits bits; omega))
  · change readTransitionSize 3 3 _ _ ≤ _
    unfold readTransitionSize readingSize
    gcongr; norm_num

variable {n m G : ℕ}

noncomputable def value (a u : ℕ) (db : DetSavedGroupBundle n m G)
    (p z : Fin m → RatPair) {d : ℕ} (pref : Prefix a u db d) (i : Fin m) (j : ℕ) :=
  readFraction (fieldExpr (Schedule.radius a) (batch a) (old db i) (newSlots db u)
    db.tExp u j) (tape a u db p z i pref)

noncomputable def exactField (a u : ℕ) (db : DetSavedGroupBundle n m G) (p z : Fin m → RatPair)
    {d : ℕ} (pref : Prefix a u db d) (i : Fin m) (j : Fin (1*(256*pauliR (Dy a))+1))
    (hle : j.val ≤ d) : RatPair :=
  let r := pauliR (Dy a)
  let y : Fin (1*(256*r)+1) → RatPair := fun k =>
    if hk : k.val < j.val then
      detReadoutStepRat a u db p z k.val (depGet k.val (hk.trans_le hle) pref) i
    else RatPair.ofNat 0
  fieldCoeffRat u (pathPredRat r 1 y j)

theorem field_valid (a u : ℕ) (db : DetSavedGroupBundle n m G) (p z : Fin m → RatPair)
    {d : ℕ} (pref : Prefix a u db d) (i : Fin m) (j : Fin (1*(256*pauliR (Dy a))+1))
    (hle : j.val ≤ d) (b : ℕ) :
    let r := Schedule.radius a
    let B := batch a
    let t₀ := old db i
    let t := newSlots db u
    RatExpr.Valid (tape a u db p z i pref) (fieldCells r B t₀ t)
      (fieldBits r B t₀ t db.tExp u b) (fieldSize r B t₀ t)
      (fieldExpr r B t₀ t db.tExp u j.val) (exactField a u db p z pref i j hle) := by
  dsimp only
  rw [← Schedule.radius_eq a]
  unfold fieldExpr exactField
  rw [dite_eq_left j.isLt]
  refine uniformFieldExpr_valid (by unfold fieldBits bits; omega) (by unfold fieldBits bits; omega)
    (prediction_valid (by decide : 1 ≤ 2) j ?_)
  intro k
  dsimp only
  rw [dite_eq_left k.isLt]
  apply sampleValid _ _ _ _ _ _ b _ (k.isLt.trans j.isLt)
  let l : Fin d := ⟨k.val, k.isLt.trans_le hle⟩
  have hr := readTransitionExpr_rep db p z _ i (px := fraction 0) (zx := fraction 3)
    (push_rep _ _) (push_rep₂ _ _ _) (tape_rows a u db p z i pref l)
  dsimp only at hr
  conv at hr => arg 2; rw [rotStep_one_eq, Schedule.radius_eq, Schedule.integerBatch a]
  conv => arg 2; arg 1; rw [Schedule.radius_eq a]
  exact hr

theorem value_eq (a u : ℕ) (db : DetSavedGroupBundle n m G) (p z : Fin m → RatPair)
    {d : ℕ} (pref : Prefix a u db d) (i : Fin m) (j : Fin (1*(256*pauliR (Dy a))+1))
    (hle : j.val ≤ d) :
    value a u db p z pref i j.val = exactField a u db p z pref i j hle :=
  readFraction_eq (field_valid a u db p z pref i j hle 0).rep

end WUP.PauliTomography.UniformKernel

