import WUP.FermionicPool.UpperCore
import WUP.Foundations.BitCost

/-! Dyadic halving schedule for Table 3. At time t all weights have common
denominator 2^t. A selected edge keeps its numerator and each other edge
doubles its numerator. The fixed set F indexes the available wires. -/

noncomputable section
namespace WUP.FermionicPool
open WUP.Foundations

variable {α : Type} [DecidableEq α] {W : ℕ}

def dyadicCellBit (m : BitWord W) (hit : Bool) : BitComp (BitWord W) :=
  (rippleAdd W m m false).bind fun z => wordMux W hit m z.1

theorem dyadicCellBit_steps (m : BitWord W) (hit : Bool) :
    (dyadicCellBit m hit).steps = 6 * W := by
  rw [dyadicCellBit, BitComp.bind_steps, rippleAdd_steps, wordMux_steps]
  omega

theorem dyadicCellBit_val (m : BitWord W) (hit : Bool) (h : 2 * wordToNat m < 2^W) :
    wordToNat (dyadicCellBit m hit).val =
      if hit then wordToNat m else 2 * wordToNat m := by
  have hsum := rippleAdd_spec W m m false
  have hdouble : wordToNat (rippleAdd W m m false).val.1 = 2 * wordToNat m := by
    cases hc : (rippleAdd W m m false).val.2 <;> simp [hc] at hsum <;> omega
  rw [dyadicCellBit, BitComp.bind_val, wordMux_val]
  cases hit
  · exact hdouble
  · rfl

def dyadicUpdateBit (F : Finset α) (m : α → BitWord W) (hit : α → Bool) :
    BitComp (α → BitWord W) :=
  let e := Fintype.equivFinOfCardEq (Fintype.card_coe F)
  (BitComp.mapFin F.card fun i => dyadicCellBit (m (e.symm i)) (hit (e.symm i))).map
    fun v x => if hx : x ∈ F then v (e ⟨x,hx⟩) else zeroWord W

lemma dyadicUpdateBit_steps_le (F : Finset α) (m : α → BitWord W) (hit : α → Bool) :
    (dyadicUpdateBit F m hit).steps ≤ F.card * (6*W) := by
  unfold dyadicUpdateBit
  rw [BitComp.map_steps]
  exact BitComp.mapFin_steps_le _ _ _ (fun _ => (dyadicCellBit_steps _ _).le)

lemma dyadicUpdateBit_val (F : Finset α) (m : α → BitWord W) (hit : α → Bool)
    (x : α) (hx : x ∈ F) (h : 2 * wordToNat (m x) < 2^W) :
    wordToNat ((dyadicUpdateBit F m hit).val x) =
      if hit x then wordToNat (m x) else 2 * wordToNat (m x) := by
  simp only [dyadicUpdateBit, BitComp.map_val, hx, ↓reduceDIte, BitComp.mapFin_val,
    Equiv.symm_apply_apply]
  exact dyadicCellBit_val _ _ h

def dyadicRunBit (F : Finset α) (pickBit : (α → BitWord W) → BitComp (α → Bool)) :
    (t : ℕ) → BitComp ((α → BitWord W) × (Fin t → α → Bool))
  | 0 => BitComp.pure (fun _ => natToWord W 1, Fin.elim0)
  | t+1 => (dyadicRunBit F pickBit t).bind fun s =>
      (pickBit s.1).bind fun hit =>
        (dyadicUpdateBit F s.1 hit).map fun next => (next, Fin.snoc s.2 hit)

def dyadicScheduleBit (F : Finset α) (pickBit : (α → BitWord W) → BitComp (α → Bool))
    (T : ℕ) : BitComp (Fin T → α → Bool) :=
  (dyadicRunBit F pickBit T).map Prod.snd

theorem dyadicScheduleBit_steps_le (F : Finset α)
    (pickBit : (α → BitWord W) → BitComp (α → Bool)) (T P : ℕ)
    (hp : ∀ m, (pickBit m).steps ≤ P) :
    (dyadicScheduleBit F pickBit T).steps ≤ T * (P + F.card * (6 * W)) := by
  rw [dyadicScheduleBit, BitComp.map_steps]
  induction T with
  | zero => simp [dyadicRunBit]
  | succ t ih =>
    rw [dyadicRunBit, BitComp.bind_steps, BitComp.bind_steps, BitComp.map_steps, Nat.succ_mul]
    exact Nat.add_le_add ih (Nat.add_le_add (hp _) (dyadicUpdateBit_steps_le _ _ _))

def DyadicPickSpec (F : Finset α) (pickBit : (α → BitWord W) → BitComp (α → Bool))
    (pick : (α → ℝ) → Finset α) (T : ℕ) : Prop :=
  ∀ (t : ℕ), t < T → ∀ (m : α → BitWord W) (w : α → ℝ),
    (∀ x ∈ F, (wordToNat (m x) : ℝ) = 2^t * w x) →
    (∀ x ∈ F, wordToNat (m x) ≤ 2^t) →
    ∀ x ∈ F, (pickBit m).val x = true ↔ x ∈ pick w

theorem dyadicRunBit_spec (F : Finset α) (pickBit : (α → BitWord W) → BitComp (α → Bool))
    (pick : (α → ℝ) → Finset α) (T : ℕ) (hW : T+1 ≤ W)
    (h : DyadicPickSpec F pickBit pick T) :
    let out := (dyadicRunBit F pickBit T).val
    (∀ x ∈ F, (wordToNat (out.1 x) : ℝ) = 2^T * halvingWeights pick T x) ∧
    (∀ x ∈ F, wordToNat (out.1 x) ≤ 2^T) ∧
    ∀ s : Fin T, ∀ x ∈ F, out.2 s x = true ↔ x ∈ halvingGroup pick s.val := by
  induction T with
  | zero =>
    have h1 : 1 < 2^W := Nat.one_lt_pow (by omega) (by decide)
    simp [dyadicRunBit, wordToNat_natToWord_of_lt h1, halvingWeights]
  | succ t ih =>
    obtain ⟨hw,hb,hs⟩ := ih (by omega)
      (fun i hi => h i (Nat.lt_succ_of_lt hi))
    let r := (dyadicRunBit F pickBit t).val
    let hit := (pickBit r.1).val
    have hh : ∀ x ∈ F, hit x = true ↔ x ∈ halvingGroup pick t :=
      h t (Nat.lt_succ_self t) r.1 (halvingWeights pick t) hw hb
    have hu (x : α) (hx : x ∈ F) :
        wordToNat ((dyadicUpdateBit F r.1 hit).val x) =
          if hit x then wordToNat (r.1 x) else 2 * wordToNat (r.1 x) := by
      apply dyadicUpdateBit_val _ _ _ _ hx
      calc
        _ ≤ 2 * 2^t := Nat.mul_le_mul_left 2 (hb x hx)
        _ = 2^(t+1) := (pow_succ' _ _).symm
        _ < 2^W := Nat.pow_lt_pow_right (by decide) (by omega)
    change (∀ x ∈ F, (wordToNat ((dyadicUpdateBit F r.1 hit).val x) : ℝ) =
          2^(t+1) * halvingWeights pick (t+1) x) ∧
      (∀ x ∈ F, wordToNat ((dyadicUpdateBit F r.1 hit).val x) ≤ 2^(t+1)) ∧
      ∀ s : Fin (t+1), ∀ x ∈ F, (Fin.snoc r.2 hit : Fin (t+1) → α → Bool) s x = true ↔
        x ∈ halvingGroup pick s.val
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      have hv : (wordToNat (r.1 x) : ℝ) = 2^t * halvingWeights pick t x := hw x hx
      have he : hit x = true ↔ x ∈ pick (halvingWeights pick t) := hh x hx
      rw [hu x hx, halvingWeights]
      simp only [he]
      split <;> push_cast <;> rw [hv] <;> ring
    · intro x hx
      have hl : wordToNat (r.1 x) ≤ 2^t := hb x hx
      rw [hu x hx, pow_succ']
      split <;> omega
    · intro s
      refine Fin.lastCases ?_ ?_ s
      · rw [Fin.snoc_last]; exact hh
      · intro i; rw [Fin.snoc_castSucc]; exact hs i

theorem dyadicScheduleBit_spec (F : Finset α)
    (pickBit : (α → BitWord W) → BitComp (α → Bool)) (pick : (α → ℝ) → Finset α)
    (T : ℕ) (hW : T+1 ≤ W) (h : DyadicPickSpec F pickBit pick T) :
    ∀ s : Fin T, ∀ x ∈ F, (dyadicScheduleBit F pickBit T).val s x = true ↔
      x ∈ halvingGroup pick s.val :=
  (dyadicRunBit_spec F pickBit pick T hW h).2.2

end WUP.FermionicPool

