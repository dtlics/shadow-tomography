import WUP.PauliTomography.UniformPairRecord

namespace WUP.PauliTomography.UniformPair
open WUP.Foundations WUP.InfoGain WUP.FeedbackInfo FeedbackRecord UniformPath

variable {n m G U : ℕ} {a : ℝ} {u : ℕ} {db : DetPairSavedBundle n m G}
    {p z : Fin m → RatPair} {d : ℕ}

def observation (r B t u i k : ℕ) : RatExpr :=
  let j := position r B i
  readTransitionExpr (frac j) (frac (j+3)) (addr r B i k) k (if k = 0 then t else u) 0
    (if k = 0 then 256*r*B else B)

theorem observation_rep (p z : Fin m → RatPair) (h : Prefix a u db d)
    (hd : d ≤ 2*(256*pauliR a)+1) (k : Fin d) (i : Fin m) :
    (observation (pauliR a) (pairB a) db.tExp u i.val k.val).Rep (tape a u db p z h)
      (detPairReading a db.tExp u db.toIdeal p z k.val (depGet k.val k.isLt h) i) := by
  let j := position (pauliR a) (pairB a) i.val
  let y := tape a u db p z h
  let e : RatExpr := if k.val = 0 then (frac j).divSafe (frac (j+3)) else .ofNat (.const 1)
  have he : e.Rep y (if k.val = 0 then (p i).divSafe (z i) else RatPair.ofNat 1) := by
    unfold e
    split_ifs
    · exact (frac_get p z h i).1.divSafe (frac_get p z h i).2
    · exact RatExpr.rep_ofNat y (.const 1)
  have hM : (if k.val = 0 then max 1 (Nat.ceil (1/db.toIdeal.t))
      else max 1 (Nat.ceil (1/((2:ℝ)^(-(u:ℤ)))))) =
      2^(if k.val = 0 then db.tExp else u) := by
    split_ifs <;> exact pairOffsetCellCount_eq_pow2 _
  unfold observation readTransitionExpr
  dsimp only [detPairReading]
  rw [Nat.zero_add, ← hM]
  rw [← rotStep_one_eq]
  exact pairReadoutExpr_rep he _ _ (tape_shots p z h hd k i)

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

lemma where_end (i : Fin m) (r B : ℕ) :
    position r B i.val + block r B ≤ memory m r B := by
  unfold position memory
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ i.isLt

lemma obs_bound {r B t k : ℕ} (i : Fin m) (hk : k < 2*(256*r)+1)
    (hr : r ≤ U) (hB : B ≤ U) (ht : t ≤ U) (hu : u ≤ U) :
    let x := observation r B t u i.val k
    x.span ≤ memory m r B ∧ x.literal < 2^inputBits U ∧
    x.size ≤ readingSize 0 0 (capacity U U) 1 := by
  let j := position r B i.val
  let A := if k = 0 then 256*r*B else B
  have hA : A ≤ capacity r B := by unfold A capacity; split <;> omega
  have hC : A ≤ capacity U U := hA.trans (by unfold capacity; gcongr)
  let v := if k = 0 then t else u
  have hv : v ≤ U := by unfold v; split <;> assumption
  have hs (x : ℕ) : (frac x).span ≤ x+3 := by
    simp [RatExpr.span, frac, IntExpr.span, NatExpr.span]
  have hj : j + block r B ≤ memory m r B := where_end i r B
  have h6 : 6 ≤ block r B := by unfold block; omega
  obtain ⟨hl,hspan,hlit⟩ := readTransitionExpr_bound (frac j) (frac (j+3))
    (addr r B i.val k) k v 0 A
  refine ⟨hspan.trans (max_le (max_le ((hs j).trans (by omega))
    ((hs (j+3)).trans (by omega))) ?_), hlit.trans_lt ?_, hl.trans ?_⟩
  · simp only [pow_zero, mul_one, addr]
    have := room r B k hk
    change j + _ + _ ≤ _
    unfold stride at this ⊢
    omega
  · have hu1 := (inputBits_lb U).trans_lt Nat.lt_two_pow_self
    refine max_lt ?_ ((read_literal A v 0).trans_le
      (Nat.pow_le_pow_right (by decide) (by unfold inputBits bits; omega)))
    change max 1 (max 0 0) < _
    omega
  · change readTransitionSize 3 3 A 0 ≤ _
    simp only [readTransitionSize, readingSize, pow_zero, Nat.zero_mul]
    omega

end WUP.PauliTomography.UniformPair
