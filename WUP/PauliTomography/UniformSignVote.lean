import WUP.PauliTomography.UniformPilotProgram

/-! # Signed slot votes and strict-majority rejection using only integer words -/
namespace WUP.PauliTomography.UniformPilot
open WUP.Foundations WUP.WeakMeasurement

def total : {t : ℕ} → (Fin t → NatExpr) → NatExpr
  | 0, _ => .const 0
  | t+1, f => .add (f 0) (total (t := t) (fun i => f i.succ))

lemma total_eval {t : ℕ} (f : Fin t → NatExpr) (m : ℕ → ℕ) :
    (total f).eval m = ∑ i, (f i).eval m := by
  induction t with
  | zero => simp [total, NatExpr.eval]
  | succ t ih => rw [total, NatExpr.eval, ih, Fin.sum_univ_succ]

lemma total_size {t k : ℕ} (f : Fin t → NatExpr) (h : ∀ i, (f i).size ≤ k) :
    (total f).size ≤ 1+t*(k+1) := by
  induction t with
  | zero => simp [total, NatExpr.size]
  | succ t ih =>
    have hs := ih (fun i => f i.succ) (fun i => h _)
    have := h 0
    rw [total, NatExpr.size, Nat.succ_mul t]
    omega

lemma total_bound {t N H : ℕ} (f : Fin t → NatExpr) (m : ℕ → ℕ)
    (h : ∀ i, (f i).peak m ≤ H ∧ (f i).span ≤ N) :
    (total f).peak m ≤ t*H ∧ (total f).span ≤ N := by
  induction t with
  | zero => simp [total, NatExpr.peak, NatExpr.span]
  | succ t ih =>
    let g := fun i : Fin t => f i.succ
    obtain ⟨hp,hs⟩ := ih g (fun i => h _)
    obtain ⟨ha,hb⟩ := h 0
    have := (f 0).eval_le_peak m
    have := (total g).eval_le_peak m
    rw [total, NatExpr.peak, NatExpr.eval, NatExpr.span, Nat.succ_mul]
    simp only [max_le_iff]; dsimp only [g] at *; omega

/-- One raw sign bit for every position of every slot, slot-major. -/
def signTally (m V L base q : ℕ) : NatExpr :=
  total fun v : Fin V => total fun t : Fin L =>
    .load (base + (v.val*L+t.val)*m + q)

def SignRows {m k V L : ℕ} (mem : ℕ → ℕ) (base : ℕ)
    (reads : Fin V → Fin L → SlotOutcome m k) : Prop :=
  ∀ v t q, mem (base + (v.val*L+t.val)*m + q.val) = (slotSignBit (reads v t) q).val

lemma signTally_spec {m k V L base : ℕ} {mem : ℕ → ℕ}
    {reads : Fin V → Fin L → SlotOutcome m k} (h : SignRows mem base reads) (q : Fin m) :
    let a := signTally m V L base q.val
    ((V*L : ℕ) : ℤ) - 2*(a.eval mem : ℤ) =
      ∑ v, ∑ t, if slotSignBit (reads v t) q = 0 then (1:ℤ) else -1 := by
  unfold SignRows at h
  simp only [signTally, total_eval, NatExpr.eval, h, Nat.cast_sum, Int.natCast_mul]
  have hs (o : Qubit) : (if o = 0 then (1:ℤ) else -1) = 1 - 2*(o.val:ℤ) := by
    fin_cases o <;> norm_num
  simp_rw [hs, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp

lemma signTally_bound {m k V L base : ℕ} {mem : ℕ → ℕ}
    {reads : Fin V → Fin L → SlotOutcome m k} (h : SignRows mem base reads) (q : Fin m) :
    let a := signTally m V L base q.val
    a.peak mem ≤ V*L ∧ a.span ≤ base + V*L*m := by
  apply total_bound
  intro v
  refine And.imp (fun h => le_trans h (Nat.mul_one L).le) id (total_bound _ mem ?_)
  intro t
  simp only [NatExpr.peak, NatExpr.span]
  have hv := Nat.mul_le_mul_right L v.isLt
  rw [Nat.succ_mul] at hv
  have he := Nat.mul_le_mul_right m (show v.val*L+t.val+1 ≤ V*L by omega)
  rw [Nat.succ_mul] at he
  rw [h]
  have := (slotSignBit (reads v t) q).isLt
  omega

/-- The Bell numerator is 2c-E, the signed slot sum is VL-2a. -/
def signVote (E V L : ℕ) (c a : NatExpr) : NatExpr :=
  .le (.add (.const (E*(V*L))) (.mul (.mul (.const 4) c) a))
    (.add (.mul (.const (2*(V*L))) c) (.mul (.const (2*E)) a))

lemma signVote_spec {E V L : ℕ} {mem : ℕ → ℕ} {c a : NatExpr} :
    (signVote E V L c a).eval mem =
      (decide (0 ≤ (2*(c.eval mem : ℤ) - E)*(((V*L:ℕ):ℤ) - 2*(a.eval mem:ℤ)))).toNat := by
  simp only [signVote, NatExpr.eval]
  have h : E*(V*L)+4*c.eval mem*a.eval mem ≤ 2*(V*L)*c.eval mem+2*E*a.eval mem ↔
      0 ≤ (2*(c.eval mem : ℤ) - E)*(((V*L:ℕ):ℤ) - 2*(a.eval mem:ℤ)) := by
    rw [← Int.ofNat_le]
    push_cast
    constructor <;> intro h <;> linarith only [h]
  simp only [h]
  split <;> rename_i hh <;> simp only [hh, decide_true, decide_false] <;> rfl

theorem rawVote_correct {n m k E V L labels bell base : ℕ} {mem : ℕ → ℕ}
    {reads : Fin V → Fin L → SlotOutcome m k} {P : PauliString n}
    {outs : Fin E → Fin n → Qubit × Qubit} (q : Fin m) (hE : 0 < E)
    (hp : PauliRow mem labels P) (hb : BellRows mem bell outs) (hs : SignRows mem base reads) :
    (signVote E V L (dynCount n labels E bell) (signTally m V L base q.val)).eval mem =
      (detVoteSignBool (bellTallyRat hE P outs) reads q).toNat := by
  rw [signVote_spec, (dynCount_spec hp hb).1, signTally_spec hs q]
  rfl

end WUP.PauliTomography.UniformPilot
