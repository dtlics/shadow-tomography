import WUP.PauliTomography.StructuralMain1Bridge
import WUP.PauliTomography.UniformRatExpr
import WUP.PauliTomography.UniformRatBound

/-! Unsigned straight-line programs for signed feedback. A shot occupies two
    consecutive words, first the sign bit, then the exact offset-cell index.
    The two words remain separate even when only one offset cell exists. -/
namespace WUP.PauliTomography
open WUP.Foundations WUP.WeakMeasurement WUP.InfoGain

namespace IntExpr

def readSum : {n : ℕ} → (Fin n → IntExpr) → IntExpr
  | 0, _ => .ofNat (.const 0)
  | n+1, f => (readSum (fun i : Fin n => f i.castSucc)).add (f (Fin.last n))

theorem readSum_eval {n : ℕ} (mem : ℕ → ℕ) (f : Fin n → IntExpr) :
    (readSum f).eval mem = ∑ i, (f i).eval mem := by
  induction n with
  | zero => simp [readSum, NatExpr.eval]
  | succ n ih => rw [readSum, eval_add, ih, Fin.sum_univ_castSucc]

theorem readSum_bound {n s a l : ℕ} (f : Fin n → IntExpr)
    (h : ∀ i, (f i).size ≤ s ∧ (f i).span ≤ a ∧ (f i).literal ≤ l) :
    (readSum f).size ≤ 2 + n*(s+2) ∧ (readSum f).span ≤ a ∧ (readSum f).literal ≤ l := by
  induction n with
  | zero =>
    simp [readSum, ofNat, size, span, literal, NatExpr.size, NatExpr.span, NatExpr.literal]
  | succ n ih =>
    have h₁ := ih (fun i => f i.castSucc) (fun i => h _)
    have h₂ := h (Fin.last n)
    rw [readSum, Nat.succ_mul]
    simp only [size, span, literal, add, NatExpr.size, NatExpr.span, NatExpr.literal] at h₁ h₂ ⊢
    omega

end IntExpr

def cellExpr (addr M : ℕ) : IntExpr :=
  ⟨.add (.mul (.const 2) (.load (addr+1))) (.const 1),
   .mux (.load addr) (.const 0) (.const (2*M))⟩

def readSumExpr (base B N M : ℕ) : IntExpr :=
  IntExpr.readSum (fun i : Fin B =>
    IntExpr.readSum (fun j : Fin N => cellExpr (base + 2*(i.val*N+j.val)) M))

def readRawExpr (base u t B M : ℕ) : RatExpr :=
  ⟨(readSumExpr base B (4^t) M).scale (.const (2^u)), .const (2*B*2^t*M)⟩

def readoutExpr (d : RatExpr) (base u t B M : ℕ) : RatExpr :=
  d.mul (readRawExpr base u t B M)

def ShotRows {B N M : ℕ} (mem : ℕ → ℕ) (base : ℕ)
    (shots : Fin B → Fin N → Bool × Fin M) : Prop :=
  ∀ i j, mem (base + 2*(i.val*N+j.val)) = (shots i j).1.toNat ∧
    mem (base + 2*(i.val*N+j.val) + 1) = (shots i j).2.val

theorem cellExpr_eval {mem : ℕ → ℕ} {addr M c : ℕ} {b : Bool}
    (h : mem addr = b.toNat) (hc : mem (addr+1) = c) :
    (cellExpr addr M).eval mem =
      (if b then (M : ℤ) else -(M : ℤ)) + (2 * (c : ℤ) + 1 - (M : ℤ)) := by
  cases b <;> simp [cellExpr, IntExpr.eval, NatExpr.eval, h, hc]; ring

theorem readoutExpr_rep {mem : ℕ → ℕ} {d : RatExpr} {q : RatPair}
    {base u t B M : ℕ} {shots : Fin B → Fin (4^t) → Bool × Fin M}
    (hd : d.Rep mem q) (hb : 0 < B) (hm : 0 < M) (hs : ShotRows mem base shots) :
    (readoutExpr d base u t B M).Rep mem (readoutStepRat q u t B M hb hm shots) := by
  unfold readoutExpr readoutStepRat
  refine hd.mul ⟨?_, rfl⟩
  simp only [readRawExpr, IntExpr.eval_scale, readSumExpr, IntExpr.readSum_eval, NatExpr.eval]
  refine congrArg (fun z : ℤ => z * ((2^u : ℕ) : ℤ)) ?_
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact cellExpr_eval (hs i j).1 (hs i j).2

theorem readSumExpr_bound (base B N M : ℕ) :
    let x := readSumExpr base B N M
    x.size ≤ 2 + B*(4+N*11) ∧ x.span ≤ base + 2*(B*N) ∧ x.literal ≤ 2+2*M := by
  intro x
  have h : ∀ i : Fin B,
      let y := IntExpr.readSum (fun j : Fin N => cellExpr (base+2*(i.val*N+j.val)) M)
      y.size ≤ 2 + N*(9+2) ∧ y.span ≤ base+2*(B*N) ∧ y.literal ≤ 2+2*M := by
    intro i
    refine IntExpr.readSum_bound (s := 9) _ ?_
    intro j
    have hh := Nat.mul_le_mul_right N i.isLt
    rw [Nat.succ_mul] at hh
    simp only [cellExpr, IntExpr.size, IntExpr.span, IntExpr.literal, NatExpr.size, NatExpr.span, NatExpr.literal]
    omega
  have ht := IntExpr.readSum_bound (fun i : Fin B =>
      IntExpr.readSum (fun j : Fin N => cellExpr (base+2*(i.val*N+j.val)) M)) h
  exact ⟨ht.1.trans_eq (by ring), ht.2⟩

theorem readoutExpr_bound (d : RatExpr) (base u t B M : ℕ) :
    let e := readoutExpr d base u t B M
    e.size ≤ 2*(d.size + (7 + B*(4+4^t*11))) + 7 ∧
    e.span ≤ max d.span (base + 2*(B*4^t)) ∧
    e.literal ≤ max d.literal (2+2*M+2^u+2*B*2^t*M) := by
  intro e
  have h := readSumExpr_bound base B (4^t) M
  dsimp only [e, readoutExpr]
  refine ⟨(RatExpr.size_mul_le _ _).trans ?_, (RatExpr.span_mul_le _ _).trans ?_,
    (RatExpr.literal_mul_le _ _).trans ?_⟩
  · have hh := h.1
    simp only [readRawExpr, RatExpr.size, IntExpr.size, IntExpr.scale, NatExpr.size] at hh ⊢
    omega
  · refine max_le_max le_rfl ?_
    have hh := h.2.1
    simp only [readRawExpr, RatExpr.span, IntExpr.span, IntExpr.scale, NatExpr.span] at hh ⊢
    omega
  · refine max_le_max le_rfl ?_
    have hh := h.2.2
    have h0 := Nat.zero_le (2^u)
    simp only [readRawExpr, RatExpr.literal, IntExpr.literal, IntExpr.scale, NatExpr.literal] at hh ⊢
    omega


/-- The memory for one label uses logical repetition and slot indices.
    Flattening into the protocol's dependent output alphabet happens only
    in the representation predicate. The program never enumerates that alphabet. -/
def TransitionRows {n m G : ℕ} (mem : ℕ → ℕ) (base aExp uExp : ℕ)
    (dbun : DetSavedGroupBundle n m G) (k' : ℕ)
    (out : oneTransitionStepV ((2 : ℝ) ^ (-(aExp : ℤ))) ((2 : ℝ) ^ (-(uExp : ℤ))) dbun.toIdeal k')
    (i : Fin m) : Prop :=
  let a : ℝ := (2 : ℝ) ^ (-(aExp : ℤ))
  let u : ℝ := (2 : ℝ) ^ (-(uExp : ℤ))
  let B := if k' = 0 then rotStep (pauliR a) 1 * pauliB a else pauliB a
  let N := oneTransitionN u dbun.toIdeal k' i
  ∀ (l : Fin B) (s : Fin N),
    let q := oneTransitionShotEquiv u dbun.toIdeal k' ⟨i, s⟩
    mem (base + 2*(l.val*N+s.val)) = (out l q).1.toNat ∧
    mem (base + 2*(l.val*N+s.val) + 1) = (out l q).2.val

def readTransitionExpr (p z : RatExpr) (base k' u t B : ℕ) : RatExpr :=
  readoutExpr (if k' = 0 then p.divSafe z else .ofNat (.const 1)) base u t B (2^(t+u))

theorem readTransitionExpr_rep {n m G : ℕ} {mem : ℕ → ℕ} {base aExp uExp : ℕ}
    (dbun : DetSavedGroupBundle n m G) (p z : Fin m → RatPair) {k' : ℕ}
    (out : oneTransitionStepV ((2 : ℝ) ^ (-(aExp : ℤ))) ((2 : ℝ) ^ (-(uExp : ℤ))) dbun.toIdeal k')
    (i : Fin m) {px zx : RatExpr} (hp : px.Rep mem (p i)) (hz : zx.Rep mem (z i))
    (h : TransitionRows mem base aExp uExp dbun k' out i) :
    let a : ℝ := (2 : ℝ) ^ (-(aExp : ℤ))
    let u := if k' = 0 then dbun.tExp else uExp
    let t := if k' = 0 then (dbun.circ (dbun.grp i)).slotExp else pauliSlotCountExp m dbun.k uExp
    let B := if k' = 0 then rotStep (pauliR a) 1 * pauliB a else pauliB a
    (readTransitionExpr px zx base k' u t B).Rep mem (detReadoutStepRat aExp uExp dbun p z k' out i) := by
  intro a u t B
  let v : ℝ := (2 : ℝ) ^ (-(uExp : ℤ))
  have he : oneTransitionN v dbun.toIdeal k' i = 4 ^ t := by
    dsimp only [oneTransitionN, t, DetSavedGroupBundle.toIdeal, DetPauliSavedCircuit.toIdeal,
      DetPauliSavedCircuit.L, v]
    split_ifs
    · rfl
    · exact pauliSlotCount_eq_pow_four_exp dbun.hk
  unfold readTransitionExpr
  dsimp only [detReadoutStepRat]
  refine readoutExpr_rep ?_ _ _ ?_
  · split_ifs
    · exact hp.divSafe hz
    · exact ⟨by simp [RatExpr.ofNat, RatExpr.ofInt, NatExpr.eval, RatPair.ofNat], rfl⟩
  · intro l s
    have hh := h l (Fin.cast he.symm s)
    simp only [Fin.val_cast] at hh
    have he' := congrArg (fun n => base+2*(l.val*n+s.val)) he
    rw [he'] at hh
    exact hh

private theorem read_literal_bound (B u t : ℕ) :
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
  change _ < r*16
  omega

def readTransitionSize (P Z B t : ℕ) :=
  2*((10*(P+Z)+40)+(7+B*(4+4^t*11)))+7

def readTransitionWidth (b B t u S : ℕ) := (b+(B+t+(t+u)+4))*S

theorem readTransitionExpr_bound (p z : RatExpr) (base k' u t B : ℕ) :
    let e := readTransitionExpr p z base k' u t B
    e.size ≤ readTransitionSize p.size z.size B t ∧
    e.span ≤ max (max p.span z.span) (base+2*(B*4^t)) ∧
    e.literal ≤ max (max 1 (max p.literal z.literal))
      (2+2*2^(t+u)+2^u+2*B*2^t*2^(t+u)) := by
  intro e
  let d : RatExpr := if k' = 0 then p.divSafe z else .ofNat (.const 1)
  have hd : d.size ≤ 10*(p.size+z.size)+40 ∧ d.span ≤ max p.span z.span ∧
      d.literal ≤ max 1 (max p.literal z.literal) := by
    unfold d
    split
    · exact ⟨p.size_divSafe_le z, p.span_divSafe_le z, p.literal_divSafe_le z⟩
    · simp [RatExpr.ofNat, RatExpr.ofInt, IntExpr.ofNat, RatExpr.size, IntExpr.size, NatExpr.size,
        RatExpr.span, IntExpr.span, NatExpr.span, RatExpr.literal, IntExpr.literal, NatExpr.literal]
  have h := readoutExpr_bound d base u t B (2^(t+u))
  exact ⟨h.1.trans (by unfold readTransitionSize; omega),
    h.2.1.trans (max_le_max hd.2.1 le_rfl), h.2.2.trans (max_le_max hd.2.2 le_rfl)⟩


theorem readTransitionExpr_peak {mem : ℕ → ℕ} {p z : RatExpr} {b : ℕ}
    (base k' u t B : ℕ) (hb : 0 < b)
    (hp : p.literal < 2^b) (hz : z.literal < 2^b)
    (hm : ∀ i < max (max p.span z.span) (base+2*(B*4^t)), mem i < 2^b) :
    let e := readTransitionExpr p z base k' u t B
    e.peak mem < 2^(readTransitionWidth b B t u (readTransitionSize p.size z.size B t)) := by
  intro e
  let w := b + (B+t+(t+u)+4)
  have h := readTransitionExpr_bound p z base k' u t B
  have hl : 2^b ≤ 2^w := Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
  have hℓ : e.literal < 2^w := by
    refine h.2.2.trans_lt (max_lt ?_ ?_)
    · exact max_lt (lt_of_lt_of_le (Nat.one_lt_pow (by omega) (by decide : 1 < 2) : 1 < 2^b) hl)
        (max_lt (hp.trans_le hl) (hz.trans_le hl))
    · exact (read_literal_bound B u t).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))
  have H := e.peak_lt (mem := mem) (b := w) (by unfold w; omega) hℓ
    (fun i hi => (hm i (hi.trans_le h.2.1)).trans_le hl)
  exact H.trans_le (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left w h.1))

end WUP.PauliTomography

