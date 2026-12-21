import WUP.PauliTomography.UniformStageBounds

/-! A live training shot is a fixed-field slot sequence. Repeat the field
in each mixture entry. This charges even a redundant draw of the mixture,
so it also covers the live branch which directly runs uniformPOVM. -/
noncomputable section
namespace WUP.PauliTomography.UniformPublic
open WUP.Foundations WUP.InfoGain WUP.WeakMeasurement UniformKernel
open UniformGroups
set_option maxHeartbeats 1600000
variable {U M idx E n m G : ℕ} {d : Schedule.Public} {P : Fin M → PauliString d.n}
  {s : DetRetryTreeState d.n M}

def fixedField (db : DetSavedGroupBundle n m G) (u : ℕ)
    (f : Fin m → RatPair) : DetPauliSavedCircuit n m where
  P_pos := db.P_pos
  uExp := u
  slotExp := newSlots db u
  k := db.k
  hk := db.hk
  isCold := true
  rRot := 1
  hrRot := le_rfl
  fieldCoeffsRat := fun _ => f

def extractWork (k p e : ℕ) :=
  let flag := ExtraCoin.rawFlag k p
  let cell := ExtraCoin.cellCode (k := 0) (p := e) e
  (12+4*k)*ExtraCoin.width k p + NatExpr.syntaxNodes flag + sramWorstBitOps flag +
    (12*ExtraCoin.width 0 e + NatExpr.syntaxNodes cell + sramWorstBitOps cell)

def LivePaid (h : Schedule.Dispatch U d) (hs : UniformGroups.Ready U d P idx s)
    (p : Fin M → RatPair) (E : ℕ) : Prop :=
  let db := bundle P d.h d.a d.k h.hkpos s idx hs.valid
  let u := strength d.h M d.a (idx+1)
  let x := fun i => p (s.active.pauliActiveOrder.symm i).1
  let z := fun i => s.zPrevRat (s.active.pauliActiveOrder.symm i).1
  Limits U d.a u E db ∧ db.k = 2^Nat.clog 2 db.k ∧
  (∀ i, extractWork db.k d.bits (old db i + db.tExp) ≤ extractionBudget U) ∧
  (extractWork db.k d.bits (newSlots db u + u) ≤ extractionBudget U) ∧
  ∀ (j : ℕ), j < lengthOfPath d.a → ∀ pref : Prefix d.a u db j,
    let f := fun i => value d.a u db x z pref i j
    let C := fixedField db u f
    Stored U d.bits s.active.card C ∧
    ∀ (t : ReadoutTape C d.bits) (o : Fin C.L → QubitVec (4*C.k)),
      C.fieldCoeffsRat (pick C t.mixBits) = f ∧
      readoutWork C d.R d.sk (childWidth U) h.hkpow t o + extractionBudget U ≤ childBudget U

theorem live_paid (h : Schedule.Dispatch U d) (hM : M ≤ d.m)
    (hs : UniformGroups.Ready U d P idx s) (hE : E ≤ 2^d.h)
    (p : Fin M → RatPair) (hp : ∀ i, PulseFits U (p i)) : LivePaid h hs p E := by
  unfold LivePaid
  intro db u x z
  have hl := limits h hM hs hE
  have hexp (t : ℕ) (ht : 4^t ≤ U) : t ≤ U :=
    Nat.lt_two_pow_self.le.trans ((Nat.pow_le_pow_left (by decide : 2 ≤ 4) _).trans ht)
  refine ⟨hl,h.hkpow,fun i => extraction_bound h.hk h.hbits
    (Nat.add_le_add (hexp _ (hl.oldSlots i)) hl.previous),
    extraction_bound h.hk h.hbits (Nat.add_le_add (hexp _ hl.slots) hl.next),?_⟩
  intro j hj pref f C
  have hr : 1 ≤ U := by have := h.big; omega
  have hfit : SavedFits C d.bits (childWidth U) := by
    refine ⟨?_,pauliTwoLamRat_child_fits hl.next hl.slots,
      by have := childWidth_ge U; have := h.hbits; omega⟩
    intro _ i
    rw [lengthOfPath,rotStep_one_eq] at hj
    exact value_fits db x z pref i ⟨j,hj⟩ le_rfl hl.rank hl.batch hl.previous hl.next
      (hl.oldSlots i) hl.slots (hp _) (hs.z _ (s.active.pauliActiveOrder.symm i).2)
  refine ⟨⟨hfit,hl.slots,hr⟩,?_⟩
  intro t o
  have hread := readoutWork_le C d.R d.sk h.hkpow t o h.hRpos h.hskpos hfit
  exact ⟨rfl,(Nat.add_le_add_right (hread.trans (Nat.le_add_right _ _)) _).trans
    (cost_le_child C h.hn hl.positions hr h.hk hl.slots h.hR h.hsk h.hbits)⟩

end WUP.PauliTomography.UniformPublic
