import WUP.PauliTomography.UniformPilotFrames

/-! The retry controller already has the signed Bell numerator, so a final
slot vote can use just its two unsigned limbs and the measured sign bits.
The denominator never enters the comparison. -/
namespace WUP.PauliTomography.UniformPilot
open WUP.Foundations WUP.WeakMeasurement NatExpr
set_option maxHeartbeats 1200000
variable {m k V L : ℕ} (z : RatPair)
    (reads : Fin V → Fin L → SlotOutcome m k) (q : Fin m)

def slotWords (j : ℕ) : ℕ :=
  if j = 0 then z.num.toNat else
  if j = 1 then (-z.num).toNat else
    rect (fun a : Fin (V*L) =>
      let vt : Fin V × Fin L := finProdFinEquiv.symm a
      fun i => (slotSignBit (reads vt.1 vt.2) i).val) (j-2)

theorem slotWords_spec : SignRows (slotWords z reads) 2 reads := by
  intro v t i
  let f := fun a : Fin (V*L) =>
    let vt : Fin V × Fin L := finProdFinEquiv.symm a
    fun i => (slotSignBit (reads vt.1 vt.2) i).val
  have he : (finProdFinEquiv (v,t)).val = v.val*L+t.val := by
    simp [finProdFinEquiv,Nat.mul_comm,Nat.add_comm]
  rw [slotWords,ite_eq_right (by omega),ite_eq_right (by omega),
    show 2+(v.val*L+t.val)*m+i.val-2 = (v.val*L+t.val)*m+i.val by omega,
    ← he,(rect_spec f (finProdFinEquiv (v,t)) i).2]
  simp only [f,Equiv.symm_apply_apply]

def slotVote (m V L q : ℕ) : NatExpr :=
  let a := NatExpr.mul (.const 2) (signTally m V L 2 q)
  .mux (.load 0) (.le a (.const (V*L)))
    (.mux (.load 1) (.le (.const (V*L)) a) (.const 1))

def slotNodes (V L : ℕ) := 20+2*(V*(2+L*2))

theorem slotVote_size (m V L q : ℕ) :
    (slotVote m V L q).size ≤ slotNodes V L := by
  have h : (signTally m V L 2 q).size ≤ 1+V*((1+L*(1+1))+1) :=
    total_size _ (fun _ => total_size _ (fun _ => le_rfl))
  simp only [slotVote,NatExpr.size,slotNodes]
  rw [show 1+L*(1+1)+1 = 2+L*2 by omega] at h
  omega

private lemma sign_iff (x : ℤ) (a b : ℕ) :
    (if x.toNat ≠ 0 then (if 2*a ≤ b then 1 else 0)
      else if (-x).toNat ≠ 0 then (if b ≤ 2*a then 1 else 0) else 1) = 1 ↔
      0 ≤ x * ((b:ℤ) - 2*(a:ℤ)) := by
  rw [mul_nonneg_iff]
  have hx : x.toNat = 0 ↔ x ≤ 0 := by omega
  have hy : (-x).toNat = 0 ↔ -x ≤ 0 := by omega
  by_cases h : x.toNat = 0
  · rw [ite_eq_right (not_not.mpr h)]
    by_cases g : (-x).toNat = 0
    · rw [ite_eq_right (not_not.mpr g)]; omega
    · rw [ite_eq_left g]
      split <;> omega
  · rw [ite_eq_left h]
    split <;> omega

theorem slotVote_eval :
    decide ((slotVote m V L q.val).eval (slotWords z reads) = 1) =
      detVoteSignBool z reads q := by
  unfold detVoteSignBool
  rw [← signTally_spec (slotWords_spec z reads) q]
  have h₀ : slotWords z reads 0 = z.num.toNat := rfl
  have h₁ : slotWords z reads 1 = (-z.num).toNat := rfl
  simp only [slotVote,NatExpr.eval,h₀,h₁]
  exact decide_eq_decide.mpr (sign_iff _ _ _)

def slotCells (m V L : ℕ) := 2+V*L*m
def slotWidth (m V L E : ℕ) := slotCells m V L + 2*V*L + E + 2

theorem slotVote_fit (E : ℕ) (hz : z.num.natAbs ≤ E) :
    let a := slotVote m V L q.val
    a.peak (slotWords z reads) ≤ E+2*V*L+2 ∧ a.span ≤ slotCells m V L := by
  obtain ⟨ha,hb⟩ := signTally_bound (slotWords_spec z reads) q
  have hc := ((signTally m V L 2 q.val).eval_le_peak _).trans ha
  have h₀ : slotWords z reads 0 = z.num.toNat := rfl
  have h₁ : slotWords z reads 1 = (-z.num).toNat := rfl
  simp only [slotVote,NatExpr.peak,NatExpr.eval,NatExpr.span,h₀,h₁,slotCells,mul_assoc,
    max_le_iff]
  rw [Nat.mul_assoc] at hb
  have iteBound {p : Prop} [Decidable p] {a b c : ℕ} (ha : a ≤ c) (hb : b ≤ c) :
      (if p then a else b) ≤ c := by split <;> assumption
  repeat' apply And.intro
  all_goals repeat' apply iteBound
  all_goals omega

def slotMachine (m V L E q : ℕ) :=
  (slotVote m V L q).compile (slotNodes V L) (slotCells m V L) (slotWidth m V L E) 0

theorem slotMachine_cost (m V L E q : ℕ) :
    let p := slotMachine m V L E q
    sramMaxCoins p = 0 ∧ syntaxNodes p ≤ 7 * slotNodes V L ∧
      sramWorstBitOps p ≤ slotNodes V L *
        (40 * (slotCells m V L + slotWidth m V L E + 2)^2) := by
  obtain ⟨hc,hb,hn⟩ := (slotVote m V L q).compile_resources
    (slotNodes V L) (slotCells m V L) (slotWidth m V L E) 0
  have hs := slotVote_size m V L q
  have ha : sramAddrWidth (slotCells m V L) ≤ slotCells m V L + 1 := by
    have : Nat.clog 2 (slotCells m V L) ≤ slotCells m V L :=
      Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
    unfold sramAddrWidth; omega
  refine ⟨hc,hn.trans (by omega),hb.trans (Nat.mul_le_mul hs ?_)⟩
  exact (NatExpr.unitCost_le _ _).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))

def runSignAt (E : ℕ) : Bool :=
  let R := slotNodes V L
  let N := slotCells m V L
  let W := slotWidth m V L E
  let st := sramInitState (R+1) N W (fun i => sramWrap W (slotWords z reads i.val))
  let s := sramFinalState (slotMachine m V L E q.val) (fun _ => false) st
  decide ((s.regs (slot R 0)).val = 1)

theorem runSignAt_eq (E : ℕ) (hz : z.num.natAbs ≤ E) :
    runSignAt z reads q E = detVoteSignBool z reads q := by
  let R := slotNodes V L
  let N := slotCells m V L
  let W := slotWidth m V L E
  let st := sramInitState (R+1) N W (fun i => sramWrap W (slotWords z reads i.val))
  let a := slotVote m V L q.val
  have hw : W < 2^W := Nat.lt_two_pow_self
  have hh : N < 2^W ∧ E+2*V*L+2 < 2^W ∧ 1 ≤ W := by
    dsimp only [N,W,slotWidth] at hw ⊢; omega
  obtain ⟨hp,hs⟩ := slotVote_fit z reads q E hz
  have hx (j : ℕ) (hj : j < a.span) : (st.readMemNat j).val = slotWords z reads j := by
    have hN : j < N := hj.trans_le hs
    have h0 := Nat.zero_lt_of_lt hN
    have hval : slotWords z reads j < 2^W := by
      apply lt_of_le_of_lt _ hh.2.1
      unfold slotWords
      split
      · omega
      split
      · omega
      unfold rect
      split
      · apply le_trans _ (show 2 ≤ E+2*V*L+2 by omega)
        exact Fin.isLt _ |>.le
      · omega
    simp only [st,sramInitState,SRamState.readMemNat,dite_eq_left h0,
      Nat.mod_eq_of_lt hN,sramWrap_val_of_lt hval]
  have he := a.compile_bounded _ (fun _ => false) st hx 0
    (by simpa only [zero_add] using slotVote_size m V L q.val)
    hh.2.2 (hs.trans_lt hh.1) (hp.trans_lt hh.2.1)
  exact (congrArg (fun b : ℕ => decide (b = 1)) he.2.2.1).trans (slotVote_eval z reads q)

def runSign := runSignAt z reads q (max z.den z.num.natAbs)

theorem runSign_eq : runSign z reads q = detVoteSignBool z reads q :=
  runSignAt_eq z reads q _ (le_max_right _ _)

/-- For every transition record the machine dimensions are fixed in advance
by the shot count, independently of the measurement bits. -/
theorem runSign_bell {n E : ℕ} (hE : 0 < E) (P : PauliString n)
    (outs : Fin E → Fin n → Qubit × Qubit) :
    runSign (bellTallyRat hE P outs) reads q =
      runSignAt (bellTallyRat hE P outs) reads q (4*E) := by
  have ht : |bellTallyInt P outs| ≤ (E : ℤ) := by
    calc
      _ ≤ ∑ j, |bellPauliSignInt P (outs j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin E, (1 : ℤ) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have h : |(bellPauliSignInt P (outs j) : ℝ)| ≤ 1 := by
          rw [bellPauliSignInt_cast]
          exact abs_le.mpr (bellPauliSign_bounds _ _)
        exact_mod_cast h
      _ = _ := by simp
  have h : (bellTallyInt P outs).natAbs ≤ E := by
    exact_mod_cast (show ((bellTallyInt P outs).natAbs : ℤ) ≤ E by
      rw [Int.natCast_natAbs]; exact ht)
  unfold runSign
  dsimp only [bellTallyRat]
  rw [max_eq_left (show (bellTallyInt P outs).natAbs ≤ 4*E by omega)]
  
end WUP.PauliTomography.UniformPilot
