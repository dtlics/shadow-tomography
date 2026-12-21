import WUP.PauliTomography.UniformRetryRoutes

/-! Read both bits of a sampled vote using the packed row lengths and sampled offset. -/
namespace WUP.PauliTomography.UniformPair
open WUP.Foundations WUP.PauliTomography.UniformRetry
variable {M : ℕ}

def pickBase (a : Fin M → ℕ) (x : ℕ) (i : Fin M) : NatExpr :=
  scan fun j => if j = i then .load x else if j.val < i.val then .load (a j) else .const 0

lemma pickBase_spec {N : ℕ} (a r : Fin M → ℕ) (x : ℕ) (mem : ℕ → ℕ)
    (ha : ∀ j, a j < N) (hr : ∀ j, mem (a j) = r j) (hx : x < N)
    (i : Fin M) (ho : mem x ≤ r i) (hsum : ∑ j, r j ≤ 2*M) :
    let e := pickBase a x i
    e.eval mem = rowBase r i + mem x ∧ e.span ≤ N ∧ e.size ≤ 1 + M*2 ∧ e.peak mem ≤ 2*M := by
  have hb : ∀ j, r j ≤ 2*M := fun j =>
    (Finset.single_le_sum (f:=r) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans hsum
  have h₁ : (pickBase a x i).span ≤ N ∧ (pickBase a x i).size ≤ 1 + M*2 ∧
      (pickBase a x i).peak mem ≤ M*(2*M) :=
    scan_bounds _ _ (K:=1) (by
      intro j; have := ha j; have := hb j; have := hb i
      split_ifs <;> simp [NatExpr.span,NatExpr.size,NatExpr.peak,hr] <;> omega)
  refine ⟨?_,h₁.1,h₁.2.1,?_⟩
  · have off : (∑ j : Fin M, if j = i then mem x else 0) = mem x := by simp
    rw [pickBase,scan_eval,rowBase]
    conv_rhs => rhs; rw [← off]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : j = i
    · subst j; simp [NatExpr.eval]
    · simp only [h,↓reduceIte,add_zero]
      split <;> simp [NatExpr.eval,hr]
  · rw [pickBase,scan_peak mem (by intro j; split_ifs <;> rfl),scan_eval]
    refine le_trans ?_ hsum
    apply Finset.sum_le_sum
    intro j _
    by_cases h : j = i
    · subst j; simpa [NatExpr.eval] using ho
    · simp only [h,↓reduceIte]
      split <;> simp [NatExpr.eval,hr]

def pickBit (a : Fin M → ℕ) (b : Fin (2*M) → ℕ) (x : ℕ) (i : Fin M) : NatExpr :=
  .mux (.load (a i)) (selectBit b (pickBase a x i)) (.const 0)

def pickMem {t : ℕ} (r : Fin M → ℕ) (out : Fin t → Bool) (k j : ℕ) :=
  if j = 3*M then k else firstMem r out j

def runPick {t : ℕ} (r : Fin M → ℕ) (out : Fin t → Option Bool) (i : Fin M)
    (k : Fin (max 1 (r i))) :=
  unpack fun b =>
    runRoute (2*M) (3*M+1) (pickMem r (fun q => decide (voteCode b (out q) ≠ 0)) k.val)
      (pickBit left (addr M) (3*M) i)

theorem runPick_eq {t : ℕ} {r : Fin M → ℕ}
    (h : Fintype.card (Σ i, Fin (r i)) = t) (ht : t ≤ 2*M)
    (out : Fin t → Option Bool) (i : Fin M) (k : Fin (max 1 (r i))) :
    runPick r out i k =
      if hi : 0 < r i then out (Fintype.pauliRowsOfCardEq h ⟨i,⟨k.val,by omega⟩⟩) else none := by
  apply unpack_eq
  intro b
  let data := fun q => decide (voteCode b (out q) ≠ 0)
  let mem := pickMem r data k.val
  have hsum : ∑ i, r i ≤ 2*M := by simpa [← h,Fintype.card_sigma] using ht
  have hb : ∀ j, r j ≤ 2*M := fun j =>
    (Finset.single_le_sum (f:=r) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans hsum
  have hr : ∀ j, mem (left j) = r j := by
    intro j; simp [mem,pickMem,firstMem,left,show j.val ≠ 3*M by omega]
  have hc : Compact mem (addr M (m:=2*M)) data := by
    constructor
    · intro j
      simp only [mem,pickMem,firstMem,addr]
      split_ifs <;> first | omega | exact Bool.toNat_le _
    · intro j hj
      simp [mem,pickMem,firstMem,addr,hj,show M+j.val ≠ 3*M by omega]
  have hi := hb i
  have hm : ∀ j, mem j ≤ 3*M+1 + 1 := by
    intro j
    unfold mem pickMem firstMem
    split
    · omega
    split
    next h => have := hb ⟨j,h⟩; omega
    next => split <;> first | omega | exact (Bool.toNat_le _).trans (by omega)
  have hx : mem (3*M) = k.val := by simp [mem,pickMem]
  obtain ⟨h1,h2,h3,h4⟩ := pickBase_spec (N:=3*M+1) left r (3*M) mem
    (by intro j; unfold left; omega) hr (by omega) i (by omega) hsum
  obtain ⟨hs,hz,hp⟩ := selectBit_bound (N:=3*M+1) (a:=addr M (m:=2*M)) (pickBase left (3*M) i)
    (by intro j; unfold addr; omega) hc.1 h2 h4
  have hmul := Nat.mul_le_mul_left (2*M)
    (show (pickBase left (3*M) i).size + 6 ≤ 1+2*M*2+6 by omega)
  have hsel := NatExpr.eval_le_peak (selectBit (addr M (m:=2*M)) (pickBase left (3*M) i)) mem
  have hq : 2*M ≤ 2*M*(2*M+1) := by nlinarith
  rw [runRoute_eq hm]
  · simp only [pickBit,NatExpr.eval,hr]
    by_cases hri : 0 < r i
    · rw [ite_eq_left hri.ne',dite_eq_left hri]
      have hh := selectBit_spec hc ht (idx:=pickBase left (3*M) i)
      rw [hh (j:=Fintype.pauliRowsOfCardEq h ⟨i,⟨k.val,by omega⟩⟩)
        (by rw [rowRank_cast,h1,hx])]
      unfold data
      generalize out _ = v
      cases b <;> cases v with
      | none => rfl
      | some v => cases v <;> rfl
    · simp [Nat.eq_zero_of_not_pos hri,voteCode]
  · simp only [pickBit,routeRegs,gateBudget,NatExpr.span,NatExpr.size,NatExpr.peak,NatExpr.eval,hr]
    have hleft : left i < 3*M+1 := by unfold left; omega
    split <;> omega

end WUP.PauliTomography.UniformPair
