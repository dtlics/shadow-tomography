import WUP.FermionicPool.Table3HeavyMask

/-! Complete dynamic mask of triples meeting a marked vertex. -/
noncomputable section
namespace WUP.FermionicPool.RecoveryRAM
open WUP.Foundations WUP.PauliTomography
set_option maxHeartbeats 1600000

variable {n : ℕ}
abbrev Triple (n : ℕ) := Finset (Fin (2*n))

lemma expr_congr (e : NatExpr) (f g : ℕ → ℕ) (h : ∀ j, j < e.span → f j = g j) :
    e.eval f = e.eval g ∧ e.peak f = e.peak g := by
  induction e with
  | const => exact ⟨rfl,rfl⟩
  | load i => exact ⟨h i (Nat.lt_succ_self _),h i (Nat.lt_succ_self _)⟩
  | sqrt x ih => simp only [NatExpr.peak,NatExpr.eval,(ih h).1,(ih h).2,and_self]
  | mux c x y ih ix iy =>
    simp only [NatExpr.span] at h
    obtain ⟨a,b⟩ := ih (fun i hi => h i (by omega))
    obtain ⟨d,e⟩ := ix (fun i hi => h i (by omega))
    obtain ⟨j,k⟩ := iy (fun i hi => h i (by omega))
    simp [NatExpr.peak,NatExpr.eval,a,b,d,e,j,k]
  | add x y ix iy | sub x y ix iy | div x y ix iy | mul x y ix iy | eq x y ix iy | le x y ix iy =>
    simp only [NatExpr.span] at h
    obtain ⟨a,b⟩ := ix (fun i hi => h i (by omega))
    obtain ⟨d,e⟩ := iy (fun i hi => h i (by omega))
    simp [NatExpr.peak,NatExpr.eval,a,b,d,e]

def mark (i : Fin (2*n)) (m : ℕ) (e : Triple n) : NatExpr :=
  .le (.const 1) (count (heavy i m) e.toList)

def regs (n : ℕ) := 2*n*(cells n*2+4)+3

lemma mark_spec (i : Fin (2*n)) (m : ℕ) (S : Finset (Triple n))
    (hS : S ⊆ triplesAt n i) (e : Triple n) :
    let b := mask (triplesAt n i) S
    (mark i m e).eval b = (if (e ∩ recoveryVertices S m).Nonempty then 1 else 0) ∧
    (mark i m e).size ≤ regs n ∧ (mark i m e).span ≤ cells n ∧
    (mark i m e).peak b ≤ cells n := by
  have hv : 2*n ≤ cells n := by unfold cells; omega
  have ht : e.card ≤ 2*n := by simpa using Finset.card_le_univ e
  obtain ⟨he,hs,hsp,hp⟩ := count_set (heavy i m) (mask (triplesAt n i) S)
    (fun v => v ∈ recoveryVertices S m) e (cells n * 2 + 3) (cells n)
    (fun v _ => heavy_spec i m S hS v) (ht.trans hv)
  rw [Nat.add_assoc (cells n*2) 3 1] at hs
  have hs' : (count (heavy i m) e.toList).size ≤ 2*n*(cells n*2+4)+1 :=
    hs.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ ht) 1)
  have hp' : 0 < cells n := by unfold cells; omega
  simp only [Finset.filter_mem_eq_inter] at he
  simp only [mark,NatExpr.eval,NatExpr.size,NatExpr.span,NatExpr.peak,he,regs,
    ← Finset.card_pos]
  split_ifs <;> omega

abbrev State (n : ℕ) := SRamState (regs n+1) (2*cells n) (2*cells n)
abbrev Prog (n : ℕ) := SRamProg (regs n+1) (2*cells n) (2*cells n)

def dst (i : Fin (2*n)) (e : Triple n) := cells n + addr (triplesAt n i) e

def scan (i : Fin (2*n)) (m : ℕ) : List (Triple n) → Prog n
  | [] => .nop
  | e::es => .seq (scan i m es)
      ((mark i m e).store (regs n) (2*cells n) (2*cells n) (dst i e))

def work (n : ℕ) := (regs n + 1) * NatExpr.unitCost (2*cells n) (2*cells n)

lemma scan_cost (i : Fin (2*n)) (m : ℕ) (l : List (Triple n)) :
    sramMaxCoins (scan i m l) = 0 ∧ sramWorstBitOps (scan i m l) ≤ l.length * work n := by
  induction l with
  | nil => simp [scan,sramMaxCoins,sramWorstBitOps]
  | cons e l ih =>
    obtain ⟨hc,hb⟩ := (mark i m e).store_cost (regs n) (2*cells n) (2*cells n) (dst i e)
    have hs := (mark_spec i m ∅ (Finset.empty_subset _) e).2.1
    simp only [scan,sramMaxCoins,sramWorstBitOps,List.length_cons,Nat.succ_mul,ih.1,hc]
    exact ⟨trivial, Nat.add_le_add ih.2 (hb.trans (Nat.mul_le_mul_right _
      (Nat.add_le_add_right hs 1)))⟩

lemma dst_bound (i : Fin (2*n)) (e : Triple n) (he : e ∈ triplesAt n i) :
    cells n ≤ dst i e ∧ dst i e < 2*cells n := by
  have h := ((mask_addr _ ∅ _ he).2).trans (cells_triples i)
  unfold dst
  omega

lemma dst_inj (i : Fin (2*n)) (e e' : Triple n)
    (he : e ∈ triplesAt n i) (he' : e' ∈ triplesAt n i) (h : dst i e = dst i e') : e = e' := by
  have hh := Nat.add_left_cancel h
  simp only [addr,dite_eq_left he,dite_eq_left he'] at hh
  exact congrArg Subtype.val ((Fintype.equivFin ↥(triplesAt n i)).injective (Fin.ext hh))

def loaded (i : Fin (2*n)) (S : Finset (Triple n)) (st : State n) : Prop :=
  ∀ j, j < cells n → (st.readMemNat j).val = mask (triplesAt n i) S j

lemma scan_spec (i : Fin (2*n)) (m : ℕ) (S : Finset (Triple n)) (hS : S ⊆ triplesAt n i)
    (cs : ℕ → Bool) (st : State n) (hst : loaded i S st)
    (l : List (Triple n)) (hl : ∀ e ∈ l, e ∈ triplesAt n i) :
    let out := sramFinalState (scan i m l) cs st
    loaded i S out ∧ ∀ e ∈ l, (out.readMemNat (dst i e)).val =
      if (e ∩ recoveryVertices S m).Nonempty then 1 else 0 := by
  induction l with
  | nil => exact ⟨hst, by simp⟩
  | cons e l ih =>
    have he := hl e (by simp)
    obtain ⟨ha,hb⟩ := dst_bound i e he
    let prev := sramFinalState (scan i m l) cs st
    obtain ⟨hi,hp⟩ := ih (fun x hx => hl x (by simp [hx]))
    let mem := fun j => (prev.readMemNat j).val
    obtain ⟨hev,hs,hsp,hpk⟩ := mark_spec i m S hS e
    obtain ⟨hev',hpk'⟩ := expr_congr (mark i m e) mem (mask (triplesAt n i) S)
      (fun j hj => hi j (hj.trans_le hsp))
    have hpow : 2*cells n < 2^(2*cells n) := Nat.lt_two_pow_self
    have hh := (mark i m e).store_spec mem cs prev (fun _ _ => rfl) (dst i e) hs
      (by omega) hb (hpk'.le.trans_lt (hpk.trans_lt (by omega))) hpow
    constructor
    · intro j hj
      exact (hh j (by omega)).trans ((ite_eq_right (by omega)).trans (hi j hj))
    intro x hx
    have hx' := hl x hx
    refine (hh (dst i x) (dst_bound i x hx').2).trans ?_
    by_cases hd : dst i x = dst i e
    · rw [ite_eq_left hd, hev', hev, dst_inj i x e hx' he hd]
    · rw [ite_eq_right hd]
      exact hp x ((List.mem_cons.mp hx).resolve_left (fun h => hd (congrArg _ h)))

def loadMask (i : Fin (2*n)) (S : Finset (Triple n)) : State n :=
  ⟨fun _ => sramZero _,fun j => sramWrap _ (mask (triplesAt n i) S j.val),0⟩

lemma loadMask_spec (i : Fin (2*n)) (S : Finset (Triple n)) : loaded i S (loadMask i S) := by
  intro j hj
  have hp : 0 < 2*cells n := by omega
  simp only [SRamState.readMemNat,hp,↓reduceDIte,loadMask,Nat.mod_eq_of_lt (by omega : j < 2*cells n)]
  apply sramWrap_val_of_lt
  apply lt_of_le_of_lt _ (show 2*cells n < 2^(2*cells n) from Nat.lt_two_pow_self)
  unfold mask
  split_ifs <;> omega

def readMask (i : Fin (2*n)) (st : State n) :=
  (triplesAt n i).filter fun e => (st.readMemNat (dst i e)).val = 1

lemma scan_work (n : ℕ) : (2*n)^3 * work n ≤ 10000*(2*n+2)^16 := by
  have hs : Nat.clog 2 (2*cells n) ≤ 2*cells n :=
    (Nat.clog_le_iff_le_pow one_lt_two).mpr Nat.lt_two_pow_self.le
  have hc : 1 ≤ 2*cells n := by unfold cells; omega
  have hu : NatExpr.unitCost (2*cells n) (2*cells n) ≤
      4*(4*(2*cells n)) + (2*cells n+2*cells n) + 2*cells n + 16*(2*cells n)^2 := by
    simp only [NatExpr.unitCost,sramAluCost,sramMemOpCost,sramWordWidth,sramAddrWidth,
      sramMulCost,max_eq_right hc]
    omega
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hu)).trans ?_
  unfold regs cells
  ring_nf
  omega

theorem markedController (i : Fin (2*n)) (m : ℕ) :
    ∃ p : Prog n, sramMaxCoins p = 0 ∧ sramWorstBitOps p ≤ 10000*(2*n+2)^16 ∧
      ∀ S, S ⊆ triplesAt n i → ∀ cs,
        readMask i (sramFinalState p cs (loadMask i S)) =
          (triplesAt n i).filter (fun e => (e ∩ recoveryVertices S m).Nonempty) := by
  obtain ⟨hc,hb⟩ := scan_cost i m (triplesAt n i).toList
  rw [Finset.length_toList] at hb
  refine ⟨_,hc,hb.trans ((Nat.mul_le_mul_right _ (card_triplesAt_le n i)).trans
    (scan_work n)), ?_⟩
  intro S hS cs
  have h := (scan_spec i m S hS cs _ (loadMask_spec i S) (triplesAt n i).toList
    (fun _ he => Finset.mem_toList.mp he)).2
  apply Finset.filter_congr
  intro e he
  rw [h e (Finset.mem_toList.mpr he)]
  simp [Finset.nonempty_iff_ne_empty]

end WUP.FermionicPool.RecoveryRAM
