import WUP.PauliTomography.UniformReadoutSRam

/-! Canonical finite input layout. The ordinal of a logical shot in the ideal
    alphabet is used only to state which observed bit is packed at an address.
    The compiled arithmetic depends solely on public counts and exponents. -/
namespace WUP.PauliTomography.FeedbackRecord
open WUP.Foundations WUP.InfoGain

variable {n J V B N : ℕ}

def interleave (base : ℕ) (a b : Fin B → Fin N → ℕ) (j : ℕ) : ℕ :=
  if (j-base)%2 = 0 then rectangle a ((j-base)/2) else rectangle b ((j-base)/2)

theorem interleave_read (base : ℕ) (a b : Fin B → Fin N → ℕ) (r : Fin B) (s : Fin N) :
    let j := base + 2*(r.val*N+s.val)
    interleave base a b j = a r s ∧ interleave base a b (j+1) = b r s := by
  intro j
  have e0 : (j-base)%2 = 0 := by unfold j; omega
  have e1 : (j+1-base)%2 ≠ 0 := by unfold j; omega
  have e2 : (j-base)/2 = r.val*N+s.val := by unfold j; omega
  have e3 : (j+1-base)/2 = r.val*N+s.val := by unfold j; omega
  simp [interleave,e0,e1,e2,e3,rectangle_get]

variable {R M W : ℕ}

def state (R M W : ℕ) (m : ℕ → ℕ) : SRamState (R+1) M W :=
  sramInitState _ _ _ fun j => sramWrap W (m j.val)

def words (s : SRamState (R+1) M W) (j : ℕ) := (s.readMemNat j).val

theorem read_state (m : ℕ → ℕ) (R : ℕ) {j v : ℕ} (hj : j < M) (h : m j = v) (hv : v < 2^W) :
    words (state R M W m) j = v := by
  simp [words,state,sramInitState,SRamState.readMemNat,show 0 < M by omega,
    Nat.mod_eq_of_lt hj,h,Nat.mod_eq_of_lt hv]

theorem state_bell {m : ℕ → ℕ} {base : ℕ} {xs : Fin J → Fin n → Qubit × Qubit}
    (h : BellRows m base xs) (hM : base+J*(2*n) ≤ M) (hW : 2 ≤ 2^W) :
    BellRows (words (state R M W m)) base xs := by
  intro v i
  have ht := Nat.mul_le_mul_right (2*n) v.isLt
  rw [Nat.succ_mul] at ht
  exact ⟨read_state m R (by omega) (h v i).1 ((xs v i).1.isLt.trans_le hW),
    read_state m R (by omega) (h v i).2 ((xs v i).2.isLt.trans_le hW)⟩

def off (n J V : ℕ) := n+J*(2*n)+V*(2*n)
def slots (n J V B t : ℕ) := off n J V + 2*(B*4^t)
def bits (n J V B t u : ℕ) := slots n J V B t + recordWordWidth J V B t u + 3
def packedExpr (n J V k' u t B : ℕ) :=
  recordReadExpr n 0 J V n (n+J*(2*n)) (off n J V) k' u t B


variable {m G aExp uExp k' : ℕ} {dbun : DetSavedGroupBundle n m G}

/-- The canonical logical input record, before machine word conversion. -/
noncomputable def observed (aExp uExp k' : ℕ) (dbun : DetSavedGroupBundle n m G)
    (i : Fin m) (xs : Fin J → Fin n → Qubit × Qubit) (ys : Fin V → Fin n → Qubit × Qubit)
    (out : oneTransitionStepV ((2 : ℝ) ^ (-(aExp : ℤ))) ((2 : ℝ) ^ (-(uExp : ℤ))) dbun.toIdeal k') :=
  let a : ℝ := (2 : ℝ) ^ (-(aExp : ℤ))
  let v : ℝ := (2 : ℝ) ^ (-(uExp : ℤ))
  let B := if k' = 0 then rotStep (pauliR a) 1 * pauliB a else pauliB a
  let q := fun s : Fin (oneTransitionN v dbun.toIdeal k' i) =>
    oneTransitionShotEquiv v dbun.toIdeal k' ⟨i,s⟩
  encode (dbun.P_pos i) xs ys (interleave (off n J V)
    (fun r : Fin B => fun s => (out r (q s)).1.toNat)
    (fun r : Fin B => fun s => (out r (q s)).2.val))

theorem observed_reads (aExp uExp k' : ℕ) (dbun : DetSavedGroupBundle n m G)
    (i : Fin m) (xs : Fin J → Fin n → Qubit × Qubit) (ys : Fin V → Fin n → Qubit × Qubit)
    (out : oneTransitionStepV ((2 : ℝ) ^ (-(aExp : ℤ))) ((2 : ℝ) ^ (-(uExp : ℤ))) dbun.toIdeal k') :
    let a : ℝ := (2 : ℝ) ^ (-(aExp : ℤ))
    let u := if k' = 0 then dbun.tExp else uExp
    let t := if k' = 0 then (dbun.circ (dbun.grp i)).slotExp else pauliSlotCountExp m dbun.k uExp
    let B := if k' = 0 then rotStep (pauliR a) 1 * pauliB a else pauliB a
    let D := slots n J V B t
    let W := bits n J V B t u
    let mem := words (state R D W (observed aExp uExp k' dbun i xs ys out))
    PauliRow mem 0 (dbun.P_pos i) ∧ BellRows mem n xs ∧ BellRows mem (n+J*(2*n)) ys ∧
    TransitionRows mem (off n J V) aExp uExp dbun k' out i := by
  intro a u t B D W mem
  let v : ℝ := (2 : ℝ) ^ (-(uExp : ℤ))
  let N := oneTransitionN v dbun.toIdeal k' i
  let q := fun s : Fin N => oneTransitionShotEquiv v dbun.toIdeal k' ⟨i,s⟩
  let A := fun (r : Fin B) s => (out r (q s)).1.toNat
  let C := fun (r : Fin B) s => (out r (q s)).2.val
  let m₀ := observed aExp uExp k' dbun i xs ys out
  have hs := encode_spec (dbun.P_pos i) xs ys (interleave (off n J V) A C)
  have hD : off n J V ≤ D := Nat.le_add_right _ _
  have hW : 4 ≤ 2^W := by
    have : 2 ≤ W := by unfold W bits; omega
    exact Nat.pow_le_pow_right (by decide : 0 < 2) this
  have he : N = 4 ^ t := by
    dsimp only [N, oneTransitionN, t, DetSavedGroupBundle.toIdeal, DetPauliSavedCircuit.toIdeal,
      DetPauliSavedCircuit.L, v]
    split_ifs
    · rfl
    · exact pauliSlotCount_eq_pow_four_exp dbun.hk

  refine ⟨fun j => ?_,state_bell hs.2.1 ?_ (by omega),state_bell hs.2.2.1 hD (by omega),?_⟩
  · unfold off at hD
    exact read_state m₀ R (by omega) (hs.1 j) ((pauliDigit_lt _).trans_le hW)
  · unfold off at hD
    omega
  · intro r s
    let j := off n J V + 2*(r.val*N+s.val)
    have hj : j+1 < D := by
      have h0 := Nat.mul_le_mul_right N r.isLt
      change (r.val+1)*N ≤ B*N at h0
      rw [Nat.succ_mul] at h0
      have h1 : s.val < N := s.isLt
      unfold j D slots
      rw [← he]
      omega
    have h₁ : m₀ j = A r s :=
      (hs.2.2.2 j (Nat.le_add_right _ _)).trans (interleave_read _ A C r s).1
    have h₂ : m₀ (j+1) = C r s :=
      (hs.2.2.2 (j+1) (by unfold j off; omega)).trans (interleave_read _ A C r s).2
    have hcell : oneTransitionM v dbun.toIdeal k' (q s) = 2^(t+u) := by
      dsimp only [oneTransitionM]
      have hi : ((oneTransitionShotEquiv v dbun.toIdeal k').symm (q s)).1 = i := by simp [q]
      rw [hi, (show oneTransitionN v dbun.toIdeal k' i = 4^t from he)]
      have hu : (if k' = 0 then dbun.toIdeal.t else v) = (2 : ℝ) ^ (-(u : ℤ)) := by
        dsimp only [u, DetSavedGroupBundle.toIdeal, v]; split_ifs <;> rfl
      rw [hu]
      exact pauliOffsetCellCount_eq_pow2 t u
    have hsize : t+u ≤ W := by unfold W bits recordWordWidth; omega
    have hbit : A r s < 2^W := by
      refine lt_of_le_of_lt (b := 1) ?_ (by omega)
      unfold A
      cases (out r (q s)).1 <;> decide
    have hbound : C r s < 2^W := (out r (q s)).2.isLt.trans_le
      (hcell.trans_le (Nat.pow_le_pow_right (by decide) hsize))
    exact ⟨read_state m₀ R (by omega : j < D) h₁ hbit, read_state m₀ R hj h₂ hbound⟩


/-- A single code generator indexed solely by public dimensions. The observed
    record supplies all dynamic data. Registers 0, 1, 2 hold respectively the
    positive and negative numerator components and the exact denominator. -/
theorem run_all (aExp uExp k' : ℕ) (dbun : DetSavedGroupBundle n m G)
    (i : Fin m) (xs : Fin J → Fin n → Qubit × Qubit) (ys : Fin V → Fin n → Qubit × Qubit)
    (out : oneTransitionStepV ((2 : ℝ) ^ (-(aExp : ℤ))) ((2 : ℝ) ^ (-(uExp : ℤ))) dbun.toIdeal k')
    (hJ : 0 < J) (hV : 0 < V) (p z : Fin m → RatPair)
    (hp : p i = bellTallyRat hJ (dbun.P_pos i) xs)
    (hz : z i = bellTallyRat hV (dbun.P_pos i) ys) :
    let a : ℝ := (2 : ℝ) ^ (-(aExp : ℤ))
    let u := if k' = 0 then dbun.tExp else uExp
    let t := if k' = 0 then (dbun.circ (dbun.grp i)).slotExp else pauliSlotCountExp m dbun.k uExp
    let B := if k' = 0 then rotStep (pauliR a) 1 * pauliB a else pauliB a
    let R := recordReadSize n J V B t
    let M := slots n J V B t
    let W := bits n J V B t u
    let st := state R M W (observed aExp uExp k' dbun i xs ys out)
    let prog := (packedExpr n J V k' u t B).compile R M W
    sramMaxCoins prog = 0 ∧ sramWorstBitOps prog ≤ R * NatExpr.unitCost M W ∧
    NatExpr.syntaxNodes prog ≤ 7*R + 2 ∧
    ∀ cs, RatExpr.Holds (detReadoutStepRat aExp uExp dbun p z k' out i) st
      (execSRam prog cs st).1 := by
  intro a u t B R M W st prog
  obtain ⟨hl,hx,hy,hs⟩ := observed_reads (R := R) aExp uExp k' dbun i xs ys out
  have hw : 1 ≤ W := by unfold W bits; omega
  have hcap : M < 2^W :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (by unfold M W bits; omega))
  have haddr : recordReadSpan n 0 J V n (n+J*(2*n)) (off n J V) B t < 2^W := by
    refine lt_of_le_of_lt ?_ hcap
    unfold recordReadSpan rowPassSpan rowTallySpan M slots off
    omega
  have hword : recordWordWidth J V B t u ≤ W := by unfold W bits; omega
  have h := runDetReadoutStepRat (M := M) (R := R) dbun p z out i hs hl hJ hV hx hy hp hz le_rfl hw haddr hword
  exact ⟨h.1,h.2.1,h.2.2.1,fun cs => h.2.2.2 cs st (fun _ _ => rfl)⟩

end WUP.PauliTomography.FeedbackRecord

