import WUP.PauliTomography.UniformTransitionWork

/-!
# Resource accounting over the dependent transition

Count the calls of the actual training loop, including the long first batch,
the coefficient array retained for Bell replay, and the final updates. Each
charge uses the widths at the call site. The bounds are uniform over branches.
-/
namespace WUP.PauliTomography.UniformKernel
open WUP.Foundations WUP.InfoGain WUP.FeedbackInfo UniformPair
set_option maxHeartbeats 2000000

def scalarWork (x : RatExpr) (M b K : ℕ) :=
  let W := RatExpr.width M b K
  let code := x.compile K M W
  (2*M+K+1)*W + NatExpr.syntaxNodes code + sramWorstBitOps code

theorem Exec.work {x : RatExpr} {mem : ℕ → ℕ} {M b K : ℕ} {q : RatPair}
    (h : Exec x mem M b K q) : scalarWork x M b K ≤ arithBudget M b K :=
  Nat.add_le_add (Nat.add_le_add le_rfl h.2.2.2.2) h.2.2.2.1

variable {U n m G a u d : ℕ}

def extractionBudget (U : ℕ) :=
  let w := ExtraCoin.width U U
  let v := ExtraCoin.width 0 (U+U)
  (12+4*U)*w + 20 + 28*w + (12*v + 10 + ((8*(U+U)+4)*v+(U+U)))

theorem extraction_poly : Poly extractionBudget := by
  change Poly fun u => extractionBudget u
  dsimp only [extractionBudget, ExtraCoin.width]
  pair_poly

theorem extraction_bound {k p e : ℕ} (hk : k ≤ U) (hp : p ≤ U) (he : e ≤ U+U) :
    let flag := ExtraCoin.rawFlag k p
    let cell := ExtraCoin.cellCode (k := 0) (p := e) e
    (12+4*k)*ExtraCoin.width k p + NatExpr.syntaxNodes flag + sramWorstBitOps flag +
      (12*ExtraCoin.width 0 e + NatExpr.syntaxNodes cell + sramWorstBitOps cell)
      ≤ extractionBudget U := by
  obtain ⟨_,h₁,h₂⟩ := ExtraCoin.rawFlag_resources k p
  obtain ⟨_,h₃,h₄⟩ := ExtraCoin.cell_resources 0 e e
  refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl h₂) h₁)
    (Nat.add_le_add (Nat.add_le_add le_rfl h₄) h₃)).trans ?_
  dsimp only [extractionBudget, ExtraCoin.width]
  gcongr

structure Limits (U a u E : ℕ) (db : DetSavedGroupBundle n m G) : Prop where
  positions : m ≤ U
  groups : G ≤ U
  rank : pauliR (Dy a) ≤ U
  batch : pauliB (Dy a) ≤ U
  previous : db.tExp ≤ U
  next : u ≤ U
  oldSlots : ∀ i, 4^old db i ≤ U
  slots : 4^newSlots db u ≤ U
  bell : pauliV (Dy a) E ≤ U
  qubits : n ≤ U

variable {db : DetSavedGroupBundle n m G} {E : ℕ}

noncomputable def rowCost (U a u : ℕ) (db : DetSavedGroupBundle n m G) (i : Fin m) (j : ℕ) :=
  let r := Schedule.radius a
  let B := batch a
  let t₀ := old db i
  let t := newSlots db u
  scalarWork (fieldExpr r B t₀ t db.tExp u j) (fieldCells r B t₀ t)
    (localBits a u U db i) (fieldSize r B t₀ t)

theorem Limits.row (h : Limits U a u E db) (p z : Fin m → RatPair)
    (pref : Prefix a u db d) (i : Fin m) (j : Fin (1*(256*pauliR (Dy a))+1)) (hle : j.val ≤ d)
    (hp : PulseFits U (p i)) (hz : PulseFits U (z i)) :
    rowCost U a u db i j.val ≤ fieldBudget U := by
  have hr := h.rank
  have hb := h.batch
  rw [Schedule.radius_eq a] at hr
  rw [Schedule.integerBatch a] at hb
  obtain ⟨hM,hw,hK⟩ := field_envelope hr hb h.previous h.next (h.oldSlots i) h.slots
  exact (field_exec db p z pref i j hle hp hz).work.trans (arithBudget_mono hM hw hK)

def updateCost (U n V : ℕ) :=
  let M := bellCells n V
  let b := bellBits U V
  let K := bellSize n V
  scalarWork (tally n V) M b K + scalarWork (flag n V) M b K

theorem updateCost_le {V : ℕ} (hn : n ≤ U) (hv : V ≤ U) (P : PauliString n)
    (p : RatPair) (ys : Fin V → Fin n → Qubit × Qubit) (hV : 0 < V) (hp : PulseFits U p) :
    updateCost U n V ≤ 2*bellBudget U := by
  have h := bell_exec P p ys hV hp
  have hb : arithBudget (bellCells n V) (bellBits U V) (bellSize n V) ≤ bellBudget U := by
    apply arithBudget_mono
    · unfold bellCells; gcongr
    · unfold bellBits; gcongr
    · unfold bellSize rowTallySize; gcongr
  rw [two_mul]
  exact Nat.add_le_add (h.1.work.trans hb) (h.2.work.trans hb)

noncomputable def trainingCalls (a u : ℕ) (db : DetSavedGroupBundle n m G) (j : ℕ) :=
  rounds (pauliR (Dy a)) (pauliB (Dy a)) j *
    ((if j = 0 then G else 1) + oneTransitionS (Dy u) db.toIdeal j)

theorem Limits.calls (h : Limits U a u E db) (j : ℕ) :
    trainingCalls a u db j ≤ (256*U*U+U)*(U+U*U+1) := by
  have hS : oneTransitionS (Dy u) db.toIdeal j ≤ U*U := by
    calc
      _ ≤ ∑ _i : Fin m, U := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [nslots]
        unfold UniformKernel.slots
        split
        · exact h.oldSlots i
        · exact h.slots
      _ = m*U := by simp
      _ ≤ U*U := Nat.mul_le_mul_right _ h.positions
  apply Nat.mul_le_mul
  · have hr := h.rank
    have hb := h.batch
    unfold rounds
    split
    · exact (Nat.mul_le_mul (Nat.mul_le_mul_left 256 hr) hb).trans (Nat.le_add_right _ _)
    · exact hb.trans (Nat.le_add_left _ _)
  · have := h.groups
    split <;> omega

theorem Limits.cell (h : Limits U a u E db) (j : ℕ) (i : Fin m) :
    UniformKernel.slots (old db i) (newSlots db u) j + UniformKernel.slots db.tExp u j ≤ U+U := by
  have hw (t : ℕ) (ht : 4^t ≤ U) : t ≤ U :=
    Nat.lt_two_pow_self.le.trans ((Nat.pow_le_pow_left (by decide : 2 ≤ 4) t).trans ht)
  unfold UniformKernel.slots
  split
  · exact Nat.add_le_add (hw _ (h.oldSlots i)) h.previous
  · exact Nat.add_le_add (hw _ h.slots) h.next

noncomputable def pathCharge (U a u E child : ℕ) (db : DetSavedGroupBundle n m G) :=
  let r := pauliR (Dy a)
  let V := pauliV (Dy a) E
  let row := fun j => ∑ i : Fin m, rowCost U a u db i j
  (∑ j ∈ Finset.range (lengthOfPath a), row j) +
  (∑ j ∈ Finset.range (256*r), row (j+1)) +
  m*updateCost U n V +
  ((∑ j ∈ Finset.range (lengthOfPath a), trainingCalls a u db j) + V)*child

theorem Limits.bound (h : Limits U a u E db) (p z : Fin m → RatPair)
    (hp : ∀ i, PulseFits U (p i)) (hz : ∀ i, PulseFits U (z i))
    (pref : Prefix a u db (lengthOfPath a))
    (ys : Fin (pauliV (Dy a) E) → Fin n → Qubit × Qubit) (child : ℕ) :
    pathCharge U a u E child db ≤ transitionCost U child := by
  let r := pauliR (Dy a)
  have hl : lengthOfPath a = 1*(256*r)+1 := by unfold lengthOfPath; rw [rotStep_one_eq]
  have hl' : lengthOfPath a ≤ 1+256*U := by have hr : r ≤ U := h.rank; omega
  have row (j : ℕ) (hj : j < 1*(256*r)+1) :
      (∑ i : Fin m, rowCost U a u db i j) ≤ U * fieldBudget U := by
    calc
      _ ≤ ∑ _i : Fin m, fieldBudget U := Finset.sum_le_sum fun i _ =>
        h.row p z pref i ⟨j,hj⟩ (by dsimp only; omega) (hp i) (hz i)
      _ = m*fieldBudget U := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ h.positions
  have main : (∑ j ∈ Finset.range (lengthOfPath a), ∑ i : Fin m, rowCost U a u db i j)
      ≤ (1+256*U)*U*fieldBudget U := by
    have hh := Finset.sum_le_sum (s := Finset.range (lengthOfPath a)) (fun j hj =>
      row j ((Finset.mem_range.mp hj).trans_eq hl))
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hh
    rw [Nat.mul_assoc]
    exact hh.trans (Nat.mul_le_mul_right _ hl')
  have saved : (∑ j ∈ Finset.range (256*r), ∑ i : Fin m, rowCost U a u db i (j+1))
      ≤ 256*U*U*fieldBudget U := by
    have hh := Finset.sum_le_sum (s := Finset.range (256*r)) (fun j hj =>
      row (j+1) (by have := Finset.mem_range.mp hj; omega))
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hh
    rw [Nat.mul_assoc (256*U)]
    exact hh.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h.rank))
  have final : m * updateCost U n (pauliV (Dy a) E) ≤ 2*U*bellBudget U := by
    by_cases hm : m = 0
    · simp [hm]
    let i : Fin m := ⟨0, by omega⟩
    refine (Nat.mul_le_mul h.positions
      (updateCost_le h.qubits h.bell (db.P_pos i) (p i) ys (le_max_left 1 _) (hp i))).trans_eq ?_
    ring
  have count : (∑ j ∈ Finset.range (lengthOfPath a), trainingCalls a u db j) + pauliV (Dy a) E ≤
      children U := by
    have hh := Finset.sum_le_sum (s := Finset.range (lengthOfPath a)) (fun j _ => h.calls j)
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hh
    unfold children
    rw [Nat.mul_assoc (1+256*U)]
    exact Nat.add_le_add (hh.trans (Nat.mul_le_mul_right _ hl')) h.bell
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add main saved) final)
    (Nat.mul_le_mul_right _ count)

theorem step_power (synth : UniformFiniteSynth1) (p z : Fin m → RatPair)
    (R q b : ℕ) (hpow : db.k = 2^Nat.clog 2 db.k) :
    step synth a u db p z R q b =
      ExtraCoin.transitionStep synth a u db hpow R q b (fun j pref i => value a u db p z pref i j) := by
  unfold step
  exact dite_eq_left hpow

/-- Every output has a measured training prefix and a Bell record. The certificate
uses the same coefficients and comparisons as the protocol, even off support. -/
theorem Limits.executed (h : Limits U a u E db) (synth : UniformFiniteSynth1)
    (p z : Fin m → RatPair) (hp : ∀ i, PulseFits U (p i)) (hz : ∀ i, PulseFits U (z i))
    (R q b child : ℕ)
    (τ : (transition synth a u E db p z R q b).Transcript) :
    let o := AdaptiveBatchProtocol.transcriptOut τ
    ∃ (pref : Prefix a u db (lengthOfPath a))
      (ys : Fin (pauliV (Dy a) E) → Fin n → Qubit × Qubit),
      o.outCircuit = save a u db p z pref ∧
      (∀ i, (o.zNewRat i, o.passed i) = update (db.P_pos i) (p i) ys) ∧
      (∀ i, let mem := bellTape (db.P_pos i) (p i) ys
            let V := pauliV (Dy a) E
            Exec (tally n V) mem (bellCells n V) (bellBits U V) (bellSize n V) (o.zNewRat i) ∧
            Exec (flag n V) mem (bellCells n V) (bellBits U V) (bellSize n V)
              (RatPair.ofNat (o.passed i).toNat)) ∧
      pathCharge U a u E child db ≤ transitionCost U child := by
  dsimp only
  obtain ⟨τh, τb, hEq⟩ := protoBind_transcriptOut_exists _ _ τ
  obtain ⟨τbell, hEqb⟩ := protoMap_transcriptOut_exists _ _ τb
  erw [hEq, hEqb]
  let pref := AdaptiveBatchProtocol.transcriptOut τh
  let ys := AdaptiveBatchProtocol.transcriptOut τbell
  exact ⟨pref, ys, rfl, fun i => rfl,
    fun i => bell_exec (db.P_pos i) (p i) ys (le_max_left 1 _) (hp i),
    h.bound p z hp hz pref ys child⟩

end WUP.PauliTomography.UniformKernel

