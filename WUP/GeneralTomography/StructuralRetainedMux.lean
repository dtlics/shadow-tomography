import WUP.GeneralTomography.StructuralRetainedRotation

noncomputable section
namespace WUP.GeneralTomography
open WUP.Foundations Matrix
set_option maxHeartbeats 1500000
variable {d N : ℕ}

/-- The leading qubit starts flipped. The one selected flag rotates its amplitude
back into the all-zero sector with coefficient √((k+1)/N). -/
def retainedAmp (k : Fin N) : ℝ := Real.sqrt (((k.val : ℝ)+1) / N)

def retainedRot (k : Fin N) :=
  realRot2 (Real.sqrt (1 - ((k.val : ℝ)+1) / N)) (-retainedAmp k)

lemma retainedRot_unitary (k : Fin N) : retainedRot k ∈ Matrix.unitaryGroup Qubit ℂ := by
  have h : (k.val : ℝ) + 1 ≤ N := by exact_mod_cast k.isLt
  have hn : (0:ℝ) < N := by linarith [Nat.cast_nonneg (α := ℝ) k.val]
  have ha : ((k.val : ℝ)+1) / N ≤ 1 := (div_le_one hn).mpr h
  apply realRot2_mem_unitary
  unfold retainedAmp
  rw [neg_sq, Real.sq_sqrt (sub_nonneg.mpr ha), Real.sq_sqrt (by positivity)]
  ring

lemma retainedRot_amp (k : Fin N) : (retainedRot k * pauliX1Mat) 0 0 = (retainedAmp k : ℂ) := by
  simp [retainedRot, realRot2, Matrix.mul_apply, Fin.sum_univ_two, pauliX1Mat]

def retainedMux (f : Fin N → Fin d) : List (Fin N) →
    Matrix (QubitVec (1+d)) (QubitVec (1+d)) ℂ
  | [] => retainedTop d pauliX1Mat
  | k :: l => retainedCondTop (f k) (retainedRot k) * retainedMux f l

def retainedMuxAt (f : Fin N → Fin d) (y : QubitVec d) : List (Fin N) →
    Matrix Qubit Qubit ℂ
  | [] => pauliX1Mat
  | k :: l => (if y (f k) = 1 then retainedRot k else 1) * retainedMuxAt f y l

lemma retainedMux_apply (f : Fin N → Fin d) (l : List (Fin N))
    (b c : Qubit) (x y : QubitVec d) :
    retainedMux f l (retainedCons d (b,x)) (retainedCons d (c,y)) =
      if x = y then retainedMuxAt f y l b c else 0 := by
  induction l generalizing b x with
  | nil => exact retainedCons_single pauliX1Mat b c x y
  | cons k l ih =>
    rw [retainedMux, retainedMuxAt, retainedCons_mul]
    simp only [retainedCondTop_apply, ih]
    by_cases h : x = y
    · subst x
      simp [Matrix.mul_apply, ite_mul, mul_ite]
    · simp [h, ite_mul, mul_ite]

lemma retainedMux_zero (f : Fin N → Fin d) (l : List (Fin N)) (y : QubitVec d)
    (hy : ∀ k ∈ l, y (f k) = 0) : retainedMuxAt f y l = pauliX1Mat := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    rw [retainedMuxAt, ih (fun j hj => hy j (List.mem_cons_of_mem _ hj))]
    simp [hy k (List.mem_cons_self ..)]

lemma retainedMux_one (f : Fin N → Fin d) (l : List (Fin N)) (y : QubitVec d)
    (k : Fin N) (hy : ∀ j, y (f j) = if j = k then 1 else 0)
    (hl : l.Nodup) (hk : k ∈ l) : retainedMuxAt f y l = retainedRot k * pauliX1Mat := by
  induction l with
  | nil => simp at hk
  | cons j l ih =>
    obtain ⟨hn, hl⟩ := List.nodup_cons.mp hl
    rw [retainedMuxAt]
    by_cases he : j = k
    · subst j
      rw [retainedMux_zero f l y (fun r hr => by
        have hne : r ≠ k := fun h => hn (h ▸ hr)
        simp [hy, hne])]
      simp [hy]
    · rw [ih hl ((List.mem_cons.mp hk).resolve_left (Ne.symm he))]
      simp [hy, he]

lemma retainedMux_ctrl (fsk : FiniteSynthSpec) (p : ℕ) (hp : 1 ≤ p)
    (f : Fin N → Fin d) (l : List (Fin N)) :
    RetainedCtrl ((l.length + 1) * ctrlLocalGateCount fsk p)
      (((l.length:ℝ)+1) * 2^(-(p:ℝ))) (retainedMux f l) := by
  induction l with
  | nil =>
    simpa [retainedMux] using retainedTop_ctrl fsk p hp d pauliX1Mat_mem_unitary
  | cons k l ih =>
    have h := (retainedCondTop_ctrl fsk p hp (f k) (retainedRot_unitary k)).mul ih
    rw [retainedMux, List.length_cons, Nat.cast_add, Nat.cast_one,
      Nat.add_mul, Nat.one_mul, Nat.add_comm ((l.length+1) * _),
      add_mul ((l.length:ℝ)+1), one_mul, add_comm (((l.length:ℝ)+1) * _)]
    exact h

lemma retainedMux_first {π σ : Equiv.Perm (QubitVec d)} (f : Fin N → Fin d)
    (l : List (Fin N)) (x y : QubitVec d) :
    (liftSubsetMat (retainedTail d) (permMat σ) *
        (retainedMux f l * liftSubsetMat (retainedTail d) (permMat π)))
      (retainedCons d (0,x)) (retainedCons d (0,y)) =
      if x = σ (π y) then retainedMuxAt f (π y) l 0 0 else 0 := by
  rw [retainedCons_mul]
  have ht (b : Qubit) (z : QubitVec d) :
      (retainedMux f l * liftSubsetMat (retainedTail d) (permMat π))
        (retainedCons d (b,z)) (retainedCons d (0,y)) =
      if z = π y then retainedMuxAt f (π y) l b 0 else 0 := by
    rw [retainedCons_mul]
    simp only [retainedCons_lift, retainedMux_apply, permMat]
    by_cases hz : z = π y <;> simp [hz, mul_ite]
  simp only [ht, retainedCons_lift, permMat]
  simp [mul_ite, ite_mul]

end WUP.GeneralTomography

