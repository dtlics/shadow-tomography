import WUP.GeneralTomography.CompiledCleanSim

noncomputable section
namespace WUP.GeneralTomography
open WUP.Foundations Matrix

def retainedHead (d : ℕ) : Fin (1+d) := ⟨0, by omega⟩
def retainedTail (d : ℕ) : Fin d ↪ Fin (1+d) := offsetEmb (1+d) 1 d le_rfl
def retainedOne : Qubit ≃ QubitVec 1 where
  toFun b := fun _ => b
  invFun x := x 0
  left_inv _ := rfl
  right_inv x := funext fun _ => congrArg x (Subsingleton.elim _ _)

def retainedCons (d : ℕ) : Qubit × QubitVec d ≃ QubitVec (1+d) :=
  (Equiv.prodCongr retainedOne (Equiv.refl _)).trans (splitAddEquiv 1 d)

@[simp] lemma retainedCons_head {d : ℕ} (b : Qubit) (x : QubitVec d) :
    retainedCons d (b,x) (retainedHead d) = b := rfl

@[simp] lemma retainedCons_tail {d : ℕ} (b : Qubit) (x : QubitVec d) (i : Fin d) :
    retainedCons d (b,x) (retainedTail d i) = x i := by
  change retainedCons d (b,x) ⟨1+i.val, by omega⟩ = x i
  simp [retainedCons, splitAddEquiv]

lemma retainedHead_ne_tail {d : ℕ} (i : Fin d) : retainedHead d ≠ retainedTail d i := by
  intro h
  have := congrArg Fin.val h
  change 0 = 1 + i.val at this
  omega

lemma retainedHead_or_tail {d : ℕ} (j : Fin (1+d)) :
    j = retainedHead d ∨ ∃ i, retainedTail d i = j := by
  by_cases h : j.val = 0
  · exact .inl (Fin.ext h)
  · exact .inr ⟨⟨j.val-1, by omega⟩, Fin.ext (show 1 + (j.val-1) = j.val by omega)⟩

lemma retainedCons_lift {d : ℕ} (A : Matrix (QubitVec d) (QubitVec d) ℂ)
    (b c : Qubit) (x y : QubitVec d) :
    liftSubsetMat (retainedTail d) A (retainedCons d (b,x)) (retainedCons d (c,y)) =
      if b = c then A x y else 0 := by
  have hi : (∀ j, j ∉ Set.range (retainedTail d) →
      retainedCons d (b,x) j = retainedCons d (c,y) j) ↔ b = c := by
    constructor
    · exact fun h => h _ (fun ⟨i,hi⟩ => retainedHead_ne_tail i hi.symm)
    · intro h j hj
      rcases retainedHead_or_tail j with rfl | he
      · exact h
      · exact (hj he).elim
  simp only [liftSubsetMat, hi, retainedCons_tail]

lemma retainedCons_ctrl {d : ℕ} (A : Matrix (QubitVec d) (QubitVec d) ℂ)
    (b c : Qubit) (x y : QubitVec d) :
    ctrlEmbeddedMat (retainedHead d) (retainedTail d) A
      (retainedCons d (b,x)) (retainedCons d (c,y)) =
      if b = c then (if b = 1 then A else 1) x y else 0 := by
  by_cases h : b = c
  · subst c
    by_cases hb : b = 1 <;> simp [ctrlEmbeddedMat, retainedCons_lift, hb, Matrix.one_apply]
  · have hn : ¬(b = 1 ∧ c = 1) := fun h' => h (h'.1.trans h'.2.symm)
    simp [ctrlEmbeddedMat, hn, h]

lemma retainedCons_single {d : ℕ} (R : Matrix Qubit Qubit ℂ)
    (b c : Qubit) (x y : QubitVec d) :
    liftSubsetMat (singleEmb (retainedHead d)) (mat1OfQubit R)
      (retainedCons d (b,x)) (retainedCons d (c,y)) =
      if x = y then R b c else 0 := by
  have hi : (∀ j, j ∉ Set.range (singleEmb (retainedHead d)) →
      retainedCons d (b,x) j = retainedCons d (c,y) j) ↔ x = y := by
    constructor
    · intro h
      funext i
      simpa using h (retainedTail d i) (fun ⟨_,he⟩ => retainedHead_ne_tail i he)
    · rintro rfl j hj
      rcases retainedHead_or_tail j with rfl | ⟨i,rfl⟩
      · exact (hj ⟨0,rfl⟩).elim
      · simp
  simp only [liftSubsetMat, hi]
  rfl

end WUP.GeneralTomography

