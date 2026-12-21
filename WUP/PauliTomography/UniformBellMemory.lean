import WUP.PauliTomography.UniformPilotRows

namespace WUP.PauliTomography.FeedbackRecord
open WUP.Foundations

def rectangle {r w : ℕ} (f : Fin r → Fin w → ℕ) (j : ℕ) : ℕ :=
  if h : j/w < r ∧ j%w < w then f ⟨_,h.1⟩ ⟨_,h.2⟩ else 0

theorem rectangle_get {r w : ℕ} (f : Fin r → Fin w → ℕ) (i : Fin r) (k : Fin w) :
    rectangle f (i.val*w+k.val) = f i k := by
  have h1 : (i.val*w+k.val)/w = i.val := by
    rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_left _ _ (by have := k.isLt; omega : 0 < w),
      Nat.div_eq_of_lt k.isLt, zero_add]
  have h2 : (i.val*w+k.val)%w = k.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt k.isLt]
  unfold rectangle
  rw [dite_eq_left (And.intro (h1.trans_lt i.isLt) (h2.trans_lt k.isLt))]
  exact congrArg₂ f (Fin.ext h1) (Fin.ext h2)

def bellWord {n V : ℕ} (ys : Fin V → Fin n → Qubit × Qubit) (i : Fin V) (k : Fin (2*n)) :=
  if h : k.val < n then (ys i ⟨k.val,h⟩).1.val else (ys i ⟨k.val-n,by omega⟩).2.val

def bellBlock {n V : ℕ} (ys : Fin V → Fin n → Qubit × Qubit) : ℕ → ℕ :=
  rectangle (bellWord ys)

theorem bellBlock_rows {n V : ℕ} {ys : Fin V → Fin n → Qubit × Qubit}
    {mem : ℕ → ℕ} {base : ℕ}
    (h : ∀ j < V*(2*n), mem (base+j) = bellBlock ys j) : BellRows mem base ys := by
  intro v k
  have hh := Nat.mul_le_mul_right (2*n) v.isLt
  rw [Nat.succ_mul] at hh
  constructor
  · rw [Nat.add_assoc, h _ (by omega)]
    exact (rectangle_get (bellWord ys) v ⟨k.val, by omega⟩).trans (dite_eq_left k.isLt)
  · rw [Nat.add_assoc, Nat.add_assoc, h _ (by omega)]
    have e := rectangle_get (bellWord ys) v ⟨n+k.val, by omega⟩
    simpa [bellWord, bellBlock, Nat.not_lt.mpr (Nat.le_add_right n k.val)] using e

variable {n J V : ℕ}
def encode (P : PauliString n) (xs : Fin J → Fin n → Qubit × Qubit)
    (ys : Fin V → Fin n → Qubit × Qubit) (tail : ℕ → ℕ) (j : ℕ) :=
  if h : j < n then pauliDigit (P ⟨j,h⟩)
  else if j < n+J*(2*n) then bellBlock xs (j-n)
  else if j < n+J*(2*n)+V*(2*n) then bellBlock ys (j-(n+J*(2*n)))
  else tail j

theorem encode_spec (P : PauliString n) (xs : Fin J → Fin n → Qubit × Qubit)
    (ys : Fin V → Fin n → Qubit × Qubit) (tail : ℕ → ℕ) :
    let m := encode P xs ys tail
    PauliRow m 0 P ∧ BellRows m n xs ∧ BellRows m (n+J*(2*n)) ys ∧
    ∀ j ≥ n+J*(2*n)+V*(2*n), m j = tail j := by
  intro m
  refine ⟨fun i => ?_,bellBlock_rows ?_,bellBlock_rows ?_,fun j hj => ?_⟩
  · simp [m, encode, i.isLt]
  · intro j hj
    simp [m, encode, hj]
  · intro j hj
    simp [m, encode, hj, show ¬ n+J*(2*n)+j < n by omega]
  · unfold m encode
    split_ifs <;> first | rfl | omega

end WUP.PauliTomography.FeedbackRecord

