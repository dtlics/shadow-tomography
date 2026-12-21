import WUP.FermionicPool.Table3ScoreSamples
import WUP.Foundations.BitCost

/-! # Bit routing of grouped measurements

A decoder sees the binary index of the sampled term and the eigenvalue bits.
The support matrix is supplied once. The gates select its row, test odd
intersection and least index, and emit a pair of signs per shot.
-/

namespace WUP.FermionicPool.GroupRouting
open WUP.Foundations
variable {n D k t N : ℕ}

def anyGate (n : ℕ) (f : Fin n → BitComp Bool) : BitComp Bool :=
  BitComp.iter n false fun i b => (f i).bind (bOr b)

lemma anyGate_spec (f : Fin n → BitComp Bool) :
    (anyGate n f).val = true ↔ ∃ i, (f i).val = true := by
  induction n with
  | zero => simp [anyGate,BitComp.iter]
  | succ n ih =>
    change ((anyGate n (fun i => f i.castSucc)).val || (f (Fin.last n)).val) = true ↔ _
    rw [Bool.or_eq_true,ih]
    constructor
    · rintro (⟨i,h⟩ | h)
      · exact ⟨i.castSucc,h⟩
      · exact ⟨_,h⟩
    · rintro ⟨i,h⟩
      cases i using Fin.lastCases with
      | last => exact Or.inr h
      | cast j => exact Or.inl ⟨j,h⟩

lemma anyGate_steps (f : Fin n → BitComp Bool) (C : ℕ) (h : ∀ i, (f i).steps ≤ C) :
    (anyGate n f).steps ≤ n*(C+1) :=
  BitComp.iter_steps_le _ _ _ _ (fun i _ => Nat.add_le_add_right (h i) _)

def parity (x : BitWord n) : BitComp Bool :=
  BitComp.iter n false fun i b => bXor b (x i)

lemma parity_steps (x : BitWord n) : (parity x).steps ≤ n := by
  simpa only [parity,Nat.mul_one] using BitComp.iter_steps_le n false
    (fun i b => bXor b (x i)) 1 (fun _ _ => le_rfl)

lemma parity_spec (x : BitWord n) :
    (parity x).val = true ↔ Odd (∑ i, if x i then 1 else 0 : ℕ) := by
  induction n with
  | zero => simp [parity,BitComp.iter]
  | succ n ih =>
    change xor (parity (fun i : Fin n => x i.castSucc)).val (x (Fin.last n)) = true ↔ _
    rw [Fin.sum_univ_castSucc]
    specialize ih (fun i => x i.castSucc)
    cases hx : x (Fin.last n) <;> cases hp : (parity (fun i : Fin n => x i.castSucc)).val <;>
      simp [hp,Nat.odd_iff] at ih ⊢ <;> omega

def mask (S : Finset (Fin n)) : BitWord n := fun i => decide (i ∈ S)

def select (supp : Fin D → BitWord n) (a : BitWord D) : BitComp (BitWord n) :=
  BitComp.mapFin n fun i => anyGate D fun j =>
    (wordEq D a (natToWord D j.val)).bind fun hit => bAnd hit (supp j i)

lemma select_steps (supp : Fin D → BitWord n) (a : BitWord D) :
    (select supp a).steps ≤ n*(D*(3*D+2)) := by
  refine BitComp.mapFin_steps_le _ _ _ (fun i => anyGate_steps _ (3*D+1) ?_)
  intro j
  exact Nat.add_le_add_right (wordEq_steps_le _ _ _) 1

lemma select_spec (supp : Fin D → BitWord n) (a : Fin D) :
    (select supp (natToWord D a.val)).val = supp a := by
  have he (j : Fin D) : natToWord D a.val = natToWord D j.val ↔ a = j := by
    constructor
    · intro h
      have hh := congrArg wordToNat h
      rw [wordToNat_natToWord_of_lt (a.isLt.trans Nat.lt_two_pow_self),
        wordToNat_natToWord_of_lt (j.isLt.trans Nat.lt_two_pow_self)] at hh
      exact Fin.ext hh
    · rintro rfl; rfl
  funext i
  apply Bool.eq_iff_iff.mpr
  simp [select, BitComp.mapFin_val, anyGate_spec,wordEq_val,bAnd,he]
def intersection (x y : BitWord n) : BitComp (BitWord n) :=
  BitComp.mapFin n fun j => bAnd (x j) (y j)

lemma intersection_spec (S T : Finset (Fin n)) :
    (intersection (mask S) (mask T)).val = mask (S ∩ T) := by
  funext i
  simp [intersection,BitComp.mapFin_val,bAnd,mask]

def assigned (i : Fin n) (x : BitWord n) : BitComp Bool :=
  (anyGate n fun j => bAnd (x j) (decide (j < i))).bind fun earlier =>
    (parity x).bind fun odd =>
      (bNot earlier).bind fun first =>
        (bAnd (x i) first).bind (bAnd odd)

lemma assigned_steps (i : Fin n) (x : BitWord n) :
    (assigned i x).steps ≤ 3*n+3 := by
  have h := anyGate_steps (fun j => bAnd (x j) (decide (j < i))) 1 (fun _ => le_rfl)
  have := parity_steps x
  simp only [assigned, BitComp.bind_steps]
  change _ + (_ + (1+(1+1))) ≤ _
  omega

lemma assigned_spec (i : Fin n) (S : Finset (Fin n)) :
    (assigned i (mask S)).val = true ↔ Odd S.card ∧ i ∈ S ∧ ∀ j ∈ S, i ≤ j := by
  have he : (∑ j, if mask S j then 1 else 0 : ℕ) = S.card := by
    simp [mask]
  have hx : (anyGate n (fun j => bAnd (mask S j) (decide (j < i)))).val = true ↔
      ∃ j ∈ S, j < i := by
    rw [anyGate_spec]
    simp [bAnd,mask]
  have hn : (bNot (anyGate n (fun j => bAnd (mask S j) (decide (j < i)))).val).val = true ↔
      ∀ j ∈ S, i ≤ j := by
    change (!((anyGate n (fun j => bAnd (mask S j) (decide (j < i)))).val)) = true ↔ _
    rw [Bool.not_eq_true', ← Bool.not_eq_true, hx]
    simp
  have ha (a b : Bool) : (bAnd a b).val = true ↔ a = true ∧ b = true := by simp [bAnd]
  simp only [assigned,BitComp.bind_val,ha,hn,parity_spec,he]
  simp [mask]

def route (i : Fin n) (supp : Fin D → BitWord n) (target : BitWord n)
    (a : BitWord D) (y fallback : Bool) : BitComp Bool :=
  (select supp a).bind fun x =>
    (intersection x target).bind fun common =>
      (assigned i common).bind fun ok => bMux ok y fallback


lemma route_steps (i : Fin n) (supp : Fin D → BitWord n) (target : BitWord n)
    (a : BitWord D) (y fallback : Bool) :
    (route i supp target a y fallback).steps ≤ n*(D*(3*D+2)+8)+8 := by
  have h1 := select_steps supp a
  have h2 : (intersection (select supp a).val target).steps ≤ n := by
    simp [intersection,BitComp.mapFin_steps_eq,bAnd]
  have h3 := assigned_steps i (intersection (select supp a).val target).val
  simp only [route,BitComp.bind_steps,bMux]
  rw [Nat.mul_add n]
  omega

noncomputable def supports (H : FermionicObjective n) :
    Fin (Fintype.card H.ι) → BitWord (2*n) :=
  fun j => mask (H.supp ((Fintype.equivFin H.ι).symm j))

noncomputable def encode (H : FermionicObjective n) (a : H.ι) : BitWord (Fintype.card H.ι) :=
  natToWord _ ((Fintype.equivFin H.ι) a).val

lemma route_spec (H : FermionicObjective n) (i : Fin (2*n)) (T : Finset (Fin (2*n)))
    (a : H.ι) (y fallback : Bool) :
    (route i (supports H) (mask T) (encode H a) y fallback).val =
      if H.assignedTo i T a then y else fallback := by
  simp only [route,BitComp.bind_val,encode,select_spec,supports,Equiv.symm_apply_apply,
    intersection_spec,bMux,assigned_spec,FermionicObjective.assignedTo]
  split_ifs <;> rfl


noncomputable def outputsDep {α : Type} [Fintype α] (H : FermionicObjective n) (K : α → ℕ)
    (out : ∀ j, Fin (Fintype.card (H.ι × (Fin (K j) → Bool)))) :
    ∀ j, BitWord (Fintype.card H.ι) × BitWord (K j) := fun j =>
  let ay := (Fintype.equivFin (H.ι × (Fin (K j) → Bool))).symm (out j)
  (encode H ay.1, ay.2)

noncomputable def scoreDep {α : Type} [Fintype α] (i : Fin (2*n)) (supp : Fin D → BitWord (2*n))
    (target : α → BitWord (2*n)) (K : α → ℕ) (r : ∀ j, Fin (K j))
    (raw : ∀ j, BitWord D × BitWord (K j)) (h : 2*Fintype.card α ≤ N) : BitComp (EmpiricalScore N) :=
  (BitComp.mapFin (Fintype.card (Bool × α)) fun j =>
    let bt := (Fintype.equivFin (Bool × α)).symm j
    route i supp (target bt.2) (raw bt.2).1 ((raw bt.2).2 (r bt.2)) bt.1).map fun z =>
  ⟨_, by simpa using h,z⟩

lemma scoreDep_steps {α : Type} [Fintype α] (i : Fin (2*n)) (supp : Fin D → BitWord (2*n))
    (target : α → BitWord (2*n)) (K : α → ℕ) (r : ∀ j, Fin (K j))
    (raw : ∀ j, BitWord D × BitWord (K j)) (h : 2*Fintype.card α ≤ N) :
    (scoreDep i supp target K r raw h).steps ≤
      2*Fintype.card α*(2*n*(D*(3*D+2)+8)+8) := by
  unfold scoreDep
  rw [BitComp.map_steps]
  refine (BitComp.mapFin_steps_le _ _ _ (fun j => route_steps _ _ _ _ _ _)).trans ?_
  simp

lemma scoreDep_eq {α : Type} [Fintype α] (H : FermionicObjective n) (i : Fin (2*n))
    (K : α → ℕ) (G : ∀ j, Fin (K j) → Finset (Fin (2*n))) (r : ∀ j, Fin (K j))
    (out : ∀ j, Fin (Fintype.card (H.ι × (Fin (K j) → Bool)))) (h : 2*Fintype.card α ≤ N) :
    (scoreDep i (supports H) (fun j => mask (G j (r j))) K r (outputsDep H K out) h).val =
      shiftScoreDep H i K G r out h := by
  classical
  unfold scoreDep shiftScoreDep
  rw [BitComp.map_val]
  congr 1
  funext j
  rw [BitComp.mapFin_val]
  exact route_spec _ _ _ _ _ _

noncomputable def outputs (H : FermionicObjective n)
    (out : Fin t → Fin (Fintype.card (H.ι × (Fin k → Bool)))) :=
  outputsDep H (fun _ : Fin t => k) out

noncomputable def score (i : Fin (2*n)) (supp : Fin D → BitWord (2*n))
    (target : BitWord (2*n)) (r : Fin k) (raw : Fin t → BitWord D × BitWord k)
    (h : 2*t ≤ N) : BitComp (EmpiricalScore N) :=
  scoreDep i supp (fun _ => target) (fun _ : Fin t => k) (fun _ => r) raw (by simpa using h)

lemma score_steps (i : Fin (2*n)) (supp : Fin D → BitWord (2*n))
    (target : BitWord (2*n)) (r : Fin k) (raw : Fin t → BitWord D × BitWord k)
    (h : 2*t ≤ N) :
    (score i supp target r raw h).steps ≤ 2*t*(2*n*(D*(3*D+2)+8)+8) := by
  unfold score
  exact (scoreDep_steps _ _ _ _ _ _ _).trans (by simp)

lemma score_eq (H : FermionicObjective n) (i : Fin (2*n))
    (G : Fin k → Finset (Fin (2*n))) (r : Fin k)
    (out : Fin t → Fin (Fintype.card (H.ι × (Fin k → Bool)))) (h : 2*t ≤ N) :
    (score i (supports H) (mask (G r)) r (outputs H (k:=k) out) h).val =
      shiftScore H i G r out (N:=N) (by simpa using h) :=
  scoreDep_eq H i (fun _ : Fin t => k) (fun _ => G) (fun _ => r) out (by simpa using h)

end WUP.FermionicPool.GroupRouting

