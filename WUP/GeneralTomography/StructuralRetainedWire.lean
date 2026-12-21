import WUP.GeneralTomography.StructuralRetainedBankCore
import WUP.GeneralTomography.StructuralRetainedFlag

/-! Physical placement of the reversible compressed-bank scan. The prefix of workspace
stores the mask, followed by scan scratch. Unused workspace stays zero throughout. -/
noncomputable section
namespace WUP.GeneralTomography.RetainedBank
open WUP.Foundations WUP.BlockEncoding

def scanWidth (L q : ℕ) := q + Nat.clog 2 (L+1)

def packedReg (M P N q : ℕ) (a : Fin (2^q)) (b : BankBits M P)
    (mask : QubitVec (M+P)) (f : QubitVec N) : Reg (M+P) N q (scanWidth (M+P) q) :=
  { idx := (qubitVecEquivFin q).symm a, bank := retainedBankEquiv M P b,
    mask := mask, flag := f }

def packedVec (M P N q : ℕ) (a : Fin (2^q)) (b : BankBits M P)
    (mask : QubitVec (M+P)) (f : QubitVec N) : QubitVec (retainedFlagWidth M P N q) :=
  retainedFlagPack M P N q (fun j => if h : j.val < M+P then mask ⟨j.val,h⟩ else 0) f a b

@[simp] theorem packedVec_zero (M P N q : ℕ) (a : Fin (2^q)) (b : BankBits M P)
    (f : QubitVec N) :
    packedVec M P N q a b 0 f = retainedFlagPack M P N q 0 f a b := by
  unfold packedVec
  congr 1
  funext j
  split <;> rfl

variable {L N q d M P : ℕ}

private def wirePos (w : ℕ) : Wire L N q d → ℕ
  | .bank i => w + (N + (q + i.val))
  | .idx i => w + (N + i.val)
  | .flag i => w + i.val
  | .mask i => i.val
  | .sel i => L + i.val
  | .pad i => 2*L + i.val
  | .over i => 3*L + i.val
  | .bad i => 4*L + i.val
  | .count i => 5*L + i.val
  | .aux i => 5*L + d + i.val
  | .zero => 7*L + N + 2*d + 8
  | .one => 7*L + N + 2*d + 9
  | .tmp => 7*L + N + 2*d + 10
  | .spare => 7*L + N + 2*d + 11
  | .valid => 7*L + N + 2*d + 12
  | .small => 7*L + N + 2*d + 13

private theorem work_fits (M P N q : ℕ) :
    7*(M+P) + N + 2*scanWidth (M+P) q + 14 ≤ retainedFlagWork M P N q := by
  have hc : Nat.clog 2 (M+P+1) ≤ M+P := Nat.clog_le_of_le_pow Nat.lt_two_pow_self
  unfold scanWidth retainedFlagWork
  omega

set_option maxHeartbeats 2000000 in
private theorem wirePos_inj {w : ℕ} (hw : 7*L + N + 2*d + 14 ≤ w) :
    Function.Injective (wirePos (L:=L) (N:=N) (q:=q) (d:=d) w) := by
  intro i j hij
  cases i <;> cases j <;> simp only [wirePos] at hij <;>
    first | rfl | exfalso; omega | congr 1; omega

def wireEmbed (M P N q : ℕ) :
    Wire (M+P) N q (scanWidth (M+P) q) ↪ Fin (retainedFlagWidth M P N q) where
  toFun i := ⟨wirePos (retainedFlagWork M P N q) i, by
    have := work_fits M P N q
    unfold retainedFlagWidth
    cases i <;> simp only [wirePos] <;> omega⟩
  inj' _ _ h := wirePos_inj (work_fits M P N q) (congrArg Fin.val h)

private theorem read_wire (a : Fin (2^q)) (b : BankBits M P)
    (mask : QubitVec (M+P)) (f : QubitVec N)
    (i : Wire (M+P) N q (scanWidth (M+P) q)) :
    packedVec M P N q a b mask f (wireEmbed M P N q i) =
      (packedReg M P N q a b mask f).get i := by
  have h := work_fits M P N q
  cases i <;> simp only [packedVec, retainedFlagPack, splitAddEquiv, Equiv.coe_fn_mk,
    wireEmbed, Function.Embedding.coeFn_mk, wirePos, packedReg, Reg.get] <;>
    repeat' first | rfl | rw [dite_eq_left (by omega)] | rw [dite_eq_right (by omega)] |
      simp only [Nat.add_sub_cancel_left]

private theorem unused (a : Fin (2^q)) (b : BankBits M P)
    (mask : QubitVec (M+P)) (f : QubitVec N)
    (j : Fin (retainedFlagWidth M P N q)) (hj : j ∉ Set.range (wireEmbed M P N q)) :
    packedVec M P N q a b mask f j = 0 := by
  let w := retainedFlagWork M P N q
  have hj' : j.val < w + (N + (q + (M+P))) := j.isLt
  have hnot : ∀ i : Wire (M+P) N q (scanWidth (M+P) q), wirePos w i ≠ j.val :=
    fun i hi => hj ⟨i, Fin.ext hi⟩
  have h₁ : M+P ≤ j.val := by
    by_contra! hn
    exact hnot (.mask ⟨j.val,hn⟩) rfl
  have h₂ : j.val < w := by
    by_contra! hn
    by_cases h : j.val < w + N
    · apply hnot (.flag ⟨j.val-w,by omega⟩)
      simp only [wirePos]; omega
    by_cases h' : j.val < w + N + q
    · apply hnot (.idx ⟨j.val-w-N,by omega⟩)
      simp only [wirePos]; omega
    apply hnot (.bank ⟨j.val-w-N-q,by omega⟩)
    simp only [wirePos]; omega
  simp only [packedVec, retainedFlagPack, splitAddEquiv, Equiv.coe_fn_mk,
    show j.val < retainedFlagWork M P N q from h₂, ↓reduceDIte, not_lt.mpr h₁]

theorem Reach.packed {cost : ℕ} {X : Type} {a : X → Fin (2^q)}
    {b b' : X → BankBits M P} {mask mask' : X → QubitVec (M+P)} {f f' : X → QubitVec N}
    (h : Reach (fun x => (packedReg M P N q (a x) (b x) (mask x) (f x)).get)
      (fun x => (packedReg M P N q (a x) (b' x) (mask' x) (f' x)).get) cost) :
    ∃ (word : List (CliffordTGate (retainedFlagWidth M P N q)))
      (π : Equiv.Perm (QubitVec (retainedFlagWidth M P N q))),
      word.length ≤ cost ∧ evalCliffordTWord word = permMat π ∧ ∀ x,
        π (packedVec M P N q (a x) (b x) (mask x) (f x)) =
          packedVec M P N q (a x) (b' x) (mask' x) (f' x) := by
  obtain ⟨word,π,hw,hπ,hp⟩ := h _ (wireEmbed M P N q)
  refine ⟨word,π,hw,hπ,fun x => ?_⟩
  obtain ⟨hin,hout⟩ := hp x _ (read_wire (a x) (b x) (mask x) (f x))
  funext j
  by_cases hj : j ∈ Set.range (wireEmbed M P N q)
  · obtain ⟨i,rfl⟩ := hj
    exact (hin i).trans (read_wire _ _ _ _ i).symm
  · rw [hout j hj, unused _ _ _ _ _ hj, unused _ _ _ _ _ hj]

end WUP.GeneralTomography.RetainedBank

