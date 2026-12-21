import WUP.FermionicPool.Table3ShotsBase
import WUP.Foundations.BitCost

/-! # Emitting a variable-length Clifford word into the group shot RAM

The prefix is the computed diagonalizer. For each possible prefix length the
gate indices, the appended objective shift, and the padding positions are
fixed. Equality tests and word multiplexers select the actual layout. -/

namespace WUP.FermionicPool
open WUP.Foundations

set_option maxHeartbeats 1200000

namespace GroupLoad

def lookup (W L : ℕ) (f : ℕ → Fin (2^W)) : ℕ → BitComp (BitWord W)
  | 0 => .pure (natToWord W (f 0).val)
  | b+1 => (lookup W L f b).bind fun prev =>
      (wordEq W (natToWord W L) (natToWord W (b+1))).bind fun hit =>
        wordMux W hit (natToWord W (f (b+1)).val) prev

lemma lookup_val (W L : ℕ) (f : ℕ → Fin (2^W)) (b : ℕ)
    (h : L ≤ b) (hb : b < 2^W) :
    (lookup W L f b).val = natToWord W (f L).val := by
  induction b with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero h; rfl
  | succ b ih =>
    rw [lookup, BitComp.bind_val, BitComp.bind_val, wordMux_val, wordEq_val]
    by_cases he : L = b+1
    · subst L; simp
    · have hne : natToWord W L ≠ natToWord W (b+1) := by
        intro h'
        have := congrArg wordToNat h'
        rw [wordToNat_natToWord_of_lt (lt_of_le_of_lt h hb),
          wordToNat_natToWord_of_lt hb] at this
        contradiction
      simpa only [hne, decide_false, Bool.false_eq_true, ↓reduceIte] using
        ih (by omega) (by omega)

lemma lookup_steps (W L : ℕ) (f : ℕ → Fin (2^W)) (b : ℕ) :
    (lookup W L f b).steps ≤ b * (4*W) := by
  induction b with
  | zero => simp [lookup]
  | succ b ih =>
    rw [lookup, BitComp.bind_steps, BitComp.bind_steps, wordMux_steps, Nat.succ_mul]
    have := wordEq_steps_le W (natToWord W L) (natToWord W (b+1))
    omega

def emit {M W : ℕ} (b L : ℕ) (layout : ℕ → Fin M → Fin (2^W)) :
    BitComp (SRamState 24 M W) :=
  (BitComp.mapFin M fun addr => lookup W L (fun j => layout j addr) b).map fun mem =>
    ⟨fun _ => sramZero W, fun a => ⟨wordToNat (mem a), wordToNat_lt _⟩, 0⟩

lemma emit_val {M W : ℕ} (b L : ℕ) (layout : ℕ → Fin M → Fin (2^W))
    (h : L ≤ b) (hb : b < 2^W) :
    (emit b L layout).val = ⟨fun _ => sramZero W, layout L, 0⟩ := by
  rw [emit, BitComp.map_val]
  congr 1
  funext a
  apply Fin.ext
  simp only [BitComp.mapFin_val, lookup_val _ _ _ _ h hb, wordToNat_natToWord_of_lt
    (layout L a).isLt]

lemma emit_steps {M W : ℕ} (b L : ℕ) (layout : ℕ → Fin M → Fin (2^W)) :
    (emit b L layout).steps ≤ M * (b * (4*W)) := by
  rw [emit, BitComp.map_steps]
  exact BitComp.mapFin_steps_le _ _ _ (fun _ => lookup_steps _ _ _ _)

def padded {α : Type} (d : α) (xs : List α) (L : ℕ) :=
  List.ofFn fun j : Fin L => xs.getD j.val d

lemma padded_eq {α : Type} (d : α) (xs : List α) :
    padded d xs xs.length = xs := by
  unfold padded
  conv => rhs; rw [← List.ofFn_get xs]
  apply congrArg List.ofFn
  funext j
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.isLt, Option.getD_some]
  rfl

end GroupLoad

end WUP.FermionicPool
