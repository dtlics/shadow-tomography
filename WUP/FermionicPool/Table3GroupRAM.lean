import WUP.FermionicPool.Table3GroupLoad
import WUP.FermionicPool.Table3TableauCoreBase

/-! # Constructing the actual initial RAM of a shifted group shot

Only the objective's rounded weights and shift words are independent of
the adaptive mask. The generated Clifford prefix, parity signs, masks
and length-dependent gate offsets pass through the emitter below. -/

namespace WUP.FermionicPool
open WUP.Foundations

set_option maxHeartbeats 1200000

def grpSg (n : ℕ) : ℕ := 4 * n ^ 2 + 8 * n + 2
def grpSaveA (D : ℕ) : ℕ := 2 * D + 1
def grpLenTab (D : ℕ) : ℕ := 2 * D + 2
def grpGateTab (D : ℕ) : ℕ := 3 * D + 2
def grpGateBuf (n D : ℕ) : ℕ := 3 * D + 2 + D * grpSg n
def grpMeas (n D : ℕ) : ℕ := grpGateBuf n D + grpSg n
def grpFlip (n D : ℕ) : ℕ := grpMeas n D + n
def grpMask (n D k : ℕ) : ℕ := grpFlip n D + k
def grpOut (n D k : ℕ) : ℕ := grpMask n D k + k * n
def grpMemSize (n D k : ℕ) : ℕ := grpOut n D k + k + 1

lemma grpSg_le {n b : ℕ} (hn : n ≤ b) (hb : 1 ≤ b) :
    grpSg n ≤ 14 * b ^ 2 := by
  unfold grpSg
  have hs := Nat.pow_le_pow_left hn 2
  nlinarith only [hn, hb, hs]

lemma grpMemSize_le (n D k : ℕ) :
    grpMemSize n D k ≤ 1024 * (D + k + n + 1) ^ 4 := by
  set B := D + k + n + 1
  have hSg : grpSg n ≤ 14 * B ^ 2 := grpSg_le (by dsimp [B]; omega) (by dsimp [B]; omega)
  have hD1 : D + 1 ≤ B := by dsimp [B]; omega
  have hDSg : (D + 1) * grpSg n ≤ 14 * B ^ 3 :=
    (Nat.mul_le_mul hD1 hSg).trans_eq (by ring)
  have hkn : k * n ≤ B ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by dsimp [B]; omega) (by dsimp [B]; omega)
  have hB1 : 1 ≤ B := by dsimp [B]; omega
  have hB12 : B ≤ B ^ 2 := by nlinarith
  have hB23 : B ^ 2 ≤ B ^ 3 := by nlinarith
  have hB34 : B ^ 3 ≤ B ^ 4 := by nlinarith
  unfold grpMemSize grpOut grpMask grpFlip grpMeas grpGateBuf
  linarith only [hDSg, hkn, hB1, hB12, hB23, hB34, show D + k + n + 1 = B from rfl, Nat.zero_le k, Nat.zero_le n]


namespace GroupLoad
variable {n D k W : ℕ}

/-- Address layout for one fixed prefix length. Gate encoding concatenates
the opcode, control and target wire fields. -/
def layout (n k W : ℕ) (raw : Fin D → ℕ)
    (wOf : Fin D → List (CliffordTGate (1*n+0))) (flip : Fin k → Bool)
    (mask : Fin k → Fin n → Bool) (addr : Fin (grpMemSize n D k)) : Fin (2^W) :=
    if h1' : addr.val < D then
      sramWrap W (raw ⟨addr.val, h1'⟩)
    else if h2' : grpLenTab D ≤ addr.val ∧ addr.val < grpLenTab D + D then
      sramWrap W (wOf ⟨addr.val - grpLenTab D, by omega⟩).length
    else if h3' : grpGateTab D ≤ addr.val ∧ addr.val < grpGateTab D + D * grpSg n then
      let off := addr.val - grpGateTab D
      let aIdx := off / grpSg n
      let jIdx := off % grpSg n
      if ha : aIdx < D then
        if hj : jIdx < (wOf ⟨aIdx, ha⟩).length then
          encodeCliffordTGate W ((wOf ⟨aIdx, ha⟩)[jIdx])
        else sramZero W
      else sramZero W
    else if h4' : grpFlip n D ≤ addr.val ∧ addr.val < grpFlip n D + k then
      sramWrap W (if flip ⟨addr.val - grpFlip n D, by omega⟩ then 1 else 0)
    else if h5' : grpMask n D k ≤ addr.val ∧ addr.val < grpMask n D k + k * n then
      let off := addr.val - grpMask n D k
      if hn0 : 0 < n then
        let rIdx := off / n
        let jIdx := off % n
        if hr : rIdx < k then
          sramWrap W (if mask ⟨rIdx, hr⟩ ⟨jIdx, Nat.mod_lt _ hn0⟩ then 1 else 0)
        else sramZero W
      else sramZero W
    else sramZero W

def load (W : ℕ) (d : CliffordTGate n) (raw : Fin D → ℕ)
    (suffix : Fin D → List (CliffordTGate n)) (T : BitComp (GroupTableau.Output n k)) :
    BitComp (SRamState 24 (grpMemSize n D k) W) :=
  T.bind fun t => emit (4*n^2) t.1.length fun L =>
    layout n k W raw (fun a => reindexCliffordTWord (by omega : n = 1*n+0)
      (padded d t.1 L ++ suffix a)) t.2.1 t.2.2

lemma load_val (W : ℕ) (d : CliffordTGate n) (raw : Fin D → ℕ)
    (suffix : Fin D → List (CliffordTGate n)) (T : BitComp (GroupTableau.Output n k))
    (ht : T.val.1.length ≤ 4*n^2) (hm : grpMemSize n D k < 2^W) :
    (load W d raw suffix T).val = ⟨fun _ => sramZero W,
      layout n k W raw (fun a => reindexCliffordTWord (by omega : n = 1*n+0)
        (T.val.1 ++ suffix a)) T.val.2.1 T.val.2.2, 0⟩ := by
  have hb : 4*n^2 < 2^W := by
    refine lt_of_le_of_lt ?_ hm
    unfold grpMemSize grpOut grpMask grpFlip grpMeas grpGateBuf grpSg
    omega
  rw [load, BitComp.bind_val, emit_val _ _ _ ht hb]
  simp only [padded_eq]

lemma load_steps (pBits : ℕ) (d : CliffordTGate n) (raw : Fin D → ℕ)
    (suffix : Fin D → List (CliffordTGate n)) (T : BitComp (GroupTableau.Output n k))
    (ht : T.steps ≤ 10000000 * (n+k+1)^7) :
    (load (shotW n D k pBits) d raw suffix T).steps ≤
      10^8 * (pBits+D+k+n+48)^8 := by
  set U := pBits+D+k+n+48
  have hu : 0 < U := by unfold U; omega
  have hw : shotW n D k pBits ≤ 4*U := by
    have := shotW_le n D k pBits
    unfold U; omega
  have hm : grpMemSize n D k ≤ 1024*U^4 :=
    (grpMemSize_le n D k).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (by unfold U; omega) _))
  have hn : n ≤ U := by unfold U; omega
  have ha : T.steps ≤ 10000000 * U^7 := ht.trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (by unfold U; omega) _))
  have hh : U^7 ≤ U^8 := Nat.pow_le_pow_right hu (by decide)
  rw [load, BitComp.bind_steps]
  refine (Nat.add_le_add ha (emit_steps ..)).trans ?_
  calc
    _ ≤ 10000000 * U^7 + 1024*U^4 * (4*U^2 * (4*(4*U))) := by gcongr
    _ = 10065536 * U^7 := by ring
    _ ≤ _ := by omega

end GroupLoad
end WUP.FermionicPool
