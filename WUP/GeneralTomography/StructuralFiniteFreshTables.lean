import WUP.GeneralTomography.StructuralFiniteFreshShot

/-! # Integer table construction for a fresh H.5 shot
Cells 0 and 1 store the numerator and scaled denominator. Taylor weights
follow, then the bit-plane table. All three passes are compiled to SRAM.
-/
noncomputable section
namespace WUP.GeneralTomography.SynthesisWork
open WUP.Foundations WUP.BlockEncoding WUP.PauliTomography
set_option maxHeartbeats 1300000

def freshTableSize (q m : ℕ) := 2 + 2^h7QLen m + 2^q

def freshTableBits (m den r : ℕ) := m+4+Nat.clog 2 den+r

def freshTableWidth (q b B m den r : ℕ) :=
  freshTableBits m den r * taylorPrepRegs m + freshTableSize q m + b + B + 1

def freshTableCap (q b B m den r : ℕ) :=
  let N := freshTableSize q m
  let W := freshTableWidth q b B m den r
  N * ((taylorPrepRegs m + 1) * (40*(N+W+1)^2))

def freshTableRow (b B i : ℕ) := if i < B then 2^i else if i = B then 2^b else 0

def freshWeightTable (q b B m num den r : ℕ) : PrepTable :=
  .seq (.seq (.sweep 0 2 (fun i => .const (if i = 0 then num else den*r)))
    (taylorWeightTable m))
    (.sweep (2+2^h7QLen m) (2^q) (fun i => .const (freshTableRow b B i)))

lemma freshTableFits {m num den r : ℕ} (hd : 0 < den) (hr : 0 < r)
    (hle : |((num:ℝ)/den)/r| ≤ 1/2) :
    m+2 < 2^freshTableBits m den r ∧ num < 2^freshTableBits m den r ∧
    den*r < 2^freshTableBits m den r := by
  have hn : num ≤ den*r := by
    have h : ((num:ℝ)/den)/r ≤ 1 := (le_abs_self _).trans (hle.trans (by norm_num))
    rw [div_div, div_le_iff₀ (by positivity), one_mul] at h
    exact_mod_cast h
  have hden := Nat.le_pow_clog (by decide : 1 < 2) den
  have hprod : den*r < 2^freshTableBits m den r := calc
    _ < 2^Nat.clog 2 den * 2^r := Nat.mul_lt_mul_of_le_of_lt hden Nat.lt_two_pow_self (Nat.two_pow_pos _)
    _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by unfold freshTableBits; omega)
  exact ⟨Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide)
    (by unfold freshTableBits; omega)), hn.trans_lt hprod,hprod⟩

lemma freshWeightTable_runs (q b B m num den r : ℕ) (hd : 0 < den) (hr : 0 < r)
    (hle : |((num:ℝ)/den)/r| ≤ 1/2) (mem : ℕ → ℕ) :
    let R := taylorPrepRegs m
    let N := freshTableSize q m
    let W := freshTableWidth q b B m den r
    ∃ out, PrepTable.Runs R N W (freshWeightTable q b B m num den r) mem out ∧
      (∀ v, out (2+qubitVecToNat v) = taylorPrepWeight m num (den*r) v) ∧
      ∀ v, out (2+2^h7QLen m+qubitVecToNat v) = bitWeightNat b B q v := by
  intro R N W
  obtain ⟨hm,hu,hv⟩ := freshTableFits (m:=m) hd hr hle
  have hR : 1 ≤ R := by change 0 < R; unfold R taylorPrepRegs; positivity
  have hN : 2+2^h7QLen m ≤ N := Nat.le_add_right _ _
  have hW : freshTableBits m den r ≤ W := by
    unfold W freshTableWidth
    have := Nat.le_mul_of_pos_right (freshTableBits m den r) hR
    unfold R at this
    omega
  let row := fun i : ℕ => if i = 0 then num else den*r
  let init := prepPatch 0 2 mem row
  have hi : PrepTable.Runs R N W (.sweep 0 2 (fun i => .const (row i))) mem init := by
    refine .sweep _ _ _ _ row (show 0 + 2 ≤ N from (Nat.le_add_right _ _).trans hN) ?_
    intro i _
    refine ⟨hR,Nat.zero_le _,?_,rfl⟩
    change row i < _
    refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) hW)
    unfold row
    split <;> assumption
  have h0 : init 0 = num := by simp [init, prepPatch, row]
  have h1 : init 1 = den*r := by simp [init, prepPatch, row]
  obtain ⟨mid,ht,hget⟩ := taylorWeightTable_runs m (R:=R) (M:=N) (W:=W) init le_rfl hN
    (by unfold freshTableBits; omega : 0 < freshTableBits m den r) hm (h0 ▸ hu) (h1 ▸ hv)
    (by unfold W freshTableWidth; omega)
  refine ⟨_, .seq (.seq hi ht) (.sweep _ _ _ _ (freshTableRow b B) le_rfl ?_), ?_, ?_⟩
  · intro i _
    refine ⟨hR,Nat.zero_le _,?_,rfl⟩
    change freshTableRow b B i < _
    unfold freshTableRow W freshTableWidth
    split
    · exact Nat.pow_lt_pow_right (by decide) (by omega)
    · split
      · exact Nat.pow_lt_pow_right (by decide) (by omega)
      · exact Nat.two_pow_pos _
  · intro v
    rw [prepPatch_before _ _ (Nat.add_lt_add_left (qubitVecToNat_lt v) _),hget,h0,h1]
  · intro v
    exact prepPatch_get _ _ (qubitVecToNat_lt v)

theorem freshWeightTable_spec (q b B m num den r : ℕ) (hd : 0 < den) (hr : 0 < r)
    (hle : |((num:ℝ)/den)/r| ≤ 1/2) :
    let R := taylorPrepRegs m
    let N := freshTableSize q m
    let W := freshTableWidth q b B m den r
    let prog := (freshWeightTable q b B m num den r).compile R N W
    ∀ (cs : ℕ → Bool) (st : SRamState (R+1) N W),
      let out := sramFinalState prog cs st
      sramMaxCoins prog = 0 ∧ sramWorstBitOps prog ≤ freshTableCap q b B m den r ∧
      (∀ v, (out.readMemNat (2+qubitVecToNat v)).val = taylorPrepWeight m num (den*r) v) ∧
      ∀ v, (out.readMemNat (2+2^h7QLen m+qubitVecToNat v)).val = bitWeightNat b B q v := by
  intro R N W prog cs st out
  have hNW : N ≤ W := by unfold W N freshTableWidth; omega
  have hn : N < 2^W := hNW.trans_lt Nat.lt_two_pow_self
  obtain ⟨mem,h,ht,hb⟩ := freshWeightTable_runs q b B m num den r hd hr hle (fun i => (st.readMemNat i).val)
  obtain ⟨hcoin,hcost⟩ := h.compile_cost
  have hs := h.compile_spec hn cs st (fun _ _ => rfl)
  refine ⟨hcoin,hcost.trans ?_,fun v => (hs _ ?_).trans (ht v),fun v => (hs _ ?_).trans (hb v)⟩
  · have ha : sramAddrWidth N ≤ N := max_le (show 1 ≤ N from (show 1 ≤ 2 by decide).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
      (Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le)
    change N * ((R+1)*NatExpr.unitCost N W) ≤ N * ((R+1)*(40*(N+W+1)^2))
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ((NatExpr.unitCost_le _ _).trans (by gcongr)))
  · have := qubitVecToNat_lt v
    exact (Nat.add_lt_add_left (qubitVecToNat_lt v) 2).trans_le (Nat.le_add_right _ _)
  · exact Nat.add_lt_add_left (qubitVecToNat_lt v) _

lemma freshTableCap_le {q b B m den r A : ℕ} {R : ℝ}
    (hR : 1024 ≤ R) (hq : (2:ℝ)^q ≤ R^A) (hb : (b:ℝ) ≤ R^A)
    (hB : B+1 ≤ 2^q) (hm : (m:ℝ) ≤ R^A) (hr : (r:ℝ) ≤ R^A)
    (hd : (Nat.clog 2 den :ℝ) ≤ R^A) :
    (freshTableCap q b B m den r : ℝ) ≤ R^(A*9+5) := by
  let z := R^A
  have hz : 1 ≤ z := one_le_pow₀ (by linarith)
  have h2 : z ≤ z^2 := by nlinarith
  have h3 : z^2 ≤ z^3 := pow_le_pow_right₀ hz (by decide)
  have h0 : 0 ≤ z := zero_le_one.trans hz
  have hB' : (B:ℝ)+1 ≤ 2^q := by exact_mod_cast hB
  have hN : (freshTableSize q m:ℝ) ≤ 10*z := by
    have h := (Nat.cast_le (α := ℝ)).mpr (h7QLen_pow_le m)
    unfold freshTableSize
    push_cast at h ⊢
    linarith
  have ht : (taylorPrepRegs m:ℝ) ≤ 128*z^2 := by
    unfold taylorPrepRegs
    push_cast
    calc
      _ ≤ 32*(2*z)^2 := by gcongr; linarith
      _ = _ := by ring
  have hW : (freshTableWidth q b B m den r:ℝ) ≤ 1000*z^3 := by
    have hf : (freshTableBits m den r:ℝ) ≤ 7*z := by
      unfold freshTableBits
      push_cast
      linarith
    have hu := mul_le_mul hf ht (Nat.cast_nonneg _) (by positivity)
    unfold freshTableWidth
    push_cast
    linarith
  have hN' : (freshTableSize q m:ℝ) + freshTableWidth q b B m den r + 1 ≤ 1100*z^3 := by linarith
  have ht' : (taylorPrepRegs m:ℝ)+1 ≤ 129*z^2 := by linarith
  unfold freshTableCap
  push_cast
  rw [pow_add,pow_mul]
  calc
    _ ≤ 10*z * (129*z^2 * (40*(1100*z^3)^2)) := by gcongr
    _ ≤ z^9 * 1024^5 := by linarith only [show 0 ≤ z^9 by positivity]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hR 5) (by positivity)

end WUP.GeneralTomography.SynthesisWork
