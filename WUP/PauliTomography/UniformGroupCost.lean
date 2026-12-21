import WUP.PauliTomography.UniformGroupMovement
import WUP.PauliTomography.UniformGroupsFit

/-! Resource bounds for one Main1 retry node. The assignment invariant
proves the well-formed branch on every reachable state. No run-time
search for witnesses is needed. -/
namespace WUP.PauliTomography.UniformGroups
open WUP.Foundations WUP.WeakMeasurement UniformKernel UniformPair

set_option maxHeartbeats 1500000
variable {U M idx : ℕ} {d : Schedule.Public} {P : Fin M → PauliString d.n}
    {s : DetRetryTreeState d.n M}

/-- Room for both input blocks of a merge, including the right offsets. -/
def extent (U : ℕ) := 1 + 6*U + (2*U)*block U
def bus (U : ℕ) := childWidth U + extent U + 8

lemma bus_large (U : ℕ) : extent U + 7 < 2 ^ (bus U - 1) := by
  have := Nat.lt_two_pow_self (n := bus U - 1)
  unfold bus at *
  omega

lemma range_bound (U : ℕ) : U < 2^childWidth U := by
  have := childWidth_ge U
  exact lt_of_le_of_lt (by omega) Nat.lt_two_pow_self

theorem row_bounded (h : Schedule.Dispatch U d) (hM : M ≤ d.m) (hs : Ready U d P idx s)
    (i : Fin M) (j : ℕ) : rowAt s i j < 2^childWidth U := by
  have hu := range_bound U
  have hb := h.big
  unfold rowAt
  split
  · rename_i hi
    have ha := Inv.address_bound P d.h d.a d.k hs hi
    have hn := h.hnu
    have hm := h.hm
    have hr := ratWord_bound ((hs.z i hi).mono (show U ≤ childWidth U by
      have := childWidth_ge U; omega)) (j-3)
    split_ifs <;> omega
  · omega

theorem block_bounded (h : Schedule.Dispatch U d) (hM : M ≤ d.m) (hs : Ready U d P idx s)
    (g : Fin s.groups.length) (j : ℕ) :
    blockAt U (s.groups.get g) j < 2^childWidth U := by
  let c := s.groups.get g
  have hm : c.1 ≤ U := (hs.size g).trans (hM.trans h.hm)
  have he : c.2.uExp ≤ U := (hs.valid.1 g).trans_le (h.hStrength hM idx)
  have hk : c.2.k ≤ U := (hs.valid.2.1 g).trans_le h.hk
  have hL : c.2.L ≤ U := (hs.good g).slots
  have hr : c.2.rRot ≤ U := (hs.good g).radius
  have hslot : c.2.slotExp ≤ U :=
    ((Nat.lt_two_pow_self (n := c.2.slotExp)).le.trans
      (Nat.pow_le_pow_left (by decide : 2 ≤ 4) _)).trans hL
  have hb : c.2.isCold.toNat ≤ 1 := by cases c.2.isCold <;> decide
  have hb' := h.big
  have hu := range_bound U
  change blockAt U c j < _
  unfold blockAt
  dsimp only
  split_ifs <;> first
    | exact ratWord_bound ((hs.good g).fits.field _ _) _
    | exact lt_trans (pauliDigit_lt _) (by omega)
    | omega

private lemma pack_lt {b i j m : ℕ} (hi : i < b) (hj : j < m) :
    i + b*j < b*m := by
  have h := Nat.mul_le_mul_left b (show j+1 ≤ m from hj)
  rw [Nat.mul_succ] at h
  omega

private lemma unpack {b i : ℕ} (hi : i < b) (j : ℕ) :
    (i + b*j)/b = j ∧ (i + b*j)%b = i := by
  rw [Nat.add_mul_div_left _ _ (by omega),Nat.add_mul_mod_self_left,
    Nat.div_eq_of_lt hi,Nat.mod_eq_of_lt hi,zero_add]
  exact ⟨rfl,rfl⟩

/-- Every saved Pauli digit has a valid address, even when the record is padded. -/
theorem block_pauli {n m : ℕ} (hn : n ≤ U) (hm : m ≤ U) (C : DetPauliSavedCircuit n m)
    (i : Fin m) (j : Fin n) :
    6 + (j.val + U*i.val) < block U ∧
    blockAt U ⟨m,C⟩ (6 + (j.val + U*i.val)) = pauliDigit (C.P_pos i j) := by
  have ht := pack_lt (j.isLt.trans_le hn) (i.isLt.trans_le hm)
  have hlt : 6 + (j.val + U*i.val) < 6 + U*U := by omega
  obtain ⟨hq,hr⟩ := unpack (j.isLt.trans_le hn) i.val
  refine ⟨by unfold block; omega,?_⟩
  unfold blockAt
  dsimp only
  rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
    ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left hlt]
  simp [hq,hr]

/-- All three words of every saved exact coefficient are represented. -/
theorem block_field {n m : ℕ} (hm : m ≤ U) (C : DetPauliSavedCircuit n m) (hc : C.rRot ≤ U)
    (j : Fin C.nMix) (i : Fin m) (k : Fin 3) :
    let t := 6 + U*U + (k.val + 3*(i.val + U*j.val))
    t < block U ∧ blockAt U ⟨m,C⟩ t = ratWord (C.fieldCoeffsRat j i) k.val := by
  have hj : j.val < 256*U := by
    have h := j.isLt
    have := C.hrRot
    unfold DetPauliSavedCircuit.nMix at h
    split at h <;> omega
  have ht := pack_lt k.isLt (pack_lt (i.isLt.trans_le hm) hj)
  rw [mul_comm U (256*U),← mul_assoc] at ht
  obtain ⟨hq,hr⟩ := unpack (i.isLt.trans_le hm) j.val
  obtain ⟨hk,hs⟩ := unpack k.isLt (i.val + U*j.val)
  dsimp only
  refine ⟨by unfold block; omega,?_⟩
  unfold blockAt
  dsimp only
  rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
    ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
  simp [hk,hs,hq,hr]
  rfl

theorem frame_bounded (h : Schedule.Dispatch U d) (hM : M ≤ d.m) (hs : Ready U d P idx s) :
    ∀ v ∈ frame U s, v < 2^(bus U - 1) := by
  intro v hv
  have hw : childWidth U ≤ bus U - 1 := by unfold bus; omega
  refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hw)
  simp only [frame,blocks,List.mem_append,List.mem_singleton,List.mem_ofFn,
    List.mem_flatMap] at hv
  rcases hv with ((rfl | ⟨j,rfl⟩) | ⟨c,hc,⟨j,rfl⟩⟩)
  · exact (hs.len.trans h.hnu).trans_lt (range_bound U)
  · split
    · exact row_bounded h hM hs _ _
    · exact Nat.two_pow_pos _
  · obtain ⟨g,rfl⟩ := List.mem_iff_get.mp hc
    exact block_bounded h hM hs g j

theorem frame_size (h : Schedule.Dispatch U d) (hM : M ≤ d.m) (hs : Ready U d P idx s) :
    (frame U s).length ≤ extent U := by
  rw [frame_length]
  unfold extent
  have hlen := hs.len.trans h.hnu
  have hm := hM.trans h.hm
  exact Nat.add_le_add (by omega) (Nat.mul_le_mul_right _ (by omega))

theorem flat_address (hs : Ready U d P idx s)
    (i : Fin M) (hi : i ∈ s.active) (t : ℕ) (ht : t < block U) :
    1 + 6*M + (block U * (address s i hi).1 + t) < (frame U s).length ∧
    (address s i hi).2 < M := by
  rw [frame_length]
  refine ⟨Nat.add_lt_add_left ?_ _,(Inv.address_bound P d.h d.a d.k hs hi).2⟩
  have hg : (address s i hi).1 + 1 ≤ s.groups.length := (s.assign i hi).1.isLt
  have := Nat.mul_le_mul_right (block U) hg
  rw [Nat.add_mul,one_mul,mul_comm (address s i hi).1] at this
  omega

/-- Four quarter steps, each with at most two restrictions and one merge.
Sixteen passes also cover initialization and return. Each pass pays for
a frame copy, both source address evaluations and the destination address,
the conditional transfer, and a full bank read/write with loop bookkeeping. -/
def groupWork (U : ℕ) {n M : ℕ} (s : DetRetryTreeState n M) :=
  let W := bus U
  16 * (1 + (frame U s).length + extent U) *
    (3*localCost indexing W + localCost routing W + 32*40*(extent U+W+2)^2 + 4*W)

def groupBudget (U : ℕ) :=
  let W := bus U
  16 * (1 + extent U + extent U) *
    (3*localBound W + localBound W + 32*40*(extent U+W+2)^2 + 4*W)

theorem groupWork_le (h : Schedule.Dispatch U d) (hM : M ≤ d.m) (hs : Ready U d P idx s) :
    groupWork U s ≤ groupBudget U := by
  have hl := frame_size h hM hs
  have hi := localCost_le indexing (by decide) (bus U)
  have hr := localCost_le routing (by decide) (bus U)
  unfold groupWork groupBudget
  dsimp only
  gcongr

theorem groupBudget_poly : UniformPair.Poly groupBudget := by
  have he : Poly (fun u => extent u) := by unfold extent block; pair_poly
  have hw : Poly (fun u => bus u) := (childWidth_poly.add he).add (Poly.const 8)
  have hl : Poly (fun u => localBound (bus u)) := by
    have hb : Poly (fun u => localBound u) := by unfold localBound; pair_poly
    exact hb.comp hw
  exact ((Poly.const 16).mul (((Poly.const 1).add he).add he)).mul
    (((((Poly.const 3).mul hl).add hl).add ((Poly.const (32*40)).mul
      (((he.add hw).add (Poly.const 2)).pow 2))).add ((Poly.const 4).mul hw))

end WUP.PauliTomography.UniformGroups

