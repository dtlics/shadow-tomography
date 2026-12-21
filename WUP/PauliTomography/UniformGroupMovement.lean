import WUP.PauliTomography.UniformGroups
import WUP.PauliTomography.UniformPulseInputs
import WUP.PauliTomography.UniformNatProgramCompiler
import WUP.PauliTomography.UniformPauliInput
import WUP.PauliTomography.UniformPairPolyBase

/-! Serialization and movement of the Main1 retry state. Active rows use six
words: membership, group, position, sign, magnitude and denominator. Inactive
rows are explicitly cleared. The circuit blocks are independent of the mask. -/
namespace WUP.PauliTomography.UniformGroups
open WUP.Foundations WUP.WeakMeasurement UniformPair

set_option maxHeartbeats 1200000
variable {n M U idx : ℕ}

def ratWord (x : RatPair) (t : ℕ) :=
  if t = 0 then (if x.num < 0 then 1 else 0) else if t = 1 then x.num.natAbs else x.den

lemma ratWord_bound {x : RatPair} {w : ℕ} (hx : PulseFits w x) (t : ℕ) : ratWord x t < 2^w := by
  have := hx.1
  have := hx.2
  have := x.hden
  unfold ratWord
  split_ifs <;> omega

def rowAt (s : DetRetryTreeState n M) (i : Fin M) (t : ℕ) : ℕ :=
  if hi : i ∈ s.active then
    if t = 0 then 1 else if t = 1 then (address s i hi).1 else
    if t = 2 then (address s i hi).2 else ratWord (s.zPrevRat i) (t-3)
  else 0

def block (U : ℕ) := 6 + U*U + 3*(256*U)*U

def blockAt (U : ℕ) (g : Σ m, DetPauliSavedCircuit n m) (t : ℕ) : ℕ :=
  let C := g.2
  if t = 0 then g.1 else
  if t = 1 then C.uExp else
  if t = 2 then C.slotExp else
  if t = 3 then C.k else
  if t = 4 then C.isCold.toNat else
  if t = 5 then C.rRot else
  if t < 6 + U*U then
    let i := (t-6)/U
    let j := (t-6)%U
    if h : i < g.1 ∧ j < n then pauliDigit (C.P_pos ⟨i,h.1⟩ ⟨j,h.2⟩) else 0
  else
    let r := t-(6+U*U)
    let j := (r/3)/U
    let i := (r/3)%U
    if h : j < C.nMix ∧ i < g.1 then
      ratWord (C.fieldCoeffsRat ⟨j,h.1⟩ ⟨i,h.2⟩) (r%3)
    else 0

def blocks (U : ℕ) (s : DetRetryTreeState n M) : List ℕ :=
  s.groups.flatMap fun g => List.ofFn (fun t : Fin (block U) => blockAt U g t.val)

def frame (U : ℕ) (s : DetRetryTreeState n M) : List ℕ :=
  [s.groups.length] ++ List.ofFn (fun j : Fin (6*M) =>
    if h : j.val/6 < M then rowAt s ⟨j.val/6,h⟩ (j.val%6) else 0) ++ blocks U s

lemma blocks_length (U : ℕ) (s : DetRetryTreeState n M) :
    (blocks U s).length = s.groups.length * block U := by
  unfold blocks
  generalize s.groups = l
  induction l with
  | nil => simp
  | cons g l ih => simp [ih, Nat.add_mul, Nat.add_comm]

lemma frame_length (U : ℕ) (s : DetRetryTreeState n M) :
    (frame U s).length = 1 + 6*M + s.groups.length * block U := by
  simp only [frame, List.length_append, List.length_ofFn, blocks_length, List.length_cons,
    List.length_nil, zero_add]

lemma frame_row (U : ℕ) (s : DetRetryTreeState n M) (i : Fin M) (j : ℕ) (hj : j < 6) :
    (frame U s)[1+(i.val*6+j)]? = some (rowAt s i j) := by
  have hi := i.isLt
  unfold frame
  rw [List.getElem?_append_left (by simp; omega),
      List.getElem?_append_right (by simp),
      List.getElem?_eq_getElem (by simp; omega),List.getElem_ofFn]
  simp [show (i.val*6+j)/6 = i.val by omega,show (i.val*6+j)%6 = j by omega]

private lemma getBlocks (U : ℕ) (l : List (Σ m, DetPauliSavedCircuit n m))
    (i : ℕ) (hi : i < l.length) (j : ℕ) (hj : j < block U) :
    (l.flatMap fun g => List.ofFn (fun t : Fin (block U) => blockAt U g t.val))[block U*i+j]? =
      some (blockAt U l[i] j) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons g l ih =>
    rw [List.flatMap_cons]
    cases i with
    | zero =>
      rw [List.getElem?_append_left (by simpa using hj),
        List.getElem?_eq_getElem (by simpa using hj),List.getElem_ofFn]
      simp
    | succ i =>
      rw [List.getElem?_append_right (by rw [List.length_ofFn,Nat.mul_succ]; omega),
        List.length_ofFn,show block U * (i+1) + j - block U = block U*i+j by
          rw [Nat.mul_succ]; omega]
      exact ih i (by simpa using hi)

lemma frame_block (U : ℕ) (s : DetRetryTreeState n M) (g : Fin s.groups.length)
    (t : ℕ) (ht : t < block U) :
    (frame U s)[1+6*M+(block U*g.val+t)]? = some (blockAt U (s.groups.get g) t) := by
  unfold frame
  rw [List.getElem?_append_right (by simp; omega)]
  simp only [List.length_append,List.length_ofFn,List.length_cons,List.length_nil,zero_add,
    Nat.add_sub_cancel_left]
  exact getBlocks U s.groups g.val g.isLt t ht

lemma blocks_merge (U : ℕ) (s t : DetRetryTreeState n M) :
    blocks U (s.merge t) = blocks U s ++ blocks U t := by
  simp only [blocks, DetRetryTreeState.merge, List.flatMap_append]

lemma blocks_restrict (U : ℕ) (s : DetRetryTreeState n M) (S : Finset (Fin M)) (h : S ⊆ s.active) :
    blocks U (s.restrict S h) = blocks U s := rfl

/-- Transfer a component of an assignment row. A merge offsets only the right
group index. Restriction uses an empty right input and the new mask. -/
def routeWord (keep l r x y shift : ℕ) :=
  if keep ≠ 0 then (if l ≠ 0 then x else if r ≠ 0 then y+shift else 0) else 0

theorem merge_word (s t : DetRetryTreeState n M) (i : Fin M) (j : ℕ) :
    routeWord 1 (rowAt s i 0) (rowAt t i 0) (rowAt s i j) (rowAt t i j)
      (if j = 1 then s.groups.length else 0) = rowAt (s.merge t) i j := by
  by_cases h : i ∈ s.active
  · have hm : i ∈ (s.merge t).active := Finset.mem_union_left _ h
    have ha := (merge_left s t i hm h).1
    have hz : (s.merge t).zPrevRat i = s.zPrevRat i := by simp [DetRetryTreeState.merge,h]
    simp [routeWord,rowAt,hm,h,ha,hz]; rfl
  by_cases hr : i ∈ t.active
  · have hm : i ∈ (s.merge t).active := Finset.mem_union_right _ hr
    have ha := (merge_right s t i hm h).1
    have hz : (s.merge t).zPrevRat i = t.zPrevRat i := by simp [DetRetryTreeState.merge,h]
    simp only [routeWord,rowAt,hm,h,hr,ha,hz,↓reduceDIte]
    split_ifs <;> simp_all only [address, Nat.add_comm, ne_eq, not_true_eq_false,
      one_ne_zero, not_false_eq_true] <;> omega
  · have hm : i ∉ (s.merge t).active := by simp [DetRetryTreeState.merge,h,hr]
    simp [routeWord,rowAt,hm,h,hr]

theorem restrict_word (s : DetRetryTreeState n M) (S : Finset (Fin M)) (h : S ⊆ s.active)
    (i : Fin M) (j : ℕ) :
    routeWord (if i ∈ S then 1 else 0) 1 0 (rowAt s i j) 0 0 = rowAt (s.restrict S h) i j := by
  by_cases hi : i ∈ S
  · simp [routeWord,rowAt,DetRetryTreeState.restrict,hi,h hi,address]
  · simp [routeWord,rowAt,DetRetryTreeState.restrict,hi]

lemma route_copy (x : ℕ) : routeWord 1 1 0 x 0 0 = x := rfl

/-- One six-word input buffer with output at cell six. -/
def routing : NatProgram :=
  [(6,.mux (.load 0) (.mux (.load 1) (.load 3)
    (.mux (.load 2) (.add (.load 4) (.load 5)) (.const 0))) (.const 0))]

/-- Compute the flat address from a prefix size, record stride, ordinal and offset. -/
def indexing : NatProgram :=
  [(6,.add (.load 0) (.add (.mul (.load 1) (.load 2)) (.load 3)))]

def localMachine (p : NatProgram) (w : ℕ) := NatProgram.compile 16 7 w p

def localCost (p : NatProgram) (w : ℕ) :=
  sramWorstBitOps (localMachine p w) + NatExpr.syntaxNodes (localMachine p w) + 24*w

def localBound (w : ℕ) := 16 * (40 * (sramAddrWidth 7 + w + 1)^2) + (7*16+1) + 24*w

lemma localCost_le (p : NatProgram) (h : NatProgram.cost p ≤ 16) (w : ℕ) :
    localCost p w ≤ localBound w :=
  Nat.add_le_add_right (Nat.add_le_add
    ((NatProgram.compile_cost p 16 7 w).2.trans (Nat.mul_le_mul h (NatExpr.unitCost_le _ _)))
    ((NatProgram.compile_nodes p 16 7 w).trans (by omega))) _

theorem routing_exec {w : ℕ} (hw : 7 < 2^w) (m : ℕ → ℕ) (hm : ∀ i < 6, m i < 2^(w-1))
    (st : SRamState 17 7 w) (hs : ∀ i < 7, (st.readMemNat i).val = m i) (cs : ℕ → Bool) :
    ((sramFinalState (localMachine routing w) cs st).readMemNat 6).val =
      routeWord (m 0) (m 1) (m 2) (m 3) (m 4) (m 5) := by
  have hpos : 1 ≤ w := by by_contra! h; rw [show w = 0 by omega] at hw; simp at hw
  have he : 2^w = 2^(w-1)*2 := by conv_lhs => rw [← Nat.sub_add_cancel hpos,pow_succ]
  have hfit : NatProgram.Fits 7 (2^w-1) routing m := by
    simp only [routing,NatProgram.Fits,NatExpr.peak,NatExpr.span,NatExpr.eval]
    have := hm 0 (by decide)
    have := hm 1 (by decide)
    have := hm 2 (by decide)
    have := hm 3 (by decide)
    have := hm 4 (by decide)
    have := hm 5 (by decide)
    refine ⟨by decide,by decide,?_,trivial⟩
    by_cases h0 : m 0 = 0 <;> by_cases h1 : m 1 = 0 <;> by_cases h2 : m 2 = 0 <;>
      simp [h0,h1,h2] <;> omega
  have h := NatProgram.compile_spec routing m cs st hs hfit (by decide) hw (by omega) 6 (by decide)
  rw [localMachine,h]
  by_cases h0 : m 0 = 0 <;> by_cases h1 : m 1 = 0 <;> by_cases h2 : m 2 = 0 <;>
    simp [routing,NatProgram.run,NatExpr.eval,routeWord,h0,h1,h2]

theorem indexing_exec {w : ℕ} (hw : 7 < 2^w) (m : ℕ → ℕ) (hm : ∀ i < 4, m i < 2^w)
    (ha : m 0 + (m 1*m 2 + m 3) < 2^w)
    (st : SRamState 17 7 w) (hs : ∀ i < 7, (st.readMemNat i).val = m i) (cs : ℕ → Bool) :
    ((sramFinalState (localMachine indexing w) cs st).readMemNat 6).val =
      m 0 + (m 1*m 2 + m 3) := by
  have hfit : NatProgram.Fits 7 (2^w-1) indexing m := by
    simp only [indexing,NatProgram.Fits,NatExpr.peak,NatExpr.span,NatExpr.eval]
    have := hm 0 (by decide)
    have := hm 1 (by decide)
    have := hm 2 (by decide)
    have := hm 3 (by decide)
    exact ⟨by decide,by decide,by omega,trivial⟩
  have h := NatProgram.compile_spec indexing m cs st hs hfit (by decide) hw (by omega) 6 (by decide)
  simpa only [indexing,NatProgram.run,NatExpr.eval,Function.update_self,localMachine] using h

end WUP.PauliTomography.UniformGroups

