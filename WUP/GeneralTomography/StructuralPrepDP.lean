import WUP.GeneralTomography.StructuralPrepWeights
import WUP.Foundations.StructuralCostModel

namespace WUP.GeneralTomography
open WUP.Foundations WUP.BlockEncoding
set_option maxHeartbeats 1600000

/-- One window of the next convolution is a difference of two prefix sums. -/
lemma fejerCount_window (m c j : ℕ) :
    fejerCount m (c+1) j = (∑ k ∈ Finset.range (j+1), fejerCount m c k) -
      ∑ k ∈ Finset.range (j+1-m), fejerCount m c k := by
  have he : (∑ k ∈ Finset.range (j+1-m), fejerCount m c k) =
      ∑ k ∈ Finset.range (j+1), if k < j+1-m then fejerCount m c k else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext k
    simp only [Finset.mem_range, Finset.mem_filter]
    omega
  rw [he, fejerCount]
  refine Eq.symm (Nat.sub_eq_of_eq_add ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  split_ifs <;> omega


def prepPatch (base n : ℕ) (mem row : ℕ → ℕ) (k : ℕ) : ℕ :=
  if base ≤ k ∧ k < base+n then row (k-base) else mem k

lemma prepPatch_before {base n k : ℕ} (mem row : ℕ → ℕ) (hk : k < base) :
    prepPatch base n mem row k = mem k := by simp [prepPatch, not_le.mpr hk]

lemma prepPatch_after {base n k : ℕ} (mem row : ℕ → ℕ) (hk : base+n ≤ k) :
    prepPatch base n mem row k = mem k := by simp [prepPatch, not_lt.mpr hk]

lemma prepPatch_get {base n k : ℕ} (mem row : ℕ → ℕ) (hk : k < n) :
    prepPatch base n mem row (base+k) = row k := by simp [prepPatch, hk]

lemma prepPatch_succ (base n : ℕ) (mem row : ℕ → ℕ) (k : ℕ) :
    prepPatch base (n+1) mem row k =
      if k = base+n then row n else prepPatch base n mem row k := by
  unfold prepPatch
  by_cases h : k = base+n
  · subst k
    simp
  · split_ifs <;> first | rfl | omega

def fejerPrefix (m c j : ℕ) := ∑ k ∈ Finset.range j, fejerCount m c k

lemma fejerPrefix_le {j D : ℕ} (m c : ℕ) (hj : j ≤ D) :
    fejerPrefix m c j ≤ D^(c+1) := by
  calc _ ≤ ∑ _k ∈ Finset.range j, D^c :=
         Finset.sum_le_sum fun k hk => fejerCount_le m c (lt_of_lt_of_le (Finset.mem_range.mp hk) hj)
       _ = j * D^c := by simp
       _ ≤ D^(c+1) := by rw [pow_succ']; exact Nat.mul_le_mul_right _ hj



variable {R M W : ℕ}

def PrepMem (st : SRamState R M W) (mem : ℕ → ℕ) : Prop :=
  ∀ k, k < M → (st.readMemNat k).val = mem k

def prepStorePass (step : ℕ → SRamProg R M W) : ℕ → SRamProg R M W
  | 0 => .nop
  | j+1 => .seq (prepStorePass step j) (step j)

lemma prepStorePass_spec (step : ℕ → SRamProg R M W) (base n : ℕ)
    (mem row : ℕ → ℕ) (cs : ℕ → Bool) (st : SRamState R M W)
    (hx : PrepMem st mem)
    (hs : ∀ j, j < n → ∀ t, PrepMem t (prepPatch base j mem row) →
      ∀ k, k < M → ((sramFinalState (step j) cs t).readMemNat k).val =
        if k = base+j then row j else prepPatch base j mem row k) :
    PrepMem (sramFinalState (prepStorePass step n) cs st) (prepPatch base n mem row) := by
  induction n with
  | zero =>
    intro k hk
    change (st.readMemNat k).val = _
    rw [hx k hk, prepPatch, ite_eq_right (by omega)]
  | succ n ih =>
    intro k hk
    rw [prepPatch_succ]
    exact hs n (by omega) _ (ih (fun j hj => hs j (by omega))) k hk

lemma prepStorePass_cost (step : ℕ → SRamProg R M W) (n b : ℕ)
    (hs : ∀ j, j < n → sramMaxCoins (step j) = 0 ∧ sramWorstBitOps (step j) ≤ b) :
    sramMaxCoins (prepStorePass step n) = 0 ∧ sramWorstBitOps (prepStorePass step n) ≤ n*b := by
  induction n with
  | zero => simp [prepStorePass, sramMaxCoins, sramWorstBitOps]
  | succ n ih =>
    obtain ⟨hc,hb⟩ := ih (fun j hj => hs j (by omega))
    obtain ⟨hc',hb'⟩ := hs n (by omega)
    rw [prepStorePass, sramMaxCoins, sramWorstBitOps, hc, hc', Nat.succ_mul]
    exact ⟨rfl, Nat.add_le_add hb hb'⟩

end WUP.GeneralTomography
