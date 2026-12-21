import WUP.PauliTomography.PauliOrder
import WUP.PauliTomography.UniformNatExpr

/-! # Scanning a retry mask in physical order

Each incoming activity bit is stored at a fixed address. Compact indices are
computed by prefix counts. A compact response at runtime is selected by
testing this count against the column indices.
-/
namespace WUP.PauliTomography.UniformRetry

variable {M N : ℕ}

def scan : {m : ℕ} → (Fin m → NatExpr) → NatExpr
  | 0, _ => .const 0
  | m+1, f => .add (f 0) (scan (m:=m) fun i => f i.succ)

theorem scan_eval (f : Fin M → NatExpr) (mem : ℕ → ℕ) :
    (scan f).eval mem = ∑ i, (f i).eval mem := by
  induction M with
  | zero => simp [scan,NatExpr.eval]
  | succ m ih => rw [scan,NatExpr.eval,Fin.sum_univ_succ,ih]

theorem scan_bounds (f : Fin M → NatExpr) (mem : ℕ → ℕ) {K H : ℕ}
    (hf : ∀ i, (f i).span ≤ N ∧ (f i).size ≤ K ∧ (f i).peak mem ≤ H) :
    (scan f).span ≤ N ∧ (scan f).size ≤ 1 + M*(K+1) ∧ (scan f).peak mem ≤ M*H := by
  induction M with
  | zero => simp [scan,NatExpr.size,NatExpr.span,NatExpr.peak]
  | succ m ih =>
    have h := ih (fun i => f i.succ) (fun i => hf _)
    have h0 := hf 0
    have h1 := NatExpr.eval_le_peak (f 0) mem
    have h2 := NatExpr.eval_le_peak (scan fun i : Fin m => f i.succ) mem
    simp only [scan,NatExpr.size,NatExpr.span,NatExpr.peak,NatExpr.eval,Nat.succ_mul]
    omega

def Mask (mem : ℕ → ℕ) (addr : Fin M → ℕ) (S : Finset (Fin M)) : Prop :=
  ∀ i, mem (addr i) = if i ∈ S then 1 else 0

def before (addr : Fin M → ℕ) (cut : ℕ) : NatExpr :=
  scan fun j => if j.val < cut then .load (addr j) else .const 0

lemma before_bounds {a : Fin M → ℕ} {S : Finset (Fin M)} {mem : ℕ → ℕ}
    (ha : ∀ i, a i < N) (hs : Mask mem a S) (cut : ℕ) :
    (before a cut).span ≤ N ∧ (before a cut).size ≤ 1 + M*2 ∧
      (before a cut).peak mem ≤ M := by
  unfold before
  simpa using scan_bounds (fun j => if j.val < cut then .load (a j) else .const 0)
    mem (N:=N) (K:=1) (H:=1) (by
      intro i
      have := ha i
      split <;> simp [NatExpr.span,NatExpr.size,NatExpr.peak,hs i]; split_ifs <;> omega)

lemma before_spec {a : Fin M → ℕ} {S : Finset (Fin M)} {mem : ℕ → ℕ}
    (hs : Mask mem a S) (cut : ℕ) :
    (before a cut).eval mem = (S.filter fun j => j.val < cut).card := by
  rw [before,scan_eval,Finset.card_filter]
  rw [← Finset.sum_filter_of_ne (s := Finset.univ) (p := fun i => i ∈ S)]
  · simp only [Finset.filter_mem_eq_inter,Finset.univ_inter]
    apply Finset.sum_congr rfl
    intro i hi
    split <;> simp_all [NatExpr.eval,hs i]
  · intro i _ h
    by_contra hn
    split at h <;> simp [NatExpr.eval,hs i,hn] at h

theorem before_all {a : Fin M → ℕ} {S : Finset (Fin M)} {mem : ℕ → ℕ}
    (hs : Mask mem a S) : (before a M).eval mem = S.card := by
  rw [before_spec hs,Finset.filter_true_of_mem (fun j _ => j.isLt)]

theorem before_rank {a : Fin M → ℕ} {S : Finset (Fin M)} {mem : ℕ → ℕ}
    (hs : Mask mem a S) (i : Fin M) (hi : i ∈ S) :
    (before a i.val).eval mem = (S.pauliActiveOrder ⟨i,hi⟩).val := by
  let e := S.pauliActiveOrder
  let k := e ⟨i,hi⟩
  have he : StrictMono (fun j => (e.symm j).val) := by
    intro j j' hj; exact S.pauliActiveOrder_strictMono j j' hj
  have hk : (e.symm k).val = i := by simp [k]
  rw [before_spec hs]
  change _ = k.val
  rw [← Fin.card_Iio k]
  symm
  refine Finset.card_bij (fun j _ => (e.symm j).val) ?_ ?_ ?_
  · intro j hj
    refine Finset.mem_filter.mpr ⟨(e.symm j).property, ?_⟩
    exact show (e.symm j).val < i from (he (Finset.mem_Iio.mp hj)).trans_eq hk
  · intro j _ j' _ h
    exact he.injective h
  · intro j hj
    obtain ⟨hj,hlt⟩ := Finset.mem_filter.mp hj
    refine ⟨e ⟨j,hj⟩,Finset.mem_Iio.mpr (he.lt_iff_lt.mp ?_),by simp⟩
    simpa [hk] using (show j < i from hlt)

/-- This table is padded to the public capacity. Only its compact prefix is
addressed for an active row. -/
def Compact (mem : ℕ → ℕ) (a : Fin M → ℕ) {l : ℕ} (out : Fin l → Bool) : Prop :=
  (∀ j, mem (a j) ≤ 1) ∧ ∀ j : Fin M, ∀ h : j.val < l, mem (a j) = (out ⟨j.val,h⟩).toNat

def selectBit (a : Fin M → ℕ) (idx : NatExpr) : NatExpr :=
  scan fun j => .mux (.eq idx (.const j.val)) (.load (a j)) (.const 0)

theorem selectBit_bound {a : Fin M → ℕ} {mem : ℕ → ℕ} (idx : NatExpr)
    (ha : ∀ i, a i < N) (hb : ∀ i, mem (a i) ≤ 1)
    (hs : idx.span ≤ N) (hp : idx.peak mem ≤ M) :
    (selectBit a idx).span ≤ N ∧ (selectBit a idx).size ≤ 1 + M*(idx.size+6) ∧
    (selectBit a idx).peak mem ≤ M*(M+1) := by
  apply scan_bounds _ _ (K:=idx.size+5) (H:=M+1)
  intro i
  have := ha i
  have h := hb i
  have hi := i.isLt
  by_cases hq : idx.eval mem = i.val <;>
    simp [NatExpr.span,NatExpr.size,NatExpr.peak,NatExpr.eval,hq] <;> omega

theorem selectBit_spec {a : Fin M → ℕ} {mem : ℕ → ℕ} {l : ℕ} {out : Fin l → Bool}
    {idx : NatExpr} (hc : Compact mem a out) (hl : l ≤ M)
    (j : Fin l) (hj : idx.eval mem = j.val) :
    (selectBit a idx).eval mem = (out j).toNat := by
  let k : Fin M := ⟨j.val, j.isLt.trans_le hl⟩
  rw [selectBit,scan_eval,Finset.sum_eq_single k]
  · simp only [NatExpr.eval,hj,show k.val = j.val from rfl,↓reduceIte,one_ne_zero,ne_eq,
      not_false_eq_true]
    exact hc.2 k j.isLt
  · intro i _ hn
    have hne : j.val ≠ i.val := fun h => hn (Fin.ext h.symm)
    simp [NatExpr.eval,hj,hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

def pass (active result : Fin M → ℕ) (i : Fin M) : NatExpr :=
  .mux (.load (active i)) (selectBit result (before active i.val)) (.const 0)

def miss (active result : Fin M → ℕ) (i : Fin M) : NatExpr :=
  .sub (.load (active i)) (pass active result i)

def passed {S : Finset (Fin M)} (out : Fin S.card → Bool) : Finset (Fin M) :=
  S.filter fun i => if hi : i ∈ S then out (S.pauliActiveOrder ⟨i,hi⟩) = true else false

theorem pass_spec {a b : Fin M → ℕ} {mem : ℕ → ℕ} {S : Finset (Fin M)}
    {out : Fin S.card → Bool} (ha : Mask mem a S) (hb : Compact mem b out) (i : Fin M) :
    (pass a b i).eval mem = (if i ∈ passed (S:=S) out then 1 else 0) ∧
    (miss a b i).eval mem = (if i ∈ S \ passed (S:=S) out then 1 else 0) := by
  by_cases hi : i ∈ S
  · have h := selectBit_spec hb (by simpa using Finset.card_le_univ S)
      (S.pauliActiveOrder ⟨i,hi⟩) (before_rank ha i hi)
    cases hq : out (S.pauliActiveOrder ⟨i,hi⟩) <;>
      simp only [miss,pass,NatExpr.eval,ha i,h,hq,passed,Finset.mem_sdiff,Finset.mem_filter,hi,
        dite_eq_left, ↓reduceIte] <;> simp
  · simp [miss,pass,NatExpr.eval,ha i,hi,passed]

def gateBudget (M : ℕ) := 1 + M*(1 + M*2 + 6) + 8

theorem pass_bounds {a b : Fin M → ℕ} {mem : ℕ → ℕ} {S : Finset (Fin M)}
    {out : Fin S.card → Bool} (ha : Mask mem a S) (hb : Compact mem b out)
    (hA : ∀ j, a j < N) (hB : ∀ j, b j < N) (i : Fin M) :
    (pass a b i).span ≤ N ∧ (miss a b i).span ≤ N ∧
    (pass a b i).size ≤ gateBudget M ∧ (miss a b i).size ≤ gateBudget M ∧
    (pass a b i).peak mem ≤ M*(M+1)+1 ∧ (miss a b i).peak mem ≤ M*(M+1)+1 := by
  obtain ⟨hs,hz,hp⟩ := before_bounds hA ha i.val
  obtain ⟨hs',hz',hp'⟩ := selectBit_bound _ hB hb.1 hs hp
  have hmul := Nat.mul_le_mul_left M (Nat.add_le_add_right hz 6)
  have hmem := ha i
  have haddr := hA i
  have hsel := NatExpr.eval_le_peak (selectBit b (before a i.val)) mem
  have hpass := (pass_spec ha hb i).1
  have hmiss := (pass_spec ha hb i).2
  have hem : mem (a i) ≤ 1 := by rw [hmem]; split <;> omega
  have hev : (miss a b i).eval mem ≤ 1 := by rw [hmiss]; split <;> omega
  have he : (pass a b i).eval mem ≤ 1 := by rw [hpass]; split <;> omega
  simp only [gateBudget,miss,pass,NatExpr.span,NatExpr.size,NatExpr.peak]
  unfold miss at hev
  unfold pass at hev he
  omega

end WUP.PauliTomography.UniformRetry
