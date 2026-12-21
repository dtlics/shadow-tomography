import WUP.GeneralTomography.CompiledSubroutines

/-!
# Coherent counting for the finite noisy-averages instrument

Count the accepting wires without observing them. The carry register is clean
after each controlled increment, so it can be reused for the entire batch.
-/

noncomputable section

namespace WUP.NoisyAverages

open Matrix WUP.Foundations WUP.BlockEncoding WUP.GeneralTomography

variable {N w d : ℕ}

/-- Number of accepting test outcomes on a computational basis vector. -/
def acceptCount (x : QubitVec N) : ℕ := ∑ i, (x i).val

lemma acceptCount_le (x : QubitVec N) : acceptCount x ≤ N := by
  calc
    _ ≤ ∑ _i : Fin N, 1 := Finset.sum_le_sum fun i _ => Nat.le_of_lt_succ (x i).isLt
    _ = N := by simp

def countIndex (x : QubitVec N) : Fin (N + 1) :=
  ⟨acceptCount x, Nat.lt_succ_of_le (acceptCount_le x)⟩

/-- Total decoder on all count-register states. Reachable counts never clip. -/
def decodeCount (N : ℕ) {w : ℕ} (x : QubitVec w) : Fin (N + 1) :=
  ⟨min N (qubitVecToNat x), Nat.lt_succ_of_le (min_le_left _ _)⟩

lemma decodeCount_exact (x : QubitVec N) (z : QubitVec w) (h : qubitVecToNat z = acceptCount x) :
    decodeCount N z = countIndex x := by
  apply Fin.ext
  change min N (qubitVecToNat z) = acceptCount x
  rw [h, min_eq_right (acceptCount_le x)]

/-- The flags may be any designated wires of the enlarged batch. -/
structure CountLayout (N w d : ℕ) where
  flag : Fin N → Fin d
  cnt : Fin w ↪ Fin d
  carry : Fin w ↪ Fin d
  fc : ∀ i r, flag i ≠ cnt r
  fs : ∀ i r, flag i ≠ carry r
  cs : ∀ r s, cnt r ≠ carry s

namespace CountLayout

def step (L : CountLayout N w d) (i : Fin N) :=
  incModWord w (L.flag i) L.cnt L.carry L.cnt.injective L.carry.injective
    (L.fc i) (L.fs i) L.cs

def tail (L : CountLayout (N+1) w d) : CountLayout N w d where
  flag i := L.flag i.succ
  cnt := L.cnt
  carry := L.carry
  fc i := L.fc i.succ
  fs i := L.fs i.succ
  cs := L.cs

def word (L : CountLayout N w d) : List (CliffordTGate d) :=
  (List.ofFn L.step).flatten

lemma word_succ (L : CountLayout (N+1) w d) : L.word = L.step 0 ++ L.tail.word := by
  rw [word, List.ofFn_succ, List.flatten_cons]
  rfl

lemma length_word (L : CountLayout N w d) : L.word.length ≤ N * (31*w) := by
  induction N with
  | zero => simp [word]
  | succ n ih =>
    rw [word_succ, List.length_append, Nat.succ_mul, Nat.add_comm (n * _)]
    exact Nat.add_le_add (incModWord_length_le _ _ _ _ _ _ _ _ _) (ih L.tail)

def clean (L : CountLayout N w d) (x : QubitVec d) : Prop :=
  (∀ r, x (L.cnt r) = 0) ∧ (∀ r, x (L.carry r) = 0)

/-- Exact permutation semantics, with no wraparound and no change on any
wire other than the count register. In particular the carry bits are clean. -/
theorem eval_word (L : CountLayout N w d) (hw : N < 2 ^ w) :
    ∃ π : QubitVec d ≃ QubitVec d, evalCliffordTWord L.word = permMat π ∧
      ∀ x, L.clean x →
        (∀ u, u ∉ Set.range L.cnt → π x u = x u) ∧
        qubitVecToNat (π x ∘ L.cnt) = acceptCount (x ∘ L.flag) := by
  induction N with
  | zero =>
    refine ⟨Equiv.refl _, by simp [word, evalCliffordTWord, permMat_one], ?_⟩
    intro x hx
    refine ⟨fun _ _ => rfl, ?_⟩
    have hz : (Equiv.refl (QubitVec d) x ∘ L.cnt) = 0 := funext hx.1
    rw [hz, show acceptCount (x ∘ L.flag) = 0 by simp [acceptCount]]
    exact congrArg Fin.val (qubitVecEquivFin_zero _)
  | succ n ih =>
    obtain ⟨π, hπ, hp⟩ := ih L.tail (by omega)
    obtain ⟨σ, hσ, hs⟩ := evalCliffordTWord_incMod w (L.flag 0) L.cnt L.carry
      L.cnt.injective L.carry.injective (L.fc 0) (L.fs 0) L.cs
    refine ⟨π.trans σ, ?_, ?_⟩
    · rw [word_succ, evalCliffordTWord_append, step, hσ, hπ, permMat_mul]
    intro x hx
    obtain ⟨hfix, hadd⟩ := hp x hx
    have hz : ∀ r, π x (L.carry r) = 0 := fun r =>
      (hfix _ (by rintro ⟨s, h⟩; exact L.cs s r h)).trans (hx.2 r)
    obtain ⟨hfix', hadd'⟩ := hs (π x) hz
    refine ⟨fun u hu => (hfix' u hu).trans (hfix u hu), ?_⟩
    have hf : π x (L.flag 0) = x (L.flag 0) :=
      hfix _ (by rintro ⟨s, h⟩; exact L.fc 0 s h.symm)
    change qubitVecToNat (π x ∘ L.cnt) = acceptCount (x ∘ L.tail.flag) at hadd
    change qubitVecToNat (σ (π x) ∘ L.cnt) =
      (qubitVecToNat (π x ∘ L.cnt) + (π x (L.flag 0)).val) % 2 ^ w at hadd'
    have hsplit : acceptCount (x ∘ L.flag) = acceptCount (x ∘ L.tail.flag) +
        (x (L.flag 0)).val := by
      unfold acceptCount
      rw [Fin.sum_univ_succ, Nat.add_comm]
      rfl
    rw [hadd, hf, ← hsplit, Nat.mod_eq_of_lt ((acceptCount_le _).trans_lt hw)] at hadd'
    exact hadd'

/-- Compute, apply the supplied circuit, uncompute. Word products act
right to left. -/
def surround (L : CountLayout N w d) (body : List (CliffordTGate d)) :=
  adjointCliffordTWord L.word ++ body ++ L.word

theorem surround_length (L : CountLayout N w d) (body : List (CliffordTGate d)) :
    (L.surround body).length ≤ body.length + 62*N*w := by
  rw [surround, List.length_append, List.length_append, adjointCliffordTWord_length]
  have h := L.length_word
  rw [show 62*N*w = N*(31*w) + N*(31*w) by ring]
  omega

lemma surround_apply (L : CountLayout N w d) (body : List (CliffordTGate d))
    (π : QubitVec d ≃ QubitVec d) (hπ : evalCliffordTWord L.word = permMat π)
    (x y : QubitVec d) :
    evalCliffordTWord (L.surround body) x y = evalCliffordTWord body (π x) (π y) := by
  rw [surround, evalCliffordTWord_append, evalCliffordTWord_append,
    evalCliffordTWord_adjoint, hπ, permMat_conj_apply]

end CountLayout

section Packed

open scoped Matrix.Norms.L2Operator
variable {p : ℕ}

private def firstWires (a b : ℕ) : Fin a ↪ Fin (a+b) :=
  ⟨Fin.castAdd b, by intro i j h; have hv := congrArg Fin.val h; exact Fin.ext hv⟩

/-- Registers are count, pointer, carries, and the enlarged data batch. -/
def packedCount (w p : ℕ) (f : Fin N → Fin d) :
    CountLayout N w ((w+p)+(w+d)) where
  flag i := Fin.natAdd (w+p) (Fin.natAdd w (f i))
  cnt := ⟨fun i => Fin.castAdd (w+d) (Fin.castAdd p i),
    by intro i j h; have hv := congrArg Fin.val h; exact Fin.ext hv⟩
  carry := ⟨fun i => Fin.natAdd (w+p) (Fin.castAdd d i), by
    intro i j h
    have hh := congrArg Fin.val h
    simp at hh
    exact Fin.ext hh⟩
  fc := by
    intro i r h
    have hv := congrArg Fin.val h
    change (w+p) + (w+(f i).val) = r.val at hv
    omega
  fs := by
    intro i r h
    have hv := congrArg Fin.val h
    change (w+p) + (w+(f i).val) = (w+p) + r.val at hv
    omega
  cs := by
    intro i r h
    have hv := congrArg Fin.val h
    change i.val = (w+p) + r.val at hv
    omega

private lemma packed_cnt (f : Fin N → Fin d) (r : Fin w) :
    (packedCount w p f).cnt r = Fin.castAdd (w+d) (Fin.castAdd p r) := rfl

private lemma packed_carry (f : Fin N → Fin d) (r : Fin w) :
    (packedCount w p f).carry r = Fin.natAdd (w+p) (Fin.castAdd d r) := rfl

private lemma first_apply (a b : ℕ) (r : Fin a) :
    firstWires a b r = Fin.castAdd b r := rfl

def packed (c : QubitVec w) (v : QubitVec p) (x : QubitVec d) :
    QubitVec ((w+p)+(w+d)) :=
  Fin.append (Fin.append c v) (Fin.append (0 : QubitVec w) x)

theorem packedCount_eval (f : Fin N → Fin d) (hw : N < 2 ^ w) :
    ∃ π : QubitVec ((w+p)+(w+d)) ≃ QubitVec ((w+p)+(w+d)),
      evalCliffordTWord (packedCount w p f).word = permMat π ∧
      ∀ (v : QubitVec p) (x : QubitVec d),
        π (packed (0 : QubitVec w) v x) =
          packed (natToQubitVec w (acceptCount (x ∘ f))) v x := by
  obtain ⟨π, hπ, hp⟩ := (packedCount w p f).eval_word hw
  refine ⟨π, hπ, ?_⟩
  intro v x
  let z := packed (0 : QubitVec w) v x
  have hc : (packedCount w p f).clean z := by
    constructor <;> intro r <;> simp [z, packed_cnt, packed_carry, packed, Fin.append]
  obtain ⟨hfix, hadd⟩ := hp z hc
  have hflags : z ∘ (packedCount w p f).flag = x ∘ f := by
    funext i
    simp [z, packedCount, packed, Fin.append]
  rw [hflags] at hadd
  have hcnt := congrArg (natToQubitVec w) hadd
  rw [natToQubitVec_qubitVecToNat] at hcnt
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · simpa [z, packed_cnt, packed, Fin.append] using congrFun hcnt k
    · have hn : Fin.castAdd (w+d) (Fin.natAdd w k) ∉ Set.range (packedCount w p f).cnt := by
        rintro ⟨r, hr⟩
        have hv := congrArg Fin.val hr
        change r.val = w + k.val at hv
        omega
      simpa [z, packed, Fin.append] using hfix _ hn
  · have hn : Fin.natAdd (w+p) j ∉ Set.range (packedCount w p f).cnt := by
      rintro ⟨r, hr⟩
      have hv := congrArg Fin.val hr
      change r.val = (w+p) + j.val at hv
      omega
    simpa [z, packed, Fin.append] using hfix _ hn

private lemma packed_lift (A : Matrix (QubitVec (w+p)) (QubitVec (w+p)) ℂ)
    (c c' : QubitVec w) (u v : QubitVec p) (x y : QubitVec d) :
    liftSubsetMat (firstWires (w+p) (w+d)) A (packed c u x) (packed c' v y) =
      if x = y then A (Fin.append c u) (Fin.append c' v) else 0 := by
  have he : (∀ i, i ∉ Set.range (firstWires (w+p) (w+d)) →
      packed c u x i = packed c' v y i) ↔ x = y := by
    constructor
    · intro h
      funext j
      have hn : Fin.natAdd (w+p) (Fin.natAdd w j) ∉ Set.range (firstWires (w+p) (w+d)) := by
        rintro ⟨r, hr⟩
        have hv := congrArg Fin.val hr
        change r.val = (w+p) + (w+j.val) at hv
        omega
      simpa [packed, Fin.append] using h _ hn
    · rintro rfl i
      refine Fin.addCases (fun j h => ?_) (fun j _ => ?_) i
      · exact (h ⟨j, rfl⟩).elim
      · simp [packed, Fin.append]
  simp only [liftSubsetMat, he]
  simp [packed, first_apply, Fin.append]

/-- Ideal pointer operation extended to the enlarged batch, including the
exact count and its inverse. -/
def attach (f : Fin N → Fin d) (w p : ℕ)
    (A : Matrix (QubitVec (w+p)) (QubitVec (w+p)) ℂ) :=
  let C := evalCliffordTWord (packedCount w p f).word
  Cᴴ * liftSubsetMat (firstWires (w+p) (w+d)) A * C

lemma attach_unitary (f : Fin N → Fin d)
    {A : Matrix (QubitVec (w+p)) (QubitVec (w+p)) ℂ}
    (hA : A ∈ Matrix.unitaryGroup (QubitVec (w+p)) ℂ) :
    attach f w p A ∈ Matrix.unitaryGroup (QubitVec ((w+p)+(w+d))) ℂ := by
  have hc := evalCliffordTWord_mem_unitary (packedCount w p f).word
  have hc' := evalCliffordTWord_mem_unitary (adjointCliffordTWord (packedCount w p f).word)
  rw [evalCliffordTWord_adjoint] at hc'
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _ hc'
    (liftSubsetMat_mem_unitary (firstWires (w+p) (w+d)) hA)) hc

def attachWord (f : Fin N → Fin d) (w p : ℕ) (body : List (CliffordTGate (w+p))) :=
  (packedCount w p f).surround (embedCliffordTWord (firstWires (w+p) (w+d)) body)

lemma attachWord_length (f : Fin N → Fin d) (w p : ℕ) (body : List (CliffordTGate (w+p))) :
    (attachWord f w p body).length ≤ body.length + 62*N*w := by
  simpa only [attachWord, embedCliffordTWord_length] using
    (packedCount w p f).surround_length (embedCliffordTWord (firstWires (w+p) (w+d)) body)

/-- Exact count/uncompute does not increase the preparation error. -/
theorem attachWord_error (f : Fin N → Fin d) (hw : N < 2 ^ w)
    (body : List (CliffordTGate (w+p))) (φ : ℝ)
    (A : Matrix (QubitVec (w+p)) (QubitVec (w+p)) ℂ) :
    ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord (attachWord f w p body) -
      attach f w p A‖ ≤ ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord body - A‖ := by
  obtain ⟨π, hπ, _⟩ := (packedCount w p f).eval_word hw
  simp only [attach, hπ]
  refine (permMat_conj_phase_sub_le π (packedCount w p f).word
    (embedCliffordTWord (firstWires (w+p) (w+d)) body) φ hπ
    (liftSubsetMat (firstWires (w+p) (w+d)) A)).trans ?_
  rw [evalCliffordTWord_embed, liftSubsetMat_smul, liftSubsetMat_sub]
  exact liftSubsetMat_l2_opNorm_le _ _

/-- Matrix element on the clean workspace. The enlarged data register is
preserved and the prepared amplitude is indexed by its accepting count. -/
theorem attach_clean (f : Fin N → Fin d) (hw : N < 2 ^ w)
    (A : Matrix (QubitVec (w+p)) (QubitVec (w+p)) ℂ)
    (blank out : QubitVec p) (a : Fin (N+1) → ℂ)
    (ha : ∀ k : QubitVec w, A (Fin.append k out) (Fin.append k blank) = a (decodeCount N k))
    (x y : QubitVec d) :
    attach f w p A (packed (0 : QubitVec w) out x) (packed (0 : QubitVec w) blank y) =
      if x = y then a (countIndex (x ∘ f)) else 0 := by
  obtain ⟨π, hπ, hp⟩ := packedCount_eval (p := p) f hw
  simp only [attach, hπ, permMat_conj_apply, hp, packed_lift]
  split
  next h =>
    subst y
    rw [ha, decodeCount_exact (x ∘ f)]
    rw [qubitVecToNat_natToQubitVec, Nat.mod_eq_of_lt ((acceptCount_le _).trans_lt hw)]
  next => rfl

/-- The entire ideal output column is supported on the original data and
zeroed scratch registers. This also excludes leakage invisible to the clean
block. Only the count-preserving property on the blank input is needed. -/
theorem attach_support (f : Fin N → Fin d) (hw : N < 2 ^ w)
    (A : Matrix (QubitVec (w+p)) (QubitVec (w+p)) ℂ) (blank : QubitVec p)
    (ha : ∀ (k l : QubitVec w) (u : QubitVec p), k ≠ l →
      A (Fin.append k u) (Fin.append l blank) = 0)
    (x : QubitVec d) (y : QubitVec ((w+p)+(w+d)))
    (hy : attach f w p A y (packed (0 : QubitVec w) blank x) ≠ 0) :
    ∃ u : QubitVec p, y = packed (0 : QubitVec w) u x := by
  obtain ⟨π, hπ, hp⟩ := packedCount_eval (p := p) f hw
  simp only [attach, hπ, permMat_conj_apply, hp, liftSubsetMat] at hy
  split at hy
  next h =>
    let k : QubitVec w := fun j => π y (Fin.castAdd (w+d) (Fin.castAdd p j))
    let u : QubitVec p := fun j => π y (Fin.castAdd (w+d) (Fin.natAdd w j))
    have he : π y = packed k u x := by
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · refine Fin.addCases (fun l => ?_) (fun l => ?_) j <;> simp [k, u, packed, Fin.append]
      · have hn : Fin.natAdd (w+p) j ∉ Set.range (firstWires (w+p) (w+d)) := by
          rintro ⟨r, hr⟩
          have hv := congrArg Fin.val hr
          change r.val = (w+p) + j.val at hv
          omega
        simpa [packed, Fin.append] using h _ hn
    have hk : k = natToQubitVec w (acceptCount (x ∘ f)) := by
      by_contra hne
      apply hy
      rw [he]
      simpa [first_apply, packed, Fin.append] using ha _ _ u hne
    refine ⟨u, π.injective ?_⟩
    rw [he, hk, hp]
  next => exact (hy rfl).elim

end Packed

section Projectors

variable {D : Type} [Fintype D] [DecidableEq D]

/-- Spectral projector in the basis in which the enlarged tests have run. -/
def countDiag (flags : D → QubitVec N) (k : Fin (N+1)) : Matrix D D ℂ :=
  diagonal fun x => if countIndex (flags x) = k then 1 else 0

/-- The common test unitary pulls the count resolution back to the original batch. -/
def countProjector (flags : D → QubitVec N) (U : Matrix D D ℂ) (k : Fin (N+1)) :=
  Uᴴ * countDiag flags k * U

lemma countDiag_mul (flags : D → QubitVec N) (i j : Fin (N+1)) :
    (countDiag flags i)ᴴ * countDiag flags j =
      if i = j then countDiag flags i else 0 := by
  unfold countDiag
  rw [diagonal_conjTranspose, diagonal_mul_diagonal]
  ext x y
  by_cases h : i = j
  · subst j
    by_cases hxi : countIndex (flags x) = i <;> simp [diagonal_apply, hxi]
  · by_cases hxi : countIndex (flags x) = i <;> simp [diagonal_apply, hxi, h]

omit [Fintype D] in
lemma sum_countDiag (flags : D → QubitVec N) :
    ∑ k, countDiag flags k = 1 := by
  ext x y
  by_cases h : x = y
  · subst y
    simp [Matrix.sum_apply, countDiag]
  · simp [Matrix.sum_apply, countDiag, h]

theorem countProjector_resolution (flags : D → QubitVec N)
    (U : Matrix D D ℂ) (hU : U ∈ Matrix.unitaryGroup D ℂ) :
    (∀ i j, i ≠ j → (countProjector flags U i)ᴴ * countProjector flags U j = 0) ∧
      ∑ i, (countProjector flags U i)ᴴ * countProjector flags U i = 1 := by
  have hu : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hv : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hm (i j : Fin (N+1)) :
      (countProjector flags U i)ᴴ * countProjector flags U j =
        Uᴴ * ((countDiag flags i)ᴴ * countDiag flags j) * U := by
    simp only [countProjector, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uᴴ, hu, Matrix.one_mul]
  constructor
  · intro i j hij
    rw [hm, countDiag_mul, ite_eq_right hij, Matrix.mul_zero, Matrix.zero_mul]
  · simp only [hm, countDiag_mul, ↓reduceIte]
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, sum_countDiag, Matrix.mul_one, hv]

/-- Conditional amplitude after running the tests, attaching the pointer and
undoing the tests, as the linear combination used by the finite instrument. -/
theorem countProjector_amplitude (flags : D → QubitVec N) (U : Matrix D D ℂ)
    (a : Fin (N+1) → ℂ) :
    Uᴴ * diagonal (fun x => a (countIndex (flags x))) * U =
      ∑ k, a k • countProjector flags U k := by
  have hd : diagonal (fun x => a (countIndex (flags x))) =
      ∑ k, a k • countDiag flags k := by
    ext x y
    by_cases h : x = y
    · subst y
      simp [Matrix.sum_apply, countDiag, mul_ite]
    · simp [Matrix.sum_apply, countDiag, h]
  rw [hd, Matrix.mul_sum, Matrix.sum_mul]
  simp only [Matrix.mul_smul, Matrix.smul_mul, countProjector]


/-- Conditioning on one pointer output and undoing the test unitary gives
exactly the Kraus operator of the finite count instrument. -/
theorem attach_kraus {p : ℕ} (f : Fin N → Fin d) (hw : N < 2 ^ w)
    (A : Matrix (QubitVec (w+p)) (QubitVec (w+p)) ℂ)
    (blank out : QubitVec p) (a : Fin (N+1) → ℂ)
    (ha : ∀ k : QubitVec w, A (Fin.append k out) (Fin.append k blank) = a (decodeCount N k))
    (T : Matrix (QubitVec d) (QubitVec d) ℂ) :
    Tᴴ * Matrix.of (fun x y =>
      attach f w p A (packed (0 : QubitVec w) out x) (packed (0 : QubitVec w) blank y)) * T =
      ∑ k, a k • countProjector (fun x => x ∘ f) T k := by
  rw [← countProjector_amplitude]
  have he : Matrix.of (fun x y =>
        attach f w p A (packed (0 : QubitVec w) out x) (packed (0 : QubitVec w) blank y)) =
      diagonal (fun x => a (countIndex (x ∘ f))) := by
    ext x y
    rw [Matrix.of_apply, attach_clean f hw A blank out a ha, diagonal_apply]
  rw [he]

end Projectors

end WUP.NoisyAverages
