import WUP.Paper.PointerTest
import WUP.Paper.PointerAdaptive

/-!
# Gate words for the complete noisy-averages query

Keep the enlarged data throughout. Only the pointer workspace is reset.
The block identity holds even for outputs outside the ideal support.
-/
noncomputable section
namespace WUP.NoisyAverages
open WUP.Foundations WUP.GeneralTomography Matrix

variable {N r d b : ℕ}

private def suffix (b d : ℕ) : Fin d ↪ Fin (b+d) :=
  ⟨Fin.natAdd b, by
    intro i j h
    have e := congrArg Fin.val h
    simp at e
    exact Fin.ext e⟩

private def frontWires (b d : ℕ) : Fin b ↪ Fin (b+d) :=
  ⟨Fin.castAdd d, by intro i j h; have hv := congrArg Fin.val h; exact Fin.ext hv⟩

private theorem suffix_eval (u : List (CliffordTGate d)) (a c : QubitVec b) (x y : QubitVec d) :
    evalCliffordTWord (embedCliffordTWord (suffix b d) u)
      (Fin.append a x) (Fin.append c y) = if a = c then evalCliffordTWord u x y else 0 := by
  have he : (∀ i, i ∉ Set.range (suffix b d) → Fin.append a x i = Fin.append c y i) ↔ a = c := by
    constructor
    · intro h
      funext j
      have hn : Fin.castAdd d j ∉ Set.range (suffix b d) := by
        rintro ⟨k,hk⟩
        have hv := congrArg Fin.val hk
        change b + k.val = j.val at hv
        omega
      simpa [Fin.append] using h _ hn
    · rintro rfl i
      refine Fin.addCases (fun j _ => ?_) (fun j h => ?_) i
      · simp [Fin.append]
      · exact (h ⟨j,rfl⟩).elim
  rw [evalCliffordTWord_embed]
  simp only [liftSubsetMat, he]
  simp [show ∀ i, suffix b d i = Fin.natAdd b i from fun i => rfl, Fin.append]

private theorem frontWires_eval (u : List (CliffordTGate b)) (a c : QubitVec b) (x y : QubitVec d) :
    evalCliffordTWord (embedCliffordTWord (frontWires b d) u)
      (Fin.append a x) (Fin.append c y) = if x = y then evalCliffordTWord u a c else 0 := by
  have he : (∀ i, i ∉ Set.range (frontWires b d) → Fin.append a x i = Fin.append c y i) ↔ x = y := by
    constructor
    · intro h
      funext j
      have hn : Fin.natAdd b j ∉ Set.range (frontWires b d) := by
        rintro ⟨k,hk⟩
        have hv := congrArg Fin.val hk
        change k.val = b + j.val at hv
        omega
      simpa [Fin.append] using h _ hn
    · rintro rfl i
      refine Fin.addCases (fun j h => ?_) (fun j _ => ?_) i
      · exact (h ⟨j,rfl⟩).elim
      · simp [Fin.append]
  rw [evalCliffordTWord_embed]
  simp only [liftSubsetMat, he]
  simp [show ∀ i, frontWires b d i = Fin.castAdd d i from fun i => rfl, Fin.append]

def dataWord (N r : ℕ) (u : List (CliffordTGate d)) :=
  embedCliffordTWord (suffix (pointerBits N r) _)
    (embedCliffordTWord (suffix (prepWidth N) d) u)

theorem dataWord_embed (N r : ℕ) (u : List (CliffordTGate d)) (a : ReadAux N r) :
    evalCliffordTWord (dataWord N r u) * readEmbed N r d a =
      readEmbed N r d a * evalCliffordTWord u := by
  ext z y
  obtain ⟨⟨c,x⟩,rfl⟩ := (readLayout N r d).surjective z
  simp only [Matrix.mul_apply, readEmbed, Matrix.of_apply, (readLayout N r d).injective.eq_iff,
    Prod.mk.injEq]
  by_cases h : c = a
  · subst c
    simp [dataWord, readLayout, joinRegisters, suffix_eval]
  · have hz : c.1 ≠ a.1 ∨ c.2 ≠ a.2 := by
      by_contra! he
      exact h (Prod.ext he.1 he.2)
    simp [h]
    change evalCliffordTWord (dataWord N r u)
      (Fin.append (layout (prepWidth N) (binEncoding (N+2*r)) c.1) (Fin.append c.2 x))
      (Fin.append (layout (prepWidth N) (binEncoding (N+2*r)) a.1) (Fin.append a.2 y)) = 0
    rcases hz with hz | hz <;>
      simp [dataWord, suffix_eval, (layout (prepWidth N) (binEncoding (N+2*r))).injective.eq_iff, hz]

def queryWord (f : Fin N → Fin d) (r p : ℕ) (u : List (CliffordTGate d)) :=
  adjointCliffordTWord (dataWord N r u) ++ pointerWord f r p ++ dataWord N r u

theorem queryWord_read (f : Fin N → Fin d) (r p : ℕ) (u : List (CliffordTGate d))
    (a : ReadAux N r) :
    (readEmbed N r d a)ᴴ * evalCliffordTWord (queryWord f r p u) *
      readEmbed N r d (readInit N r) =
    readK N r (evalCliffordTWord u) a * evalCliffordTWord (pointerWord f r p) *
      readV N r (evalCliffordTWord u) := by
  have he := congrArg Matrix.conjTranspose (dataWord_embed N r u a)
  simp only [Matrix.conjTranspose_mul] at he
  rw [queryWord, evalCliffordTWord_append, evalCliffordTWord_append, evalCliffordTWord_adjoint,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, he, Matrix.mul_assoc, dataWord_embed]
  rfl

theorem queryWord_length (f : Fin N → Fin d) (r p : ℕ) (u : List (CliffordTGate d)) :
    (queryWord f r p u).length = (pointerWord f r p).length + 2*u.length := by
  simp only [queryWord, List.length_append, adjointCliffordTWord_length, dataWord,
    embedCliffordTWord_length]
  omega


/-- Copy zero occupies the final d wires. -/
def batchWord (u : List (CliffordTGate d)) : (n : ℕ) → List (CliffordTGate (d*n))
  | 0 => []
  | n+1 => embedCliffordTWord (frontWires (d*n) d) (batchWord u n) ++
      embedCliffordTWord (suffix (d*n) d) u

theorem batchWord_length (u : List (CliffordTGate d)) (n : ℕ) :
    (batchWord u n).length = n*u.length := by
  induction n with
  | zero => simp [batchWord]
  | succ n ih => rw [batchWord, List.length_append, embedCliffordTWord_length,
      embedCliffordTWord_length, ih, Nat.succ_mul]

def batchWire (d : ℕ) : (n : ℕ) → Fin n → Fin d → Fin (d*n)
  | 0, i => Fin.elim0 i
  | n+1, i => Fin.cases (Fin.natAdd (d*n)) (fun j k => Fin.castAdd d (batchWire d n j k)) i

private theorem parallel_eval (u : List (CliffordTGate b)) (t : List (CliffordTGate d))
    (a c : QubitVec b) (v w : QubitVec d) :
    evalCliffordTWord (embedCliffordTWord (frontWires b d) u ++
      embedCliffordTWord (suffix b d) t) (joinRegisters b d (a,v)) (joinRegisters b d (c,w)) =
    evalCliffordTWord t v w * evalCliffordTWord u a c := by
  rw [evalCliffordTWord_append, Matrix.mul_apply,
    ← Equiv.sum_comp (joinRegisters b d), Fintype.sum_prod_type]
  simp only [joinRegisters, Equiv.coe_fn_mk, frontWires_eval, suffix_eval]
  simp [mul_comm]

theorem batchWord_eval (u : List (CliffordTGate d)) (n : ℕ) (x y : QubitVec (d*n)) :
    evalCliffordTWord (batchWord u n) x y =
      ∏ i : Fin n, evalCliffordTWord u (x ∘ batchWire d n i) (y ∘ batchWire d n i) := by
  induction n with
  | zero =>
    have h : x = y := by funext i; exact Fin.elim0 i
    simp [batchWord, evalCliffordTWord, h]
  | succ n ih =>
    obtain ⟨⟨a,v⟩,rfl⟩ := (joinRegisters (d*n) d).surjective x
    obtain ⟨⟨c,w⟩,rfl⟩ := (joinRegisters (d*n) d).surjective y
    rw [batchWord, parallel_eval, Fin.prod_univ_succ, ih]
    simp [joinRegisters, batchWire, Function.comp_def, Fin.append]

theorem batchQuery_length (u : List (CliffordTGate d)) (flag : Fin d)
    (N : ℕ) (hr : 0 < r) (p : ℕ) (hp : 1 ≤ p) :
    (queryWord (fun i => batchWire d N i flag) r p (batchWord u N)).length ≤
    finiteSynthSteps (pointerBits N r) p (pointerInput N r p) +
      62*N*prepWidth N + 2*(N*u.length) := by
  rw [queryWord_length, batchWord_length]
  exact Nat.add_le_add_right (pointer_compile _ hr p hp).1 _


section Adaptive
variable {Y : Type} [Fintype Y] (f : Fin N → Fin d) (hr : 0 < r)
    (p : ℕ) (u : List ℤ → List (CliffordTGate d)) (leaf : List ℤ → POVM Y (QubitVec d))

def queryBlock (h : List ℤ) (a : ReadAux N r) :=
  (readEmbed N r d a)ᴴ * evalCliffordTWord (queryWord f r p (u h)) *
    readEmbed N r d (readInit N r)

def queryEffect (h : List ℤ) (y : Y) : ℕ → Matrix (QubitVec d) (QubitVec d) ℂ
  | 0 => ((leaf h).mats y).mat
  | m+1 => ∑ a : ReadAux N r, (queryBlock f p u h a)ᴴ *
      queryEffect (h ++ [((readBin N hr a).val : ℤ) - r]) y m * queryBlock f p u h a

private theorem effectStep {D S A : Type} [Fintype D] [DecidableEq D] [Fintype S]
    [DecidableEq S] [Fintype A] (V : Matrix S D ℂ) (hV : Vᴴ * V = 1)
    (U : Matrix S S ℂ) (hU : U ∈ Matrix.unitaryGroup S ℂ)
    (K : A → Matrix D S ℂ) (hK : ∑ a, (K a)ᴴ * K a = 1)
    (M : A → POVM Y D) (y : Y) :
    ((isoPullbackPOVM V hV (directUnitaryPOVM U hU (readPOVM K hK M))).mats y).mat =
      ∑ a, (K a * U * V)ᴴ * ((M a).mats y).mat * (K a * U * V) := by
  change Vᴴ * (Uᴴ * (∑ a, (K a)ᴴ * ((M a).mats y).mat * K a) * U) * V = _
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Exact effect of any adaptive continuation in the compiled protocol,
using only complete gate words between workspace preparation and readout. -/
theorem queryEffect_eq (h : List ℤ) (y : Y) (m : ℕ) :
    queryEffect f hr p u leaf h y m =
    ((adaptivePOVM (fun t => readV N r (evalCliffordTWord (u t)))
      (fun t => readV_iso N r _ (evalCliffordTWord_mem_unitary (u t)))
      (fun t => readK N r (evalCliffordTWord (u t)))
      (fun t => readK_complete N r _ (evalCliffordTWord_mem_unitary (u t)))
      ((fun i : Fin (N+2*r) => (i.val : ℤ) - r) ∘ readBin N hr)
      (evalCliffordTWord (pointerWord f r p)) (evalCliffordTWord_mem_unitary _)
      leaf h m).mats y).mat := by
  induction m generalizing h with
  | zero => rfl
  | succ m ih =>
    rw [queryEffect, adaptivePOVM]
    rw [effectStep]
    simp only [queryBlock, queryWord_read, ih, Function.comp_apply]

end Adaptive


open scoped Matrix.Norms.L2Operator

section TestError
variable {D S Y A : Type} [Fintype D] [DecidableEq D] [Fintype S] [DecidableEq S]
    [Fintype A] [Fintype Y]

private theorem adjMem (T : Matrix D D ℂ) (ht : T ∈ Matrix.unitaryGroup D ℂ) :
    Tᴴ ∈ Matrix.unitaryGroup D ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_conjTranspose]
  exact Matrix.mem_unitaryGroup_iff'.mp ht

private theorem splitTest (V : Matrix S D ℂ) (hv : Vᴴ * V = 1)
    (U : Matrix S S ℂ) (hu : U ∈ Matrix.unitaryGroup S ℂ)
    (K : A → Matrix D S ℂ) (hk : ∑ a, (K a)ᴴ * K a = 1)
    (T : Matrix D D ℂ) (ht : T ∈ Matrix.unitaryGroup D ℂ)
    (hv' : (V*T)ᴴ * (V*T) = 1) (hk' : ∑ a, (Tᴴ * K a)ᴴ * (Tᴴ * K a) = 1)
    (M : A → POVM Y D) :
    isoPullbackPOVM (V*T) hv' (directUnitaryPOVM U hu
      (readPOVM (fun a => Tᴴ * K a) hk' M)) =
    directUnitaryPOVM T ht (isoPullbackPOVM V hv (directUnitaryPOVM U hu
      (readPOVM K hk (fun a => directUnitaryPOVM Tᴴ (adjMem T ht) (M a))))) := by
  have extP (P Q : POVM Y D) (he : ∀ y, (P.mats y).mat = (Q.mats y).mat) : P = Q := by
    have hm : P.mats = Q.mats := funext fun y => Subtype.ext (he y)
    cases P
    cases Q
    congr
  apply extP
  intro y
  rw [effectStep]
  change _ = Tᴴ * ((isoPullbackPOVM V hv (directUnitaryPOVM U hu
    (readPOVM K hk (fun a => directUnitaryPOVM Tᴴ (adjMem T ht) (M a))))).mats y).mat * T
  rw [effectStep, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  change _ = Tᴴ * ((K a * U * V)ᴴ * (Tᴴᴴ * ((M a).mats y).mat * Tᴴ) * (K a * U * V)) * T
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

private theorem directTV (T W : Matrix D D ℂ)
    (ht : T ∈ Matrix.unitaryGroup D ℂ) (hw : W ∈ Matrix.unitaryGroup D ℂ)
    (φ δ ε : ℝ) (he : ‖Complex.exp (Complex.I * (φ : ℂ)) • T - W‖ ≤ δ)
    (M L : POVM Y D) (h : ∀ ρ, tvDist (M.measure ρ) (L.measure ρ) ≤ ε) (ρ : MState D) :
    tvDist ((directUnitaryPOVM T ht M).measure ρ) ((directUnitaryPOVM W hw L).measure ρ)
      ≤ δ + ε :=
  (tvDist_triangle _ ((directUnitaryPOVM W hw M).measure ρ) _).trans
    (add_le_add ((directUnitaryPOVM_tvDist_le_opNorm_phase _ _ ht hw M φ ρ).trans he)
      (isoTV W (Matrix.mem_unitaryGroup_iff'.mp hw) M L h ρ))

private theorem adaptiveTestTV (V : Matrix S D ℂ) (hv : Vᴴ * V = 1)
    (U : Matrix S S ℂ) (hu : U ∈ Matrix.unitaryGroup S ℂ)
    (K : A → Matrix D S ℂ) (hk : ∑ a, (K a)ᴴ * K a = 1)
    (T W : List ℤ → Matrix D D ℂ)
    (ht : ∀ h, T h ∈ Matrix.unitaryGroup D ℂ) (hw : ∀ h, W h ∈ Matrix.unitaryGroup D ℂ)
    (v₁ : ∀ h, (V*T h)ᴴ * (V*T h) = 1) (k₁ : ∀ h, ∑ a, ((T h)ᴴ * K a)ᴴ * ((T h)ᴴ * K a) = 1)
    (v₂ : ∀ h, (V*W h)ᴴ * (V*W h) = 1) (k₂ : ∀ h, ∑ a, ((W h)ᴴ * K a)ᴴ * ((W h)ᴴ * K a) = 1)
    (δ : ℝ) (he : ∀ h, ∃ φ : ℝ, ‖Complex.exp (Complex.I * (φ : ℂ)) • T h - W h‖ ≤ δ)
    (label : A → ℤ) (leaf : List ℤ → POVM Y D) (hist : List ℤ) (m : ℕ) (ρ : MState D) :
    tvDist ((adaptivePOVM (fun h => V*T h) v₁ (fun h a => (T h)ᴴ * K a) k₁ label U hu leaf hist m).measure ρ)
      ((adaptivePOVM (fun h => V*W h) v₂ (fun h a => (W h)ᴴ * K a) k₂ label U hu leaf hist m).measure ρ)
      ≤ 2*m*δ := by
  induction m generalizing hist ρ with
  | zero => simp [adaptivePOVM, tvDist]
  | succ m ih =>
    obtain ⟨φ,hφ⟩ := he hist
    have ha : ‖Complex.exp (Complex.I * ((-φ : ℝ) : ℂ)) • (T hist)ᴴ - (W hist)ᴴ‖ ≤ δ := by
      rw [← Matrix.l2_opNorm_conjTranspose] at hφ
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Complex.star_def,
        ← Complex.exp_conj] at hφ
      simpa using hφ
    rw [adaptivePOVM, adaptivePOVM, splitTest V hv U hu K hk _ (ht hist),
      splitTest V hv U hu K hk _ (hw hist), Nat.cast_succ,
      show 2*((m:ℝ)+1)*δ = δ + (δ + 2*m*δ) by ring]
    refine directTV _ _ _ _ φ _ _ hφ _ _ ?_ ρ
    intro σ
    refine isoTV V hv _ _ ?_ σ
    intro τ
    refine isoTV U (Matrix.mem_unitaryGroup_iff'.mp hu) _ _ ?_ τ
    intro state
    refine readPOVM_tv K hk _ _ ?_ state
    intro a
    exact directTV _ _ _ _ (-φ) _ _ ha _ _ (ih _)

end TestError

theorem query_event_tv {m : ℕ} (f : Fin N → Fin d) (hr : 0 < r)
    (p : ℕ) (hp : 1 ≤ p) (u : List ℤ → List (CliffordTGate d))
    (T : List ℤ → Matrix (QubitVec d) (QubitVec d) ℂ)
    (ht : ∀ h, T h ∈ Matrix.unitaryGroup _ ℂ)
    (δ : ℝ) (he : ∀ h, ∃ φ : ℝ, ‖Complex.exp (Complex.I * (φ : ℂ)) •
      evalCliffordTWord (u h) - T h‖ ≤ δ)
    {w : ℝ} (hN : 0 < N) (hw : (N : ℝ) * w = r) (ρ : MState (QubitVec d))
    (E : Set (Fin m → ℤ)) :
    |roundedMass f T r w ρ E - binEvent N r
      (compiledLaw f hr (fun h => evalCliffordTWord (u h))
        (fun _ => evalCliffordTWord_mem_unitary _) m p ρ) E| ≤
        (m : ℝ) * (2 : ℝ)^(-(p : ℝ)) + 2*m*δ := by
  classical
  have htv : tvDist (compiledLaw f hr (fun h => evalCliffordTWord (u h))
        (fun _ => evalCliffordTWord_mem_unitary _) m p ρ)
      (compiledLaw f hr T ht m p ρ) ≤ 2*m*δ := by
    unfold compiledLaw pointerLaw
    refine adaptiveTestTV (readEmbed N r d (readInit N r)) (readEmbed_iso _ _ _ _)
      (evalCliffordTWord (pointerWord f r p)) (evalCliffordTWord_mem_unitary _)
      (fun a => (readEmbed N r d a)ᴴ) ?_ (fun h => evalCliffordTWord (u h)) T
      (fun _ => evalCliffordTWord_mem_unitary _) ht
      (fun h => readV_iso _ _ _ (evalCliffordTWord_mem_unitary _))
      (fun h => readK_complete _ _ _ (evalCliffordTWord_mem_unitary _))
      (fun h => readV_iso _ _ _ (ht h)) (fun h => readK_complete _ _ _ (ht h))
      δ he ((fun i : Fin (N+2*r) => (i.val : ℤ) - r) ∘ readBin N hr) _ [] m ρ
    simp only [Matrix.conjTranspose_conjTranspose, readEmbed_complete]
  refine (abs_sub_le _ (binEvent N r (compiledLaw f hr T ht m p ρ) E) _).trans
    (add_le_add (pointer_event_tv f hr T ht hN hw p hp ρ E) ?_)
  rw [abs_sub_comm]
  exact (abs_event_diff_le_tvDist _ _ _).trans htv

def batchMatrix (T : Matrix (QubitVec d) (QubitVec d) ℂ) :
    (n : ℕ) → Matrix (QubitVec (d*n)) (QubitVec (d*n)) ℂ
  | 0 => 1
  | n+1 => liftSubsetMat (frontWires (d*n) d) (batchMatrix T n) *
      liftSubsetMat (suffix (d*n) d) T

theorem batchMatrix_mem {T : Matrix (QubitVec d) (QubitVec d) ℂ}
    (ht : T ∈ Matrix.unitaryGroup _ ℂ) (n : ℕ) :
    batchMatrix T n ∈ Matrix.unitaryGroup _ ℂ := by
  induction n with
  | zero => exact one_mem _
  | succ n ih => exact mul_mem (liftSubsetMat_mem_unitary _ ih) (liftSubsetMat_mem_unitary _ ht)

theorem batchWord_error (u : List (CliffordTGate d)) {T : Matrix (QubitVec d) (QubitVec d) ℂ}
    (ht : T ∈ Matrix.unitaryGroup _ ℂ) (φ δ : ℝ)
    (he : ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord u - T‖ ≤ δ)
    (n : ℕ) : ∃ ψ : ℝ, ‖Complex.exp (Complex.I * (ψ : ℂ)) •
      evalCliffordTWord (batchWord u n) - batchMatrix T n‖ ≤ n*δ := by
  induction n with
  | zero => exact ⟨0, by simp [batchWord, batchMatrix, evalCliffordTWord]⟩
  | succ n ih =>
    obtain ⟨ψ,hψ⟩ := ih
    refine ⟨ψ+φ, ?_⟩
    rw [batchWord, batchMatrix, Nat.cast_succ, add_mul, one_mul]
    refine (phase_word_mul_sub_le _ _ _ _ (liftSubsetMat_mem_unitary _ ht)).trans
      (add_le_add ?_ ?_)
    · rw [evalCliffordTWord_embed, liftSubsetMat_smul, liftSubsetMat_sub]
      exact (liftSubsetMat_l2_opNorm_le _ _).trans hψ
    · rw [evalCliffordTWord_embed, liftSubsetMat_smul, liftSubsetMat_sub]
      exact (liftSubsetMat_l2_opNorm_le _ _).trans he


section LocalTests
open WUP.BlockEncoding
variable {m a n S : ℕ}

def queryBits (m N S : ℕ) := recordBits (m + 2*m*N*S)

def testBatch (N : ℕ) (fsk : FiniteSynthSpec) (p : ℕ) (C : LocalGateCircuitDesc a n S) :=
  batchWord (compiledPointerTest fsk p C) N

def testFlags (a n N : ℕ) (i : Fin N) := batchWire (a+n+1) N i 0

/-- Per-history gate bound, including both layers of local circuit synthesis. -/
theorem localQuery_length (N : ℕ) (hr : 0 < r) (fsk : FiniteSynthSpec)
    (p : ℕ) (hp : 1 ≤ p) (C : LocalGateCircuitDesc a n S) :
    (queryWord (testFlags a n N) r p (testBatch N fsk p C)).length ≤
    finiteSynthSteps (pointerBits N r) p (pointerInput N r p) +
      62*N*prepWidth N + 2*(N*(S*ctrlLocalGateCount fsk p + 6)) :=
  (batchQuery_length (compiledPointerTest fsk p C) 0 N hr p hp).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (compiledPointerTest_spec fsk p hp C).2.1)) _)

/-- All adaptive transcript events, relative to the integrated protocol
for the exact local tests. One precision suffices for both synthesis calls. -/
theorem localQuery_event {w : ℝ} (hN : 0 < N) (hr : 0 < r) (hw : (N : ℝ) * w = r)
    (fsk : FiniteSynthSpec) (C : List ℤ → LocalGateCircuitDesc a n S)
    (ρ : MState (QubitVec ((a+n+1)*N))) (E : Set (Fin m → ℤ)) :
    let p := queryBits m N S
    |roundedMass (testFlags a n N) (fun h => batchMatrix (pointerTest (C h)) N) r w ρ E -
      binEvent N r (compiledLaw (testFlags a n N) hr
        (fun h => evalCliffordTWord (testBatch N fsk p (C h)))
        (fun _ => evalCliffordTWord_mem_unitary _) m p ρ) E| < 1/30 := by
  intro p
  have hp : 1 ≤ p := Nat.succ_pos _
  refine (query_event_tv (testFlags a n N) hr p hp (fun h => testBatch N fsk p (C h))
    (fun h => batchMatrix (pointerTest (C h)) N)
    (fun h => batchMatrix_mem (pointerTest_unitary (C h)) N)
    ((N : ℝ) * (S * (2 : ℝ)^(-(p : ℝ)))) ?_ hN hw ρ E).trans_lt ?_
  · intro h
    obtain ⟨φ,hφ⟩ := (compiledPointerTest_spec fsk p hp (C h)).2.2.2
    exact batchWord_error _ (pointerTest_unitary (C h)) φ _ hφ N
  · have h := recordBits_error (m+2*m*N*S)
    change ((m+2*m*N*S : ℕ) : ℝ) * (2 : ℝ)^(-(p : ℝ)) < 1/30 at h
    push_cast at h
    convert h using 1
    ring

/-- Apply the external continuous success premise to the full implementation,
with no test-accuracy hypothesis on the compiled circuit. -/
theorem localQuery_success {ε c t w : ℝ} (rate : PointerRate m ε c t w N r)
    (fsk : FiniteSynthSpec) (C : List ℤ → LocalGateCircuitDesc a n S)
    (ρ : MState (QubitVec ((a+n+1)*N))) (μ : (Fin m → ℤ) → Fin m → ℝ)
    (P : Set (Fin m → ℝ) → ℝ) (mono : Monotone P)
    (bins : ∀ E, P {y | pointerBin N ∘ y ∈ E} =
      roundedMass (testFlags a n N) (fun h => batchMatrix (pointerTest (C h)) N) r w ρ E)
    (copw : 9/10 ≤ P {y | ∀ i, |y i - (1 + μ (pointerBin N ∘ y) i)/2| ≤ t}) :
    let p := queryBits m N S
    let Q := binEvent N r (compiledLaw (testFlags a n N) rate.radius
      (fun h => evalCliffordTWord (testBatch N fsk p (C h)))
      (fun _ => evalCliffordTWord_mem_unitary _) m p ρ)
    13/15 ≤ Q {z | ∀ i, |midpointMean N (z i) - μ z i| ≤ ε} ∧
    2/3 < Q {z | ∀ i, |midpointMean N (z i) - μ z i| ≤ ε} := by
  intro p Q
  apply rate.simultaneous μ P Q mono copw
  intro E
  rw [bins]
  exact (localQuery_event rate.positive rate.radius rate.grid fsk C ρ E).le

end LocalTests
end WUP.NoisyAverages
