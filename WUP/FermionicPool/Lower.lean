import WUP.FermionicPool.LowerBatches
import WUP.LowerBounds.GeneralWeylCore

/-!
# Short Real Preparation Circuits with Uniform Probabilities (`WUP.FermionicPool.Lower`)

Section 5 (Appendix K.6, `app_pool_lower.tex` L270–335) of *What Uncertainty Protects*,
re-exporting all of `WUP.FermionicPool.LowerCore`, `LowerMoments`, `LowerStopping`, and
`LowerBatches` (`prop_pool_batches`, Proposition K.2):
- **Section 5.1:** Multi-bit `t`-wise independent vertex records over `GaloisField 2 n`
  (`qubitEquivBool`, `galoisBitsCoord`, `qubitVecToGF`, `MatchRec`, `polyMatchRec`,
  `polyMatchRec_t_wise_independent`).
- **Section 5.2:** Active colored matching graph (`ColoredMatchingSpec`, `edgeSelected`,
  `edgeSelected_unique`, `matchedPhase`, `matchedPhaseKet`) giving real pure states with
  exact **uniform** occupation probabilities `‖ψ_x‖^2 = 1 / D` on `HalfFilled n`.
- **Section 5.3:** Exact entrywise moment agreement `V_t(row, col) = symWeight t ρ (row, col)`
  on pairwise graph-distance `> 2` rows (`matchedPhase_moment_agree_far`), trace-norm bound
  `‖V_t - symWeight t ρ‖_1 ≤ t(t-1)(1 + d^2) / D + (Z_t(ρ) - 1)` (`matchedPhase_moment_traceNorm`),
  and second-moment variance bound `matchedPhase_exp_val_var_le`.
- **Section 5.4:** Explicit polynomial-size real preparation circuits:
  - **§5.4A:** Explicit Dicke-state real-rotation circuit (`DickeGate`, `dickePrepCircuit` using
    exact `√(1 - r/b), √(r/b)` rotations with reversible particle counter cleanly uncomputed
    to `|0⟩`, `evalDickeCircuit_dickePrep`).
  - **§5.4B:** Explicit elementary 1/2/3-qubit reversible `{X, Z, CNOT, Toffoli}` phase circuit
    (`matchedPhaseCircuit : List (WUP.LowerBounds.RealGate (n + a_work))`, compiling Horner
    polynomial evaluation over `GF(2^n)`, active-edge matching, and Jordan-Wigner sign XOR
    with all `a_work` clean ancillas uncomputed to `|0^{a_work}⟩`, `evalRealCircuit_matchedPhaseCircuit`).
- **Section 5.5:** Master **`pool_short_prep_circuits`** proving all Table 3 lower bounds and
  `eq:block-converse` persist on `ShortCircuitUniformHF n (C_circ * n ^ K_circ)` — real pure
  states with exact uniform occupation probabilities, explicit Dicke preparation, and explicit
  polynomial-size elementary 1/2/3-qubit `RealGate` phase circuits.
-/

noncomputable section

namespace WUP.FermionicPool

open BigOperators Finset WUP.Foundations WUP.LowerBounds
open scoped InnerProductSpace Matrix.Norms.L2Operator ComplexOrder Matrix HermitianMat

/-! ## Section 5.1: Multi-Bit `t`-Wise Independence over `GaloisField 2 n` -/

section PolyMatchRecords

/-- Canonical bijection `Qubit ≃ Bool` (`0 ↔ false`, `1 ↔ true`). -/
def qubitEquivBool : Qubit ≃ Bool where
  toFun q := decide (q = 1)
  invFun b := if b then 1 else 0
  left_inv q := by fin_cases q <;> decide
  right_inv b := by cases b <;> decide

lemma qubitEquivBool_zero : qubitEquivBool 0 = false := by decide
lemma qubitEquivBool_one : qubitEquivBool 1 = true := by decide
lemma qubitEquivBool_add_one (q : Qubit) : qubitEquivBool (q + 1) = !(qubitEquivBool q) := by
  fin_cases q <;> decide

/-- Surjective `ZMod 2`-linear projection extracting the first `b ≤ n` power-basis coordinates
    from `GaloisField 2 n` (`app_pool_lower.tex` L321–322). -/
def galoisBitsCoord {n b : ℕ} (hn : 0 < n) (hb : b ≤ n) :
    GaloisField 2 n →+ (Fin b → ZMod 2) where
  toFun x i := galoisCoords hn x ⟨i.val, lt_of_lt_of_le i.isLt hb⟩
  map_zero' := by ext i; exact galoisCoords_zero hn _
  map_add' x y := by ext i; exact galoisCoords_add hn x y _

lemma galoisBitsCoord_surjective {n b : ℕ} (hn : 0 < n) (hb : b ≤ n) :
    Function.Surjective (galoisBitsCoord hn hb) := by
  intro z
  let bits : Fin n → Bool := fun i =>
    if hi : i.val < b then zmod2EquivBool (z ⟨i.val, hi⟩) else false
  refine ⟨(galoisToBits hn).symm bits, ?_⟩
  funext j
  dsimp only [galoisBitsCoord, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  apply zmod2EquivBool.injective
  rw [← galoisToBits_apply hn, Equiv.apply_symm_apply]
  simp [bits, j.isLt]

/-- Canonical bijection between `n`-qubit bitstrings `QubitVec n` and `GaloisField 2 n`
    aligned with the power-basis bit encoding `galoisToBits` from `WUP.LowerBounds.GeneralWeylCore`. -/
def qubitVecToGF (n : ℕ) (hn : 0 < n) : QubitVec n ≃ GaloisField 2 n :=
  (Equiv.piCongrRight fun _ => qubitEquivBool).trans (galoisToBits hn).symm

lemma galoisToBits_qubitVecToGF {n : ℕ} (hn : 0 < n) (x : QubitVec n) (i : Fin n) :
    galoisToBits hn (qubitVecToGF n hn x) i = qubitEquivBool (x i) := by
  dsimp only [qubitVecToGF, Equiv.trans_apply]
  rw [Equiv.apply_symm_apply]
  rfl

/-- Injective encoding of half-filled occupation strings into `GaloisField 2 n`. -/
def hfToGF (n : ℕ) (hn : 0 < n) (x : HalfFilled n) : GaloisField 2 n :=
  qubitVecToGF n hn x.1

lemma hfToGF_injective (n : ℕ) (hn : 0 < n) : Function.Injective (hfToGF n hn) :=
  fun _ _ h => Subtype.ext ((qubitVecToGF n hn).injective h)

/-- Vertex record drawn at each occupation string (`app_pool_lower.tex` L287–288):
    uniform color in `2^{e_q}` colors, fair selection bit, and fair `±1` sign bit. -/
structure MatchRec (e_q : ℕ) where
  color : Fin e_q → ZMod 2
  bit : Bool
  sign : Bool
  deriving DecidableEq

/-- Exact bijection `MatchRec e_q ≃ (Fin (e_q + 2) → ZMod 2)` (total `e_q + 2 = log_2 q + 2` bits). -/
def matchRecEquiv (e_q : ℕ) : MatchRec e_q ≃ (Fin (e_q + 2) → ZMod 2) where
  toFun r i :=
    if hi : i.val < e_q then r.color ⟨i.val, hi⟩
    else if i.val = e_q then (if r.bit then 1 else 0)
    else (if r.sign then 1 else 0)
  invFun v :=
    ⟨fun i => v ⟨i.val, by omega⟩,
     decide (v ⟨e_q, by omega⟩ = 1),
     decide (v ⟨e_q + 1, by omega⟩ = 1)⟩
  left_inv r := by
    cases r with
    | mk c b s =>
      dsimp only
      congr 1
      · funext i; simp [i.isLt]
      · simp only [lt_self_iff_false, ↓reduceDIte, ↓reduceIte]
        cases b <;> simp [show (0 : ZMod 2) ≠ 1 by decide]
      · simp only [show ¬ (e_q + 1 < e_q) by omega, show ¬ (e_q + 1 = e_q) by omega,
          ↓reduceDIte, ↓reduceIte]
        cases s <;> simp [show (0 : ZMod 2) ≠ 1 by decide]
  right_inv v := by
    funext ⟨iv, hil⟩
    dsimp only
    by_cases h1 : iv < e_q
    · simp [h1]
    · by_cases h2 : iv = e_q
      · subst iv
        simp only [lt_self_iff_false, ↓reduceDIte, ↓reduceIte]
        have hz : ∀ z : ZMod 2, (if decide (z = 1) = true then (1 : ZMod 2) else 0) = z := by decide
        exact hz (v ⟨e_q, hil⟩)
      · have h3 : iv = e_q + 1 := by omega
        subst iv
        simp only [show ¬ (e_q + 1 < e_q) by omega, show ¬ (e_q + 1 = e_q) by omega,
          ↓reduceDIte, ↓reduceIte]
        have hz : ∀ z : ZMod 2, (if decide (z = 1) = true then (1 : ZMod 2) else 0) = z := by decide
        exact hz (v ⟨e_q + 1, hil⟩)

instance instFintypeMatchRec (e_q : ℕ) : Fintype (MatchRec e_q) :=
  Fintype.ofEquiv (Fin (e_q + 2) → ZMod 2) (matchRecEquiv e_q).symm

instance instNonemptyMatchRec (e_q : ℕ) : Nonempty (MatchRec e_q) :=
  ⟨⟨fun _ => 0, false, false⟩⟩

lemma card_matchRec (e_q : ℕ) : Fintype.card (MatchRec e_q) = 2 ^ (e_q + 2) := by
  rw [Fintype.card_congr (matchRecEquiv e_q), Fintype.card_fun, Fintype.card_fin, ZMod.card]

/-- Polynomial-seeded vertex record at `x : HalfFilled n` from seed `c : Fin T → GaloisField 2 n`. -/
def polyMatchRec {n e_q T : ℕ} (hn : 0 < n) (hb : e_q + 2 ≤ n)
    (c : Fin T → GaloisField 2 n) (x : HalfFilled n) : MatchRec e_q :=
  (matchRecEquiv e_q).symm (galoisBitsCoord hn hb (polyEval c (hfToGF n hn x)))

/-- **`T`-wise independence of polynomial-seeded vertex records (`app_pool_lower.tex` L319–323):**
    On any `r ≤ T` distinct half-filled strings `v : Fin r → HalfFilled n`, the joint law of
    `(polyMatchRec hn hb c (v i))_{i=0}^{r-1}` under a uniform polynomial seed `c` is identically
    `r` independent uniform `MatchRec e_q` records! -/
theorem polyMatchRec_t_wise_independent {n e_q T r : ℕ} (hn : 0 < n) (hb : e_q + 2 ≤ n)
    (hr : r ≤ T) (v : Fin r → HalfFilled n) (hv : Function.Injective v) :
    probMap (fun (c : Fin T → GaloisField 2 n) (i : Fin r) => polyMatchRec hn hb c (v i))
      (ProbDistribution.uniform (α := Fin T → GaloisField 2 n)) =
    probProdPi (fun _ : Fin r => ProbDistribution.uniform (α := MatchRec e_q)) := by
  let : DecidableEq (GaloisField 2 n) := Classical.decEq (GaloisField 2 n)
  have hgf_inj : Function.Injective (fun i => hfToGF n hn (v i)) :=
    (hfToGF_injective n hn).comp hv
  have hpoly := poly_t_wise_independent_field (K := GaloisField 2 n) hr (fun i => hfToGF n hn (v i)) hgf_inj
  -- Compose with coordinatewise `galoisBitsCoord` and `matchRecEquiv.symm`:
  let proj : (Fin r → GaloisField 2 n) →+ (Fin r → (Fin (e_q + 2) → ZMod 2)) :=
    { toFun := fun f i => galoisBitsCoord hn hb (f i)
      map_zero' := by funext i; simp
      map_add' := fun f g => by funext i; simp }
  have hproj_surj : Function.Surjective proj := by
    intro y
    choose g hg using fun i => galoisBitsCoord_surjective hn hb (y i)
    exact ⟨g, funext hg⟩
  have hbits_unif : probMap proj (ProbDistribution.uniform (α := Fin r → GaloisField 2 n)) =
      ProbDistribution.uniform (α := Fin r → (Fin (e_q + 2) → ZMod 2)) :=
    probMap_uniform_of_surjective_addMonoidHom proj hproj_surj
  have hprod_unif : probProdPi (fun _ : Fin r => ProbDistribution.uniform (α := GaloisField 2 n)) =
      ProbDistribution.uniform (α := Fin r → GaloisField 2 n) := by
    ext f
    rw [probProdPi_apply, ProbDistribution.uniform_def]
    simp only [ProbDistribution.uniform_def, Finset.prod_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, one_div, inv_pow, Nat.cast_pow]
  rw [hprod_unif] at hpoly
  have hcomp : (fun (c : Fin T → GaloisField 2 n) (i : Fin r) => polyMatchRec hn hb c (v i)) =
      (fun (b : Fin r → (Fin (e_q + 2) → ZMod 2)) (i : Fin r) => (matchRecEquiv e_q).symm (b i)) ∘
        proj ∘ (fun (c : Fin T → GaloisField 2 n) (i : Fin r) => polyEval c (hfToGF n hn (v i))) := rfl
  have hmap_comp : ∀ {α β γ : Type} [Fintype α] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
      (f : α → β) (g : β → γ) (p : ProbDistribution α),
      probMap (g ∘ f) p = probMap g (probMap f p) := by
    intro α β γ _ _ _ _ _ f g p
    ext z
    rw [probMap_apply, probMap_apply]
    simp_rw [probMap_apply]
    simp only [Finset.sum_filter]
    have hsum : ∑ y : β, (if g y = z then ∑ x : α, (if f x = y then (p x : ℝ) else 0) else 0) =
        ∑ x : α, ∑ y : β, if g y = z ∧ f x = y then (p x : ℝ) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hgy : g y = z
      · simp [hgy]
      · simp [hgy]
    rw [hsum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single (f x)]
    · by_cases hgfx : g (f x) = z <;> simp [hgfx]
    · intro y _ hy; simp [Ne.symm hy]
    · simp
  rw [hcomp,
    hmap_comp (α := Fin T → GaloisField 2 n) (β := Fin r → (Fin (e_q + 2) → ZMod 2)) (γ := Fin r → MatchRec e_q)
      (⇑proj ∘ fun c i => polyEval c (hfToGF n hn (v i)))
      (fun b i => (matchRecEquiv e_q).symm (b i)),
    hmap_comp (α := Fin T → GaloisField 2 n) (β := Fin r → GaloisField 2 n) (γ := Fin r → (Fin (e_q + 2) → ZMod 2))
      (fun c i => polyEval c (hfToGF n hn (v i))) ⇑proj,
    hpoly, hbits_unif]
  -- Pushing uniform on `Fin r → (Fin (e_q + 2) → ZMod 2)` through bijection `matchRecEquiv.symm`:
  let e_rec : (Fin r → (Fin (e_q + 2) → ZMod 2)) ≃ (Fin r → MatchRec e_q) :=
    Equiv.arrowCongr (Equiv.refl (Fin r)) (matchRecEquiv e_q).symm
  ext y
  rw [probMap_apply, probProdPi_apply]
  simp only [Finset.sum_filter]
  have huniq : ∑ b : Fin r → (Fin (e_q + 2) → ZMod 2),
      (if e_rec b = y then (ProbDistribution.uniform b : ℝ) else 0) =
      (ProbDistribution.uniform (e_rec.symm y) : ℝ) := by
    rw [Finset.sum_eq_single (e_rec.symm y)]
    · simp
    · intro b _ hb; rw [ite_eq_right (fun hc => hb (e_rec.injective (hc.trans (e_rec.apply_symm_apply y).symm)))]
    · simp
  change (∑ b : Fin r → (Fin (e_q + 2) → ZMod 2),
      if e_rec b = y then (ProbDistribution.uniform b : ℝ) else 0) = _
  rw [huniq, ProbDistribution.uniform_def]
  simp only [ProbDistribution.uniform_def, Finset.prod_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, one_div, inv_pow, Nat.cast_pow,
    Fintype.card_congr (matchRecEquiv e_q)]

end PolyMatchRecords

/-! ## Section 5.2: Colored Matching Graph & Uniform-Probability Real Pure States -/

section ColoredMatchingGraph

/-- Specification of up to `q = 2^{e_q}` active mode-0 double labels with distinct colors and
    optional challenger flag `isDouble` (`true` for weight `2 u`, `false` for weight `u`;
    `app_pool_lower.tex` L283–294). -/
structure ColoredMatchingSpec (n e_q : ℕ) where
  active : Finset (StarDouble n)
  colorOf : StarDouble n → (Fin e_q → ZMod 2)
  colorOf_inj : Set.InjOn colorOf active
  isDouble : StarDouble n → Bool

/-- Perturbation weight vector `w` realized by `spec` (`u = 1 / (2 q^2)` where `q = 2^{e_q}`). -/
def ColoredMatchingSpec.weight {n e_q : ℕ} (spec : ColoredMatchingSpec n e_q)
    (s : StarDouble n) : ℝ :=
  let u : ℝ := 1 / (2 * ((2 : ℝ) ^ e_q) ^ 2)
  if s ∈ spec.active then (if spec.isDouble s then 2 * u else u) else 0

/-- Every admissible weight vector with `≤ d ≤ 2^{e_q}` active labels taking values in `{0, u, 2 u}`
    is realized by a `ColoredMatchingSpec n e_q` with `spec.active.card ≤ d`. -/
lemma exists_coloredMatchingSpec {n e_q d : ℕ} (hdq : d ≤ 2 ^ e_q)
    (w : StarDouble n → ℝ)
    (hcard : (Finset.univ.filter (fun s : StarDouble n => w s ≠ 0)).card ≤ d)
    (hvals : ∀ s : StarDouble n, w s = 0 ∨
      w s = 1 / (2 * ((2 : ℝ) ^ e_q) ^ 2) ∨ w s = 2 * (1 / (2 * ((2 : ℝ) ^ e_q) ^ 2))) :
    ∃ spec : ColoredMatchingSpec n e_q, spec.active.card ≤ d ∧ spec.weight = w := by
  let A : Finset (StarDouble n) := Finset.univ.filter (fun s : StarDouble n => w s ≠ 0)
  have hA_le : A.card ≤ Fintype.card (Fin e_q → ZMod 2) := by
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]; exact hcard.trans hdq
  let eA : {s // s ∈ A} ≃ Fin A.card := Fintype.equivFinOfCardEq (Fintype.card_coe A)
  let eC : (Fin e_q → ZMod 2) ≃ Fin (Fintype.card (Fin e_q → ZMod 2)) := Fintype.equivFin _
  let col : StarDouble n → (Fin e_q → ZMod 2) := fun s =>
    if hs : s ∈ A then eC.symm ⟨(eA ⟨s, hs⟩).val, lt_of_lt_of_le (eA ⟨s, hs⟩).isLt hA_le⟩
    else fun _ => 0
  have hinj : Set.InjOn col A := by
    intro s₁ hs₁ s₂ hs₂ heq
    have h1 : eC.symm ⟨(eA ⟨s₁, hs₁⟩).val, lt_of_lt_of_le (eA ⟨s₁, hs₁⟩).isLt hA_le⟩ =
        eC.symm ⟨(eA ⟨s₂, hs₂⟩).val, lt_of_lt_of_le (eA ⟨s₂, hs₂⟩).isLt hA_le⟩ := by
      have hs₁' : s₁ ∈ A := hs₁
      have hs₂' : s₂ ∈ A := hs₂
      dsimp only [col] at heq
      rw [dite_eq_left hs₁', dite_eq_left hs₂'] at heq
      exact heq
    have h2 : (eA ⟨s₁, hs₁⟩).val = (eA ⟨s₂, hs₂⟩).val :=
      congrArg (fun x : Fin (Fintype.card (Fin e_q → ZMod 2)) => x.val) (eC.symm.injective h1)
    exact congrArg Subtype.val (eA.injective (Fin.ext h2))
  set u : ℝ := 1 / (2 * ((2 : ℝ) ^ e_q) ^ 2)
  have hu_pos : 0 < u := by positivity
  refine ⟨⟨A, col, hinj, fun s => decide (w s = 2 * u)⟩, hcard, ?_⟩
  funext s
  unfold ColoredMatchingSpec.weight
  change (if s ∈ A then (if decide (w s = 2 * u) = true then 2 * u else u) else 0) = w s
  rcases hvals s with h0 | hu | h2u
  · have hnot : s ∉ A := by simp [A, h0]
    rw [ite_eq_right hnot, h0]
  · have hmem : s ∈ A := by simp [A, hu, hu_pos.ne']
    have hne : w s ≠ 2 * u := by rw [hu]; linarith
    rw [ite_eq_left hmem, decide_eq_false hne, ite_eq_right (by decide), hu]
  · have hmem : s ∈ A := by simp [A, h2u]; positivity
    rw [ite_eq_left hmem, decide_eq_true h2u, ite_eq_left rfl, h2u]

/-- `flip4 s` never fixes any bitstring `x` (it always flips mode `0`). -/
lemma flip4_ne_self {n : ℕ} (s : StarDouble n) (x : QubitVec n) : flip4 s x ≠ x := by
  intro h
  have h0 := congrFun h ⟨0, s.zero_lt⟩
  unfold flip4 at h0
  simp only [true_or, ↓reduceIte] at h0
  generalize x ⟨0, s.zero_lt⟩ = b at h0
  fin_cases b <;> exact absurd h0 (by decide)

/-- Total involution on `HalfFilled n` applying `flip4HF s x h` on incident endpoints of `s`
    and fixing non-incident strings. -/
def flipEdgeHF {n : ℕ} (s : StarDouble n) (x : HalfFilled n) : HalfFilled n :=
  if h : isEdgeSrc s x.1 ∨ isEdgeTgt s x.1 then flip4HF s x h else x

lemma flipEdgeHF_val {n : ℕ} (s : StarDouble n) (x : HalfFilled n)
    (h : isEdgeSrc s x.1 ∨ isEdgeTgt s x.1) : (flipEdgeHF s x).1 = flip4 s x.1 := by
  unfold flipEdgeHF; rw [dite_eq_left h]; rfl

lemma isEdgeSrc_flipEdgeHF {n : ℕ} (s : StarDouble n) (x : HalfFilled n) :
    isEdgeSrc s (flipEdgeHF s x).1 ↔ isEdgeTgt s x.1 := by
  unfold flipEdgeHF
  by_cases h : isEdgeSrc s x.1 ∨ isEdgeTgt s x.1
  · rw [dite_eq_left h]; exact isEdgeSrc_flip4 s x.1
  · rw [dite_eq_right h]; push Not at h; exact ⟨fun hs => absurd hs h.1, fun ht => absurd ht h.2⟩

lemma isEdgeTgt_flipEdgeHF {n : ℕ} (s : StarDouble n) (x : HalfFilled n) :
    isEdgeTgt s (flipEdgeHF s x).1 ↔ isEdgeSrc s x.1 := by
  unfold flipEdgeHF
  by_cases h : isEdgeSrc s x.1 ∨ isEdgeTgt s x.1
  · rw [dite_eq_left h]
    have h1 := isEdgeSrc_flip4 s (flip4 s x.1)
    rw [flip4_invol] at h1
    exact h1.symm
  · rw [dite_eq_right h]; push Not at h; exact ⟨fun ht => absurd ht h.2, fun hs => absurd hs h.1⟩

lemma flipEdgeHF_invol {n : ℕ} (s : StarDouble n) (x : HalfFilled n) :
    flipEdgeHF s (flipEdgeHF s x) = x := by
  by_cases h : isEdgeSrc s x.1 ∨ isEdgeTgt s x.1
  · have h' : isEdgeSrc s (flipEdgeHF s x).1 ∨ isEdgeTgt s (flipEdgeHF s x).1 := by
      rw [isEdgeSrc_flipEdgeHF, isEdgeTgt_flipEdgeHF]; exact h.symm
    apply Subtype.ext
    rw [flipEdgeHF_val s (flipEdgeHF s x) h', flipEdgeHF_val s x h, flip4_invol]
  · unfold flipEdgeHF; rw [dite_eq_right h, dite_eq_right h]

lemma flipEdgeHF_ne_self {n : ℕ} (s : StarDouble n) (x : HalfFilled n)
    (h : isEdgeSrc s x.1 ∨ isEdgeTgt s x.1) : flipEdgeHF s x ≠ x := by
  intro heq
  exact flip4_ne_self s x.1 ((flipEdgeHF_val s x h).symm.trans (congrArg Subtype.val heq))

/-- Edge selection predicate for active mode-0 double `s` incident to `x` (`app_pool_lower.tex` L286–291):
    both endpoints carry `spec.colorOf s`, AND (unless `spec.isDouble s = true`) the source endpoint
    (occupying mode `0`) has `bit = true`. -/
def edgeSelected {n e_q : ℕ} (spec : ColoredMatchingSpec n e_q)
    (rec : HalfFilled n → MatchRec e_q) (s : StarDouble n) (x : HalfFilled n) : Prop :=
  s ∈ spec.active ∧
  (rec x).color = spec.colorOf s ∧
  (rec (flipEdgeHF s x)).color = spec.colorOf s ∧
  ((isEdgeSrc s x.1 ∧ (spec.isDouble s = true ∨ (rec x).bit = true)) ∨
   (isEdgeTgt s x.1 ∧ (spec.isDouble s = true ∨ (rec (flipEdgeHF s x)).bit = true)))

instance instDecidableEdgeSelected {n e_q : ℕ} (spec : ColoredMatchingSpec n e_q)
    (rec : HalfFilled n → MatchRec e_q) (s : StarDouble n) (x : HalfFilled n) :
    Decidable (edgeSelected spec rec s x) := by
  unfold edgeSelected; infer_instance

lemma edgeSelected_symm {n e_q : ℕ} (spec : ColoredMatchingSpec n e_q)
    (rec : HalfFilled n → MatchRec e_q) (s : StarDouble n) (x : HalfFilled n) :
    edgeSelected spec rec s (flipEdgeHF s x) ↔ edgeSelected spec rec s x := by
  unfold edgeSelected
  rw [flipEdgeHF_invol, isEdgeSrc_flipEdgeHF, isEdgeTgt_flipEdgeHF]
  tauto

/-- **Matching property (`app_pool_lower.tex` L290):** every occupation string `x` is incident to
    AT MOST ONE selected edge (since all active labels carry distinct colors!). -/
lemma edgeSelected_unique {n e_q : ℕ} (spec : ColoredMatchingSpec n e_q)
    (rec : HalfFilled n → MatchRec e_q) {s₁ s₂ : StarDouble n} {x : HalfFilled n}
    (h₁ : edgeSelected spec rec s₁ x) (h₂ : edgeSelected spec rec s₂ x) :
    s₁ = s₂ :=
  spec.colorOf_inj h₁.1 h₂.1 (h₁.2.1.symm.trans h₂.2.1)

/-- Closed neighborhood `N[x]` of `x` in the active graph (size `≤ 1 + spec.active.card`). -/
def closedNbhd {n e_q : ℕ} (spec : ColoredMatchingSpec n e_q) (x : HalfFilled n) :
    Finset (HalfFilled n) :=
  insert x ((spec.active.filter (fun s => isEdgeSrc s x.1 ∨ isEdgeTgt s x.1)).image (fun s => flipEdgeHF s x))

lemma mem_closedNbhd_self {n e_q : ℕ} (spec : ColoredMatchingSpec n e_q) (x : HalfFilled n) :
    x ∈ closedNbhd spec x :=
  Finset.mem_insert_self _ _

lemma mem_closedNbhd_iff {n e_q : ℕ} (spec : ColoredMatchingSpec n e_q) (x y : HalfFilled n) :
    y ∈ closedNbhd spec x ↔
      y = x ∨ ∃ s ∈ spec.active, (isEdgeSrc s x.1 ∨ isEdgeTgt s x.1) ∧ y = flipEdgeHF s x := by
  simp only [closedNbhd, Finset.mem_insert, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro (rfl | ⟨s, ⟨hs, hst⟩, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨s, hs, hst, rfl⟩
  · rintro (rfl | ⟨s, hs, hst, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨s, ⟨hs, hst⟩, rfl⟩

lemma closedNbhd_symm {n e_q : ℕ} (spec : ColoredMatchingSpec n e_q) (x y : HalfFilled n) :
    y ∈ closedNbhd spec x ↔ x ∈ closedNbhd spec y := by
  have hdir : ∀ a b : HalfFilled n, b ∈ closedNbhd spec a → a ∈ closedNbhd spec b := by
    intro a b h
    rw [mem_closedNbhd_iff] at h ⊢
    rcases h with rfl | ⟨s, hs, hst, rfl⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨s, hs, ?_, (flipEdgeHF_invol s a).symm⟩
      rw [isEdgeSrc_flipEdgeHF, isEdgeTgt_flipEdgeHF]
      exact hst.symm
  exact ⟨hdir x y, hdir y x⟩

lemma closedNbhd_card_le {n e_q : ℕ} (spec : ColoredMatchingSpec n e_q) (x : HalfFilled n) :
    (closedNbhd spec x).card ≤ 1 + spec.active.card := by
  calc (closedNbhd spec x).card
      ≤ 1 + ((spec.active.filter (fun s => isEdgeSrc s x.1 ∨ isEdgeTgt s x.1)).image (fun s => flipEdgeHF s x)).card := by
        unfold closedNbhd
        have := Finset.card_insert_le x
          ((spec.active.filter (fun s => isEdgeSrc s x.1 ∨ isEdgeTgt s x.1)).image (fun s => flipEdgeHF s x))
        omega
    _ ≤ 1 + (spec.active.filter (fun s => isEdgeSrc s x.1 ∨ isEdgeTgt s x.1)).card :=
        Nat.add_le_add_left Finset.card_image_le 1
    _ ≤ 1 + spec.active.card := Nat.add_le_add_left (Finset.card_filter_le _ _) 1

/-- Phase representative `rep x`: if `x` is the target of a selected edge `s`, returns its matched
    source `flipEdgeHF s x`; otherwise returns `x`. Depends ONLY on `color` and `bit`! -/
def matchedRep {n e_q : ℕ} (spec : ColoredMatchingSpec n e_q)
    (rec : HalfFilled n → MatchRec e_q) (x : HalfFilled n) : HalfFilled n :=
  if h : ∃ s ∈ spec.active, isEdgeTgt s x.1 ∧ edgeSelected spec rec s x then
    flipEdgeHF (Classical.choose h) x
  else x

/-- Edge-sign factor `efac x ∈ {±1}`: if `x` is the target of selected edge `s`, returns
    `doubleEdgeSign s x.1`; otherwise returns `1`. Depends ONLY on `color` and `bit`! -/
def matchedEdgeFactor {n e_q : ℕ} (spec : ColoredMatchingSpec n e_q)
    (rec : HalfFilled n → MatchRec e_q) (x : HalfFilled n) : ℝ :=
  if h : ∃ s ∈ spec.active, isEdgeTgt s x.1 ∧ edgeSelected spec rec s x then
    doubleEdgeSign (Classical.choose h) x.1
  else 1

/-- Resulting phase `±1` at `x : HalfFilled n` (`app_pool_lower.tex` L292–294):
    replaces the sign at target `y` by the sign at source `x` times the edge sign. -/
def matchedPhase {n e_q : ℕ} (spec : ColoredMatchingSpec n e_q)
    (rec : HalfFilled n → MatchRec e_q) (x : HalfFilled n) : ℝ :=
  boolSign (rec (matchedRep spec rec x)).sign * matchedEdgeFactor spec rec x

lemma matchedEdgeFactor_sq {n e_q : ℕ} (spec : ColoredMatchingSpec n e_q)
    (rec : HalfFilled n → MatchRec e_q) (x : HalfFilled n) :
    (matchedEdgeFactor spec rec x) ^ 2 = 1 := by
  unfold matchedEdgeFactor
  split_ifs
  · exact doubleEdgeSign_sq _ _
  · norm_num

lemma matchedPhase_sq {n e_q : ℕ} (spec : ColoredMatchingSpec n e_q)
    (rec : HalfFilled n → MatchRec e_q) (x : HalfFilled n) :
    (matchedPhase spec rec x) ^ 2 = 1 := by
  unfold matchedPhase
  rw [mul_pow, boolSign_sq, matchedEdgeFactor_sq, one_mul]

lemma matchedRep_mem_closedNbhd {n e_q : ℕ} (spec : ColoredMatchingSpec n e_q)
    (rec : HalfFilled n → MatchRec e_q) (x : HalfFilled n) :
    matchedRep spec rec x ∈ closedNbhd spec x := by
  unfold matchedRep
  split_ifs with h
  · rcases Classical.choose_spec h with ⟨hs, htgt, _⟩
    exact (mem_closedNbhd_iff spec x _).mpr (Or.inr ⟨Classical.choose h, hs, Or.inr htgt, rfl⟩)
  · exact mem_closedNbhd_self spec x

/-- Equivalence of `matchedRep`: `rep u = rep v` iff `u = v` OR `u` and `v` are endpoints of the
    same selected edge! -/
lemma matchedRep_eq_iff {n e_q : ℕ} (spec : ColoredMatchingSpec n e_q)
    (rec : HalfFilled n → MatchRec e_q) (u v : HalfFilled n) :
    matchedRep spec rec u = matchedRep spec rec v ↔
      u = v ∨ ∃ s ∈ spec.active, edgeSelected spec rec s u ∧ v = flipEdgeHF s u := by
  -- Helper: characterize `(matchedRep z, matchedRep z ≠ z)`:
  have hrep_case : ∀ z : HalfFilled n,
      (matchedRep spec rec z = z ∧ ¬ ∃ s ∈ spec.active, isEdgeTgt s z.1 ∧ edgeSelected spec rec s z) ∨
      (∃ s ∈ spec.active, isEdgeTgt s z.1 ∧ edgeSelected spec rec s z ∧ matchedRep spec rec z = flipEdgeHF s z) := by
    intro z
    unfold matchedRep
    by_cases h : ∃ s ∈ spec.active, isEdgeTgt s z.1 ∧ edgeSelected spec rec s z
    · right; rw [dite_eq_left h]
      rcases Classical.choose_spec h with ⟨hs, htgt, hsel⟩
      exact ⟨Classical.choose h, hs, htgt, hsel, rfl⟩
    · left; rw [dite_eq_right h]; exact ⟨rfl, h⟩
  constructor
  · intro heq
    rcases hrep_case u with ⟨hu_eq, hu_no⟩ | ⟨su, hsu, htu, hselu, hu_eq⟩ <;>
    rcases hrep_case v with ⟨hv_eq, hv_no⟩ | ⟨sv, hsv, htv, hselv, hv_eq⟩
    · left; rw [← hu_eq, heq, hv_eq]
    · right
      rw [hu_eq, hv_eq] at heq
      have hvf : v = flipEdgeHF sv u := by rw [heq, flipEdgeHF_invol]
      have hselu' : edgeSelected spec rec sv u := by
        rw [heq]; exact (edgeSelected_symm spec rec sv v).mpr hselv
      exact ⟨sv, hsv, hselu', hvf⟩
    · right
      rw [hu_eq, hv_eq] at heq
      exact ⟨su, hsu, hselu, heq.symm⟩
    · rw [hu_eq, hv_eq] at heq
      have hsel1 : edgeSelected spec rec su (flipEdgeHF su u) := (edgeSelected_symm spec rec su u).mpr hselu
      have hsel2 : edgeSelected spec rec sv (flipEdgeHF su u) := by
        rw [heq]; exact (edgeSelected_symm spec rec sv v).mpr hselv
      have hs_eq : su = sv := edgeSelected_unique spec rec hsel1 hsel2
      subst hs_eq
      left
      calc u = flipEdgeHF su (flipEdgeHF su u) := (flipEdgeHF_invol su u).symm
        _ = flipEdgeHF su (flipEdgeHF su v) := by rw [heq]
        _ = v := flipEdgeHF_invol su v
  · rintro (rfl | ⟨s, hs, hsel, rfl⟩)
    · rfl
    · rcases hsel.2.2.2 with ⟨hsrc, _⟩ | ⟨htgt, _⟩
      · -- `u` is source (`u_0 = 1`), `flipEdgeHF s u` is target (`_0 = 0`)!
        have hu_no : ¬ ∃ s' ∈ spec.active, isEdgeTgt s' u.1 ∧ edgeSelected spec rec s' u := by
          rintro ⟨s', _, ht', _⟩
          have h1 : u.1 ⟨0, s.zero_lt⟩ = 1 := hsrc.1
          have h0 : u.1 ⟨0, s'.zero_lt⟩ = 0 := ht'.1
          rw [h1] at h0; exact absurd h0 (by decide)
        have hrep_u : matchedRep spec rec u = u := by unfold matchedRep; rw [dite_eq_right hu_no]
        have hv_tgt : isEdgeTgt s (flipEdgeHF s u).1 := (isEdgeTgt_flipEdgeHF s u).mpr hsrc
        have hv_sel : edgeSelected spec rec s (flipEdgeHF s u) := (edgeSelected_symm spec rec s u).mpr hsel
        have hv_ex : ∃ s' ∈ spec.active, isEdgeTgt s' (flipEdgeHF s u).1 ∧ edgeSelected spec rec s' (flipEdgeHF s u) :=
          ⟨s, hs, hv_tgt, hv_sel⟩
        have hrep_v : matchedRep spec rec (flipEdgeHF s u) = u := by
          unfold matchedRep; rw [dite_eq_left hv_ex]
          have hch_eq : Classical.choose hv_ex = s :=
            edgeSelected_unique spec rec (Classical.choose_spec hv_ex).2.2 hv_sel
          rw [hch_eq, flipEdgeHF_invol]
        rw [hrep_u, hrep_v]
      · -- `u` is target, `flipEdgeHF s u` is source!
        have hv_src : isEdgeSrc s (flipEdgeHF s u).1 := (isEdgeSrc_flipEdgeHF s u).mpr htgt
        have hv_no : ¬ ∃ s' ∈ spec.active, isEdgeTgt s' (flipEdgeHF s u).1 ∧ edgeSelected spec rec s' (flipEdgeHF s u) := by
          rintro ⟨s', _, ht', _⟩
          have h1 : (flipEdgeHF s u).1 ⟨0, s.zero_lt⟩ = 1 := hv_src.1
          have h0 : (flipEdgeHF s u).1 ⟨0, s'.zero_lt⟩ = 0 := ht'.1
          rw [h1] at h0; exact absurd h0 (by decide)
        have hrep_v : matchedRep spec rec (flipEdgeHF s u) = flipEdgeHF s u := by
          unfold matchedRep; rw [dite_eq_right hv_no]
        have hu_ex : ∃ s' ∈ spec.active, isEdgeTgt s' u.1 ∧ edgeSelected spec rec s' u :=
          ⟨s, hs, htgt, hsel⟩
        have hrep_u : matchedRep spec rec u = flipEdgeHF s u := by
          unfold matchedRep; rw [dite_eq_left hu_ex]
          have hch_eq : Classical.choose hu_ex = s :=
            edgeSelected_unique spec rec (Classical.choose_spec hu_ex).2.2 hsel
          rw [hch_eq]
        rw [hrep_u, hrep_v]

lemma matchedEdgeFactor_mul_of_selected {n e_q : ℕ} (spec : ColoredMatchingSpec n e_q)
    (rec : HalfFilled n → MatchRec e_q) {s : StarDouble n} {u : HalfFilled n}
    (hsel : edgeSelected spec rec s u) :
    matchedEdgeFactor spec rec u * matchedEdgeFactor spec rec (flipEdgeHF s u) =
      doubleEdgeSign s u.1 := by
  rcases hsel.2.2.2 with ⟨hsrc, _⟩ | ⟨htgt, _⟩
  · have hu_no : ¬ ∃ s' ∈ spec.active, isEdgeTgt s' u.1 ∧ edgeSelected spec rec s' u := by
      rintro ⟨s', _, ht', _⟩
      have h1 : u.1 ⟨0, s.zero_lt⟩ = 1 := hsrc.1
      have h0 : u.1 ⟨0, s'.zero_lt⟩ = 0 := ht'.1
      rw [h1] at h0; exact absurd h0 (by decide)
    have hv_tgt : isEdgeTgt s (flipEdgeHF s u).1 := (isEdgeTgt_flipEdgeHF s u).mpr hsrc
    have hv_sel : edgeSelected spec rec s (flipEdgeHF s u) := (edgeSelected_symm spec rec s u).mpr hsel
    have hv_ex : ∃ s' ∈ spec.active, isEdgeTgt s' (flipEdgeHF s u).1 ∧ edgeSelected spec rec s' (flipEdgeHF s u) :=
      ⟨s, hsel.1, hv_tgt, hv_sel⟩
    unfold matchedEdgeFactor
    rw [dite_eq_right hu_no, dite_eq_left hv_ex, one_mul]
    have hch : Classical.choose hv_ex = s :=
      edgeSelected_unique spec rec (Classical.choose_spec hv_ex).2.2 hv_sel
    rw [hch, flipEdgeHF_val s u (Or.inl hsrc)]; exact doubleEdgeSign_flip4 s u.1
  · have hv_src : isEdgeSrc s (flipEdgeHF s u).1 := (isEdgeSrc_flipEdgeHF s u).mpr htgt
    have hv_no : ¬ ∃ s' ∈ spec.active, isEdgeTgt s' (flipEdgeHF s u).1 ∧ edgeSelected spec rec s' (flipEdgeHF s u) := by
      rintro ⟨s', _, ht', _⟩
      have h1 : (flipEdgeHF s u).1 ⟨0, s.zero_lt⟩ = 1 := hv_src.1
      have h0 : (flipEdgeHF s u).1 ⟨0, s'.zero_lt⟩ = 0 := ht'.1
      rw [h1] at h0; exact absurd h0 (by decide)
    have hu_ex : ∃ s' ∈ spec.active, isEdgeTgt s' u.1 ∧ edgeSelected spec rec s' u :=
      ⟨s, hsel.1, htgt, hsel⟩
    unfold matchedEdgeFactor
    rw [dite_eq_left hu_ex, dite_eq_right hv_no, mul_one]
    have hch : Classical.choose hu_ex = s :=
      edgeSelected_unique spec rec (Classical.choose_spec hu_ex).2.2 hsel
    rw [hch]

/-- **Uniform-probability real pure state `|ψ_{spec, rec}⟩` on `HalfFilled n`**
    (`app_pool_lower.tex` L293–294). -/
def matchedPhaseKet {n e_q : ℕ} (spec : ColoredMatchingSpec n e_q)
    (rec : HalfFilled n → MatchRec e_q) : Ket (HalfFilled n) where
  vec x := (((Real.sqrt (Fintype.card (HalfFilled n) : ℝ))⁻¹ * matchedPhase spec rec x : ℝ) : ℂ)
  normalized' := by
    have hD_pos : (0 : ℝ) < (Fintype.card (HalfFilled n) : ℝ) :=
      Nat.cast_pos.mpr (card_halfFilled_pos n)
    have hterm : ∀ x : HalfFilled n,
        ‖(((Real.sqrt (Fintype.card (HalfFilled n) : ℝ))⁻¹ * matchedPhase spec rec x : ℝ) : ℂ)‖ ^ 2 =
        (Fintype.card (HalfFilled n) : ℝ)⁻¹ := fun x => by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, inv_pow,
        Real.sq_sqrt hD_pos.le, matchedPhase_sq, mul_one]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hD_pos.ne'

lemma matchedPhaseKet_isReal {n e_q : ℕ} (spec : ColoredMatchingSpec n e_q)
    (rec : HalfFilled n → MatchRec e_q) : IsRealKet (matchedPhaseKet spec rec) :=
  fun _ => Complex.ofReal_im _

lemma matchedPhaseKet_uniform_prob {n e_q : ℕ} (spec : ColoredMatchingSpec n e_q)
    (rec : HalfFilled n → MatchRec e_q) (x : HalfFilled n) :
    ‖(matchedPhaseKet spec rec).vec x‖ ^ 2 = (Fintype.card (HalfFilled n) : ℝ)⁻¹ := by
  have hD_pos : (0 : ℝ) < (Fintype.card (HalfFilled n) : ℝ) :=
    Nat.cast_pos.mpr (card_halfFilled_pos n)
  change ‖(((Real.sqrt (Fintype.card (HalfFilled n) : ℝ))⁻¹ * matchedPhase spec rec x : ℝ) : ℂ)‖ ^ 2 = _
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, inv_pow,
    Real.sq_sqrt hD_pos.le, matchedPhase_sq, mul_one]

end ColoredMatchingGraph

/-! ## Section 5.3: Exact Moment Agreement on Far Rows & Trace-Norm Bound -/

section MatchedMomentTransfer

/-- Distance-`≤ 2` closed ball `B_2(x)` in the active graph: size `≤ 1 + |active|^2`
    (`app_pool_lower.tex` L307–308). -/
def ball2 {n e_q : ℕ} (spec : ColoredMatchingSpec n e_q) (x : HalfFilled n) :
    Finset (HalfFilled n) :=
  (closedNbhd spec x).biUnion (closedNbhd spec)

lemma not_disjoint_closedNbhd_iff_mem_ball2 {n e_q : ℕ} (spec : ColoredMatchingSpec n e_q)
    (x y : HalfFilled n) :
    ¬ Disjoint (closedNbhd spec x) (closedNbhd spec y) ↔ y ∈ ball2 spec x := by
  rw [Finset.not_disjoint_iff]
  simp only [ball2, Finset.mem_biUnion]
  constructor
  · rintro ⟨z, hzx, hzy⟩
    exact ⟨z, hzx, (closedNbhd_symm spec z y).mpr hzy⟩
  · rintro ⟨z, hzx, hyz⟩
    exact ⟨z, hzx, (closedNbhd_symm spec z y).mp hyz⟩

lemma ball2_card_le {n e_q : ℕ} (spec : ColoredMatchingSpec n e_q) (x : HalfFilled n) :
    (ball2 spec x).card ≤ 1 + spec.active.card ^ 2 := by
  let N1 : Finset (HalfFilled n) :=
    (spec.active.filter (fun s => isEdgeSrc s x.1 ∨ isEdgeTgt s x.1)).image (fun s => flipEdgeHF s x)
  have hN1_card : N1.card ≤ spec.active.card :=
    Finset.card_image_le.trans (Finset.card_filter_le _ _)
  by_cases hA0 : spec.active.card = 0
  · have hN1_empty : N1 = ∅ := Finset.card_eq_zero.mp (by omega)
    have hc : closedNbhd spec x = {x} := by simp [closedNbhd, N1, hN1_empty]
    have hb : ball2 spec x = {x} := by simp [ball2, hc]
    rw [hb, Finset.card_singleton]; omega
  · have hsub : ball2 spec x ⊆ closedNbhd spec x ∪ N1.biUnion (fun z => ((closedNbhd spec z).erase x).erase z) := by
      intro y hy
      rw [ball2, Finset.mem_biUnion] at hy
      rcases hy with ⟨z, hzx, hyz⟩
      by_cases hy_in : y ∈ closedNbhd spec x
      · exact Finset.mem_union_left _ hy_in
      · apply Finset.mem_union_right
        rw [Finset.mem_biUnion]
        have hzx' : z ∈ N1 := by
          have : z ∈ insert x N1 := hzx
          rcases Finset.mem_insert.mp this with rfl | hmem
          · exact False.elim (hy_in hyz)
          · exact hmem
        have hyx : y ≠ x := fun h => hy_in (h ▸ mem_closedNbhd_self spec x)
        have hyz_ne : y ≠ z := fun h => hy_in (h ▸ hzx)
        exact ⟨z, hzx', Finset.mem_erase.mpr ⟨hyz_ne, Finset.mem_erase.mpr ⟨hyx, hyz⟩⟩⟩
    have hper_z : ∀ z ∈ N1, (((closedNbhd spec z).erase x).erase z).card ≤ spec.active.card - 1 := by
      intro z hz
      have hxz : x ∈ closedNbhd spec z := (closedNbhd_symm spec x z).mp (Finset.mem_insert_of_mem hz)
      have hzz : z ∈ closedNbhd spec z := mem_closedNbhd_self spec z
      have hzx_ne : z ≠ x := by
        rcases Finset.mem_image.mp hz with ⟨s, hs, rfl⟩
        exact flipEdgeHF_ne_self s x (Finset.mem_filter.mp hs).2
      have hz_in : z ∈ (closedNbhd spec z).erase x := Finset.mem_erase.mpr ⟨hzx_ne, hzz⟩
      have h1 : (((closedNbhd spec z).erase x).erase z).card = (closedNbhd spec z).card - 2 := by
        rw [Finset.card_erase_of_mem hz_in, Finset.card_erase_of_mem hxz]; omega
      have h2 := closedNbhd_card_le spec z
      omega
    calc (ball2 spec x).card
        ≤ (closedNbhd spec x ∪ N1.biUnion (fun z => ((closedNbhd spec z).erase x).erase z)).card :=
          Finset.card_le_card hsub
      _ ≤ (closedNbhd spec x).card + (N1.biUnion (fun z => ((closedNbhd spec z).erase x).erase z)).card :=
          Finset.card_union_le _ _
      _ ≤ (1 + spec.active.card) + ∑ z ∈ N1, (((closedNbhd spec z).erase x).erase z).card :=
          Nat.add_le_add (closedNbhd_card_le spec x) Finset.card_biUnion_le
      _ ≤ (1 + spec.active.card) + ∑ _z ∈ N1, (spec.active.card - 1) :=
          Nat.add_le_add_left (Finset.sum_le_sum hper_z) _
      _ = (1 + spec.active.card) + N1.card * (spec.active.card - 1) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (1 + spec.active.card) + spec.active.card * (spec.active.card - 1) :=
          Nat.add_le_add_left (Nat.mul_le_mul_right _ hN1_card) _
      _ = 1 + spec.active.card ^ 2 := by
          have hpos : 1 ≤ spec.active.card := Nat.pos_of_ne_zero hA0
          have : spec.active.card + spec.active.card * (spec.active.card - 1) = spec.active.card * spec.active.card := by
            zify [hpos]; ring
          rw [sq]; omega

/-- Pairwise graph-distance `> 2` predicate on `t`-tuples (`app_pool_lower.tex` L297). -/
def IsFarRow {n e_q t : ℕ} (spec : ColoredMatchingSpec n e_q) (row : Fin t → HalfFilled n) : Prop :=
  ∀ a b : Fin t, a ≠ b → Disjoint (closedNbhd spec (row a)) (closedNbhd spec (row b))

instance instDecidableIsFarRow {n e_q t : ℕ} (spec : ColoredMatchingSpec n e_q)
    (row : Fin t → HalfFilled n) : Decidable (IsFarRow spec row) := by
  unfold IsFarRow; infer_instance

/-- Upper bound on the number of non-far rows (`app_pool_lower.tex` L307):
    `2 * |{row | ¬ IsFarRow spec row}| ≤ t * (t - 1) * (1 + d^2) * D^{t - 1}`. -/
lemma not_isFarRow_card_le {n e_q t : ℕ} (spec : ColoredMatchingSpec n e_q) :
    2 * ((Finset.univ : Finset (Fin t → HalfFilled n)).filter (fun row => ¬ IsFarRow spec row)).card ≤
      t * (t - 1) * (1 + spec.active.card ^ 2) * (Fintype.card (HalfFilled n)) ^ (t - 1) := by
  by_cases ht2 : t < 2
  · have hemp : (Finset.univ : Finset (Fin t → HalfFilled n)).filter (fun row => ¬ IsFarRow spec row) = ∅ := by
      ext row; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_not]
      intro a b hab; omega
    rw [hemp, Finset.card_empty, mul_zero]; exact Nat.zero_le _
  · push Not at ht2
    let Pairs : Finset (Fin t × Fin t) := Finset.univ.filter (fun p : Fin t × Fin t => p.1 < p.2)
    have hsub : (Finset.univ : Finset (Fin t → HalfFilled n)).filter (fun row => ¬ IsFarRow spec row) ⊆
        Pairs.biUnion (fun p => Finset.univ.filter (fun row : Fin t → HalfFilled n =>
          row p.2 ∈ ball2 spec (row p.1))) := by
      intro row hrow
      have hnot := (Finset.mem_filter.mp hrow).2
      unfold IsFarRow at hnot; push Not at hnot
      rcases hnot with ⟨a, b, hab, hnd⟩
      rw [Finset.mem_biUnion]
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (not_disjoint_closedNbhd_iff_mem_ball2 spec _ _).mp hnd⟩⟩
      · have hnd' : ¬ Disjoint (closedNbhd spec (row b)) (closedNbhd spec (row a)) :=
          fun h => hnd h.symm
        exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (not_disjoint_closedNbhd_iff_mem_ball2 spec _ _).mp hnd'⟩⟩
    have hpair_card : ∀ p ∈ Pairs,
        (Finset.univ.filter (fun row : Fin t → HalfFilled n => row p.2 ∈ ball2 spec (row p.1))).card ≤
          (1 + spec.active.card ^ 2) * (Fintype.card (HalfFilled n)) ^ (t - 1) := by
      intro ⟨a, b⟩ hp
      have hab : a ≠ b := ne_of_lt (Finset.mem_filter.mp hp).2
      let e_split : (Fin t → HalfFilled n) ≃ HalfFilled n × ({i : Fin t // i ≠ b} → HalfFilled n) :=
        splitCoordEquiv b
      have hcard_eq : (Finset.univ.filter (fun row : Fin t → HalfFilled n => row b ∈ ball2 spec (row a))).card =
          ∑ z : {i : Fin t // i ≠ b} → HalfFilled n, (ball2 spec (z ⟨a, hab⟩)).card := by
        have hbij : (Finset.univ.filter (fun row : Fin t → HalfFilled n => row b ∈ ball2 spec (row a))).card =
            (Finset.univ.sigma (fun z : {i : Fin t // i ≠ b} → HalfFilled n => ball2 spec (z ⟨a, hab⟩))).card := by
          refine Finset.card_bij
            (fun row _ => ⟨fun i => row i.1, row b⟩)
            (fun row hrow => by
              have hmem := (Finset.mem_filter.mp hrow).2
              exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, hmem⟩)
            (fun r₁ _ r₂ _ heq => by
              funext i
              by_cases hib : i = b
              · subst hib; exact congrArg Sigma.snd heq
              · exact congrFun (congrArg Sigma.fst heq) ⟨i, hib⟩)
            (fun ⟨z, u⟩ hzu => by
              refine ⟨insertAt b z u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
              · have hu := (Finset.mem_sigma.mp hzu).2
                simp only [insertAt, hab, ↓reduceDIte]
                exact hu
              · exact Sigma.ext (funext fun ⟨i, hi⟩ => by simp [insertAt, hi])
                  (heq_of_eq (by simp [insertAt])))
        rw [hbij, Finset.card_sigma]
      rw [hcard_eq]
      calc ∑ z : {i : Fin t // i ≠ b} → HalfFilled n, (ball2 spec (z ⟨a, hab⟩)).card
          ≤ ∑ _z : {i : Fin t // i ≠ b} → HalfFilled n, (1 + spec.active.card ^ 2) :=
            Finset.sum_le_sum fun z _ => ball2_card_le spec (z ⟨a, hab⟩)
        _ = (Fintype.card ({i : Fin t // i ≠ b} → HalfFilled n)) * (1 + spec.active.card ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        _ = (1 + spec.active.card ^ 2) * (Fintype.card (HalfFilled n)) ^ (t - 1) := by
            rw [Fintype.card_fun, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
              Fintype.card_fin, mul_comm]
    have hPairs2 : 2 * Pairs.card = t * (t - 1) := by
      let PairsRev : Finset (Fin t × Fin t) := Finset.univ.filter (fun p : Fin t × Fin t => p.2 < p.1)
      have hdisj : Disjoint Pairs PairsRev := by
        rw [Finset.disjoint_left]; intro p h1 h2
        exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have hsym : PairsRev.card = Pairs.card :=
        Finset.card_bij (fun p _ => (p.2, p.1)) (fun _ hp => by simpa [Pairs, PairsRev] using hp)
          (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h => by cases h; rfl)
          (fun ⟨a, b⟩ hp => ⟨(b, a), by simpa [Pairs, PairsRev] using hp, rfl⟩)
      have hunion : Pairs ∪ PairsRev = Finset.univ.filter (fun p : Fin t × Fin t => p.1 ≠ p.2) := by
        ext ⟨a, b⟩
        simp only [Pairs, PairsRev, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ne_iff_lt_or_gt.symm
      have hdiag : (Finset.univ.filter (fun p : Fin t × Fin t => p.1 ≠ p.2)).card + t = t * t := by
        have hcompl := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin t × Fin t))) (p := fun p : Fin t × Fin t => p.1 ≠ p.2)
        have hdiag_c : (Finset.univ.filter (fun p : Fin t × Fin t => ¬ p.1 ≠ p.2)).card = t := by
          have heq : (Finset.univ.filter (fun p : Fin t × Fin t => ¬ p.1 ≠ p.2)) =
              (Finset.univ : Finset (Fin t)).image (fun i => (i, i)) := by
            ext ⟨a, b⟩; simp [eq_comm]
          rw [heq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Finset.card_fin]
        simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hcompl
        omega
      have hsum : 2 * Pairs.card = (Finset.univ.filter (fun p : Fin t × Fin t => p.1 ≠ p.2)).card := by
        rw [← hunion, Finset.card_union_of_disjoint hdisj, hsym, two_mul]
      have hmul : t * (t - 1) + t = t * t := by
        have : 1 ≤ t := by omega
        zify [this]; ring
      omega
    calc 2 * ((Finset.univ : Finset (Fin t → HalfFilled n)).filter (fun row => ¬ IsFarRow spec row)).card
        ≤ 2 * (Pairs.biUnion (fun p => Finset.univ.filter (fun row : Fin t → HalfFilled n =>
            row p.2 ∈ ball2 spec (row p.1)))).card := Nat.mul_le_mul_left 2 (Finset.card_le_card hsub)
      _ ≤ 2 * ∑ p ∈ Pairs, (Finset.univ.filter (fun row : Fin t → HalfFilled n =>
            row p.2 ∈ ball2 spec (row p.1))).card := Nat.mul_le_mul_left 2 Finset.card_biUnion_le
      _ ≤ 2 * ∑ _p ∈ Pairs, ((1 + spec.active.card ^ 2) * (Fintype.card (HalfFilled n)) ^ (t - 1)) :=
          Nat.mul_le_mul_left 2 (Finset.sum_le_sum hpair_card)
      _ = (2 * Pairs.card) * ((1 + spec.active.card ^ 2) * (Fintype.card (HalfFilled n)) ^ (t - 1)) := by
          rw [Finset.sum_const, smul_eq_mul, mul_assoc]
      _ = t * (t - 1) * (1 + spec.active.card ^ 2) * (Fintype.card (HalfFilled n)) ^ (t - 1) := by
          rw [hPairs2]; ring

/-- Exact probability of selecting a single active edge `s` under independent uniform `(color, bit)`
    records on its two endpoints (`u = 1 / (2 q^2)` if `isDouble = false`, `2 u = 1 / q^2` if `true`). -/
private lemma single_edge_selection_prob {n e_q : ℕ} (spec : ColoredMatchingSpec n e_q)
    {s : StarDouble n} (hs : s ∈ spec.active) {u : HalfFilled n}
    (_hst : isEdgeSrc s u.1 ∨ isEdgeTgt s u.1) :
    let CB := (Fin e_q → ZMod 2) × Bool
    probExpect (ProbDistribution.uniform (α := CB × CB)) (fun p =>
      if p.1.1 = spec.colorOf s ∧ p.2.1 = spec.colorOf s ∧
          (spec.isDouble s = true ∨ (if isEdgeSrc s u.1 then p.1.2 else p.2.2) = true)
      then (1 : ℝ) else 0) =
      spec.weight s := by
  intro CB
  have hcard_CB : (Fintype.card CB : ℝ) = (2 : ℝ) ^ e_q * 2 := by
    simp [CB, Fintype.card_prod, Fintype.card_fin, ZMod.card]
  have hcard_prod : (Fintype.card (CB × CB) : ℝ) = 4 * ((2 : ℝ) ^ e_q) ^ 2 := by
    rw [Fintype.card_prod, Nat.cast_mul, hcard_CB]; ring
  let P : CB × CB → Prop := fun p =>
    p.1.1 = spec.colorOf s ∧ p.2.1 = spec.colorOf s ∧
      (spec.isDouble s = true ∨ (if isEdgeSrc s u.1 then p.1.2 else p.2.2) = true)
  have hunif : ∀ p : CB × CB, (ProbDistribution.uniform p : ℝ) = (4 * ((2 : ℝ) ^ e_q) ^ 2)⁻¹ := fun p => by
    rw [ProbDistribution.uniform_def, Finset.card_univ, hcard_prod, one_div]
  unfold probExpect ColoredMatchingSpec.weight
  rw [ite_eq_left hs]
  change (∑ p : CB × CB, (ProbDistribution.uniform p : ℝ) * if P p then (1 : ℝ) else 0) = _
  simp_rw [hunif, ← Finset.mul_sum]
  have hsum_card : (∑ p : CB × CB, if P p then (1 : ℝ) else 0) =
      ((Finset.univ.filter P).card : ℝ) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsum_card]
  by_cases hd : spec.isDouble s = true
  · rw [ite_eq_left hd]
    have hfilt : (Finset.univ.filter P).card = 4 := by
      have heq : Finset.univ.filter P =
          (Finset.univ : Finset (Bool × Bool)).image (fun b => ((spec.colorOf s, b.1), (spec.colorOf s, b.2))) := by
        ext ⟨⟨c1, b1⟩, ⟨c2, b2⟩⟩
        simp only [P, hd, true_or, and_true, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_image, Prod.mk.injEq, Prod.exists]
        constructor
        · rintro ⟨rfl, rfl⟩; exact ⟨b1, b2, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
        · rintro ⟨_, _, ⟨rfl, _⟩, ⟨rfl, _⟩⟩; exact ⟨rfl, rfl⟩
      rw [heq, Finset.card_image_of_injective _ (fun ⟨a1, a2⟩ ⟨b1, b2⟩ h => by
        simp only [Prod.mk.injEq] at h; exact Prod.ext h.1.2 h.2.2)]
      simp
    rw [hfilt]; push_cast
    have hq_ne : ((2 : ℝ) ^ e_q) ^ 2 ≠ 0 := by positivity
    field_simp [hq_ne]
  · rw [ite_eq_right hd]
    have hfilt : (Finset.univ.filter P).card = 2 := by
      by_cases hsrc : isEdgeSrc s u.1
      · have heq : Finset.univ.filter P =
            (Finset.univ : Finset Bool).image (fun b2 => ((spec.colorOf s, true), (spec.colorOf s, b2))) := by
          ext ⟨⟨c1, b1⟩, ⟨c2, b2⟩⟩
          simp only [P, hd, Bool.false_eq_true, false_or, hsrc, ↓reduceIte, Finset.mem_filter,
            Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
          constructor
          · rintro ⟨rfl, rfl, rfl⟩; exact ⟨b2, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
          · rintro ⟨_, ⟨rfl, rfl⟩, ⟨rfl, _⟩⟩; exact ⟨rfl, rfl, rfl⟩
        rw [heq, Finset.card_image_of_injective _ (fun a b h => by simp only [Prod.mk.injEq] at h; exact h.2.2)]
        simp
      · have heq : Finset.univ.filter P =
            (Finset.univ : Finset Bool).image (fun b1 => ((spec.colorOf s, b1), (spec.colorOf s, true))) := by
          ext ⟨⟨c1, b1⟩, ⟨c2, b2⟩⟩
          simp only [P, hd, Bool.false_eq_true, false_or, hsrc, ↓reduceIte, Finset.mem_filter,
            Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
          constructor
          · rintro ⟨rfl, rfl, rfl⟩; exact ⟨b1, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
          · rintro ⟨_, ⟨rfl, _⟩, ⟨rfl, rfl⟩⟩; exact ⟨rfl, rfl, rfl⟩
        rw [heq, Finset.card_image_of_injective _ (fun a b h => by simp only [Prod.mk.injEq] at h; exact h.1.2)]
        simp
    rw [hfilt]; push_cast
    have hq_ne : ((2 : ℝ) ^ e_q) ^ 2 ≠ 0 := by positivity
    field_simp [hq_ne]; norm_num

/-- **Exact Entrywise Moment Agreement on Far Rows (`app_pool_lower.tex` L296–306):**
    When `T ≥ 2 * t * (|active| + 1)`, for EVERY `row` of `t` strings at pairwise graph distance
    `> 2` (`IsFarRow spec row`) and EVERY column `col`, the polynomial-seeded colored-matching
    moment `V_t(row, col)` agrees **EXACTLY** with `(symWeight t ρ).mat row col`! -/
theorem matchedPhase_moment_agree_far {n e_q T t : ℕ}
    (hn : 0 < n) (hb : e_q + 2 ≤ n) (spec : ColoredMatchingSpec n e_q)
    (hT : 2 * t * (spec.active.card + 1) ≤ T)
    (hW : ∑ s : StarDouble n, |spec.weight s| < 1)
    (row col : Fin t → HalfFilled n) (hfar : IsFarRow spec row) :
    let ρ := perturbState n spec.weight hW (card_halfFilled_pos n)
    let V := ensembleMoment t (ProbDistribution.uniform (α := Fin T → GaloisField 2 n))
      (fun c => matchedPhaseKet spec (polyMatchRec hn hb c))
    V.m row col = (symWeight t ρ).mat row col := by
  intro ρ V
  set D : ℝ := (Fintype.card (HalfFilled n) : ℝ)
  have hD_pos : 0 < D := Nat.cast_pos.mpr (card_halfFilled_pos n)
  -- Express `V.m row col` as `D^{-t} * E_c[∏_a matchedPhase(row a) * matchedPhase(col a)]`.
  have hV_eq : V.m row col =
      (((D⁻¹) ^ t * probExpect (ProbDistribution.uniform (α := Fin T → GaloisField 2 n))
        (fun c => ∏ a : Fin t, matchedPhase spec (polyMatchRec hn hb c) (row a) *
          matchedPhase spec (polyMatchRec hn hb c) (col a)) : ℝ) : ℂ) := by
    rw [ensembleMoment_apply]
    have hprod_c : ∀ c : Fin T → GaloisField 2 n,
        (∏ a : Fin t,
          (matchedPhaseKet spec (polyMatchRec hn hb c)).vec (row a) *
          star ((matchedPhaseKet spec (polyMatchRec hn hb c)).vec (col a))) =
        (((D⁻¹) ^ t * ∏ a : Fin t, matchedPhase spec (polyMatchRec hn hb c) (row a) *
            matchedPhase spec (polyMatchRec hn hb c) (col a) : ℝ) : ℂ) := by
      intro c
      have hterm : ∀ a : Fin t,
          (matchedPhaseKet spec (polyMatchRec hn hb c)).vec (row a) *
          star ((matchedPhaseKet spec (polyMatchRec hn hb c)).vec (col a)) =
          ((D⁻¹ * (matchedPhase spec (polyMatchRec hn hb c) (row a) *
            matchedPhase spec (polyMatchRec hn hb c) (col a)) : ℝ) : ℂ) := by
        intro a
        dsimp only [matchedPhaseKet]
        rw [RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
        congr 1
        have hsq : (Real.sqrt D)⁻¹ * (Real.sqrt D)⁻¹ = D⁻¹ := by
          rw [← mul_inv, Real.mul_self_sqrt hD_pos.le]
        calc (Real.sqrt D)⁻¹ * matchedPhase spec (polyMatchRec hn hb c) (row a) *
              ((Real.sqrt D)⁻¹ * matchedPhase spec (polyMatchRec hn hb c) (col a))
            = ((Real.sqrt D)⁻¹ * (Real.sqrt D)⁻¹) *
                (matchedPhase spec (polyMatchRec hn hb c) (row a) *
                 matchedPhase spec (polyMatchRec hn hb c) (col a)) := by ring
          _ = _ := by rw [hsq]
      simp_rw [hterm, ← Complex.ofReal_prod, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
    simp_rw [hprod_c, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
    congr 1
    unfold probExpect
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => by ring
  -- Closed-neighborhood union `U` has cardinality `≤ 2 * t * (|active| + 1) ≤ T`!
  let U : Finset (HalfFilled n) :=
    (Finset.univ.biUnion (fun a : Fin t => closedNbhd spec (row a))) ∪
    (Finset.univ.biUnion (fun a : Fin t => closedNbhd spec (col a)))
  have hU_card : U.card ≤ T := by
    have h1 : (Finset.univ.biUnion (fun a : Fin t => closedNbhd spec (row a))).card ≤
        t * (spec.active.card + 1) := by
      calc _ ≤ ∑ a : Fin t, (closedNbhd spec (row a)).card := Finset.card_biUnion_le
        _ ≤ ∑ _a : Fin t, (spec.active.card + 1) :=
            Finset.sum_le_sum fun a _ => by have := closedNbhd_card_le spec (row a); omega
        _ = t * (spec.active.card + 1) := by rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]
    have h2 : (Finset.univ.biUnion (fun a : Fin t => closedNbhd spec (col a))).card ≤
        t * (spec.active.card + 1) := by
      calc _ ≤ ∑ a : Fin t, (closedNbhd spec (col a)).card := Finset.card_biUnion_le
        _ ≤ ∑ _a : Fin t, (spec.active.card + 1) :=
            Finset.sum_le_sum fun a _ => by have := closedNbhd_card_le spec (col a); omega
        _ = t * (spec.active.card + 1) := by rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]
    calc U.card ≤ _ + _ := Finset.card_union_le _ _
      _ ≤ t * (spec.active.card + 1) + t * (spec.active.card + 1) := Nat.add_le_add h1 h2
      _ = 2 * t * (spec.active.card + 1) := by ring
      _ ≤ T := hT
  -- Locality: `matchedPhase spec rec z` depends ONLY on `rec` restricted to `closedNbhd spec z`!
  let defaultRec : MatchRec e_q := ⟨fun _ => 0, false, false⟩
  let extendRec : ({v // v ∈ U} → MatchRec e_q) → (HalfFilled n → MatchRec e_q) :=
    fun r x => if hx : x ∈ U then r ⟨x, hx⟩ else defaultRec
  have hlocal : ∀ (rec₁ rec₂ : HalfFilled n → MatchRec e_q) (z : HalfFilled n),
      (∀ w ∈ closedNbhd spec z, rec₁ w = rec₂ w) →
      matchedPhase spec rec₁ z = matchedPhase spec rec₂ z := by
    intro rec₁ rec₂ z hagree
    have hsel_iff : ∀ s ∈ spec.active, edgeSelected spec rec₁ s z ↔ edgeSelected spec rec₂ s z := by
      intro s hs
      unfold edgeSelected
      have hz := hagree z (mem_closedNbhd_self spec z)
      constructor <;> rintro ⟨_, hc1, hc2, hor⟩ <;> refine ⟨hs, ?_, ?_, ?_⟩
      · rwa [← hz]
      · have hfl : flipEdgeHF s z ∈ closedNbhd spec z :=
          (mem_closedNbhd_iff spec z _).mpr (Or.inr ⟨s, hs, hor.elim (Or.inl ∘ And.left) (Or.inr ∘ And.left), rfl⟩)
        rwa [← hagree _ hfl]
      · rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; exact ⟨h1, by rwa [← hz]⟩
        · right
          have hfl : flipEdgeHF s z ∈ closedNbhd spec z :=
            (mem_closedNbhd_iff spec z _).mpr (Or.inr ⟨s, hs, Or.inr h1, rfl⟩)
          exact ⟨h1, by rwa [← hagree _ hfl]⟩
      · rwa [hz]
      · have hfl : flipEdgeHF s z ∈ closedNbhd spec z :=
          (mem_closedNbhd_iff spec z _).mpr (Or.inr ⟨s, hs, hor.elim (Or.inl ∘ And.left) (Or.inr ∘ And.left), rfl⟩)
        rwa [hagree _ hfl]
      · rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; exact ⟨h1, by rwa [hz]⟩
        · right
          have hfl : flipEdgeHF s z ∈ closedNbhd spec z :=
            (mem_closedNbhd_iff spec z _).mpr (Or.inr ⟨s, hs, Or.inr h1, rfl⟩)
          exact ⟨h1, by rwa [hagree _ hfl]⟩
    have hex_iff : (∃ s ∈ spec.active, isEdgeTgt s z.1 ∧ edgeSelected spec rec₁ s z) ↔
        (∃ s ∈ spec.active, isEdgeTgt s z.1 ∧ edgeSelected spec rec₂ s z) :=
      exists_congr fun s => and_congr_right fun hs => and_congr_right fun _ => hsel_iff s hs
    unfold matchedPhase matchedRep matchedEdgeFactor
    by_cases h1 : ∃ s ∈ spec.active, isEdgeTgt s z.1 ∧ edgeSelected spec rec₁ s z
    · have h2 := hex_iff.mp h1
      rw [dite_eq_left h1, dite_eq_left h2, dite_eq_left h1, dite_eq_left h2]
      have hch : Classical.choose h1 = Classical.choose h2 := by
        rcases Classical.choose_spec h1 with ⟨hs1, _, hsel1⟩
        rcases Classical.choose_spec h2 with ⟨_, _, hsel2⟩
        exact edgeSelected_unique spec rec₂ ((hsel_iff _ hs1).mp hsel1) hsel2
      rw [hch]
      rcases Classical.choose_spec h2 with ⟨hs2, ht2, _⟩
      have hfl : flipEdgeHF (Classical.choose h2) z ∈ closedNbhd spec z :=
        (mem_closedNbhd_iff spec z _).mpr (Or.inr ⟨_, hs2, Or.inr ht2, rfl⟩)
      rw [hagree _ hfl]
    · have h2 : ¬ ∃ s ∈ spec.active, isEdgeTgt s z.1 ∧ edgeSelected spec rec₂ s z := mt hex_iff.mpr h1
      rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h1, dite_eq_right h2, hagree z (mem_closedNbhd_self spec z)]
  -- Replace polynomial seed `c` by fully independent uniform records on `U` via `polyMatchRec_t_wise_independent`!
  let eU : {v // v ∈ U} ≃ Fin U.card := Fintype.equivFinOfCardEq (Fintype.card_coe U)
  have hpoly_ind := polyMatchRec_t_wise_independent (e_q := e_q) hn hb hU_card
    (fun i => (eU.symm i).1) (fun i j h => eU.symm.injective (Subtype.ext h))
  have hprod_unif_U : probMap (fun (c : Fin T → GaloisField 2 n) (v : {v // v ∈ U}) => polyMatchRec hn hb c v.1)
      (ProbDistribution.uniform (α := Fin T → GaloisField 2 n)) =
      ProbDistribution.uniform (α := {v // v ∈ U} → MatchRec e_q) := by
    let e_fun : (Fin U.card → MatchRec e_q) ≃ ({v // v ∈ U} → MatchRec e_q) :=
      Equiv.arrowCongr eU.symm (Equiv.refl _)
    have hcomp_eq : (fun (c : Fin T → GaloisField 2 n) (v : {v // v ∈ U}) => polyMatchRec hn hb c v.1) =
        e_fun ∘ (fun c i => polyMatchRec hn hb c (eU.symm i).1) := by
      funext c v
      simp only [Function.comp_def, e_fun, Equiv.arrowCongr_apply, Equiv.refl_apply,
        Equiv.symm_symm, eU.symm_apply_apply]
    have hmap_e : probMap (e_fun ∘ (fun c i => polyMatchRec hn hb c (eU.symm i).1))
        (ProbDistribution.uniform (α := Fin T → GaloisField 2 n)) =
        probMap e_fun (probMap (fun c i => polyMatchRec hn hb c (eU.symm i).1)
          (ProbDistribution.uniform (α := Fin T → GaloisField 2 n))) := by
      ext r; rw [probMap_apply, probMap_apply]
      simp_rw [probMap_apply]
      simp only [Finset.sum_filter]
      rw [Finset.sum_eq_single (e_fun.symm r)]
      · simp only [Equiv.apply_symm_apply, ↓reduceIte]
        refine Finset.sum_congr rfl fun c _ => ?_
        by_cases hc : (fun i => polyMatchRec hn hb c (eU.symm i).1) = e_fun.symm r
        · rw [ite_eq_left (by simp [hc]), ite_eq_left hc]
        · rw [ite_eq_right (fun h => hc (e_fun.injective (h.trans (e_fun.apply_symm_apply r).symm))), ite_eq_right hc]
      · intro b _ hb; rw [ite_eq_right (fun h => hb (e_fun.injective (h.trans (e_fun.apply_symm_apply r).symm)))]
      · simp
    rw [hcomp_eq, hmap_e, hpoly_ind]
    ext r
    rw [probMap_apply, ProbDistribution.uniform_def]
    simp only [Finset.sum_filter]
    rw [Finset.sum_eq_single (e_fun.symm r)]
    · rw [ite_eq_left (e_fun.apply_symm_apply r), probProdPi_apply]
      simp only [ProbDistribution.uniform_def, Finset.prod_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, one_div, inv_pow, Nat.cast_pow]
    · intro b _ hb; rw [ite_eq_right (fun h => hb (e_fun.injective (h.trans (e_fun.apply_symm_apply r).symm)))]
    · simp
  have hexp_indep : probExpect (ProbDistribution.uniform (α := Fin T → GaloisField 2 n))
        (fun c => ∏ a : Fin t, matchedPhase spec (polyMatchRec hn hb c) (row a) *
          matchedPhase spec (polyMatchRec hn hb c) (col a)) =
      probExpect (ProbDistribution.uniform (α := {v // v ∈ U} → MatchRec e_q))
        (fun r => ∏ a : Fin t, matchedPhase spec (extendRec r) (row a) *
          matchedPhase spec (extendRec r) (col a)) := by
    have hcongr : ∀ c : Fin T → GaloisField 2 n,
        (∏ a : Fin t, matchedPhase spec (polyMatchRec hn hb c) (row a) *
          matchedPhase spec (polyMatchRec hn hb c) (col a)) =
        (∏ a : Fin t, matchedPhase spec (extendRec (fun v => polyMatchRec hn hb c v.1)) (row a) *
          matchedPhase spec (extendRec (fun v => polyMatchRec hn hb c v.1)) (col a)) := by
      intro c
      refine Finset.prod_congr rfl fun a _ => ?_
      have hr : matchedPhase spec (polyMatchRec hn hb c) (row a) =
          matchedPhase spec (extendRec (fun v => polyMatchRec hn hb c v.1)) (row a) :=
        hlocal _ _ (row a) fun w hw => by
          have hwU : w ∈ U := Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, hw⟩)
          simp [extendRec, hwU]
      have hc : matchedPhase spec (polyMatchRec hn hb c) (col a) =
          matchedPhase spec (extendRec (fun v => polyMatchRec hn hb c v.1)) (col a) :=
        hlocal _ _ (col a) fun w hw => by
          have hwU : w ∈ U := Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, hw⟩)
          simp [extendRec, hwU]
      rw [hr, hc]
    simp_rw [hcongr]
    have hpm := probExpect_map
      (fun (c : Fin T → GaloisField 2 n) (v : {v // v ∈ U}) => polyMatchRec hn hb c v.1)
      (ProbDistribution.uniform (α := Fin T → GaloisField 2 n))
      (fun r => ∏ a : Fin t, matchedPhase spec (extendRec r) (row a) *
        matchedPhase spec (extendRec r) (col a))
    rw [hprod_unif_U] at hpm
    exact hpm.symm
  -- Split `r : U → MatchRec e_q` into independent `(cb : U → CB)` and `(sgn : U → Bool)`!
  let CB := (Fin e_q → ZMod 2) × Bool
  let mkRec : ({v // v ∈ U} → CB) → ({v // v ∈ U} → Bool) → (HalfFilled n → MatchRec e_q) :=
    fun cb sgn x => if hx : x ∈ U then ⟨(cb ⟨x, hx⟩).1, (cb ⟨x, hx⟩).2, sgn ⟨x, hx⟩⟩ else defaultRec
  let e_split : ({v // v ∈ U} → MatchRec e_q) ≃ ({v // v ∈ U} → CB) × ({v // v ∈ U} → Bool) :=
    { toFun := fun r => (fun v => ((r v).color, (r v).bit), fun v => (r v).sign)
      invFun := fun ⟨cb, sgn⟩ v => ⟨(cb v).1, (cb v).2, sgn v⟩
      left_inv := fun r => by funext v; rfl
      right_inv := fun ⟨cb, sgn⟩ => rfl }
  -- Notice `matchedRep` and `matchedEdgeFactor` for `mkRec cb sgn` depend ONLY on `cb` (not `sgn`!):
  have hrep_indep_sgn : ∀ (cb : {v // v ∈ U} → CB) (s₁ s₂ : {v // v ∈ U} → Bool) (z : HalfFilled n),
      matchedRep spec (mkRec cb s₁) z = matchedRep spec (mkRec cb s₂) z ∧
      matchedEdgeFactor spec (mkRec cb s₁) z = matchedEdgeFactor spec (mkRec cb s₂) z := by
    intro cb s₁ s₂ z
    have hsel : ∀ s : StarDouble n, edgeSelected spec (mkRec cb s₁) s z ↔ edgeSelected spec (mkRec cb s₂) s z := by
      intro s; unfold edgeSelected mkRec
      by_cases h1 : z ∈ U <;> by_cases h2 : flipEdgeHF s z ∈ U <;> simp [h1, h2]
    have hex : (∃ s ∈ spec.active, isEdgeTgt s z.1 ∧ edgeSelected spec (mkRec cb s₁) s z) ↔
        (∃ s ∈ spec.active, isEdgeTgt s z.1 ∧ edgeSelected spec (mkRec cb s₂) s z) :=
      exists_congr fun s => and_congr_right fun _ => and_congr_right fun _ => hsel s
    constructor
    · unfold matchedRep
      by_cases h1 : ∃ s ∈ spec.active, isEdgeTgt s z.1 ∧ edgeSelected spec (mkRec cb s₁) s z
      · have h2 := hex.mp h1; rw [dite_eq_left h1, dite_eq_left h2]
        have hch : Classical.choose h1 = Classical.choose h2 :=
          edgeSelected_unique spec (mkRec cb s₂) ((hsel _).mp (Classical.choose_spec h1).2.2)
            (Classical.choose_spec h2).2.2
        rw [hch]
      · rw [dite_eq_right h1, dite_eq_right (mt hex.mpr h1)]
    · unfold matchedEdgeFactor
      by_cases h1 : ∃ s ∈ spec.active, isEdgeTgt s z.1 ∧ edgeSelected spec (mkRec cb s₁) s z
      · have h2 := hex.mp h1; rw [dite_eq_left h1, dite_eq_left h2]
        have hch : Classical.choose h1 = Classical.choose h2 :=
          edgeSelected_unique spec (mkRec cb s₂) ((hsel _).mp (Classical.choose_spec h1).2.2)
            (Classical.choose_spec h2).2.2
        rw [hch]
      · rw [dite_eq_right h1, dite_eq_right (mt hex.mpr h1)]
  -- Check whether there exists a permutation `σ : Equiv.Perm (Fin t)` with `∀ a, col (σ a) ∈ closedNbhd (row a)`!
  -- Because `row` is `IsFarRow`, such a `σ` is UNIQUE if it exists!
  have hσ_uniq : ∀ σ₁ σ₂ : Equiv.Perm (Fin t),
      (∀ a : Fin t, col (σ₁ a) ∈ closedNbhd spec (row a)) →
      (∀ a : Fin t, col (σ₂ a) ∈ closedNbhd spec (row a)) → σ₁ = σ₂ := by
    intro σ₁ σ₂ h1 h2
    refine Equiv.ext fun a => ?_
    by_contra hne
    have hdisj := hfar a (σ₂.symm (σ₁ a)) (fun h => hne (by
      have := congrArg σ₂ h; simpa using this.symm))
    have hm1 : col (σ₁ a) ∈ closedNbhd spec (row a) := h1 a
    have hm2 : col (σ₁ a) ∈ closedNbhd spec (row (σ₂.symm (σ₁ a))) := by
      simpa using h2 (σ₂.symm (σ₁ a))
    exact Finset.disjoint_left.mp hdisj hm1 hm2
  -- Entry formula for `symWeight t ρ`:
  have hW_entry : (symWeight t ρ).mat row col =
      ∑ σ : Equiv.Perm (Fin t), ∏ a : Fin t, ρ.m (row a) (col (σ a)) := by
    rw [symWeight_mat_eq_sum]
    simp only [Matrix.sum_apply, Matrix.mul_apply, permMat]
    refine Finset.sum_bij (fun π _ => π⁻¹) (fun _ _ => Finset.mem_univ _)
      (fun π₁ _ π₂ _ h => inv_injective h) (fun σ _ => ⟨σ⁻¹, Finset.mem_univ _, inv_inv σ⟩) ?_
    intro π _
    rw [Finset.sum_eq_single (row ∘ π)]
    · rw [ite_eq_left rfl, one_mul]
      change (∏ a : Fin t, ρ.m (row (π a)) (col a)) = ∏ a : Fin t, ρ.m (row a) (col (π⁻¹ a))
      refine (Equiv.prod_comp π⁻¹ (fun a => ρ.m (row (π a)) (col a))).symm.trans ?_
      refine Finset.prod_congr rfl fun a _ => by simp
    · intro z _ hz; rw [ite_eq_right (Ne.symm hz), zero_mul]
    · simp
  -- Every entry `ρ.m x y` vanishes outside `y ∈ closedNbhd spec x`!
  have hρ_zero_outside : ∀ x y : HalfFilled n, y ∉ closedNbhd spec x → ρ.m x y = 0 := by
    intro x y hnot
    have hxy : x ≠ y := fun h => hnot (h ▸ mem_closedNbhd_self spec x)
    simp only [ρ, perturbState, MState.m, perturbOp, HermitianMat.mat_smul, HermitianMat.mat_add,
      HermitianMat.mat_one, HermitianMat.mat_finset_sum, Matrix.smul_apply, Matrix.add_apply,
      Matrix.one_apply, Matrix.sum_apply, ite_eq_right hxy, zero_add]
    have hsum0 : ∑ s : StarDouble n, spec.weight s • (starG n s).mat x y = 0 := by
      refine Finset.sum_eq_zero fun s _ => ?_
      simp only [starG_apply]
      by_cases hs : s ∈ spec.active
      · by_cases hcond : (isEdgeSrc s x.1 ∨ isEdgeTgt s x.1) ∧ y.1 = flip4 s x.1
        · exfalso
          exact hnot ((mem_closedNbhd_iff spec x y).mpr (Or.inr ⟨s, hs, hcond.1,
            Subtype.ext (show y.1 = (flipEdgeHF s x).1 by rw [flipEdgeHF_val s x hcond.1]; exact hcond.2)⟩))
        · rw [ite_eq_right hcond, smul_zero]
      · simp [ColoredMatchingSpec.weight, hs]
    rw [hsum0, smul_zero]
  -- Evaluate the average over `sgn : U → Bool` for fixed `cb`:
  let sgn0 : {v // v ∈ U} → Bool := fun _ => false
  have hsgn_avg : ∀ cb : {v // v ∈ U} → CB,
      probExpect (ProbDistribution.uniform (α := {v // v ∈ U} → Bool)) (fun sgn =>
        ∏ a : Fin t, matchedPhase spec (mkRec cb sgn) (row a) *
          matchedPhase spec (mkRec cb sgn) (col a)) =
      (if ∃ σ : Equiv.Perm (Fin t), ∀ a : Fin t,
          matchedRep spec (mkRec cb sgn0) (col (σ a)) = matchedRep spec (mkRec cb sgn0) (row a)
       then ∏ a : Fin t, matchedEdgeFactor spec (mkRec cb sgn0) (row a) *
            matchedEdgeFactor spec (mkRec cb sgn0) (col a)
       else 0) := by
    intro cb
    let rep : HalfFilled n → HalfFilled n := matchedRep spec (mkRec cb sgn0)
    let efac : HalfFilled n → ℝ := matchedEdgeFactor spec (mkRec cb sgn0)
    have hrep_in_U : ∀ a : Fin t, rep (row a) ∈ U ∧ rep (col a) ∈ U := fun a =>
      ⟨Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, matchedRep_mem_closedNbhd spec _ _⟩),
       Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, matchedRep_mem_closedNbhd spec _ _⟩)⟩
    have hrep_inj : Function.Injective (fun a : Fin t => (⟨rep (row a), (hrep_in_U a).1⟩ : {v // v ∈ U})) := by
      intro a b hab
      by_contra hne
      have hdisj := hfar a b hne
      have hm1 : rep (row a) ∈ closedNbhd spec (row a) := matchedRep_mem_closedNbhd spec _ _
      have hm2 : rep (row a) ∈ closedNbhd spec (row b) := by
        have hval : rep (row a) = rep (row b) := congrArg Subtype.val hab
        rw [hval]; exact matchedRep_mem_closedNbhd spec _ _
      exact Finset.disjoint_left.mp hdisj hm1 hm2
    have hfactor : ∀ sgn : {v // v ∈ U} → Bool,
        (∏ a : Fin t, matchedPhase spec (mkRec cb sgn) (row a) *
          matchedPhase spec (mkRec cb sgn) (col a)) =
        (∏ a : Fin t, efac (row a) * efac (col a)) *
        (∏ a : Fin t, boolSign (sgn ⟨rep (row a), (hrep_in_U a).1⟩) *
          boolSign (sgn ⟨rep (col a), (hrep_in_U a).2⟩)) := by
      intro sgn
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun a _ => ?_
      have h1 := hrep_indep_sgn cb sgn sgn0 (row a)
      have h2 := hrep_indep_sgn cb sgn sgn0 (col a)
      unfold matchedPhase
      rw [h1.1, h1.2, h2.1, h2.2]
      have hs1 : (mkRec cb sgn (rep (row a))).sign = sgn ⟨rep (row a), (hrep_in_U a).1⟩ := by
        simp [mkRec, (hrep_in_U a).1]
      have hs2 : (mkRec cb sgn (rep (col a))).sign = sgn ⟨rep (col a), (hrep_in_U a).2⟩ := by
        simp [mkRec, (hrep_in_U a).2]
      rw [hs1, hs2]; ring
    simp_rw [hfactor, probExpect_smul]
    -- Apply `expect_boolSign_prod_eq_ite` to the `2 * t` sign indices!
    let idx : Fin (t + t) → {v // v ∈ U} := fun i =>
      if h : i.val < t then ⟨rep (row ⟨i.val, h⟩), (hrep_in_U ⟨i.val, h⟩).1⟩
      else ⟨rep (col ⟨i.val - t, by omega⟩), (hrep_in_U ⟨i.val - t, by omega⟩).2⟩
    have hprod_idx : ∀ sgn : {v // v ∈ U} → Bool,
        (∏ a : Fin t, boolSign (sgn ⟨rep (row a), (hrep_in_U a).1⟩) *
          boolSign (sgn ⟨rep (col a), (hrep_in_U a).2⟩)) =
        ∏ i : Fin (t + t), boolSign (sgn (idx i)) := by
      intro sgn
      rw [Finset.prod_mul_distrib, Fin.prod_univ_add]
      congr 1
      · refine Finset.prod_congr rfl fun a _ => by simp [idx, a.isLt]
      · refine Finset.prod_congr rfl fun a _ => by simp [idx]
    simp_rw [hprod_idx, expect_boolSign_prod_eq_ite]
    -- Parity iff `∃ σ : Perm (Fin t), ∀ a, rep (col (σ a)) = rep (row a)` (same bijection as `lem_sym_transfer_real`!)
    have hiff : (∀ v : {v // v ∈ U}, Even (Finset.univ.filter (fun i : Fin (t + t) => idx i = v)).card) ↔
        ∃ σ : Equiv.Perm (Fin t), ∀ a : Fin t, rep (col (σ a)) = rep (row a) := by
      have hcnt : ∀ v : {v // v ∈ U},
          (Finset.univ.filter (fun i : Fin (t + t) => idx i = v)).card =
            (Finset.univ.filter (fun a : Fin t => (⟨rep (row a), (hrep_in_U a).1⟩ : {v // v ∈ U}) = v)).card +
            (Finset.univ.filter (fun a : Fin t => (⟨rep (col a), (hrep_in_U a).2⟩ : {v // v ∈ U}) = v)).card := by
        intro v
        rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Fin.sum_univ_add]
        congr 1
        · refine Finset.sum_congr rfl fun a _ => by simp [idx, a.isLt]
        · refine Finset.sum_congr rfl fun a _ => by simp [idx]
      have hrow_cnt : ∀ v : {v // v ∈ U},
          (Finset.univ.filter (fun a : Fin t => (⟨rep (row a), (hrep_in_U a).1⟩ : {v // v ∈ U}) = v)).card =
            if ∃ a : Fin t, (⟨rep (row a), (hrep_in_U a).1⟩ : {v // v ∈ U}) = v then 1 else 0 := by
        intro v
        by_cases h : ∃ a : Fin t, (⟨rep (row a), (hrep_in_U a).1⟩ : {v // v ∈ U}) = v
        · rcases h with ⟨a₀, ha₀⟩
          rw [ite_eq_left ⟨a₀, ha₀⟩]
          have hf : Finset.univ.filter (fun a : Fin t => (⟨rep (row a), (hrep_in_U a).1⟩ : {v // v ∈ U}) = v) = {a₀} := by
            ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun ha => hrep_inj (ha.trans ha₀.symm), fun h => h ▸ ha₀⟩
          rw [hf, Finset.card_singleton]
        · rw [ite_eq_right h]
          have hf : Finset.univ.filter (fun a : Fin t => (⟨rep (row a), (hrep_in_U a).1⟩ : {v // v ∈ U}) = v) = ∅ := by
            ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
            intro ha; exact h ⟨a, ha⟩
          rw [hf, Finset.card_empty]
      constructor
      · intro hall
        have hge1 : ∀ a : Fin t,
            1 ≤ (Finset.univ.filter (fun b : Fin t => (⟨rep (col b), (hrep_in_U b).2⟩ : {v // v ∈ U}) =
              ⟨rep (row a), (hrep_in_U a).1⟩)).card := by
          intro a
          have he := hall ⟨rep (row a), (hrep_in_U a).1⟩
          rw [hcnt, hrow_cnt, ite_eq_left ⟨a, rfl⟩] at he
          by_contra hlt; push Not at hlt
          have h0 : (Finset.univ.filter (fun b : Fin t => (⟨rep (col b), (hrep_in_U b).2⟩ : {v // v ∈ U}) =
              ⟨rep (row a), (hrep_in_U a).1⟩)).card = 0 := by omega
          rw [h0, add_zero] at he; exact Nat.not_even_one he
        have hex : ∀ a : Fin t, ∃ b : Fin t, rep (col b) = rep (row a) := fun a => by
          obtain ⟨b, hb⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one (hge1 a))
          exact ⟨b, congrArg Subtype.val (Finset.mem_filter.mp hb).2⟩
        choose g hg using hex
        have hg_inj : Function.Injective g := fun a₁ a₂ heq =>
          hrep_inj (Subtype.ext (by dsimp only; rw [← hg a₁, ← hg a₂, heq]))
        exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj), hg⟩
      · rintro ⟨σ, hσ⟩ v
        rw [hcnt]
        have hbij : (Finset.univ.filter (fun b : Fin t => (⟨rep (col b), (hrep_in_U b).2⟩ : {v // v ∈ U}) = v)).card =
            (Finset.univ.filter (fun a : Fin t => (⟨rep (row a), (hrep_in_U a).1⟩ : {v // v ∈ U}) = v)).card :=
          Finset.card_bij (fun b _ => σ.symm b)
            (fun b hb => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext (by
              have h1 := hσ (σ.symm b); rw [σ.apply_symm_apply] at h1
              exact h1.symm.trans (congrArg Subtype.val (Finset.mem_filter.mp hb).2))⟩)
            (fun _ _ _ _ h => σ.symm.injective h)
            (fun a ha => ⟨σ a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext (by
              change rep (col (σ a)) = v.1
              rw [hσ a]; exact congrArg Subtype.val (Finset.mem_filter.mp ha).2)⟩, σ.symm_apply_apply a⟩)
        rw [hbij]; exact ⟨_, rfl⟩
    by_cases h : ∃ σ : Equiv.Perm (Fin t), ∀ a : Fin t, rep (col (σ a)) = rep (row a)
    · rw [ite_eq_left h, ite_eq_left (hiff.mpr h), mul_one]
    · rw [ite_eq_right h, ite_eq_right (mt hiff.mp h), mul_zero]
  -- Split `probExpect` over `U → MatchRec e_q` into outer `cb` and inner `sgn`:
  have hsplit_cb_sgn : probExpect (ProbDistribution.uniform (α := {v // v ∈ U} → MatchRec e_q))
        (fun r => ∏ a : Fin t, matchedPhase spec (extendRec r) (row a) *
          matchedPhase spec (extendRec r) (col a)) =
      probExpect (ProbDistribution.uniform (α := {v // v ∈ U} → CB)) (fun cb =>
        if ∃ σ : Equiv.Perm (Fin t), ∀ a : Fin t,
            matchedRep spec (mkRec cb sgn0) (col (σ a)) = matchedRep spec (mkRec cb sgn0) (row a)
        then ∏ a : Fin t, matchedEdgeFactor spec (mkRec cb sgn0) (row a) *
             matchedEdgeFactor spec (mkRec cb sgn0) (col a)
        else 0) := by
    unfold probExpect
    rw [← Equiv.sum_comp e_split.symm, Fintype.sum_prod_type]
    have hcard_eq : (Fintype.card ({v // v ∈ U} → MatchRec e_q) : ℝ) =
        (Fintype.card ({v // v ∈ U} → CB) : ℝ) * (Fintype.card ({v // v ∈ U} → Bool) : ℝ) := by
      rw [Fintype.card_congr e_split, Fintype.card_prod, Nat.cast_mul]
    refine Finset.sum_congr rfl fun cb _ => ?_
    dsimp only
    rw [← hsgn_avg cb]
    unfold probExpect
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun sgn _ => ?_
    have hext : extendRec (e_split.symm (cb, sgn)) = mkRec cb sgn := by
      funext x; simp [extendRec, mkRec, e_split]
    rw [hext]
    simp only [ProbDistribution.uniform_def, Finset.card_univ, one_div]
    rw [hcard_eq, mul_inv, mul_assoc]
  -- Now split on whether there exists `σ : Equiv.Perm (Fin t)` with `∀ a, col (σ a) ∈ closedNbhd (row a)`!
  rw [hV_eq, hexp_indep, hsplit_cb_sgn, hW_entry]
  by_cases hσ_ex : ∃ σ : Equiv.Perm (Fin t), ∀ a : Fin t, col (σ a) ∈ closedNbhd spec (row a)
  · rcases hσ_ex with ⟨σ₀, hσ₀⟩
    -- RHS: only `σ₀` can be nonzero!
    have hW_single : (∑ σ : Equiv.Perm (Fin t), ∏ a : Fin t, ρ.m (row a) (col (σ a))) =
        ∏ a : Fin t, ρ.m (row a) (col (σ₀ a)) := by
      rw [Finset.sum_eq_single σ₀]
      · intro σ _ hne
        have hex_out : ∃ a : Fin t, col (σ a) ∉ closedNbhd spec (row a) := by
          by_contra hall; push Not at hall; exact hne (hσ_uniq σ σ₀ hall hσ₀)
        rcases hex_out with ⟨a, ha⟩
        exact Finset.prod_eq_zero (Finset.mem_univ a) (hρ_zero_outside _ _ ha)
      · simp
    rw [hW_single]
    -- LHS: for every `cb`, the `∃ σ` condition is equivalent to `∀ a, rep (col (σ₀ a)) = rep (row a)`,
    -- and the product `∏_a efac(row a) * efac(col a)` equals `∏_a efac(row a) * efac(col (σ₀ a))`!
    have hlhs_rew : ∀ cb : {v // v ∈ U} → CB,
        (if ∃ σ : Equiv.Perm (Fin t), ∀ a : Fin t,
            matchedRep spec (mkRec cb sgn0) (col (σ a)) = matchedRep spec (mkRec cb sgn0) (row a)
         then ∏ a : Fin t, matchedEdgeFactor spec (mkRec cb sgn0) (row a) *
              matchedEdgeFactor spec (mkRec cb sgn0) (col a)
         else 0) =
        ∏ a : Fin t,
          (if matchedRep spec (mkRec cb sgn0) (col (σ₀ a)) = matchedRep spec (mkRec cb sgn0) (row a)
           then matchedEdgeFactor spec (mkRec cb sgn0) (row a) *
                matchedEdgeFactor spec (mkRec cb sgn0) (col (σ₀ a))
           else 0) := by
      intro cb
      have hiff : (∃ σ : Equiv.Perm (Fin t), ∀ a : Fin t,
            matchedRep spec (mkRec cb sgn0) (col (σ a)) = matchedRep spec (mkRec cb sgn0) (row a)) ↔
          (∀ a : Fin t, matchedRep spec (mkRec cb sgn0) (col (σ₀ a)) = matchedRep spec (mkRec cb sgn0) (row a)) := by
        constructor
        · rintro ⟨σ, hσ⟩
          have hσ_in : ∀ a : Fin t, col (σ a) ∈ closedNbhd spec (row a) := fun a => by
            rcases (matchedRep_eq_iff spec (mkRec cb sgn0) (row a) (col (σ a))).mp (hσ a).symm with h | ⟨s, hs, hsel, hf⟩
            · exact h ▸ mem_closedNbhd_self spec _
            · exact (mem_closedNbhd_iff spec _ _).mpr (Or.inr ⟨s, hs,
                hsel.2.2.2.elim (Or.inl ∘ And.left) (Or.inr ∘ And.left), hf⟩)
          have hseq := hσ_uniq σ σ₀ hσ_in hσ₀
          subst hseq; exact hσ
        · intro h; exact ⟨σ₀, h⟩
      by_cases hall : ∀ a : Fin t,
          matchedRep spec (mkRec cb sgn0) (col (σ₀ a)) = matchedRep spec (mkRec cb sgn0) (row a)
      · rw [ite_eq_left (hiff.mpr hall)]
        have hperm_prod : (∏ a : Fin t, matchedEdgeFactor spec (mkRec cb sgn0) (row a) *
              matchedEdgeFactor spec (mkRec cb sgn0) (col a)) =
            ∏ a : Fin t, matchedEdgeFactor spec (mkRec cb sgn0) (row a) *
              matchedEdgeFactor spec (mkRec cb sgn0) (col (σ₀ a)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
          congr 1
          exact (Equiv.prod_comp σ₀ (fun a => matchedEdgeFactor spec (mkRec cb sgn0) (col a))).symm
        rw [hperm_prod]
        refine Finset.prod_congr rfl fun a _ => (ite_eq_left (hall a)).symm
      · rw [ite_eq_right (mt hiff.mp hall)]
        push Not at hall
        rcases hall with ⟨a₀, ha₀⟩
        exact (Finset.prod_eq_zero (Finset.mem_univ a₀) (ite_eq_right ha₀)).symm
    simp_rw [hlhs_rew]
    -- Partition `U` into pairwise disjoint blocks `B a = closedNbhd spec (row a)` plus `U_rem`!
    let B : Fin t → Finset (HalfFilled n) := fun a => closedNbhd spec (row a)
    let U_allB : Finset (HalfFilled n) := Finset.univ.biUnion B
    let U_rem : Finset (HalfFilled n) := U \ U_allB
    have hB_sub : ∀ a : Fin t, B a ⊆ U := fun a w hw =>
      Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, hw⟩)
    have hU_rem_sub : U_rem ⊆ U := Finset.sdiff_subset
    have hU_part : ∀ v : {v // v ∈ U}, v.1 ∈ U_rem ∨ ∃ a : Fin t, v.1 ∈ B a := by
      intro ⟨v, hv⟩
      by_cases h : v ∈ U_allB
      · right; rcases Finset.mem_biUnion.mp h with ⟨a, _, ha⟩; exact ⟨a, ha⟩
      · left; exact Finset.mem_sdiff.mpr ⟨hv, h⟩
    -- Equivalence `({v // v ∈ U} → CB) ≃ ({v // v ∈ U_rem} → CB) × (∀ a : Fin t, {v // v ∈ B a} → CB)`:
    let e_part : ({v // v ∈ U} → CB) ≃
        ({v // v ∈ U_rem} → CB) × (∀ a : Fin t, {v // v ∈ B a} → CB) :=
      { toFun := fun cb => (fun v => cb ⟨v.1, hU_rem_sub v.2⟩, fun a v => cb ⟨v.1, hB_sub a v.2⟩)
        invFun := fun ⟨c_rem, c_B⟩ v =>
          if h : v.1 ∈ U_rem then c_rem ⟨v.1, h⟩
          else
            have hex : ∃ a : Fin t, v.1 ∈ B a := (hU_part v).resolve_left h
            c_B (Classical.choose hex) ⟨v.1, Classical.choose_spec hex⟩
        left_inv := fun cb => by
          funext v; dsimp only
          by_cases h : v.1 ∈ U_rem
          · rw [dite_eq_left h]
          · rw [dite_eq_right h]
        right_inv := fun ⟨c_rem, c_B⟩ =>
          Prod.ext
            (funext fun v => by dsimp only; rw [dite_eq_left v.2])
            (funext fun a => funext fun v => by
              dsimp only
              have hnot : v.1 ∉ U_rem := fun h =>
                (Finset.mem_sdiff.mp h).2 (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, v.2⟩)
              rw [dite_eq_right hnot]
              have hch : Classical.choose ((hU_part ⟨v.1, hB_sub a v.2⟩).resolve_left hnot) = a := by
                by_contra hne
                exact Finset.disjoint_left.mp (hfar _ a hne)
                  (Classical.choose_spec ((hU_part ⟨v.1, hB_sub a v.2⟩).resolve_left hnot)) v.2
              generalize_proofs hp1 hp2
              revert hp2
              rw [hch]
              intro _
              rfl) }
    -- Per-coordinate factor `g_a : ({v // v ∈ B a} → CB) → ℝ` depending ONLY on `B a`:
    have hcoord_eq : ∀ (a : Fin t),
        ∃ g : ({v // v ∈ B a} → CB) → ℝ,
          (∀ cb : {v // v ∈ U} → CB,
            (if matchedRep spec (mkRec cb sgn0) (col (σ₀ a)) = matchedRep spec (mkRec cb sgn0) (row a)
             then matchedEdgeFactor spec (mkRec cb sgn0) (row a) *
                  matchedEdgeFactor spec (mkRec cb sgn0) (col (σ₀ a))
             else 0) = g (fun v => cb ⟨v.1, hB_sub a v.2⟩)) ∧
          probExpect (ProbDistribution.uniform (α := {v // v ∈ B a} → CB)) g =
            ((perturbOp n spec.weight).mat (row a) (col (σ₀ a))).re := by
      intro a
      by_cases heq : col (σ₀ a) = row a
      · refine ⟨fun _ => 1, fun cb => ?_, ?_⟩
        · rw [heq, ite_eq_left rfl, ← sq, matchedEdgeFactor_sq]
        · rw [probExpect_const, heq]
          simp only [perturbOp, HermitianMat.mat_add, HermitianMat.mat_one, HermitianMat.mat_finset_sum,
            Matrix.add_apply, Matrix.one_apply, Matrix.sum_apply, ↓reduceIte, Complex.add_re,
            Complex.one_re, Complex.re_sum]
          have h0 : ∑ s : StarDouble n, ((spec.weight s • starG n s).mat (row a) (row a)).re = 0 := by
            refine Finset.sum_eq_zero fun s _ => ?_
            simp only [HermitianMat.mat_smul, Matrix.smul_apply, starG_apply, Complex.real_smul]
            have hne : (row a).1 ≠ flip4 s (row a).1 := (flip4_ne_self s (row a).1).symm
            simp [hne]
          rw [h0, add_zero]
      · -- `col (σ₀ a) ≠ row a`: unique `s_a ∈ spec.active` with `col (σ₀ a) = flipEdgeHF s_a (row a)`!
        have hex_s : ∃ s ∈ spec.active, (isEdgeSrc s (row a).1 ∨ isEdgeTgt s (row a).1) ∧
            col (σ₀ a) = flipEdgeHF s (row a) :=
          ((mem_closedNbhd_iff spec (row a) (col (σ₀ a))).mp (hσ₀ a)).resolve_left heq
        rcases hex_s with ⟨sa, hsa, hst_a, hcol_fl⟩
        have hcol_val : (col (σ₀ a)).1 = flip4 sa (row a).1 :=
          (congrArg Subtype.val hcol_fl).trans (flipEdgeHF_val sa (row a) hst_a)
        have hra_mem : row a ∈ B a := mem_closedNbhd_self spec (row a)
        have hca_mem : col (σ₀ a) ∈ B a := hσ₀ a
        let g : ({v // v ∈ B a} → CB) → ℝ := fun f =>
          if (f ⟨row a, hra_mem⟩).1 = spec.colorOf sa ∧ (f ⟨col (σ₀ a), hca_mem⟩).1 = spec.colorOf sa ∧
              (spec.isDouble sa = true ∨
                (if isEdgeSrc sa (row a).1 then (f ⟨row a, hra_mem⟩).2 else (f ⟨col (σ₀ a), hca_mem⟩).2) = true)
          then doubleEdgeSign sa (row a).1 else 0
        refine ⟨g, ?_, ?_⟩
        · intro cb
          have hsel_iff : matchedRep spec (mkRec cb sgn0) (col (σ₀ a)) = matchedRep spec (mkRec cb sgn0) (row a) ↔
              edgeSelected spec (mkRec cb sgn0) sa (row a) := by
            rw [eq_comm, matchedRep_eq_iff]
            constructor
            · rintro (h | ⟨s', _, hsel', hfl'⟩)
              · exact False.elim (heq h.symm)
              · have hst' : isEdgeSrc s' (row a).1 ∨ isEdgeTgt s' (row a).1 :=
                  hsel'.2.2.2.elim (Or.inl ∘ And.left) (Or.inr ∘ And.left)
                have hs_eq : s' = sa := starDouble_eq_of_flip4_eq
                  ((flipEdgeHF_val s' (row a) hst').symm.trans ((congrArg Subtype.val hfl').symm.trans hcol_val))
                rwa [← hs_eq]
            · intro hsel; exact Or.inr ⟨sa, hsa, hsel, hcol_fl⟩
          have hcond_iff : edgeSelected spec (mkRec cb sgn0) sa (row a) ↔
              (cb ⟨row a, hB_sub a hra_mem⟩).1 = spec.colorOf sa ∧
              (cb ⟨col (σ₀ a), hB_sub a hca_mem⟩).1 = spec.colorOf sa ∧
              (spec.isDouble sa = true ∨
                (if isEdgeSrc sa (row a).1 then (cb ⟨row a, hB_sub a hra_mem⟩).2
                 else (cb ⟨col (σ₀ a), hB_sub a hca_mem⟩).2) = true) := by
            unfold edgeSelected
            have h1 : (mkRec cb sgn0 (row a)).color = (cb ⟨row a, hB_sub a hra_mem⟩).1 := by
              simp [mkRec, hB_sub a hra_mem]
            have h2 : (mkRec cb sgn0 (flipEdgeHF sa (row a))).color = (cb ⟨col (σ₀ a), hB_sub a hca_mem⟩).1 := by
              rw [← hcol_fl]; simp [mkRec, hB_sub a hca_mem]
            have h3 : (mkRec cb sgn0 (row a)).bit = (cb ⟨row a, hB_sub a hra_mem⟩).2 := by
              simp [mkRec, hB_sub a hra_mem]
            have h4 : (mkRec cb sgn0 (flipEdgeHF sa (row a))).bit = (cb ⟨col (σ₀ a), hB_sub a hca_mem⟩).2 := by
              rw [← hcol_fl]; simp [mkRec, hB_sub a hca_mem]
            rw [h1, h2, h3, h4]
            rcases hst_a with hsrc | htgt
            · have hnt : ¬ isEdgeTgt sa (row a).1 := fun ht => by
                have h01 : (row a).1 ⟨0, sa.zero_lt⟩ = 1 := hsrc.1
                have h00 : (row a).1 ⟨0, sa.zero_lt⟩ = 0 := ht.1
                rw [h01] at h00; exact absurd h00 (by decide)
              simp [hsa, hsrc, hnt]
            · have hns : ¬ isEdgeSrc sa (row a).1 := fun hs => by
                have h01 : (row a).1 ⟨0, sa.zero_lt⟩ = 1 := hs.1
                have h00 : (row a).1 ⟨0, sa.zero_lt⟩ = 0 := htgt.1
                rw [h01] at h00; exact absurd h00 (by decide)
              simp [hsa, htgt, hns]
          dsimp only [g]
          by_cases hsel : edgeSelected spec (mkRec cb sgn0) sa (row a)
          · rw [ite_eq_left (hsel_iff.mpr hsel), ite_eq_left (hcond_iff.mp hsel), hcol_fl]
            exact matchedEdgeFactor_mul_of_selected spec (mkRec cb sgn0) hsel
          · rw [ite_eq_right (mt hsel_iff.mp hsel), ite_eq_right (mt hcond_iff.mpr hsel)]
        · -- Evaluate `E_{f ~ Unif(B a → CB)}[g f]`: isolate `{row a, col (σ₀ a)}` and apply `single_edge_selection_prob`!
          let pairFin : Finset {v // v ∈ B a} := {⟨row a, hra_mem⟩, ⟨col (σ₀ a), hca_mem⟩}
          have hne_sub : (⟨row a, hra_mem⟩ : {v // v ∈ B a}) ≠ ⟨col (σ₀ a), hca_mem⟩ :=
            fun h => heq (congrArg Subtype.val h).symm
          let e_pair : ({v // v ∈ B a} → CB) ≃ (CB × CB) × ({v : {v // v ∈ B a} // v ∉ pairFin} → CB) :=
            { toFun := fun f => ((f ⟨row a, hra_mem⟩, f ⟨col (σ₀ a), hca_mem⟩), fun v => f v.1)
              invFun := fun ⟨⟨p1, p2⟩, rest⟩ v =>
                if h1 : v = ⟨row a, hra_mem⟩ then p1
                else if h2 : v = ⟨col (σ₀ a), hca_mem⟩ then p2
                else rest ⟨v, by simp [pairFin, h1, h2]⟩
              left_inv := fun f => by
                funext v; dsimp only
                split_ifs with h1 h2
                · rw [h1]
                · rw [h2]
                · rfl
              right_inv := fun ⟨⟨p1, p2⟩, rest⟩ =>
                Prod.ext
                  (Prod.ext (by simp) (by simp [hne_sub.symm]))
                  (funext fun v => by
                    have h1 : v.1 ≠ ⟨row a, hra_mem⟩ := fun h => v.2 (by simp [pairFin, h])
                    have h2 : v.1 ≠ ⟨col (σ₀ a), hca_mem⟩ := fun h => v.2 (by simp [pairFin, h])
                    simp [h1, h2]) }
          have hcard_p : (Fintype.card ({v // v ∈ B a} → CB) : ℝ) =
              (Fintype.card (CB × CB) : ℝ) * (Fintype.card ({v : {v // v ∈ B a} // v ∉ pairFin} → CB) : ℝ) := by
            rw [Fintype.card_congr e_pair, Fintype.card_prod, Nat.cast_mul]
          have hexp_g : probExpect (ProbDistribution.uniform (α := {v // v ∈ B a} → CB)) g =
              doubleEdgeSign sa (row a).1 * spec.weight sa := by
            rw [← single_edge_selection_prob spec hsa hst_a]
            unfold probExpect
            rw [← Equiv.sum_comp e_pair.symm, Fintype.sum_prod_type]
            have hconst : ∀ p : CB × CB,
                ∑ rest : {v : {v // v ∈ B a} // v ∉ pairFin} → CB,
                  (ProbDistribution.uniform (e_pair.symm (p, rest)) : ℝ) * g (e_pair.symm (p, rest)) =
                doubleEdgeSign sa (row a).1 *
                  ((ProbDistribution.uniform p : ℝ) *
                    if p.1.1 = spec.colorOf sa ∧ p.2.1 = spec.colorOf sa ∧
                        (spec.isDouble sa = true ∨ (if isEdgeSrc sa (row a).1 then p.1.2 else p.2.2) = true)
                    then (1 : ℝ) else 0) := by
              intro ⟨p1, p2⟩
              have hterm : ∀ rest : {v : {v // v ∈ B a} // v ∉ pairFin} → CB,
                  (ProbDistribution.uniform (e_pair.symm ((p1, p2), rest)) : ℝ) * g (e_pair.symm ((p1, p2), rest)) =
                  (Fintype.card ({v : {v // v ∈ B a} // v ∉ pairFin} → CB) : ℝ)⁻¹ *
                    (doubleEdgeSign sa (row a).1 *
                      ((ProbDistribution.uniform (p1, p2) : ℝ) *
                        if p1.1 = spec.colorOf sa ∧ p2.1 = spec.colorOf sa ∧
                            (spec.isDouble sa = true ∨ (if isEdgeSrc sa (row a).1 then p1.2 else p2.2) = true)
                        then (1 : ℝ) else 0)) := by
                intro rest
                rw [ProbDistribution.uniform_def, ProbDistribution.uniform_def, Finset.card_univ,
                  Finset.card_univ, hcard_p, one_div, one_div, mul_inv]
                have hg_val : g (e_pair.symm ((p1, p2), rest)) =
                    if p1.1 = spec.colorOf sa ∧ p2.1 = spec.colorOf sa ∧
                        (spec.isDouble sa = true ∨ (if isEdgeSrc sa (row a).1 then p1.2 else p2.2) = true)
                    then doubleEdgeSign sa (row a).1 else 0 := by
                  simp [g, e_pair, hne_sub.symm]
                rw [hg_val]; split_ifs <;> ring
              simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              have hne0 : (Fintype.card ({v : {v // v ∈ B a} // v ∉ pairFin} → CB) : ℝ) ≠ 0 := by
                have hne : Nonempty ({v : {v // v ∈ B a} // v ∉ pairFin} → CB) :=
                  ⟨fun _ => (fun _ => 0, false)⟩
                exact Nat.cast_ne_zero.mpr (@Fintype.card_ne_zero _ _ hne)
              rw [← mul_assoc, mul_inv_cancel₀ hne0, one_mul]
            simp_rw [hconst, ← Finset.mul_sum]; rfl
          rw [hexp_g]
          simp only [perturbOp, HermitianMat.mat_add, HermitianMat.mat_one, HermitianMat.mat_finset_sum,
            Matrix.add_apply, Matrix.one_apply, Matrix.sum_apply, ite_eq_right (Ne.symm heq),
            zero_add, Complex.re_sum]
          rw [Finset.sum_eq_single sa]
          · simp only [HermitianMat.mat_smul, Matrix.smul_apply, starG_apply, Complex.real_smul,
              Complex.re_ofReal_mul]
            rw [ite_eq_left ⟨hst_a, hcol_val⟩, Complex.ofReal_re]; ring
          · intro s _ hne
            simp only [HermitianMat.mat_smul, Matrix.smul_apply, starG_apply, Complex.real_smul]
            have hnot : ¬ ((isEdgeSrc s (row a).1 ∨ isEdgeTgt s (row a).1) ∧ (col (σ₀ a)).1 = flip4 s (row a).1) := by
              rintro ⟨_, hf⟩
              exact hne (starDouble_eq_of_flip4_eq (hf.symm.trans hcol_val))
            rw [ite_eq_right hnot, mul_zero, Complex.zero_re]
          · simp
    choose g hg_eq hg_exp using hcoord_eq
    simp_rw [hg_eq]
    -- Factor expectation over `U → CB` via `e_part` and `Fintype.prod_sum`!
    have hcard_part : (Fintype.card ({v // v ∈ U} → CB) : ℝ) =
        (Fintype.card ({v // v ∈ U_rem} → CB) : ℝ) * ∏ a : Fin t, (Fintype.card ({v // v ∈ B a} → CB) : ℝ) := by
      rw [Fintype.card_congr e_part, Fintype.card_prod, Nat.cast_mul]
      congr 1
      rw [Fintype.card_pi, Nat.cast_prod]
    have hexp_prod : probExpect (ProbDistribution.uniform (α := {v // v ∈ U} → CB))
          (fun cb => ∏ a : Fin t, g a (fun v => cb ⟨v.1, hB_sub a v.2⟩)) =
        ∏ a : Fin t, probExpect (ProbDistribution.uniform (α := {v // v ∈ B a} → CB)) (g a) := by
      unfold probExpect
      rw [← Equiv.sum_comp e_part.symm, Fintype.sum_prod_type]
      have hinner : ∀ c_rem : {v // v ∈ U_rem} → CB,
          ∑ c_B : (∀ a : Fin t, {v // v ∈ B a} → CB),
            (ProbDistribution.uniform (e_part.symm (c_rem, c_B)) : ℝ) *
              ∏ a : Fin t, g a (fun v => (e_part.symm (c_rem, c_B)) ⟨v.1, hB_sub a v.2⟩) =
          (Fintype.card ({v // v ∈ U_rem} → CB) : ℝ)⁻¹ *
            ∏ a : Fin t, probExpect (ProbDistribution.uniform (α := {v // v ∈ B a} → CB)) (g a) := by
        intro c_rem
        have hterm : ∀ c_B : (∀ a : Fin t, {v // v ∈ B a} → CB),
            (ProbDistribution.uniform (e_part.symm (c_rem, c_B)) : ℝ) *
              ∏ a : Fin t, g a (fun v => (e_part.symm (c_rem, c_B)) ⟨v.1, hB_sub a v.2⟩) =
            (Fintype.card ({v // v ∈ U_rem} → CB) : ℝ)⁻¹ *
              ∏ a : Fin t, (ProbDistribution.uniform (c_B a) : ℝ) * g a (c_B a) := by
          intro c_B
          have hsub_eq : ∀ a : Fin t, (fun v : {v // v ∈ B a} => (e_part.symm (c_rem, c_B)) ⟨v.1, hB_sub a v.2⟩) = c_B a := by
            intro a
            have hr := congrArg (fun p => p.2 a) (e_part.apply_symm_apply (c_rem, c_B))
            exact hr
          simp_rw [hsub_eq]
          rw [ProbDistribution.uniform_def, Finset.card_univ, hcard_part, one_div, mul_inv, Finset.prod_mul_distrib]
          simp_rw [ProbDistribution.uniform_def, Finset.card_univ, one_div, Finset.prod_inv_distrib]
          ring
        simp_rw [hterm, ← Finset.mul_sum]
        congr 1
        exact (Fintype.prod_sum (fun a (f : {v // v ∈ B a} → CB) => (ProbDistribution.uniform f : ℝ) * g a f)).symm
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hne0 : (Fintype.card ({v // v ∈ U_rem} → CB) : ℝ) ≠ 0 := by
        have hne : Nonempty ({v // v ∈ U_rem} → CB) := ⟨fun _ => (fun _ => 0, false)⟩
        exact Nat.cast_ne_zero.mpr (@Fintype.card_ne_zero _ _ hne)
      rw [← mul_assoc, mul_inv_cancel₀ hne0, one_mul]; rfl
    rw [hexp_prod]
    simp_rw [hg_exp]
    have hρ_real : ∀ a : Fin t, ρ.m (row a) (col (σ₀ a)) =
        ((D⁻¹ * ((perturbOp n spec.weight).mat (row a) (col (σ₀ a))).re : ℝ) : ℂ) := by
      intro a
      apply Complex.ext
      · change (((D⁻¹ : ℝ) : ℂ) * (perturbOp n spec.weight).mat (row a) (col (σ₀ a))).re = _
        rw [Complex.re_ofReal_mul, Complex.ofReal_re]
      · change (((D⁻¹ : ℝ) : ℂ) * (perturbOp n spec.weight).mat (row a) (col (σ₀ a))).im = _
        rw [Complex.im_ofReal_mul, perturbOp_isReal n spec.weight, mul_zero, Complex.ofReal_im]
    simp_rw [hρ_real, ← Complex.ofReal_prod, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  · -- No `σ` maps `col` into `closedNbhd spec (row)`: BOTH LHS and RHS are `0`!
    have hW_zero : (∑ σ : Equiv.Perm (Fin t), ∏ a : Fin t, ρ.m (row a) (col (σ a))) = 0 := by
      refine Finset.sum_eq_zero fun σ _ => ?_
      have hex_out : ∃ a : Fin t, col (σ a) ∉ closedNbhd spec (row a) := by
        by_contra hall; push Not at hall; exact hσ_ex ⟨σ, hall⟩
      rcases hex_out with ⟨a, ha⟩
      exact Finset.prod_eq_zero (Finset.mem_univ a) (hρ_zero_outside _ _ ha)
    have hV_zero : probExpect (ProbDistribution.uniform (α := {v // v ∈ U} → CB)) (fun cb =>
        if ∃ σ : Equiv.Perm (Fin t), ∀ a : Fin t,
            matchedRep spec (mkRec cb sgn0) (col (σ a)) = matchedRep spec (mkRec cb sgn0) (row a)
        then ∏ a : Fin t, matchedEdgeFactor spec (mkRec cb sgn0) (row a) *
             matchedEdgeFactor spec (mkRec cb sgn0) (col a)
        else 0) = 0 := by
      unfold probExpect
      refine Finset.sum_eq_zero fun cb _ => ?_
      have hnot : ¬ ∃ σ : Equiv.Perm (Fin t), ∀ a : Fin t,
          matchedRep spec (mkRec cb sgn0) (col (σ a)) = matchedRep spec (mkRec cb sgn0) (row a) := by
        rintro ⟨σ, hσ⟩
        refine hσ_ex ⟨σ, fun a => ?_⟩
        rcases (matchedRep_eq_iff spec (mkRec cb sgn0) (row a) (col (σ a))).mp (hσ a).symm with h | ⟨s, hs, hsel, hf⟩
        · exact h ▸ mem_closedNbhd_self spec _
        · exact (mem_closedNbhd_iff spec _ _).mpr (Or.inr ⟨s, hs,
            hsel.2.2.2.elim (Or.inl ∘ And.left) (Or.inr ∘ And.left), hf⟩)
      dsimp only
      rw [ite_eq_right hnot, mul_zero]
    rw [hW_zero, hV_zero, mul_zero, Complex.ofReal_zero]

end MatchedMomentTransfer

/-! ### Trace-Norm Transfer & Second-Moment Variance Bound (`app_pool_lower.tex` L307–316) -/

section MatchedTraceNormAndVar

/-- **Moment Trace-Norm Bound (`app_pool_lower.tex` L307–310):**
    When `T ≥ 2 * t * (|active| + 1)`, the `t`-copy moment `V_t` of polynomial-seeded
    colored-matching pure states satisfies:
    `‖V_t - symWeight t ρ‖_1 ≤ t * (t - 1) * (1 + |active|^2) / D + (symPartition t ρ - 1)`. -/
theorem matchedPhase_moment_traceNorm {n e_q T t : ℕ}
    (hn : 0 < n) (hb : e_q + 2 ≤ n) (spec : ColoredMatchingSpec n e_q)
    (hT : 2 * t * (spec.active.card + 1) ≤ T)
    (hW : ∑ s : StarDouble n, |spec.weight s| < 1) :
    let ρ := perturbState n spec.weight hW (card_halfFilled_pos n)
    let V := ensembleMoment t (ProbDistribution.uniform (α := Fin T → GaloisField 2 n))
      (fun c => matchedPhaseKet spec (polyMatchRec hn hb c))
    (V.m - (symWeight t ρ).mat).traceNorm ≤
      (t : ℝ) * ((t : ℝ) - 1) * (1 + (spec.active.card : ℝ) ^ 2) / (Fintype.card (HalfFilled n) : ℝ) +
      (symPartition t ρ - 1) := by
  intro ρ V
  set D : ℝ := (Fintype.card (HalfFilled n) : ℝ)
  have hD_pos : 0 < D := Nat.cast_pos.mpr (card_halfFilled_pos n)
  -- `V` and `symWeight t ρ` agree whenever `IsFarRow spec row ∨ IsFarRow spec col` (by Hermiticity!).
  have hagree : ∀ row col : Fin t → HalfFilled n,
      IsFarRow spec row ∨ IsFarRow spec col → V.m row col = (symWeight t ρ).mat row col := by
    intro row col hor
    rcases hor with hr | hc
    · exact matchedPhase_moment_agree_far hn hb spec hT hW row col hr
    · have hv := congrFun₂ V.Hermitian.eq row col
      have hw := congrFun₂ (symWeight t ρ).H.eq row col
      simp only [Matrix.conjTranspose_apply] at hv hw
      rw [← hv, ← hw, matchedPhase_moment_agree_far hn hb spec hT hW col row hc]
  let Q : Matrix (Fin t → HalfFilled n) (Fin t → HalfFilled n) ℂ :=
    Matrix.diagonal (fun row => if IsFarRow spec row then (1 : ℂ) else 0)
  let Qp : Matrix (Fin t → HalfFilled n) (Fin t → HalfFilled n) ℂ :=
    Matrix.diagonal (fun row => if IsFarRow spec row then (0 : ℂ) else 1)
  have hQpH : Qpᴴ = Qp := by
    ext x y
    by_cases h : x = y
    · subst h; by_cases hf : IsFarRow spec x <;> simp [Qp, Matrix.conjTranspose_apply, hf]
    · simp [Qp, Matrix.conjTranspose_apply, h, Ne.symm h]
  have hdiff_eq : V.m - (symWeight t ρ).mat = Qp * V.m * Qp - Qp * (symWeight t ρ).mat * Qp := by
    ext row col
    simp only [Matrix.sub_apply, Qp, Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hrc : IsFarRow spec row ∨ IsFarRow spec col
    · rw [hagree row col hrc, sub_self]
      rcases hrc with hr | hc
      · simp [hr]
      · simp [hc]
    · push Not at hrc
      simp [hrc.1, hrc.2]
  have hQV_psd : (Qp * V.m * Qp).PosSemidef := by
    simpa [hQpH] using V.psd.mul_mul_conjTranspose_same Qp
  have hQW_psd : (Qp * (symWeight t ρ).mat * Qp).PosSemidef := by
    simpa [hQpH] using (HermitianMat.zero_le_iff.mp (symWeight_nonneg t ρ)).mul_mul_conjTranspose_same Qp
  have htn_le : (V.m - (symWeight t ρ).mat).traceNorm ≤
      ((Qp * V.m * Qp).trace).re + ((Qp * (symWeight t ρ).mat * Qp).trace).re := by
    rw [hdiff_eq, sub_eq_add_neg]
    calc (Qp * V.m * Qp + -(Qp * (symWeight t ρ).mat * Qp)).traceNorm
        ≤ (Qp * V.m * Qp).traceNorm + (-(Qp * (symWeight t ρ).mat * Qp)).traceNorm := Matrix.traceNorm_add_le _ _
      _ = (Qp * V.m * Qp).traceNorm + (Qp * (symWeight t ρ).mat * Qp).traceNorm := by rw [Matrix.traceNorm_neg]
      _ = ((Qp * V.m * Qp).trace).re + ((Qp * (symWeight t ρ).mat * Qp).trace).re := by
          have h1 := congrArg Complex.re hQV_psd.traceNorm_eq_trace
          have h2 := congrArg Complex.re hQW_psd.traceNorm_eq_trace
          simpa using congrArg₂ (· + ·) h1 h2
  -- Exact trace identity: `Tr(Qp W Qp) = (Z_t(ρ) - 1) + Tr(Qp V Qp)`!
  have htr_QW : ((Qp * (symWeight t ρ).mat * Qp).trace).re =
      (symPartition t ρ - 1) + ((Qp * V.m * Qp).trace).re := by
    have hsplit : ∀ M : Matrix (Fin t → HalfFilled n) (Fin t → HalfFilled n) ℂ,
        M.trace = (Q * M * Q).trace + (Qp * M * Qp).trace := by
      intro M
      simp only [Matrix.trace, Matrix.diag, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun row _ => ?_
      simp only [Q, Qp, Matrix.diagonal_mul, Matrix.mul_diagonal]
      by_cases hf : IsFarRow spec row <;> simp [hf]
    have hQ_eq : (Q * V.m * Q).trace = (Q * (symWeight t ρ).mat * Q).trace := by
      simp only [Matrix.trace, Matrix.diag]
      refine Finset.sum_congr rfl fun row _ => ?_
      simp only [Q, Matrix.diagonal_mul, Matrix.mul_diagonal]
      by_cases hf : IsFarRow spec row
      · simp [hf, hagree row row (Or.inl hf)]
      · simp [hf]
    have hV1 := congrArg Complex.re (hsplit V.m)
    have hW1 := congrArg Complex.re (hsplit (symWeight t ρ).mat)
    have hVt : V.m.trace.re = 1 := V.tr
    have hWt : (symWeight t ρ).mat.trace.re = symPartition t ρ := rfl
    simp only [Complex.add_re, hVt, hWt, hQ_eq] at hV1 hW1
    linarith
  -- Compute `Tr(Qp V Qp) = |{¬ IsFarRow}| / D^t` using exact uniform diagonal `V.m row row = D^{-t}`!
  have hV_diag : ∀ row : Fin t → HalfFilled n, (V.m row row).re = (D⁻¹) ^ t := by
    intro row
    rw [ensembleMoment_apply]
    have hprod_c : ∀ c : Fin T → GaloisField 2 n,
        (∏ a : Fin t, (matchedPhaseKet spec (polyMatchRec hn hb c)).vec (row a) *
          star ((matchedPhaseKet spec (polyMatchRec hn hb c)).vec (row a))) = (((D⁻¹) ^ t : ℝ) : ℂ) := by
      intro c
      have h1 : ∀ a : Fin t, (matchedPhaseKet spec (polyMatchRec hn hb c)).vec (row a) *
          star ((matchedPhaseKet spec (polyMatchRec hn hb c)).vec (row a)) = ((D⁻¹ : ℝ) : ℂ) := fun a => by
        rw [RCLike.star_def, Complex.mul_conj', ← Complex.ofReal_pow, matchedPhaseKet_uniform_prob]
      simp_rw [h1, Finset.prod_const, Finset.card_fin, Complex.ofReal_pow]
    simp_rw [hprod_c, ← Finset.sum_mul, ← Complex.ofReal_sum, (ProbDistribution.uniform).normalized,
      Complex.ofReal_one, one_mul, Complex.ofReal_re]
  have htr_QV_le : 2 * ((Qp * V.m * Qp).trace).re ≤
      (t : ℝ) * ((t : ℝ) - 1) * (1 + (spec.active.card : ℝ) ^ 2) / D := by
    have htr_eq : ((Qp * V.m * Qp).trace).re =
        (((Finset.univ : Finset (Fin t → HalfFilled n)).filter (fun row => ¬ IsFarRow spec row)).card : ℝ) *
          (D⁻¹) ^ t := by
      simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
      have hterm : ∀ row : Fin t → HalfFilled n,
          ((Qp * V.m * Qp) row row).re = if ¬ IsFarRow spec row then (D⁻¹) ^ t else 0 := by
        intro row
        simp only [Qp, Matrix.diagonal_mul, Matrix.mul_diagonal]
        by_cases hf : IsFarRow spec row
        · simp [hf]
        · simp [hf, hV_diag row]
      simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    rw [htr_eq]
    by_cases ht2 : t < 2
    · have hemp : (Finset.univ : Finset (Fin t → HalfFilled n)).filter (fun row => ¬ IsFarRow spec row) = ∅ := by
        ext row; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_not]
        intro a b hab; omega
      rw [hemp, Finset.card_empty, Nat.cast_zero, zero_mul, mul_zero]
      interval_cases t <;> simp
    · push Not at ht2
      have hcard := not_isFarRow_card_le (t := t) spec
      have hcardR : (2 : ℝ) *
          (((Finset.univ : Finset (Fin t → HalfFilled n)).filter (fun row => ¬ IsFarRow spec row)).card : ℝ) ≤
          (t : ℝ) * ((t : ℝ) - 1) * (1 + (spec.active.card : ℝ) ^ 2) * D ^ (t - 1) := by
        have h1 : ((2 * ((Finset.univ : Finset (Fin t → HalfFilled n)).filter (fun row => ¬ IsFarRow spec row)).card : ℕ) : ℝ) ≤
            ((t * (t - 1) * (1 + spec.active.card ^ 2) * (Fintype.card (HalfFilled n)) ^ (t - 1) : ℕ) : ℝ) := by
          exact_mod_cast hcard
        push_cast [Nat.cast_sub (by omega : 1 ≤ t)] at h1
        exact h1
      have hpow_mul : D ^ (t - 1) * (D⁻¹) ^ t = D⁻¹ := by
        have ht1 : t = (t - 1) + 1 := by omega
        nth_rw 2 [ht1]
        rw [pow_succ, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hD_pos.ne', one_pow, one_mul]
      calc 2 * ((((Finset.univ : Finset (Fin t → HalfFilled n)).filter (fun row => ¬ IsFarRow spec row)).card : ℝ) * (D⁻¹) ^ t)
          = (2 * (((Finset.univ : Finset (Fin t → HalfFilled n)).filter (fun row => ¬ IsFarRow spec row)).card : ℝ)) * (D⁻¹) ^ t := by ring
        _ ≤ ((t : ℝ) * ((t : ℝ) - 1) * (1 + (spec.active.card : ℝ) ^ 2) * D ^ (t - 1)) * (D⁻¹) ^ t :=
            mul_le_mul_of_nonneg_right hcardR (by positivity)
        _ = (t : ℝ) * ((t : ℝ) - 1) * (1 + (spec.active.card : ℝ) ^ 2) * (D ^ (t - 1) * (D⁻¹) ^ t) := by ring
        _ = (t : ℝ) * ((t : ℝ) - 1) * (1 + (spec.active.card : ℝ) ^ 2) / D := by rw [hpow_mul, div_eq_mul_inv]
  linarith

/-- **Second-Moment Variance Bound (`app_pool_lower.tex` L311–314):**
    For `T ≥ 4 * (|active| + 1)` and ANY Hermitian contraction `A` (`‖A.mat‖ ≤ 1`),
    `E_c[(⟨ψ_c | A | ψ_c⟩ - Tr(ρ A))^2] ≤ (32 + 8 |active|^2) / D`! -/
theorem matchedPhase_exp_val_var_le {n e_q T : ℕ}
    (hn : 0 < n) (hb : e_q + 2 ≤ n) (spec : ColoredMatchingSpec n e_q)
    (hT : 4 * (spec.active.card + 1) ≤ T)
    (hW : ∑ s : StarDouble n, |spec.weight s| ≤ 3 / 8)
    (A : HermitianMat (HalfFilled n) ℂ) (hA : ‖A.mat‖ ≤ 1) :
    let hW_lt : ∑ s : StarDouble n, |spec.weight s| < 1 := by linarith
    let ρ := perturbState n spec.weight hW_lt (card_halfFilled_pos n)
    probExpect (ProbDistribution.uniform (α := Fin T → GaloisField 2 n)) (fun c =>
      ((MState.pure (matchedPhaseKet spec (polyMatchRec hn hb c))).exp_val A - ρ.exp_val A) ^ 2) ≤
      (32 + 8 * (spec.active.card : ℝ) ^ 2) / (Fintype.card (HalfFilled n) : ℝ) := by
  intro hW_lt ρ
  set D : ℝ := (Fintype.card (HalfFilled n) : ℝ)
  have hD_pos : 0 < D := Nat.cast_pos.mpr (card_halfFilled_pos n)
  let B : HermitianMat (HalfFilled n) ℂ := A - (ρ.exp_val A) • (1 : HermitianMat (HalfFilled n) ℂ)
  have hB_tr : ρ.exp_val B = 0 := by
    change ⟪ρ.M, A - (ρ.exp_val A) • 1⟫_ℝ = 0
    rw [inner_sub_right, real_inner_smul_right, HermitianMat.inner_one, ρ.tr, mul_one]; exact sub_self _
  have hB_norm : ‖B.mat‖ ≤ 2 := by
    have hρA_le : |ρ.exp_val A| ≤ 1 := by
      have h1 := norm_trace_mstate_mul_le_opNorm ρ A.mat
      have hre : |ρ.exp_val A| ≤ ‖(ρ.m * A.mat).trace‖ := Complex.abs_re_le_norm _
      linarith
    calc ‖B.mat‖ = ‖A.mat - ((ρ.exp_val A : ℝ) : ℂ) • (1 : Matrix _ _ ℂ)‖ := rfl
      _ ≤ ‖A.mat‖ + ‖((ρ.exp_val A : ℝ) : ℂ) • (1 : Matrix _ _ ℂ)‖ := norm_sub_le _ _
      _ ≤ 1 + |ρ.exp_val A| * ‖(1 : Matrix (HalfFilled n) (HalfFilled n) ℂ)‖ := by
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]; linarith
      _ ≤ 1 + 1 * 1 := by
          have := mul_le_mul hρA_le matrix_one_l2_opNorm_le_one
            (norm_nonneg (1 : Matrix (HalfFilled n) (HalfFilled n) ℂ)) zero_le_one
          linarith
      _ = 2 := by norm_num
  let B2 : HermitianMat (Fin 2 → HalfFilled n) ℂ :=
    ⟨Matrix.piProd (fun _ : Fin 2 => B.mat), Matrix.IsHermitian.piProd fun _ => B.H⟩
  have hB2_norm : ‖B2.mat‖ ≤ 4 := by
    -- Use spectral decomposition of `B` on `Fin 2 → HalfFilled n` via `B2.mat = (U⊗U) diag(λ_i λ_j) (U⊗U)ᴴ`!
    let U := B.H.eigenvectorUnitary
    let ev := B.H.eigenvalues
    have hev_le : ∀ i : HalfFilled n, |ev i| ≤ 2 := fun i => by
      have hmem : ev i ∈ spectrum ℝ B.mat := by
        rw [B.H.spectrum_real_eq_range_eigenvalues]; exact ⟨i, rfl⟩
      have h1 : ‖ev i‖ ≤ ‖B.mat‖ := spectrum.norm_le_norm_of_mem hmem
      rw [Real.norm_eq_abs] at h1; exact h1.trans hB_norm
    have hU_mul : U.valᴴ * U.val = 1 := by
      have h := (Matrix.mem_unitaryGroup_iff').mp U.2; rwa [Matrix.star_eq_conjTranspose] at h
    let U2 : Matrix (Fin 2 → HalfFilled n) (Fin 2 → HalfFilled n) ℂ := Matrix.piProd (fun _ => U.val)
    have hU2_unit : U2ᴴ * U2 = 1 := by
      have hH : U2ᴴ = Matrix.piProd (fun _ => U.valᴴ) := by
        ext x y; simp [U2, Matrix.piProd, Matrix.conjTranspose_apply, RCLike.star_def]
      rw [hH]
      ext x y
      simp only [U2, Matrix.mul_apply, Matrix.piProd, Matrix.of_apply, Matrix.one_apply]
      rw [Finset.sum_congr rfl fun _ _ => Finset.prod_mul_distrib.symm]
      rw [(Fintype.prod_sum (fun t w => U.valᴴ (x t) w * U.val w (y t))).symm]
      have hfac : ∀ t : Fin 2, ∑ w : HalfFilled n, U.valᴴ (x t) w * U.val w (y t) =
          if x t = y t then 1 else 0 := fun t => by
        simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun₂ hU_mul (x t) (y t)
      refine (Finset.prod_congr rfl fun t _ => hfac t).trans ?_
      by_cases hxy : x = y
      · subst hxy; simp
      · rw [ite_eq_right hxy]
        obtain ⟨t, ht⟩ : ∃ t, x t ≠ y t := by by_contra h; push Not at h; exact hxy (funext h)
        exact Finset.prod_eq_zero (Finset.mem_univ t) (ite_eq_right ht)
    have hU2_norm : ‖U2‖ ≤ 1 := by
      have hsq : ‖U2‖ ^ 2 = ‖U2ᴴ * U2‖ := by rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self]
      rw [hU2_unit] at hsq
      have hle : ‖U2‖ ^ 2 ≤ 1 := hsq.le.trans matrix_one_l2_opNorm_le_one
      nlinarith [norm_nonneg U2]
    have hU2H_norm : ‖U2ᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact hU2_norm
    let D2 : Matrix (Fin 2 → HalfFilled n) (Fin 2 → HalfFilled n) ℂ :=
      Matrix.diagonal (fun x => ((ev (x 0) * ev (x 1) : ℝ) : ℂ))
    have hB2_spec : B2.mat = U2 * D2 * U2ᴴ := by
      have hsp := hermitian_spectral_eq B
      have hpi : ∀ P Q : Matrix (HalfFilled n) (HalfFilled n) ℂ,
          Matrix.piProd (fun _ : Fin 2 => P) * Matrix.piProd (fun _ : Fin 2 => Q) =
          Matrix.piProd (fun _ : Fin 2 => P * Q) := fun P Q => by
        ext x y; simp only [Matrix.mul_apply, Matrix.piProd, Matrix.of_apply]
        simp_rw [← Finset.prod_mul_distrib]
        exact (Fintype.prod_sum (fun t w => P (x t) w * Q w (y t))).symm
      have hD2_eq : D2 = Matrix.piProd (fun _ : Fin 2 => Matrix.diagonal (fun i => (ev i : ℂ))) := by
        ext x y
        simp only [D2, Matrix.diagonal_apply, Matrix.piProd, Matrix.of_apply, Fin.prod_univ_two]
        by_cases hxy : x = y
        · subst hxy; simp
        · rw [ite_eq_right hxy]
          by_cases h0 : x 0 = y 0
          · have h1 : x 1 ≠ y 1 := fun h => hxy (funext fun i => by fin_cases i <;> assumption)
            simp [h0, h1]
          · simp [h0]
      have hU2H : U2ᴴ = Matrix.piProd (fun _ => U.valᴴ) := by
        ext x y; simp [U2, Matrix.piProd, Matrix.conjTranspose_apply, RCLike.star_def]
      rw [hD2_eq, hU2H, hpi, hpi]
      change Matrix.piProd (fun _ : Fin 2 => B.mat) = _
      exact congrArg Matrix.piProd (funext fun _ => hsp)
    have hD2_norm : ‖D2‖ ≤ 4 := by
      rw [Matrix.l2_opNorm_diagonal]
      refine (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)).mpr fun x => ?_
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (hev_le (x 0)) (hev_le (x 1)) (abs_nonneg _) (by norm_num)).trans (by norm_num)
    rw [hB2_spec]
    calc ‖U2 * D2 * U2ᴴ‖ ≤ ‖U2 * D2‖ * ‖U2ᴴ‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖U2‖ * ‖D2‖) * ‖U2ᴴ‖ := mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ (1 * 4) * 1 := mul_le_mul (mul_le_mul hU2_norm hD2_norm (norm_nonneg _) zero_le_one) hU2H_norm (norm_nonneg _) (by positivity)
      _ = 4 := by ring
  -- Rewrite LHS as `Tr(V_2 * B2)` and compare against `Tr(symWeight 2 ρ * B2)`!
  let V2 := ensembleMoment 2 (ProbDistribution.uniform (α := Fin T → GaloisField 2 n))
    (fun c => matchedPhaseKet spec (polyMatchRec hn hb c))
  have hlhs_eq : probExpect (ProbDistribution.uniform (α := Fin T → GaloisField 2 n)) (fun c =>
      ((MState.pure (matchedPhaseKet spec (polyMatchRec hn hb c))).exp_val A - ρ.exp_val A) ^ 2) =
      (V2.m * B2.mat).trace.re := by
    have hper : ∀ c : Fin T → GaloisField 2 n,
        ((MState.pure (matchedPhaseKet spec (polyMatchRec hn hb c))).exp_val A - ρ.exp_val A) ^ 2 =
        (((MState.pure (matchedPhaseKet spec (polyMatchRec hn hb c)) ⊗ᴹ^ 2).m * B2.mat).trace).re := by
      intro c
      let σ := MState.pure (matchedPhaseKet spec (polyMatchRec hn hb c))
      have hdiff : σ.exp_val A - ρ.exp_val A = σ.exp_val B := by
        change σ.exp_val A - ρ.exp_val A = ⟪σ.M, A - (ρ.exp_val A) • 1⟫_ℝ
        rw [inner_sub_right, real_inner_smul_right, HermitianMat.inner_one, σ.tr, mul_one]; rfl
      rw [hdiff, sq]
      have htr : ((σ ⊗ᴹ^ 2).m * B2.mat).trace = (σ.m * B.mat).trace * (σ.m * B.mat).trace := by
        have hmul : (σ ⊗ᴹ^ 2).m * B2.mat = Matrix.piProd (fun _ : Fin 2 => σ.m * B.mat) := by
          ext x y
          change ∑ z : Fin 2 → HalfFilled n, (∏ t : Fin 2, σ.m (x t) (z t)) * (∏ t : Fin 2, B.mat (z t) (y t)) = _
          simp_rw [← Finset.prod_mul_distrib]
          exact (Fintype.prod_sum (fun t w => σ.m (x t) w * B.mat w (y t))).symm
        rw [hmul]
        simp only [Matrix.trace, Matrix.diag, Matrix.piProd, Matrix.of_apply]
        rw [(Fintype.prod_sum (fun (_ : Fin 2) (i : HalfFilled n) => (σ.m * B.mat) i i)).symm, Fin.prod_univ_two]
      have hrc : ((σ.m * B.mat).trace.re : ℂ) = (σ.m * B.mat).trace := by
        simpa [HermitianMat.inner_eq_re_trace, RCLike.re_to_complex] using
          HermitianMat.inner_eq_trace_rc σ.M B
      change (σ.m * B.mat).trace.re * (σ.m * B.mat).trace.re = _
      rw [htr, ← hrc, ← Complex.ofReal_mul]
      exact (Complex.ofReal_re _).symm
    simp_rw [hper]
    unfold probExpect
    rw [ensembleMoment_m_eq]
    rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  -- Evaluate `Tr(symWeight 2 ρ * B2) = (Tr(ρ B))^2 + Tr(ρ B ρ B) ≤ 4 ‖ρ‖ ≤ 8 / D`!
  have hW2_le : ((symWeight 2 ρ).mat * B2.mat).trace.re ≤ 8 / D := by
    rw [symWeight_mat_eq_sum, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
    have hperm_card : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
      ext π
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      by_cases h0 : π 0 = 0
      · left; refine Equiv.ext fun i => ?_; fin_cases i
        · exact h0
        · have h1 : π 1 ≠ 0 := fun hc => by have := π.injective (hc.trans h0.symm); exact absurd this (by decide)
          have hlt := (π 1).isLt
          have hne : (π 1).val ≠ 0 := fun hv => h1 (Fin.ext hv)
          exact Fin.ext (by change (π 1).val = 1; omega)
      · right; refine Equiv.ext fun i => ?_; fin_cases i
        · have hlt := (π 0).isLt
          have hne : (π 0).val ≠ 0 := fun hv => h0 (Fin.ext hv)
          exact Fin.ext (by change (π 0).val = 1; omega)
        · have h1 : π 0 = 1 := by
            have hlt := (π 0).isLt; have hne : (π 0).val ≠ 0 := fun hv => h0 (Fin.ext hv)
            exact Fin.ext (by change (π 0).val = 1; omega)
          have h2 : π 1 ≠ 1 := fun hc => by have := π.injective (hc.trans h1.symm); exact absurd this (by decide)
          have hlt := (π 1).isLt
          have hne : (π 1).val ≠ 1 := fun hv => h2 (Fin.ext hv)
          exact Fin.ext (by change (π 1).val = 0; omega)
    have hne_sw : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := fun h => by
      have := congrArg (fun π : Equiv.Perm (Fin 2) => π 0) h; simp at this
    rw [hperm_card, Finset.sum_pair hne_sw]
    -- `π = 1`: `Tr((ρ ⊗ ρ)(B ⊗ B)) = (Tr(ρ B))^2 = 0`!
    have h1_zero : ((permMat 2 1 * (ρ ⊗ᴹ^ 2).m) * B2.mat).trace.re = 0 := by
      rw [permMat_one, Matrix.one_mul]
      have hmul : (ρ ⊗ᴹ^ 2).m * B2.mat = Matrix.piProd (fun _ : Fin 2 => ρ.m * B.mat) := by
        ext x y
        change ∑ z : Fin 2 → HalfFilled n, (∏ t : Fin 2, ρ.m (x t) (z t)) * (∏ t : Fin 2, B.mat (z t) (y t)) = _
        simp_rw [← Finset.prod_mul_distrib]
        exact (Fintype.prod_sum (fun t w => ρ.m (x t) w * B.mat w (y t))).symm
      rw [hmul]
      have htr : (Matrix.piProd (fun _ : Fin 2 => ρ.m * B.mat)).trace =
          (ρ.m * B.mat).trace * (ρ.m * B.mat).trace := by
        simp only [Matrix.trace, Matrix.diag, Matrix.piProd, Matrix.of_apply]
        rw [(Fintype.prod_sum (fun (_ : Fin 2) (i : HalfFilled n) => (ρ.m * B.mat) i i)).symm, Fin.prod_univ_two]
      have hrc : ((ρ.m * B.mat).trace.re : ℂ) = (ρ.m * B.mat).trace := by
        simpa [HermitianMat.inner_eq_re_trace, RCLike.re_to_complex] using
          HermitianMat.inner_eq_trace_rc ρ.M B
      have hre0 : (ρ.m * B.mat).trace.re = 0 := hB_tr
      rw [htr, ← hrc, ← Complex.ofReal_mul, Complex.ofReal_re, hre0, zero_mul]
    -- `π = swap 0 1`: `Tr(SWAP (ρ ⊗ ρ)(B ⊗ B)) = Tr(ρ B ρ B) ≤ ‖ρ‖ * ‖B‖^2 ≤ (2/D) * 4 = 8 / D`!
    have hsw_le : ((permMat 2 (Equiv.swap 0 1) * (ρ ⊗ᴹ^ 2).m) * B2.mat).trace.re ≤ 8 / D := by
      have htr_sw : ((permMat 2 (Equiv.swap 0 1) * (ρ ⊗ᴹ^ 2).m) * B2.mat).trace =
          (ρ.m * B.mat * ρ.m * B.mat).trace := by
        have hmul : (ρ ⊗ᴹ^ 2).m * B2.mat = Matrix.piProd (fun _ : Fin 2 => ρ.m * B.mat) := by
          ext x y
          change ∑ z : Fin 2 → HalfFilled n, (∏ t : Fin 2, ρ.m (x t) (z t)) * (∏ t : Fin 2, B.mat (z t) (y t)) = _
          simp_rw [← Finset.prod_mul_distrib]
          exact (Fintype.prod_sum (fun t w => ρ.m (x t) w * B.mat w (y t))).symm
        rw [Matrix.mul_assoc, hmul, Matrix.mul_assoc (ρ.m * B.mat) ρ.m B.mat]
        conv_lhs => simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, permMat, Matrix.piProd, Matrix.of_apply]
        have hsum_x : ∀ x : Fin 2 → HalfFilled n,
            ∑ z : Fin 2 → HalfFilled n,
              (if x ∘ Equiv.swap 0 1 = z then (1 : ℂ) else 0) * ∏ t : Fin 2, (ρ.m * B.mat) (z t) (x t) =
            (ρ.m * B.mat) (x 1) (x 0) * (ρ.m * B.mat) (x 0) (x 1) := by
          intro x
          rw [Finset.sum_eq_single (x ∘ Equiv.swap 0 1)]
          · simp [Fin.prod_univ_two]
          · intro z _ hz; simp [Ne.symm hz]
          · simp
        refine (Finset.sum_congr rfl fun x _ => hsum_x x).trans ?_
        let e2 : (Fin 2 → HalfFilled n) ≃ HalfFilled n × HalfFilled n :=
          { toFun := fun x => (x 0, x 1)
            invFun := fun p i => if i = 0 then p.1 else p.2
            left_inv := fun x => by funext i; fin_cases i <;> rfl
            right_inv := fun ⟨_, _⟩ => rfl }
        rw [← Equiv.sum_comp e2.symm, Fintype.sum_prod_type]
        simp only [e2, Equiv.coe_fn_symm_mk]
        simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
        rw [Finset.sum_comm]
        change ∑ b : HalfFilled n, ∑ a : HalfFilled n, (ρ.m * B.mat) b a * (ρ.m * B.mat) a b =
          ∑ b : HalfFilled n, ((ρ.m * B.mat) * (ρ.m * B.mat)) b b
        refine Finset.sum_congr rfl fun b _ => Matrix.mul_apply.symm
      rw [htr_sw, Matrix.mul_assoc, Matrix.mul_assoc]
      have h1 := norm_trace_mstate_mul_le_opNorm ρ (B.mat * (ρ.m * B.mat))
      have hre : (ρ.m * (B.mat * (ρ.m * B.mat))).trace.re ≤ ‖(ρ.m * (B.mat * (ρ.m * B.mat))).trace‖ :=
        le_trans (le_abs_self _) (Complex.abs_re_le_norm _)
      have hρ_norm : ‖ρ.m‖ ≤ 2 / D :=
        (perturbState_opNorm_le n spec.weight hW_lt (card_halfFilled_pos n)).trans
          (div_le_div_of_nonneg_right (by linarith) hD_pos.le)
      have hop : ‖B.mat * (ρ.m * B.mat)‖ ≤ 8 / D := by
        calc ‖B.mat * (ρ.m * B.mat)‖ ≤ ‖B.mat‖ * ‖ρ.m * B.mat‖ := Matrix.l2_opNorm_mul _ _
          _ ≤ ‖B.mat‖ * (‖ρ.m‖ * ‖B.mat‖) := mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
          _ ≤ 2 * ((2 / D) * 2) := mul_le_mul hB_norm
              (mul_le_mul hρ_norm hB_norm (norm_nonneg _) (by positivity)) (by positivity) (by norm_num)
          _ = 8 / D := by ring
      exact hre.trans (h1.trans hop)
    rw [h1_zero, zero_add]; exact hsw_le
  -- Bound `|Tr((V2 - symWeight 2 ρ) * B2)| ≤ ‖V2 - symWeight 2 ρ‖_1 * ‖B2‖ ≤ 4 * ‖V2 - symWeight 2 ρ‖_1`!
  have hdiff_le : ((V2.m - (symWeight 2 ρ).mat) * B2.mat).trace.re ≤
      4 * (V2.m - (symWeight 2 ρ).mat).traceNorm := by
    have htn_nn : 0 ≤ (V2.m - (symWeight 2 ρ).mat).traceNorm :=
      le_trans (norm_nonneg _) (Matrix.abs_trace_le_traceNorm _)
    calc ((V2.m - (symWeight 2 ρ).mat) * B2.mat).trace.re
        ≤ ‖((V2.m - (symWeight 2 ρ).mat) * B2.mat).trace‖ :=
          le_trans (le_abs_self _) (Complex.abs_re_le_norm _)
      _ ≤ ((V2.m - (symWeight 2 ρ).mat) * B2.mat).traceNorm :=
          Matrix.abs_trace_le_traceNorm _
      _ ≤ (V2.m - (symWeight 2 ρ).mat).traceNorm * ‖B2.mat‖ :=
          Matrix.traceNorm_mul_le_traceNorm_opNorm _ _
      _ ≤ (V2.m - (symWeight 2 ρ).mat).traceNorm * 4 :=
          mul_le_mul_of_nonneg_left hB2_norm htn_nn
      _ = 4 * (V2.m - (symWeight 2 ρ).mat).traceNorm := mul_comm _ _
  -- Bound `Z_2(ρ) - 1 ≤ 4 / D` (via `sym_cycle_count_bound`: `Z_2 ≤ 1 + ‖ρ‖ ≤ 1 + 2 / D`)!
  have htn2 := matchedPhase_moment_traceNorm (t := 2) hn hb spec (by omega) hW_lt
  have hZ2_le : symPartition 2 ρ - 1 ≤ 4 / D := by
    have hρ_norm : ‖ρ.m‖ ≤ 2 / D :=
      (perturbState_opNorm_le n spec.weight hW_lt (card_halfFilled_pos n)).trans
        (div_le_div_of_nonneg_right (by linarith) hD_pos.le)
    have hprod := (sym_cycle_count_bound 2 ρ).2.1
    rw [Fin.prod_univ_two] at hprod
    simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, zero_mul, add_zero, one_mul] at hprod
    have h24 : (2 : ℝ) / D ≤ 4 / D := div_le_div_of_nonneg_right (by norm_num) hD_pos.le
    linarith
  rw [hlhs_eq]
  have hsplit : (V2.m * B2.mat).trace.re =
      ((V2.m - (symWeight 2 ρ).mat) * B2.mat).trace.re + ((symWeight 2 ρ).mat * B2.mat).trace.re := by
    rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]; ring
  rw [hsplit]
  have htn2' : (V2.m - (symWeight 2 ρ).mat).traceNorm ≤ (6 + 2 * (spec.active.card : ℝ) ^ 2) / D := by
    have h2 : ((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - 1) * (1 + (spec.active.card : ℝ) ^ 2) / D =
        (2 + 2 * (spec.active.card : ℝ) ^ 2) / D := by push_cast; ring
    rw [h2] at htn2
    calc _ ≤ (2 + 2 * (spec.active.card : ℝ) ^ 2) / D + 4 / D := by linarith
      _ = (6 + 2 * (spec.active.card : ℝ) ^ 2) / D := by ring
  linarith [show 4 * ((6 + 2 * (spec.active.card : ℝ) ^ 2) / D) + 8 / D =
    (32 + 8 * (spec.active.card : ℝ) ^ 2) / D by ring]

end MatchedTraceNormAndVar

/-! ## Section 5.4: Explicit Polynomial-Size Real-Rotation Preparation Circuits (`app_pool_lower.tex` L325–335) -/

section RealPrepCircuits

/-- Concrete real-orthogonal Dicke-preparation gates acting on `n` data qubits + reversible
    particle counter `Fin (n + 1)` (`⌈log_2(n + 1)⌉` ancilla qubits), implementing
    `app_pool_lower.tex` L325–328 (ZERO black-box phase gates!):
    1. `initCounter r₀`: sets the counter register `|0⟩ ↦ |r₀⟩` reversibly.
    2. `ctrlRy j r_ctrl c s hcs`: real rotation `[[c, -s], [s, c]]` (`c^2 + s^2 = 1`) on qubit `j`
       controlled on counter `= r_ctrl` (using exact `c = √(1 - r/b), s = √(r/b)`).
    3. `decCounterIfOne j`: reversible decrement `(x, r) ↦ (x, r - 1)` when `x j = 1`. -/
inductive DickeGate (n : ℕ) : Type
  | initCounter (r₀ : Fin (n + 1)) : DickeGate n
  | ctrlRy (j : Fin n) (r_ctrl : Fin (n + 1)) (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) : DickeGate n
  | decCounterIfOne (j : Fin n) : DickeGate n

/-- Gate cost of a concrete `DickeGate n` (each acts on 1 qubit + `⌈log_2(n + 1)⌉` counter qubits). -/
def DickeGate.cost {n : ℕ} : DickeGate n → ℕ
  | .initCounter _ => n + 1
  | .ctrlRy _ _ _ _ _ => n + 1
  | .decCounterIfOne _ => n + 1

/-- Total gate count of a Dicke preparation circuit. -/
def totalDickeCost {n : ℕ} (circ : List (DickeGate n)) : ℕ :=
  (circ.map DickeGate.cost).sum

/-- Flip bit `j` of an `n`-qubit bitstring `x : QubitVec n`. -/
def flipBit {n : ℕ} (j : Fin n) (x : QubitVec n) : QubitVec n :=
  Function.update x j (x j + 1)

lemma flipBit_invol {n : ℕ} (j : Fin n) (x : QubitVec n) : flipBit j (flipBit j x) = x := by
  funext i; unfold flipBit
  by_cases h : i = j
  · subst h; simp only [Function.update_self]; generalize x i = b; fin_cases b <;> decide
  · simp [h]

lemma flipBit_ne {n : ℕ} (j : Fin n) (x : QubitVec n) : flipBit j x ≠ x := by
  intro h
  have hj := congrFun h j
  simp only [flipBit, Function.update_self] at hj
  generalize x j = b at hj; fin_cases b <;> exact absurd hj (by decide)

/-- Exact real-orthogonal matrix semantics of each `DickeGate n` on `QubitVec n × Fin (n + 1)`. -/
def DickeGate.toMatrix {n : ℕ} :
    DickeGate n → Matrix (QubitVec n × Fin (n + 1)) (QubitVec n × Fin (n + 1)) ℂ
  | .initCounter r₀ =>
      fun ⟨x, r⟩ ⟨y, r'⟩ => if x = y ∧ r = r' + r₀ then 1 else 0
  | .ctrlRy j r_ctrl c s _ =>
      fun ⟨x, r⟩ ⟨y, r'⟩ =>
        if r = r' then
          if r = r_ctrl then
            if x = y then (c : ℂ)
            else if x = flipBit j y then (if y j = 0 then (s : ℂ) else (-s : ℂ))
            else 0
          else if x = y then 1 else 0
        else 0
  | .decCounterIfOne j =>
      fun ⟨x, r⟩ ⟨y, r'⟩ =>
        if x = y ∧ r = (if y j = 1 then r' - 1 else r') then 1 else 0

lemma DickeGate.toMatrix_isReal {n : ℕ} (g : DickeGate n) :
    IsRealMatrix g.toMatrix := by
  intro ⟨x, r⟩ ⟨y, r'⟩
  cases g with
  | initCounter r₀ => simp only [toMatrix]; split_ifs <;> simp
  | ctrlRy j r_ctrl c s hcs => simp only [toMatrix]; split_ifs <;> simp
  | decCounterIfOne j => simp only [toMatrix]; split_ifs <;> simp

lemma DickeGate.toMatrix_unitary {n : ℕ} (g : DickeGate n) :
    g.toMatrix ∈ Matrix.unitaryGroup (QubitVec n × Fin (n + 1)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext ⟨x, r⟩ ⟨y, r'⟩
  rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.conjTranspose_apply]
  cases g with
  | initCounter r₀ =>
      simp only [toMatrix]
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single x]
      · rw [Finset.sum_eq_single (r + r₀)]
        · by_cases h : (x, r) = (y, r')
          · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp
          · rw [ite_eq_right h]
            have hnot : ¬ (x = y ∧ r + r₀ = r' + r₀) := by
              rintro ⟨rfl, hr⟩; exact h (Prod.ext rfl (add_right_cancel hr))
            rw [ite_eq_right hnot, mul_zero]
        · intro b _ hb; simp [hb]
        · simp
      · intro a _ ha; refine Finset.sum_eq_zero fun b _ => ?_; simp [ha]
      · simp
  | decCounterIfOne j =>
      simp only [toMatrix]
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single x]
      · rw [Finset.sum_eq_single (if x j = 1 then r - 1 else r)]
        · by_cases h : (x, r) = (y, r')
          · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp
          · rw [ite_eq_right h]
            have hnot : ¬ (x = y ∧ (if x j = 1 then r - 1 else r) = (if y j = 1 then r' - 1 else r')) := by
              rintro ⟨rfl, hr⟩
              by_cases hj : x j = 1
              · simp only [hj, ↓reduceIte] at hr
                exact h (Prod.ext rfl (by rw [← sub_add_cancel r 1, ← sub_add_cancel r' 1, hr]))
              · simp only [hj, ↓reduceIte] at hr; exact h (Prod.ext rfl hr)
            simp [hnot]
        · intro b _ hb; simp [hb]
        · simp
      · intro a _ ha; refine Finset.sum_eq_zero fun b _ => ?_; simp [ha]
      · simp
  | ctrlRy j r_ctrl c s hcs =>
      simp only [toMatrix]
      rw [Fintype.sum_prod_type]
      by_cases hrr' : r = r'
      · subst hrr'
        have hsum_r : ∀ a : QubitVec n,
            ∑ b : Fin (n + 1),
              star (if b = r then (if b = r_ctrl then (if a = x then (c : ℂ) else if a = flipBit j x then (if x j = 0 then (s : ℂ) else (-s : ℂ)) else 0) else if a = x then 1 else 0) else 0) *
              (if b = r then (if b = r_ctrl then (if a = y then (c : ℂ) else if a = flipBit j y then (if y j = 0 then (s : ℂ) else (-s : ℂ)) else 0) else if a = y then 1 else 0) else 0) =
            star (if r = r_ctrl then (if a = x then (c : ℂ) else if a = flipBit j x then (if x j = 0 then (s : ℂ) else (-s : ℂ)) else 0) else if a = x then 1 else 0) *
              (if r = r_ctrl then (if a = y then (c : ℂ) else if a = flipBit j y then (if y j = 0 then (s : ℂ) else (-s : ℂ)) else 0) else if a = y then 1 else 0) := by
          intro a
          rw [Finset.sum_eq_single r]
          · simp
          · intro b _ hb; simp [hb]
          · simp
        simp_rw [hsum_r]
        by_cases hrc : r = r_ctrl
        · simp only [hrc, ↓reduceIte]
          -- Sum over `a ∈ {x, flipBit j x}`!
          have hpair : ∑ a : QubitVec n,
                star (if a = x then (c : ℂ) else if a = flipBit j x then (if x j = 0 then (s : ℂ) else (-s : ℂ)) else 0) *
                (if a = y then (c : ℂ) else if a = flipBit j y then (if y j = 0 then (s : ℂ) else (-s : ℂ)) else 0) =
              (c : ℂ) * (if x = y then (c : ℂ) else if x = flipBit j y then (if y j = 0 then (s : ℂ) else (-s : ℂ)) else 0) +
              (if x j = 0 then (s : ℂ) else (-s : ℂ)) *
                (if flipBit j x = y then (c : ℂ) else if flipBit j x = flipBit j y then (if y j = 0 then (s : ℂ) else (-s : ℂ)) else 0) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
            have hmem : flipBit j x ∈ Finset.univ.erase x :=
              Finset.mem_erase.mpr ⟨flipBit_ne j x, Finset.mem_univ _⟩
            rw [← Finset.add_sum_erase _ _ hmem]
            have hrest : ∑ a ∈ (Finset.univ.erase x).erase (flipBit j x),
                star (if a = x then (c : ℂ) else if a = flipBit j x then (if x j = 0 then (s : ℂ) else (-s : ℂ)) else 0) *
                (if a = y then (c : ℂ) else if a = flipBit j y then (if y j = 0 then (s : ℂ) else (-s : ℂ)) else 0) = 0 := by
              refine Finset.sum_eq_zero fun a ha => ?_
              have h1 : a ≠ flipBit j x := (Finset.mem_erase.mp ha).1
              have h2 : a ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
              simp [h1, h2]
            rw [hrest, add_zero, ite_eq_left rfl, ite_eq_right (flipBit_ne j x), ite_eq_left rfl]
            simp only [RCLike.star_def, Complex.conj_ofReal]
            congr 1; split_ifs <;> simp
          rw [hpair]
          by_cases hxy : x = y
          · subst hxy
            simp only [↓reduceIte, flipBit_ne j x]
            have hcsC : (c : ℂ) * (c : ℂ) + (s : ℂ) * (s : ℂ) = 1 := by
              have : ((c ^ 2 + s ^ 2 : ℝ) : ℂ) = (1 : ℂ) := by exact_mod_cast hcs
              push_cast at this; linear_combination this
            by_cases hx0 : x j = 0 <;> simp [hx0] <;> linear_combination hcsC
          · rw [ite_eq_right (fun h => hxy (Prod.mk.inj h).1), ite_eq_right hxy]
            by_cases hfl : x = flipBit j y
            · have hfl' : flipBit j x = y := by rw [hfl, flipBit_invol]
              have hne_fl : flipBit j x ≠ flipBit j y := by rw [hfl']; exact (flipBit_ne j y).symm
              rw [ite_eq_left hfl, ite_eq_left hfl']
              have hbit_opp : x j = 0 ↔ y j ≠ 0 := by
                have hj := congrFun hfl j
                simp only [flipBit, Function.update_self] at hj
                rw [hj]; generalize y j = b; fin_cases b <;> decide
              by_cases hy0 : y j = 0
              · have hx0 : x j ≠ 0 := mt hbit_opp.mp (not_not.mpr hy0)
                simp [hy0, hx0]; ring
              · have hx0 : x j = 0 := hbit_opp.mpr hy0
                simp [hy0, hx0]; ring
            · have hfl' : flipBit j x ≠ y := fun h => hfl (by rw [← h, flipBit_invol])
              have hfl'' : flipBit j x ≠ flipBit j y := fun h => hxy (by
                have := congrArg (flipBit j) h; rwa [flipBit_invol, flipBit_invol] at this)
              simp [hfl, hfl', hfl'']
        · simp only [hrc, ↓reduceIte]
          rw [Finset.sum_eq_single x]
          · by_cases hxy : x = y <;> simp [hxy]
          · intro a _ ha; simp [ha]
          · simp
      · rw [ite_eq_right (fun h => hrr' (Prod.mk.inj h).2)]
        refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
        by_cases hbr : b = r
        · subst hbr; simp [hrr']
        · simp [hbr]

/-- Matrix of a list of Dicke preparation gates applied left-to-right (head gate applied FIRST):
    `evalDickeCircuit (g :: gs) = evalDickeCircuit gs * g.toMatrix`. -/
def evalDickeCircuit {n : ℕ} :
    List (DickeGate n) → Matrix (QubitVec n × Fin (n + 1)) (QubitVec n × Fin (n + 1)) ℂ
  | [] => 1
  | g :: gs => evalDickeCircuit gs * g.toMatrix

lemma evalDickeCircuit_append {n : ℕ} (c₁ c₂ : List (DickeGate n)) :
    evalDickeCircuit (c₁ ++ c₂) = evalDickeCircuit c₂ * evalDickeCircuit c₁ := by
  induction c₁ with
  | nil => simp [evalDickeCircuit]
  | cons g gs ih => simp [evalDickeCircuit, ih, Matrix.mul_assoc]

lemma evalDickeCircuit_isReal {n : ℕ} (circ : List (DickeGate n)) :
    IsRealMatrix (evalDickeCircuit circ) := by
  induction circ with
  | nil =>
      intro x y; simp only [evalDickeCircuit, Matrix.one_apply]; split_ifs <;> simp
  | cons g gs ih =>
      intro x y
      simp only [evalDickeCircuit, Matrix.mul_apply, Complex.im_sum]
      refine Finset.sum_eq_zero fun z _ => ?_
      rw [Complex.mul_im, ih x z, g.toMatrix_isReal z y, mul_zero, zero_mul, add_zero]

lemma evalDickeCircuit_unitary {n : ℕ} (circ : List (DickeGate n)) :
    evalDickeCircuit circ ∈ Matrix.unitaryGroup (QubitVec n × Fin (n + 1)) ℂ := by
  induction circ with
  | nil => exact one_mem _
  | cons g gs ih => exact mul_mem ih g.toMatrix_unitary

/-- Real rotation step for mode `j` (`b = n - j` modes remaining) rotating qubit `j` by
    `c = √(1 - r / b), s = √(r / b)` for each `r ∈ {1, ..., min b (n / 2)}`, followed by
    reversible decrement `decCounterIfOne j` (`app_pool_lower.tex` L325–328). -/
def dickeModeStep (n : ℕ) (j : Fin n) : List (DickeGate n) :=
  let b : ℕ := n - j.val
  let rots : List (DickeGate n) :=
    (List.range (min b (n / 2))).map fun idx =>
      let r : ℕ := idx + 1
      if hrb : r ≤ b ∧ r < n + 1 then
        DickeGate.ctrlRy j ⟨r, hrb.2⟩
          (Real.sqrt (1 - (r : ℝ) / (b : ℝ)))
          (Real.sqrt ((r : ℝ) / (b : ℝ)))
          (by
            have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
            have hr_le : (r : ℝ) / (b : ℝ) ≤ 1 := (div_le_one hb_pos).mpr (by exact_mod_cast hrb.1)
            rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by positivity)]; ring)
      else
        DickeGate.initCounter 0
  rots ++ [DickeGate.decCounterIfOne j]

private def finPrefix (n : ℕ) : (k : ℕ) → k ≤ n → List (Fin n)
  | 0, _ => []
  | k + 1, hk => finPrefix n k (by omega) ++ [⟨k, hk⟩]

private lemma finPrefix_length (n : ℕ) : ∀ (k : ℕ) (hk : k ≤ n), (finPrefix n k hk).length = k
  | 0, _ => rfl
  | k + 1, hk => by simp [finPrefix, finPrefix_length n k (by omega)]

private lemma list_sum_le_length_mul (l : List ℕ) (B : ℕ) (h : ∀ x ∈ l, x ≤ B) :
    l.sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.sum_cons, List.length_cons]
      have ha : a ≤ B := h a (List.mem_cons_self ..)
      have ht : t.sum ≤ t.length * B := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
      nlinarith

private lemma list_sum_map_flatMap {α β : Type*} (l : List α) (f : α → List β) (g : β → ℕ) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

/-- **Explicit Dicke-state real-rotation circuit (`app_pool_lower.tex` L325–327):**
    initializes the particle counter to `n / 2`, then applies `dickeModeStep n j` for
    `j = 0, 1, ..., n - 1` (total `≤ n^2 + 1` elementary real gates, total cost `≤ (n + 1)^3`). -/
def dickePrepCircuit (n : ℕ) : List (DickeGate n) :=
  DickeGate.initCounter ⟨n / 2, by omega⟩ ::
    ((finPrefix n n le_rfl).flatMap (dickeModeStep n))

lemma dickePrepCircuit_cost_le (n : ℕ) :
    totalDickeCost (dickePrepCircuit n) ≤ (n + 1) * (n * (n / 2 + 1) + 1) := by
  have hstep : ∀ j : Fin n, totalDickeCost (dickeModeStep n j) ≤ (n + 1) * (n / 2 + 1) := by
    intro j
    unfold dickeModeStep totalDickeCost
    rw [List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, DickeGate.cost]
    have hterm : ∀ x ∈ ((List.range (min (n - j.val) (n / 2))).map fun idx =>
        if hrb : idx + 1 ≤ n - j.val ∧ idx + 1 < n + 1 then
          DickeGate.ctrlRy j ⟨idx + 1, hrb.2⟩
            (Real.sqrt (1 - ((idx + 1 : ℕ) : ℝ) / ((n - j.val : ℕ) : ℝ)))
            (Real.sqrt (((idx + 1 : ℕ) : ℝ) / ((n - j.val : ℕ) : ℝ)))
            (by
              have hb_pos : (0 : ℝ) < ((n - j.val : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - j.val)
              have hr_le : ((idx + 1 : ℕ) : ℝ) / ((n - j.val : ℕ) : ℝ) ≤ 1 :=
                (div_le_one hb_pos).mpr (by exact_mod_cast hrb.1)
              rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by positivity)]; ring)
        else DickeGate.initCounter 0).map DickeGate.cost, x ≤ n + 1 := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨g, hg, rfl⟩
      rcases List.mem_map.mp hg with ⟨idx, _, rfl⟩
      split_ifs <;> simp [DickeGate.cost]
    have h1 := list_sum_le_length_mul _ (n + 1) hterm
    simp only [List.length_map, List.length_range] at h1
    have h2 : min (n - j.val) (n / 2) ≤ n / 2 := min_le_right _ _
    nlinarith
  unfold dickePrepCircuit totalDickeCost
  rw [List.map_cons, List.sum_cons, list_sum_map_flatMap]
  have hflat : ((finPrefix n n le_rfl).map (fun j => ((dickeModeStep n j).map DickeGate.cost).sum)).sum ≤
      n * ((n + 1) * (n / 2 + 1)) := by
    have hterm : ∀ x ∈ (finPrefix n n le_rfl).map (fun j => ((dickeModeStep n j).map DickeGate.cost).sum),
        x ≤ (n + 1) * (n / 2 + 1) := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨j, _, rfl⟩
      exact hstep j
    calc _ ≤ ((finPrefix n n le_rfl).map _).length * ((n + 1) * (n / 2 + 1)) := list_sum_le_length_mul _ _ hterm
      _ = n * ((n + 1) * (n / 2 + 1)) := by rw [List.length_map, finPrefix_length]
  simp only [DickeGate.cost]
  nlinarith

/-- Computational basis state `|0^n, 0⟩` on `QubitVec n × Fin (n + 1)`. -/
def basisZeroState (n : ℕ) : (QubitVec n × Fin (n + 1)) → ℂ :=
  fun ⟨x, r⟩ => if x = (fun _ => 0) ∧ r = 0 then 1 else 0

/-- Embed a half-filled ket `ψ` onto `QubitVec n × Fin (n + 1)` with the counter ancilla cleanly in `|0⟩`. -/
def embedKetZeroAnc {n : ℕ} (ψ : Ket (HalfFilled n)) : (QubitVec n × Fin (n + 1)) → ℂ :=
  fun ⟨x, r⟩ => if r = 0 then (embedHalfFilledKet ψ).vec x else 0

/-- Prefix Hamming weight of modes `< k` in `x : QubitVec n`. -/
private def prefixOcc {n : ℕ} (k : ℕ) (x : QubitVec n) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => i.val < k ∧ x i = 1)).card

private lemma nat_mul_choose_succ (m k : ℕ) :
    (k + 1) * Nat.choose (m + 1) (k + 1) = (m + 1) * Nat.choose m k := by
  induction m generalizing k with
  | zero =>
      cases k with
      | zero => simp
      | succ k => simp [Nat.choose_eq_zero_of_lt (by omega : 1 < k + 2)]
  | succ m ih =>
      cases k with
      | zero => simp
      | succ k =>
          have h1 := ih (k + 1)
          have h2 := ih k
          calc (k + 2) * Nat.choose (m + 2) (k + 2)
              = (k + 2) * (Nat.choose (m + 1) (k + 1) + Nat.choose (m + 1) (k + 2)) := by
                  rw [Nat.choose_succ_succ (m + 1) (k + 1)]
            _ = (k + 1) * Nat.choose (m + 1) (k + 1) + Nat.choose (m + 1) (k + 1) +
                  (k + 2) * Nat.choose (m + 1) (k + 2) := by ring
            _ = (m + 1) * Nat.choose m k + Nat.choose (m + 1) (k + 1) +
                  (m + 1) * Nat.choose m (k + 1) := by rw [h2, h1]
            _ = (m + 1) * (Nat.choose m k + Nat.choose m (k + 1)) + Nat.choose (m + 1) (k + 1) := by ring
            _ = (m + 1) * Nat.choose (m + 1) (k + 1) + Nat.choose (m + 1) (k + 1) := by
                  rw [← Nat.choose_succ_succ m k]
            _ = (m + 2) * Nat.choose (m + 1) (k + 1) := by ring

/-- **Exact Dicke-State Preparation Theorem (`app_pool_lower.tex` L325–327):**
    Applying `evalDickeCircuit (dickePrepCircuit n)` to `|0^n, 0⟩` produces the **EXACT** uniform
    half-filled superposition `D^{-1/2} ∑_{occCount x = n/2} |x, 0⟩` with the counter ancilla
    cleanly uncomputed back to `|0⟩`! -/
theorem evalDickeCircuit_dickePrep (n : ℕ) :
    evalDickeCircuit (dickePrepCircuit n) *ᵥ basisZeroState n =
      fun ⟨x, r⟩ =>
        if occCount x = n / 2 ∧ r = 0 then
          (((Real.sqrt (Nat.choose n (n / 2) : ℝ))⁻¹ : ℝ) : ℂ)
        else 0 := by
  -- Loop invariant after processing prefix `k ≤ n` (`0, ..., k - 1`):
  -- amplitude at `(x, r)` is `√(C(n - k, r) / C(n, n/2))` when `x` is `0` on modes `≥ k`,
  -- `prefixOcc k x + r.val = n / 2`, and `r.val ≤ n - k`, and `0` otherwise!
  let invVec : (k : ℕ) → (QubitVec n × Fin (n + 1)) → ℂ := fun k ⟨x, r⟩ =>
    if (∀ i : Fin n, k ≤ i.val → x i = 0) ∧ prefixOcc k x + r.val = n / 2 ∧ r.val ≤ n - k then
      ((Real.sqrt ((Nat.choose (n - k) r.val : ℝ) / (Nat.choose n (n / 2) : ℝ)) : ℝ) : ℂ)
    else 0
  have hC_pos : (0 : ℝ) < (Nat.choose n (n / 2) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.div_le_self n 2))
  -- Base case `k = 0`: `initCounter (n / 2)` maps `|0^n, 0⟩` to `invVec 0`!
  have hbase : (DickeGate.initCounter ⟨n / 2, by omega⟩).toMatrix *ᵥ basisZeroState n = invVec 0 := by
    funext ⟨x, r⟩
    simp only [Matrix.mulVec, dotProduct, DickeGate.toMatrix, basisZeroState, invVec]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (fun _ : Fin n => (0 : Qubit))]
    · rw [Finset.sum_eq_single (0 : Fin (n + 1))]
      · simp only [true_and, ↓reduceIte, mul_one, zero_add]
        have h0_occ : prefixOcc 0 x = 0 := by
          unfold prefixOcc; convert Finset.card_empty; ext i; simp
        have hcond : (x = (fun _ => 0) ∧ r = ⟨n / 2, by omega⟩) ↔
            ((∀ i : Fin n, 0 ≤ i.val → x i = 0) ∧ prefixOcc 0 x + r.val = n / 2 ∧ r.val ≤ n - 0) := by
          rw [h0_occ, zero_add]
          constructor
          · rintro ⟨rfl, rfl⟩; exact ⟨fun _ _ => rfl, rfl, Nat.div_le_self n 2⟩
          · rintro ⟨hx0, hr, _⟩; exact ⟨funext fun i => hx0 i (Nat.zero_le _), Fin.ext hr⟩
        by_cases h : x = (fun _ => 0) ∧ r = ⟨n / 2, by omega⟩
        · rw [ite_eq_left h, ite_eq_left (hcond.mp h), h.2]
          simp [div_self hC_pos.ne']
        · rw [ite_eq_right h, ite_eq_right (mt hcond.mpr h)]
      · intro b _ hb; simp [hb]
      · simp
    · intro y _ hy; refine Finset.sum_eq_zero fun b _ => ?_; simp [hy]
    · simp
  -- Single mode step `j`: `evalDickeCircuit (dickeModeStep n j) *ᵥ invVec j.val = invVec (j.val + 1)`!
  have hstep : ∀ j : Fin n,
      evalDickeCircuit (dickeModeStep n j) *ᵥ invVec j.val = invVec (j.val + 1) := by
    intro j
    set b : ℕ := n - j.val
    have hb_pos : 0 < b := by omega
    have hbR_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb_pos
    -- First evaluate the rotation loop `rots` on `invVec j.val`:
    -- For each `r_val ∈ {1, ..., min b (n / 2)}`, `ctrlRy j r_val` acts ONLY on counter `= r_val`,
    -- splitting `|x_0, r⟩` (with `x j = 0`) into `c |x_0, r⟩ + s |flipBit j x_0, r⟩`!
    let midVec : (QubitVec n × Fin (n + 1)) → ℂ := fun ⟨x, r⟩ =>
      if (∀ i : Fin n, j.val + 1 ≤ i.val → x i = 0) ∧ prefixOcc j.val x + r.val = n / 2 ∧ r.val ≤ b then
        if x j = 0 then
          if r.val ≤ b - 1 then
            ((Real.sqrt ((Nat.choose (b - 1) r.val : ℝ) / (Nat.choose n (n / 2) : ℝ)) : ℝ) : ℂ)
          else 0
        else
          if 1 ≤ r.val then
            ((Real.sqrt ((Nat.choose (b - 1) (r.val - 1) : ℝ) / (Nat.choose n (n / 2) : ℝ)) : ℝ) : ℂ)
          else 0
      else 0
    -- Apply a list of disjoint-control `ctrlRy` gates on `invVec j.val` by induction on `L ≤ min b (n/2)`!
    let rotGate : ℕ → DickeGate n := fun idx =>
      let r : ℕ := idx + 1
      if hrb : r ≤ b ∧ r < n + 1 then
        DickeGate.ctrlRy j ⟨r, hrb.2⟩
          (Real.sqrt (1 - (r : ℝ) / (b : ℝ)))
          (Real.sqrt ((r : ℝ) / (b : ℝ)))
          (by
            have hr_le : (r : ℝ) / (b : ℝ) ≤ 1 := (div_le_one hbR_pos).mpr (by exact_mod_cast hrb.1)
            rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by positivity)]; ring)
      else DickeGate.initCounter 0
    let partialVec : ℕ → (QubitVec n × Fin (n + 1)) → ℂ := fun L ⟨x, r⟩ =>
      if r.val ≤ L ∧ 1 ≤ r.val then midVec (x, r) else invVec j.val (x, r)
    have hrots_ind : ∀ L : ℕ, L ≤ min b (n / 2) →
        evalDickeCircuit ((List.range L).map rotGate) *ᵥ invVec j.val = partialVec L := by
      intro L hL
      induction L with
      | zero =>
          funext ⟨x, r⟩
          simp only [List.range_zero, List.map_nil, evalDickeCircuit, Matrix.one_mulVec, partialVec]
          have hnot : ¬ (r.val ≤ 0 ∧ 1 ≤ r.val) := by omega
          rw [ite_eq_right hnot]
      | succ L ih =>
          rw [List.range_succ, List.map_append, evalDickeCircuit_append, ← Matrix.mulVec_mulVec,
            ih (by omega)]
          simp only [List.map_cons, List.map_nil, evalDickeCircuit, Matrix.one_mul]
          have hrb : L + 1 ≤ b ∧ L + 1 < n + 1 := by
            have := le_min_iff.mp hL; omega
          have hcs_L : (Real.sqrt (1 - ((L + 1 : ℕ) : ℝ) / (b : ℝ))) ^ 2 +
              (Real.sqrt (((L + 1 : ℕ) : ℝ) / (b : ℝ))) ^ 2 = 1 := by
            have hr_le : ((L + 1 : ℕ) : ℝ) / (b : ℝ) ≤ 1 := (div_le_one hbR_pos).mpr (by exact_mod_cast hrb.1)
            rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by positivity)]; ring
          have hgate : rotGate L = DickeGate.ctrlRy j ⟨L + 1, hrb.2⟩
              (Real.sqrt (1 - ((L + 1 : ℕ) : ℝ) / (b : ℝ)))
              (Real.sqrt (((L + 1 : ℕ) : ℝ) / (b : ℝ))) hcs_L := by
            dsimp only [rotGate]; rw [dite_eq_left hrb]
          rw [hgate]
          funext ⟨x, r⟩
          simp only [Matrix.mulVec, dotProduct, DickeGate.toMatrix]
          rw [Fintype.sum_prod_type]
          have hsum_r : ∀ y : QubitVec n,
              ∑ r' : Fin (n + 1),
                (if r = r' then (if r = ⟨L + 1, hrb.2⟩ then
                  (if x = y then (Real.sqrt (1 - ((L + 1 : ℕ) : ℝ) / (b : ℝ)) : ℂ)
                   else if x = flipBit j y then (if y j = 0 then (Real.sqrt (((L + 1 : ℕ) : ℝ) / (b : ℝ)) : ℂ)
                     else -(Real.sqrt (((L + 1 : ℕ) : ℝ) / (b : ℝ)) : ℂ))
                   else 0)
                  else if x = y then 1 else 0) else 0) * partialVec L (y, r') =
              (if r = ⟨L + 1, hrb.2⟩ then
                (if x = y then (Real.sqrt (1 - ((L + 1 : ℕ) : ℝ) / (b : ℝ)) : ℂ)
                 else if x = flipBit j y then (if y j = 0 then (Real.sqrt (((L + 1 : ℕ) : ℝ) / (b : ℝ)) : ℂ)
                   else -(Real.sqrt (((L + 1 : ℕ) : ℝ) / (b : ℝ)) : ℂ))
                 else 0)
                else if x = y then 1 else 0) * partialVec L (y, r) := by
            intro y
            rw [Finset.sum_eq_single r]
            · simp
            · intro r' _ hr'; simp [Ne.symm hr']
            · simp
          simp_rw [hsum_r]
          by_cases hrc : r = ⟨L + 1, hrb.2⟩
          · -- Active control `r = L + 1`: `partialVec L (y, r) = invVec j.val (y, r)` (supported ONLY on `y j = 0`!)
            simp only [hrc, ↓reduceIte]
            have hpart_L : ∀ y : QubitVec n, partialVec L (y, ⟨L + 1, hrb.2⟩) = invVec j.val (y, ⟨L + 1, hrb.2⟩) := by
              intro y; dsimp only [partialVec]; rw [ite_eq_right (by omega)]
            simp_rw [hpart_L]
            have hsum_two : ∑ y : QubitVec n,
                  (if x = y then (Real.sqrt (1 - ((L + 1 : ℕ) : ℝ) / (b : ℝ)) : ℂ)
                   else if x = flipBit j y then (if y j = 0 then (Real.sqrt (((L + 1 : ℕ) : ℝ) / (b : ℝ)) : ℂ)
                     else -(Real.sqrt (((L + 1 : ℕ) : ℝ) / (b : ℝ)) : ℂ))
                   else 0) * invVec j.val (y, ⟨L + 1, hrb.2⟩) =
                (Real.sqrt (1 - ((L + 1 : ℕ) : ℝ) / (b : ℝ)) : ℂ) * invVec j.val (x, ⟨L + 1, hrb.2⟩) +
                (if (flipBit j x) j = 0 then (Real.sqrt (((L + 1 : ℕ) : ℝ) / (b : ℝ)) : ℂ)
                 else -(Real.sqrt (((L + 1 : ℕ) : ℝ) / (b : ℝ)) : ℂ)) * invVec j.val (flipBit j x, ⟨L + 1, hrb.2⟩) := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
              have hmem : flipBit j x ∈ Finset.univ.erase x :=
                Finset.mem_erase.mpr ⟨flipBit_ne j x, Finset.mem_univ _⟩
              rw [← Finset.add_sum_erase _ _ hmem]
              have hrest : ∑ y ∈ (Finset.univ.erase x).erase (flipBit j x),
                  (if x = y then (Real.sqrt (1 - ((L + 1 : ℕ) : ℝ) / (b : ℝ)) : ℂ)
                   else if x = flipBit j y then (if y j = 0 then (Real.sqrt (((L + 1 : ℕ) : ℝ) / (b : ℝ)) : ℂ)
                     else -(Real.sqrt (((L + 1 : ℕ) : ℝ) / (b : ℝ)) : ℂ))
                   else 0) * invVec j.val (y, ⟨L + 1, hrb.2⟩) = 0 := by
                refine Finset.sum_eq_zero fun y hy => ?_
                have h1 : y ≠ flipBit j x := (Finset.mem_erase.mp hy).1
                have h2 : y ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
                have h3 : x ≠ flipBit j y := fun hc => h1 (by rw [hc, flipBit_invol])
                simp [h2.symm, h3]
              rw [hrest, add_zero, ite_eq_left rfl, ite_eq_right (flipBit_ne j x).symm,
                ite_eq_left (flipBit_invol j x).symm]
            rw [hsum_two]
            -- Simplify RHS `partialVec (L + 1) (x, ⟨L + 1, hrb.2⟩) = midVec (x, ⟨L + 1, hrb.2⟩)`!
            have hrhs : partialVec (L + 1) (x, ⟨L + 1, hrb.2⟩) = midVec (x, ⟨L + 1, hrb.2⟩) := by
              dsimp only [partialVec]; rw [ite_eq_left (by omega)]
            rw [hrhs]
            -- Notice `prefixOcc j.val (flipBit j x) = prefixOcc j.val x`!
            have hpref_fl : prefixOcc j.val (flipBit j x) = prefixOcc j.val x := by
              unfold prefixOcc; congr 1; ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, flipBit]
              by_cases hij : i = j
              · subst hij; simp
              · simp [hij]
            have htail_fl : (∀ i : Fin n, j.val + 1 ≤ i.val → flipBit j x i = 0) ↔
                (∀ i : Fin n, j.val + 1 ≤ i.val → x i = 0) := by
              constructor <;> intro h i hi
              · have := h i hi; have hne : i ≠ j := fun hc => by subst hc; omega
                simpa [flipBit, hne] using this
              · have hne : i ≠ j := fun hc => by subst hc; omega
                simpa [flipBit, hne] using h i hi
            by_cases hxj0 : x j = 0
            · -- `x j = 0`: `(flipBit j x) j = 1`, so `invVec j.val (flipBit j x, _)` vanishes!
              have hfl1 : (flipBit j x) j = 1 := by simp [flipBit, hxj0]
              have hinv_fl0 : invVec j.val (flipBit j x, ⟨L + 1, hrb.2⟩) = 0 := by
                dsimp only [invVec]; rw [ite_eq_right]; rintro ⟨h0, _, _⟩
                have := h0 j le_rfl; rw [hfl1] at this; exact absurd this (by decide)
              rw [hinv_fl0, mul_zero, add_zero]
              dsimp only [invVec, midVec]
              rw [ite_eq_left hxj0]
              have hcond_eq : ((∀ i : Fin n, j.val ≤ i.val → x i = 0) ∧ prefixOcc j.val x + (L + 1) = n / 2 ∧ L + 1 ≤ b) ↔
                  ((∀ i : Fin n, j.val + 1 ≤ i.val → x i = 0) ∧ prefixOcc j.val x + (L + 1) = n / 2 ∧ L + 1 ≤ b) := by
                constructor
                · rintro ⟨h0, h1, h2⟩; exact ⟨fun i hi => h0 i (by omega), h1, h2⟩
                · rintro ⟨h0, h1, h2⟩; refine ⟨fun i hi => ?_, h1, h2⟩
                  by_cases hij : i = j
                  · subst hij; exact hxj0
                  · exact h0 i (by have : i.val ≠ j.val := fun hc => hij (Fin.ext hc); omega)
              by_cases hc : (∀ i : Fin n, j.val + 1 ≤ i.val → x i = 0) ∧ prefixOcc j.val x + (L + 1) = n / 2 ∧ L + 1 ≤ b
              · rw [ite_eq_left (hcond_eq.mpr hc), ite_eq_left hc]
                by_cases hLb : L + 1 ≤ b - 1
                · rw [ite_eq_left hLb, ← Complex.ofReal_mul]
                  congr 1
                  rw [← Real.sqrt_mul (by
                    have : ((L + 1 : ℕ) : ℝ) / (b : ℝ) ≤ 1 := (div_le_one hbR_pos).mpr (by exact_mod_cast hrb.1)
                    linarith)]
                  congr 1
                  -- Binomial identity: `(1 - r / b) * C(b, r) = C(b - 1, r)` (`b * C(b - 1, r) = (b - r) * C(b, r)`)!
                  have hbin : (b - (L + 1)) * Nat.choose b (L + 1) = b * Nat.choose (b - 1) (L + 1) := by
                    have hsym1 : Nat.choose b (L + 1) = Nat.choose b (b - (L + 1)) :=
                      (Nat.choose_symm hrb.1).symm
                    have hsym2 : Nat.choose (b - 1) (L + 1) = Nat.choose (b - 1) (b - 1 - (L + 1)) :=
                      (Nat.choose_symm hLb).symm
                    rw [hsym1, hsym2]
                    have hsub : b - (L + 1) = (b - 1 - (L + 1)) + 1 := by omega
                    have hb1 : b = (b - 1) + 1 := by omega
                    rw [hsub]
                    conv_lhs => rw [hb1]
                    conv_rhs => rw [hb1]
                    exact nat_mul_choose_succ (b - 1) (b - 1 - (L + 1))
                  have hbinR : ((b : ℝ) - ((L + 1 : ℕ) : ℝ)) * (Nat.choose b (L + 1) : ℝ) =
                      (b : ℝ) * (Nat.choose (b - 1) (L + 1) : ℝ) := by
                    have h1 : (((b - (L + 1)) * Nat.choose b (L + 1) : ℕ) : ℝ) =
                        ((b * Nat.choose (b - 1) (L + 1) : ℕ) : ℝ) := by exact_mod_cast hbin
                    push_cast [Nat.cast_sub hrb.1] at h1 ⊢
                    exact h1
                  field_simp [hbR_pos.ne', hC_pos.ne']
                  linarith
                · rw [ite_eq_right hLb]
                  have heq_b : L + 1 = b := by omega
                  rw [heq_b, div_self hbR_pos.ne', sub_self, Real.sqrt_zero, Complex.ofReal_zero, zero_mul]
              · rw [ite_eq_right (mt hcond_eq.mp hc), ite_eq_right hc, mul_zero]
            · -- `x j = 1`: `invVec j.val (x, _)` vanishes, while `(flipBit j x) j = 0` contributes!
              have hxj1 : x j = 1 := by generalize x j = q at hxj0 ⊢; fin_cases q <;> simp_all
              have hfl0 : (flipBit j x) j = 0 := by simp [flipBit, hxj1]
              have hinv_x0 : invVec j.val (x, ⟨L + 1, hrb.2⟩) = 0 := by
                dsimp only [invVec]; rw [ite_eq_right]; rintro ⟨h0, _, _⟩
                have := h0 j le_rfl; rw [hxj1] at this; exact absurd this (by decide)
              rw [hinv_x0, mul_zero, zero_add, ite_eq_left hfl0]
              dsimp only [invVec, midVec]
              rw [ite_eq_right hxj0, ite_eq_left (by omega : 1 ≤ L + 1)]
              have hcond_eq : ((∀ i : Fin n, j.val ≤ i.val → flipBit j x i = 0) ∧
                    prefixOcc j.val (flipBit j x) + (L + 1) = n / 2 ∧ L + 1 ≤ b) ↔
                  ((∀ i : Fin n, j.val + 1 ≤ i.val → x i = 0) ∧ prefixOcc j.val x + (L + 1) = n / 2 ∧ L + 1 ≤ b) := by
                rw [hpref_fl]
                constructor
                · rintro ⟨h0, h1, h2⟩; exact ⟨htail_fl.mp (fun i hi => h0 i (by omega)), h1, h2⟩
                · rintro ⟨h0, h1, h2⟩; refine ⟨fun i hi => ?_, h1, h2⟩
                  by_cases hij : i = j
                  · subst hij; exact hfl0
                  · exact htail_fl.mpr h0 i (by have : i.val ≠ j.val := fun hc => hij (Fin.ext hc); omega)
              by_cases hc : (∀ i : Fin n, j.val + 1 ≤ i.val → x i = 0) ∧ prefixOcc j.val x + (L + 1) = n / 2 ∧ L + 1 ≤ b
              · rw [ite_eq_left (hcond_eq.mpr hc), ite_eq_left hc, ← Complex.ofReal_mul]
                congr 1
                rw [← Real.sqrt_mul (by positivity)]
                congr 1
                -- Binomial identity: `(L + 1) * C(b, L + 1) = b * C(b - 1, L)`!
                have hbin : (L + 1) * Nat.choose b (L + 1) = b * Nat.choose (b - 1) L := by
                  have hb1 : b = (b - 1) + 1 := by omega
                  conv_lhs => rw [hb1]
                  conv_rhs => rw [hb1]
                  exact nat_mul_choose_succ (b - 1) L
                have hbinR : ((L + 1 : ℕ) : ℝ) * (Nat.choose b (L + 1) : ℝ) =
                    (b : ℝ) * (Nat.choose (b - 1) L : ℝ) := by exact_mod_cast hbin
                simp only [Nat.add_sub_cancel]
                field_simp [hbR_pos.ne', hC_pos.ne']
                linarith
              · rw [ite_eq_right (mt hcond_eq.mp hc), ite_eq_right hc, mul_zero]
          · -- Inactive control `r ≠ L + 1`: gate acts as identity!
            simp only [hrc, ↓reduceIte]
            rw [Finset.sum_eq_single x]
            · simp only [↓reduceIte, one_mul, partialVec]
              have hiff : (r.val ≤ L ∧ 1 ≤ r.val) ↔ (r.val ≤ L + 1 ∧ 1 ≤ r.val) := by
                have hne : r.val ≠ L + 1 := fun hc => hrc (Fin.ext hc)
                omega
              by_cases h1 : r.val ≤ L ∧ 1 ≤ r.val
              · rw [ite_eq_left h1, ite_eq_left (hiff.mp h1)]
              · rw [ite_eq_right h1, ite_eq_right (mt hiff.mpr h1)]
            · intro y _ hy; simp [hy.symm]
            · simp
    -- At `L = min b (n / 2)`, `partialVec L = midVec` everywhere (including `r = 0` and `r > min b (n/2)`!):
    have hpart_eq_mid : partialVec (min b (n / 2)) = midVec := by
      funext ⟨x, r⟩
      dsimp only [partialVec]
      by_cases h : r.val ≤ min b (n / 2) ∧ 1 ≤ r.val
      · rw [ite_eq_left h]
      · rw [ite_eq_right h]
        dsimp only [invVec, midVec]
        by_cases hr0 : r.val = 0
        · -- `r = 0`: both `invVec j` and `midVec` require `x j = 0`, `prefixOcc j x = n / 2`, and give `√(1 / C(n, n/2))`!
          have hcond_iff : ((∀ i : Fin n, j.val ≤ i.val → x i = 0) ∧ prefixOcc j.val x + r.val = n / 2 ∧ r.val ≤ b) ↔
              (((∀ i : Fin n, j.val + 1 ≤ i.val → x i = 0) ∧ prefixOcc j.val x + r.val = n / 2 ∧ r.val ≤ b) ∧ x j = 0) := by
            constructor
            · rintro ⟨h0, h1, h2⟩; exact ⟨⟨fun i hi => h0 i (by omega), h1, h2⟩, h0 j le_rfl⟩
            · rintro ⟨⟨h0, h1, h2⟩, hxj⟩; refine ⟨fun i hi => ?_, h1, h2⟩
              by_cases hij : i = j
              · subst hij; exact hxj
              · exact h0 i (by have : i.val ≠ j.val := fun hc => hij (Fin.ext hc); omega)
          by_cases hc : (∀ i : Fin n, j.val + 1 ≤ i.val → x i = 0) ∧ prefixOcc j.val x + r.val = n / 2 ∧ r.val ≤ b
          · rw [ite_eq_left hc]
            by_cases hxj : x j = 0
            · rw [ite_eq_left hxj, ite_eq_left (by omega : r.val ≤ b - 1), ite_eq_left (hcond_iff.mpr ⟨hc, hxj⟩)]
              simp [hr0]
            · rw [ite_eq_right hxj, ite_eq_right (by omega : ¬ 1 ≤ r.val), ite_eq_right (fun h1 => hxj (hcond_iff.mp h1).2)]
          · rw [ite_eq_right hc, ite_eq_right (fun h1 => hc (hcond_iff.mp h1).1)]
        · -- `r > min b (n / 2)`: impossible for `prefixOcc + r = n / 2 ∧ r ≤ b`, so BOTH are `0`!
          have hnot : ¬ (prefixOcc j.val x + r.val = n / 2 ∧ r.val ≤ b) := by omega
          rw [ite_eq_right (fun hc => hnot hc.2), ite_eq_right (fun hc => hnot hc.2)]
    -- Now apply `decCounterIfOne j` to `midVec` to obtain `invVec (j.val + 1)`!
    unfold dickeModeStep
    rw [evalDickeCircuit_append, ← Matrix.mulVec_mulVec]
    change (evalDickeCircuit [DickeGate.decCounterIfOne j]) *ᵥ
      (evalDickeCircuit ((List.range (min b (n / 2))).map rotGate) *ᵥ invVec j.val) = _
    rw [hrots_ind (min b (n / 2)) le_rfl, hpart_eq_mid]
    simp only [evalDickeCircuit, Matrix.one_mul]
    funext ⟨x, r⟩
    simp only [Matrix.mulVec, dotProduct, DickeGate.toMatrix]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
    · have hpref_succ : prefixOcc (j.val + 1) x = prefixOcc j.val x + if x j = 1 then 1 else 0 := by
        unfold prefixOcc
        have hf : Finset.univ.filter (fun i : Fin n => i.val < j.val + 1 ∧ x i = 1) =
            (if x j = 1 then insert j else id) (Finset.univ.filter (fun i : Fin n => i.val < j.val ∧ x i = 1)) := by
          by_cases hxj : x j = 1
          · rw [ite_eq_left hxj]; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            constructor
            · rintro ⟨hlt, h1⟩
              by_cases hij : i = j
              · left; exact hij
              · right; exact ⟨by have : i.val ≠ j.val := fun hc => hij (Fin.ext hc); omega, h1⟩
            · rintro (rfl | ⟨hlt, h1⟩); exact ⟨by omega, hxj⟩; exact ⟨by omega, h1⟩
          · rw [ite_eq_right hxj]; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, id_eq]
            constructor
            · rintro ⟨hlt, h1⟩
              have hij : i ≠ j := fun hc => hxj (hc ▸ h1)
              exact ⟨by have : i.val ≠ j.val := fun hc => hij (Fin.ext hc); omega, h1⟩
            · rintro ⟨hlt, h1⟩; exact ⟨by omega, h1⟩
        rw [hf]
        by_cases hxj : x j = 1
        · rw [ite_eq_left hxj, ite_eq_left hxj, Finset.card_insert_of_notMem (by simp)]
        · rw [ite_eq_right hxj, ite_eq_right hxj, id_eq, add_zero]
      by_cases hxj0 : x j = 0
      · have hxj1 : x j ≠ 1 := by rw [hxj0]; decide
        rw [Finset.sum_eq_single r]
        · simp only [hxj0, show (0 : Qubit) ≠ 1 by decide, true_and, ↓reduceIte, one_mul, midVec,
            invVec, hpref_succ, add_zero]
          have hb1 : n - (j.val + 1) = b - 1 := by omega
          rw [hb1]
          by_cases hc : (∀ i : Fin n, j.val + 1 ≤ i.val → x i = 0) ∧ prefixOcc j.val x + r.val = n / 2 ∧ r.val ≤ b - 1
          · rw [ite_eq_left ⟨hc.1, hc.2.1, by omega⟩, ite_eq_left hc.2.2, ite_eq_left hc]
          · rw [ite_eq_right hc]
            by_cases hc' : (∀ i : Fin n, j.val + 1 ≤ i.val → x i = 0) ∧ prefixOcc j.val x + r.val = n / 2 ∧ r.val ≤ b
            · rw [ite_eq_left hc', ite_eq_right (fun hr => hc ⟨hc'.1, hc'.2.1, hr⟩)]
            · rw [ite_eq_right hc']
        · intro r' _ hr'; simp [hxj1, Ne.symm hr']
        · simp
      · have hxj1 : x j = 1 := by generalize x j = q at hxj0 ⊢; fin_cases q <;> simp_all
        rw [Finset.sum_eq_single (r + 1)]
        · have hsub : (r + 1) - 1 = r := by abel
          simp only [hxj1, show (1 : Qubit) ≠ 0 by decide, true_and, ↓reduceIte, hsub, one_mul,
            midVec, invVec, hpref_succ]
          have hb1 : n - (j.val + 1) = b - 1 := by omega
          rw [hb1]
          have h1val : (1 : Fin (n + 1)).val = 1 := by
            change 1 % (n + 1) = 1; exact Nat.mod_eq_of_lt (by have := j.isLt; omega)
          by_cases hr_lt : r.val < n
          · have hr1_val : (r + 1).val = r.val + 1 := by
              rw [Fin.val_add, h1val]; exact Nat.mod_eq_of_lt (by omega)
            rw [hr1_val, ite_eq_left (by omega : 1 ≤ r.val + 1), Nat.add_sub_cancel]
            have hiff : ((∀ i : Fin n, j.val + 1 ≤ i.val → x i = 0) ∧
                  prefixOcc j.val x + (r.val + 1) = n / 2 ∧ r.val + 1 ≤ b) ↔
                ((∀ i : Fin n, j.val + 1 ≤ i.val → x i = 0) ∧
                  prefixOcc j.val x + 1 + r.val = n / 2 ∧ r.val ≤ b - 1) := by
              constructor <;> rintro ⟨h0, h1, h2⟩ <;> exact ⟨h0, by omega, by omega⟩
            by_cases hc : (∀ i : Fin n, j.val + 1 ≤ i.val → x i = 0) ∧
                prefixOcc j.val x + 1 + r.val = n / 2 ∧ r.val ≤ b - 1
            · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]
            · rw [ite_eq_right (mt hiff.mp hc), ite_eq_right hc]
          · -- `r.val = n`, so `r + 1 = 0` (`(r + 1).val = 0`), and `r.val ≤ b - 1` is FALSE!
            have hr_eq : r.val = n := by omega
            have hr1_0 : (r + 1).val = 0 := by
              rw [Fin.val_add, h1val, hr_eq]; exact Nat.mod_self (n + 1)
            rw [hr1_0, ite_eq_right (by omega : ¬ 1 ≤ 0)]
            have hnot : ¬ ((∀ i : Fin n, j.val + 1 ≤ i.val → x i = 0) ∧
                prefixOcc j.val x + 1 + r.val = n / 2 ∧ r.val ≤ b - 1) := by omega
            rw [ite_eq_right hnot]
            split_ifs <;> rfl
        · intro r' _ hr'
          simp only [hxj1, ↓reduceIte, true_and]
          have hne : r ≠ r' - 1 := fun hc => hr' (by rw [hc, sub_add_cancel])
          simp [hne]
        · simp
    · intro y _ hy; refine Finset.sum_eq_zero fun r' _ => ?_; simp [Ne.symm hy]
    · simp
  -- Induct across `finPrefix n k hk`!
  have hprefix : ∀ k : ℕ, (hk : k ≤ n) →
      evalDickeCircuit ((finPrefix n k hk).flatMap (dickeModeStep n)) *ᵥ invVec 0 = invVec k := by
    intro k hk
    induction k with
    | zero => simp [finPrefix, evalDickeCircuit]
    | succ k ih =>
        rw [finPrefix, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          evalDickeCircuit_append, ← Matrix.mulVec_mulVec, ih (by omega)]
        exact hstep ⟨k, hk⟩
  -- Combine `initCounter` + all `n` mode steps!
  unfold dickePrepCircuit
  rw [evalDickeCircuit, ← Matrix.mulVec_mulVec, hbase, hprefix n le_rfl]
  funext ⟨x, r⟩
  dsimp only [invVec]
  have hocc_n : prefixOcc n x = occCount x := by
    unfold prefixOcc occCount; congr 1; ext i; simp
  rw [hocc_n, Nat.sub_self]
  have hiff : ((∀ i : Fin n, n ≤ i.val → x i = 0) ∧ occCount x + r.val = n / 2 ∧ r.val ≤ 0) ↔
      (occCount x = n / 2 ∧ r = 0) := by
    constructor
    · rintro ⟨_, h1, h2⟩
      have hr0 : r = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
      exact ⟨by omega, hr0⟩
    · rintro ⟨h1, rfl⟩
      exact ⟨fun i hi => absurd hi (not_le_of_gt i.isLt), by simp [h1], le_rfl⟩
  by_cases h : occCount x = n / 2 ∧ r = 0
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h, h.2]
    simp only [Fin.val_zero, Nat.choose_zero_right, Nat.cast_one]
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one, one_div]
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]

end RealPrepCircuits

/-! ### Section 5.4B: Explicit Elementary `{X, Z, CNOT, Toffoli}` Phase Compiler (`WUP.LowerBounds.RealGate`) -/

section ElementaryPhaseCompiler

/-- Embed an `n`-qubit bitstring `x : QubitVec n` onto the first `n` qubits of `Fin (n + a) → Bool`
    with `a` clean `|0⟩` ancillas (`false`). -/
def embedQubitClean {n : ℕ} (a : ℕ) (x : QubitVec n) : Fin (n + a) → Bool :=
  fun i => if hi : i.val < n then qubitEquivBool (x ⟨i.val, hi⟩) else false

/-- Predicate asserting that `g : RealGate q` is classical (`X`/`CNOT`/`Toffoli`) and every qubit
    it reads or writes satisfies `R`. -/
def _root_.WUP.LowerBounds.RealGate.readsWrites {q : ℕ} (R : Fin q → Prop) : RealGate q → Prop
  | .gateX t => R t
  | .gateCNOT c t _ => R c ∧ R t
  | .gateToffoli c₁ c₂ t _ _ => R c₁ ∧ R c₂ ∧ R t
  | _ => False

/-- Predicate asserting that `g : RealGate q` is classical and its target qubit does NOT satisfy `R`. -/
def _root_.WUP.LowerBounds.RealGate.targetOutside {q : ℕ} (R : Fin q → Prop) : RealGate q → Prop
  | .gateX t => ¬ R t
  | .gateCNOT _ t _ => ¬ R t
  | .gateToffoli _ _ t _ _ => ¬ R t
  | _ => False

lemma _root_.WUP.LowerBounds.RealGate.readsWrites_isClassical {q : ℕ} {R : Fin q → Prop} {g : RealGate q}
    (h : g.readsWrites R) : g.isClassical := by
  cases g <;> simp [RealGate.readsWrites, RealGate.isClassical] at h ⊢

lemma _root_.WUP.LowerBounds.RealGate.targetOutside_isClassical {q : ℕ} {R : Fin q → Prop} {g : RealGate q}
    (h : g.targetOutside R) : g.isClassical := by
  cases g <;> simp [RealGate.targetOutside, RealGate.isClassical] at h ⊢

private lemma evalClassicalList_readsWrites_agree {q : ℕ} {R : Fin q → Prop}
    (L : List (RealGate q)) (hL : ∀ g ∈ L, g.readsWrites R)
    (u v : Fin q → Bool) (huv : ∀ i, R i → u i = v i) :
    ∀ i, R i → evalClassicalList L u i = evalClassicalList L v i := by
  induction L generalizing u v with
  | nil => exact huv
  | cons g gs ih =>
      have hg := hL g (by simp)
      have hgs : ∀ g' ∈ gs, g'.readsWrites R := fun g' hg' => hL g' (by simp [hg'])
      refine ih hgs (g.classicalAct u) (g.classicalAct v) fun j hj => ?_
      cases g with
      | gateH _ => exact False.elim hg
      | gateZ _ => exact False.elim hg
      | gateX t =>
          dsimp only [RealGate.classicalAct]
          by_cases hjt : j = t
          · subst hjt; simp [huv j hj]
          · simp [hjt, huv j hj]
      | gateCNOT c t hct =>
          dsimp only [RealGate.classicalAct]
          by_cases hjt : j = t
          · subst hjt; simp [huv j hj, huv c hg.1]
          · simp [hjt, huv j hj]
      | gateToffoli c₁ c₂ t h1t h2t =>
          dsimp only [RealGate.classicalAct]
          by_cases hjt : j = t
          · subst hjt; simp [huv j hj, huv c₁ hg.1, huv c₂ hg.2.1]
          · simp [hjt, huv j hj]

private lemma evalClassicalList_readsWrites_outside {q : ℕ} {R : Fin q → Prop}
    (L : List (RealGate q)) (hL : ∀ g ∈ L, g.readsWrites R)
    (s : Fin q → Bool) (i : Fin q) (hi : ¬ R i) :
    evalClassicalList L s i = s i := by
  induction L generalizing s with
  | nil => rfl
  | cons g gs ih =>
      have hg := hL g (by simp)
      have hgs : ∀ g' ∈ gs, g'.readsWrites R := fun g' hg' => hL g' (by simp [hg'])
      rw [evalClassicalList, ih hgs]
      cases g with
      | gateH _ => exact False.elim hg
      | gateZ _ => exact False.elim hg
      | gateX t =>
          have hne : i ≠ t := fun h => hi (h ▸ hg)
          simp [RealGate.classicalAct, hne]
      | gateCNOT c t hct =>
          have hne : i ≠ t := fun h => hi (h ▸ hg.2)
          simp [RealGate.classicalAct, hne]
      | gateToffoli c₁ c₂ t h1t h2t =>
          have hne : i ≠ t := fun h => hi (h ▸ hg.2.2)
          simp [RealGate.classicalAct, hne]

private lemma evalClassicalList_targetOutside_preserve {q : ℕ} {R : Fin q → Prop}
    (M : List (RealGate q)) (hM : ∀ g ∈ M, g.targetOutside R)
    (s : Fin q → Bool) (i : Fin q) (hi : R i) :
    evalClassicalList M s i = s i := by
  induction M generalizing s with
  | nil => rfl
  | cons g gs ih =>
      have hg := hM g (by simp)
      have hgs : ∀ g' ∈ gs, g'.targetOutside R := fun g' hg' => hM g' (by simp [hg'])
      rw [evalClassicalList, ih hgs]
      cases g with
      | gateH _ => exact False.elim hg
      | gateZ _ => exact False.elim hg
      | gateX t =>
          have hne : i ≠ t := fun h => hg (h ▸ hi)
          simp [RealGate.classicalAct, hne]
      | gateCNOT c t hct =>
          have hne : i ≠ t := fun h => hg (h ▸ hi)
          simp [RealGate.classicalAct, hne]
      | gateToffoli c₁ c₂ t h1t h2t =>
          have hne : i ≠ t := fun h => hg (h ▸ hi)
          simp [RealGate.classicalAct, hne]

/-- **Universal Compute-Act-Uncompute Lemma:** if `L` only reads/writes qubits in `R`, and `M`
    only writes qubits outside `R` (it may read `R`), then `L ++ M ++ L.reverse` restores EVERY
    qubit in `R` back to `s`, and updates EVERY qubit outside `R` identically to `M` evaluated on
    `evalClassicalList L s`! -/
lemma evalClassicalList_disjoint_conjugate {q : ℕ} {R : Fin q → Prop}
    (L M : List (RealGate q))
    (hL : ∀ g ∈ L, g.readsWrites R) (hM : ∀ g ∈ M, g.targetOutside R)
    (s : Fin q → Bool) :
    (∀ i, R i → evalClassicalList (L ++ M ++ L.reverse) s i = s i) ∧
    (∀ i, ¬ R i → evalClassicalList (L ++ M ++ L.reverse) s i =
      evalClassicalList M (evalClassicalList L s) i) := by
  have hrev : ∀ g ∈ L.reverse, g.readsWrites R := fun g hg => hL g (List.mem_reverse.mp hg)
  rw [evalClassicalList_append, evalClassicalList_append]
  set s₁ := evalClassicalList L s
  set s₂ := evalClassicalList M s₁
  have hagree : ∀ i, R i → s₂ i = s₁ i := fun i hi =>
    evalClassicalList_targetOutside_preserve M hM s₁ i hi
  constructor
  · intro i hi
    rw [evalClassicalList_readsWrites_agree L.reverse hrev s₂ s₁ hagree i hi]
    exact congrFun (evalClassicalList_reverse L s) i
  · intro i hi
    exact evalClassicalList_readsWrites_outside L.reverse hrev s₂ i hi

/-- Embed an elementary gate `RealGate q₁` into `RealGate q₂` along an injective qubit map `f`. -/
def liftRealGate {q₁ q₂ : ℕ} (f : Fin q₁ → Fin q₂) (hf : Function.Injective f) :
    RealGate q₁ → RealGate q₂
  | .gateH t => .gateH (f t)
  | .gateX t => .gateX (f t)
  | .gateZ t => .gateZ (f t)
  | .gateCNOT c t h => .gateCNOT (f c) (f t) (hf.ne h)
  | .gateToffoli c₁ c₂ t h1 h2 => .gateToffoli (f c₁) (f c₂) (f t) (hf.ne h1) (hf.ne h2)

lemma liftRealGate_readsWrites {q₁ q₂ : ℕ} (f : Fin q₁ → Fin q₂) (hf : Function.Injective f)
    {R : Fin q₂ → Prop} (hRf : ∀ i : Fin q₁, R (f i)) {g : RealGate q₁} (hg : g.isClassical) :
    (liftRealGate f hf g).readsWrites R := by
  cases g with
  | gateH _ => exact False.elim hg
  | gateZ _ => exact False.elim hg
  | gateX t => exact hRf t
  | gateCNOT c t _ => exact ⟨hRf c, hRf t⟩
  | gateToffoli c₁ c₂ t _ _ => exact ⟨hRf c₁, hRf c₂, hRf t⟩

lemma evalClassicalList_lift_mem {q₁ q₂ : ℕ} (f : Fin q₁ → Fin q₂) (hf : Function.Injective f)
    (L : List (RealGate q₁)) (s : Fin q₂ → Bool) (i : Fin q₁) :
    evalClassicalList (L.map (liftRealGate f hf)) s (f i) =
      evalClassicalList L (s ∘ f) i := by
  induction L generalizing s with
  | nil => rfl
  | cons g gs ih =>
      simp only [List.map_cons, evalClassicalList]
      rw [ih ((liftRealGate f hf g).classicalAct s)]
      have hstep : ((liftRealGate f hf g).classicalAct s) ∘ f = g.classicalAct (s ∘ f) := by
        funext k
        cases g with
        | gateH _ => rfl
        | gateZ _ => rfl
        | gateX t =>
            dsimp only [Function.comp_def, liftRealGate, RealGate.classicalAct]
            by_cases hkt : k = t
            · subst hkt; simp
            · simp [hkt, hf.ne hkt]
        | gateCNOT c t _ =>
            dsimp only [Function.comp_def, liftRealGate, RealGate.classicalAct]
            by_cases hkt : k = t
            · subst hkt; simp
            · simp [hkt, hf.ne hkt]
        | gateToffoli c₁ c₂ t _ _ =>
            dsimp only [Function.comp_def, liftRealGate, RealGate.classicalAct]
            by_cases hkt : k = t
            · subst hkt; simp
            · simp [hkt, hf.ne hkt]
      rw [hstep]

/-- Local helper: nodup of pair-tagged `flatMap`. -/
private lemma nodup_flatMap_pair_pool {α β : Type*} (xs : List α) (ys : α → List β)
    (hxs : xs.Nodup) (hys : ∀ a ∈ xs, (ys a).Nodup) :
    (xs.flatMap fun a => (ys a).map fun b => (a, b)).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a as ih =>
      simp only [List.flatMap_cons, List.nodup_append]
      rw [List.nodup_cons] at hxs
      refine ⟨(hys a (by simp)).map (fun _ _ h => (Prod.mk.inj h).2),
        ih hxs.2 (fun a' ha' => hys a' (by simp [ha'])), ?_⟩
      intro p₁ hp1 p₂ hp2 heq
      subst heq
      simp only [List.mem_map] at hp1
      simp only [List.mem_flatMap, List.mem_map] at hp2
      rcases hp1 with ⟨b₁, _, rfl⟩
      rcases hp2 with ⟨a', ha', b₂, _, heq⟩
      exact hxs.1 ((Prod.mk.inj heq).1 ▸ ha')

/-- Local helper: folding XOR-target gates over a list when no gate modifies the XORed bit `val a`. -/
private lemma evalClassicalList_xor_fold_pool {q : ℕ} {α : Type*} (xs : List α)
    (target : α → Fin q) (val : α → Bool) (gate : α → RealGate q)
    (hgate : ∀ a ∈ xs, ∀ s : Fin q → Bool,
      (gate a).classicalAct s = Function.update s (target a) (xor (s (target a)) (val a)))
    (s : Fin q → Bool) (i : Fin q) :
    zmod2EquivBool.symm (evalClassicalList (xs.map gate) s i) =
      zmod2EquivBool.symm (s i) +
        ((xs.filter (fun a => decide (target a = i))).map (fun a => zmod2EquivBool.symm (val a))).sum := by
  induction xs generalizing s with
  | nil => simp [evalClassicalList]
  | cons a as ih =>
      simp only [List.map_cons, evalClassicalList, List.filter_cons]
      rw [ih (fun b hb => hgate b (by simp [hb])), hgate a (by simp)]
      by_cases hti : target a = i
      · simp only [hti, decide_true, ↓reduceIte, List.map_cons, List.sum_cons, Function.update_self,
          zmod2EquivBool_symm_xor]
        ring
      · simp only [hti, decide_false, Bool.false_eq_true, ↓reduceIte,
          Function.update_of_ne (Ne.symm hti)]

/-! #### Generalized Reversible Horner Evaluator over `GF(2^n)` (`T` terms, `{X, CNOT, Toffoli}`) -/

/-- Qubit count for the reversible Horner evaluator of a degree-`< T` polynomial over `GF(2^n)`:
    `n` data qubits + `(T + 1) * n` accumulator ancillas + `(2 * n - 1)` convolution scratch. -/
def hornerPolyQubits (n T : ℕ) : ℕ := n + (T + 1) * n + (2 * n - 1)

private lemma hpData_lt (n T : ℕ) (r : Fin n) : r.val < hornerPolyQubits n T := by
  dsimp only [hornerPolyQubits]; omega

private lemma hpAcc_lt (n T : ℕ) (j : Fin (T + 1)) (r : Fin n) :
    n + j.val * n + r.val < hornerPolyQubits n T := by
  dsimp only [hornerPolyQubits]
  have h1 : j.val * n + r.val < (T + 1) * n := by
    have hj : j.val + 1 ≤ T + 1 := j.isLt
    calc j.val * n + r.val < j.val * n + n := Nat.add_lt_add_left r.isLt _
      _ = (j.val + 1) * n := by ring
      _ ≤ (T + 1) * n := Nat.mul_le_mul_right n hj
  omega

private lemma hpConv_lt (n T : ℕ) (t : Fin (2 * n - 1)) :
    n + (T + 1) * n + t.val < hornerPolyQubits n T := by
  dsimp only [hornerPolyQubits]; omega

def hpData (n T : ℕ) (r : Fin n) : Fin (hornerPolyQubits n T) := ⟨r.val, hpData_lt n T r⟩
def hpAcc (n T : ℕ) (j : Fin (T + 1)) (r : Fin n) : Fin (hornerPolyQubits n T) :=
  ⟨n + j.val * n + r.val, hpAcc_lt n T j r⟩
def hpConv (n T : ℕ) (t : Fin (2 * n - 1)) : Fin (hornerPolyQubits n T) :=
  ⟨n + (T + 1) * n + t.val, hpConv_lt n T t⟩

/-- Binary convolution Toffoli block for arbitrary degree `T` (`n^2` Toffoli gates). -/
def hpConvToffoliGates (n T : ℕ) (j : Fin T) : List (RealGate (hornerPolyQubits n T)) :=
  (List.finRange n).flatMap fun r₁ =>
    (List.finRange n).map fun r₂ =>
      RealGate.gateToffoli
        (hpData n T r₁)
        (hpAcc n T ⟨j.val, by omega⟩ r₂)
        (hpConv n T ⟨r₁.val + r₂.val, by omega⟩)
        (by intro h; have := congrArg Fin.val h; dsimp [hpData, hpConv] at this; omega)
        (by
          intro h; have := congrArg Fin.val h; dsimp [hpAcc, hpConv] at this
          have h1 : j.val * n + r₂.val < (T + 1) * n := by
            calc j.val * n + r₂.val < j.val * n + n := Nat.add_lt_add_left r₂.isLt _
              _ = (j.val + 1) * n := by ring
              _ ≤ (T + 1) * n := Nat.mul_le_mul_right n (by omega)
          omega)

lemma hpConvToffoliGates_length (n T : ℕ) (j : Fin T) :
    (hpConvToffoliGates n T j).length = n * n := by
  simp [hpConvToffoliGates, List.length_flatMap]

lemma hpConvToffoliGates_classical (n T : ℕ) (j : Fin T) :
    ∀ g ∈ hpConvToffoliGates n T j, g.isClassical := by
  intro g hg
  simp only [hpConvToffoliGates, List.mem_flatMap, List.mem_map] at hg
  rcases hg with ⟨_, _, _, _, rfl⟩; trivial

/-- Power-basis linear reduction CNOT block (`≤ (2 * n - 1) * n` CNOT gates). -/
def hpReduceCNOTGates {n : ℕ} (hn : 0 < n) (T : ℕ) (j : Fin T) :
    List (RealGate (hornerPolyQubits n T)) :=
  (List.finRange (2 * n - 1)).flatMap fun t =>
    ((List.finRange n).filter (fun r =>
        zmod2EquivBool (galoisCoords hn ((galoisPowerBasis hn).gen ^ t.val) r))).map fun r =>
      RealGate.gateCNOT
        (hpConv n T t)
        (hpAcc n T ⟨j.val + 1, by omega⟩ r)
        (by
          intro h; have := congrArg Fin.val h; dsimp [hpConv, hpAcc] at this
          have h1 : (j.val + 1) * n + r.val < (T + 1) * n := by
            calc (j.val + 1) * n + r.val < (j.val + 1) * n + n := Nat.add_lt_add_left r.isLt _
              _ = (j.val + 2) * n := by ring
              _ ≤ (T + 1) * n := Nat.mul_le_mul_right n (by omega)
          omega)

lemma hpReduceCNOTGates_length_le {n : ℕ} (hn : 0 < n) (T : ℕ) (j : Fin T) :
    (hpReduceCNOTGates hn T j).length ≤ (2 * n - 1) * n := by
  dsimp only [hpReduceCNOTGates]
  rw [List.length_flatMap]
  refine (list_sum_le_length_mul _ n fun x hx => ?_).trans ?_
  · rcases List.mem_map.mp hx with ⟨t, _, rfl⟩
    rw [List.length_map]
    exact (List.length_filter_le _ _).trans (by simp)
  · simp [List.length_map, List.length_finRange]

lemma hpReduceCNOTGates_classical {n : ℕ} (hn : 0 < n) (T : ℕ) (j : Fin T) :
    ∀ g ∈ hpReduceCNOTGates hn T j, g.isClassical := by
  intro g hg
  simp only [hpReduceCNOTGates, List.mem_flatMap, List.mem_map] at hg
  rcases hg with ⟨_, _, _, _, rfl⟩; trivial

/-- Constant-addition X-gate block (`≤ n` X gates). -/
def hpAddConstXGates {n T : ℕ} (hn : 0 < n) (c : Fin T → GaloisField 2 n) (j : Fin T) :
    List (RealGate (hornerPolyQubits n T)) :=
  ((List.finRange n).filter (fun r => galoisToBits hn (c ⟨T - 1 - j.val, by omega⟩) r)).map
    fun r => RealGate.gateX (hpAcc n T ⟨j.val + 1, by omega⟩ r)

lemma hpAddConstXGates_length_le {n T : ℕ} (hn : 0 < n) (c : Fin T → GaloisField 2 n) (j : Fin T) :
    (hpAddConstXGates hn c j).length ≤ n := by
  dsimp only [hpAddConstXGates]; rw [List.length_map]
  exact (List.length_filter_le _ _).trans (by simp)

lemma hpAddConstXGates_classical {n T : ℕ} (hn : 0 < n) (c : Fin T → GaloisField 2 n) (j : Fin T) :
    ∀ g ∈ hpAddConstXGates hn c j, g.isClassical := by
  intro g hg; simp only [hpAddConstXGates, List.mem_map] at hg
  rcases hg with ⟨_, _, rfl⟩; trivial

/-- One reversible Horner step `acc[j + 1] := x * acc[j] + c[T - 1 - j]`, leaving `conv = 0`. -/
def hpStepGates {n T : ℕ} (hn : 0 < n) (c : Fin T → GaloisField 2 n) (j : Fin T) :
    List (RealGate (hornerPolyQubits n T)) :=
  hpConvToffoliGates n T j ++ hpReduceCNOTGates hn T j ++ (hpConvToffoliGates n T j).reverse ++
    hpAddConstXGates hn c j

lemma hpStepGates_length_le {n T : ℕ} (hn : 0 < n) (c : Fin T → GaloisField 2 n) (j : Fin T) :
    (hpStepGates hn c j).length ≤ 4 * n * n + n := by
  dsimp only [hpStepGates]
  simp only [List.length_append, List.length_reverse, hpConvToffoliGates_length]
  have h1 := hpReduceCNOTGates_length_le hn T j
  have h2 := hpAddConstXGates_length_le hn c j
  have h3 : (2 * n - 1) * n ≤ 2 * n * n := Nat.mul_le_mul_right n (by omega)
  nlinarith

lemma hpStepGates_classical {n T : ℕ} (hn : 0 < n) (c : Fin T → GaloisField 2 n) (j : Fin T) :
    ∀ g ∈ hpStepGates hn c j, g.isClassical := by
  intro g hg
  simp only [hpStepGates, List.mem_append, List.mem_reverse] at hg
  rcases hg with ((hg | hg) | hg) | hg
  · exact hpConvToffoliGates_classical n T j g hg
  · exact hpReduceCNOTGates_classical hn T j g hg
  · exact hpConvToffoliGates_classical n T j g hg
  · exact hpAddConstXGates_classical hn c j g hg

/-- Full reversible Horner polynomial evaluator (`≤ T * (4 * n^2 + n)` elementary `{X, CNOT, Toffoli}` gates). -/
def hornerPolyGates {n T : ℕ} (hn : 0 < n) (c : Fin T → GaloisField 2 n) :
    List (RealGate (hornerPolyQubits n T)) :=
  (List.finRange T).flatMap (hpStepGates hn c)

lemma hornerPolyGates_classical {n T : ℕ} (hn : 0 < n) (c : Fin T → GaloisField 2 n) :
    ∀ g ∈ hornerPolyGates hn c, g.isClassical := by
  intro g hg
  simp only [hornerPolyGates, List.mem_flatMap] at hg
  rcases hg with ⟨j, _, hg⟩
  exact hpStepGates_classical hn c j g hg

lemma hornerPolyGates_length_le {n T : ℕ} (hn : 0 < n) (c : Fin T → GaloisField 2 n) :
    (hornerPolyGates hn c).length ≤ T * (4 * n * n + n) := by
  dsimp only [hornerPolyGates]
  rw [List.length_flatMap]
  have hterm : ∀ x ∈ (List.finRange T).map (fun j => (hpStepGates hn c j).length), x ≤ 4 * n * n + n := by
    intro x hx; rcases List.mem_map.mp hx with ⟨j, _, rfl⟩; exact hpStepGates_length_le hn c j
  have h1 := list_sum_le_length_mul _ (4 * n * n + n) hterm
  simpa [List.length_map, List.length_finRange] using h1

private def hornerPolyPartial {n T : ℕ} (c : Fin T → GaloisField 2 n) (x : GaloisField 2 n)
    (m : ℕ) (hm : m ≤ T) : GaloisField 2 n :=
  ∑ r : Fin m, c ⟨T - m + r.val, by omega⟩ * x ^ r.val

private lemma hornerPolyPartial_zero {n T : ℕ} (c : Fin T → GaloisField 2 n) (x : GaloisField 2 n) :
    hornerPolyPartial c x 0 (Nat.zero_le _) = 0 := by simp [hornerPolyPartial]

private lemma hornerPolyPartial_succ {n T : ℕ} (c : Fin T → GaloisField 2 n) (x : GaloisField 2 n)
    (m : ℕ) (hm : m < T) :
    hornerPolyPartial c x (m + 1) hm =
      x * hornerPolyPartial c x m (Nat.le_of_lt hm) + c ⟨T - 1 - m, by omega⟩ := by
  unfold hornerPolyPartial
  rw [Fin.sum_univ_succ, Finset.mul_sum, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun r _ => ?_
    have hidx : (⟨T - (m + 1) + r.succ.val, by omega⟩ : Fin T) =
        ⟨T - m + r.val, by omega⟩ := Fin.ext (by simp only [Fin.val_succ]; omega)
    rw [hidx]; simp only [Fin.val_succ, pow_succ]; ring
  · have hidx : (⟨T - (m + 1) + (0 : Fin (m + 1)).val, by omega⟩ : Fin T) =
        ⟨T - 1 - m, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx, Fin.val_zero, pow_zero, mul_one]

private lemma hornerPolyPartial_full {n T : ℕ} (c : Fin T → GaloisField 2 n) (x : GaloisField 2 n) :
    hornerPolyPartial c x T le_rfl = polyEval c x := by
  unfold hornerPolyPartial polyEval
  refine Finset.sum_congr rfl fun r _ => ?_
  have hidx : (⟨T - T + r.val, by omega⟩ : Fin T) = r := Fin.ext (by dsimp; omega)
  rw [hidx]

/-- Single Horner step correctness lemma (factored out for fast checking). -/
private lemma hpStepGates_correct {n T : ℕ} (hn : 0 < n) (c : Fin T → GaloisField 2 n)
    (x : GaloisField 2 n) (m : ℕ) (hm : m < T) (s₀ : Fin (hornerPolyQubits n T) → Bool)
    (hdata : ∀ r : Fin n, s₀ (hpData n T r) = galoisToBits hn x r)
    (hacc_le : ∀ (j : Fin (T + 1)), j.val ≤ m → ∀ r : Fin n,
      s₀ (hpAcc n T j r) = galoisToBits hn (hornerPolyPartial c x j.val (by omega)) r)
    (hacc_gt : ∀ (j : Fin (T + 1)), m < j.val → ∀ r : Fin n, s₀ (hpAcc n T j r) = false)
    (hconv0 : ∀ t : Fin (2 * n - 1), s₀ (hpConv n T t) = false) :
    let s₄ := evalClassicalList (hpStepGates hn c ⟨m, hm⟩) s₀
    (∀ r : Fin n, s₄ (hpData n T r) = galoisToBits hn x r) ∧
    (∀ (j : Fin (T + 1)), j.val ≤ m + 1 → ∀ r : Fin n,
      s₄ (hpAcc n T j r) = galoisToBits hn (hornerPolyPartial c x j.val (by omega)) r) ∧
    (∀ (j : Fin (T + 1)), m + 1 < j.val → ∀ r : Fin n, s₄ (hpAcc n T j r) = false) ∧
    (∀ t : Fin (2 * n - 1), s₄ (hpConv n T t) = false) := by
  let j₀ : Fin T := ⟨m, hm⟩
  dsimp only [hpStepGates]
  rw [evalClassicalList_append, evalClassicalList_append, evalClassicalList_append]
  set s₁ := evalClassicalList (hpConvToffoliGates n T j₀) s₀
  set s₂ := evalClassicalList (hpReduceCNOTGates hn T j₀) s₁
  set s₃ := evalClassicalList (hpConvToffoliGates n T j₀).reverse s₂
  set s₄ := evalClassicalList (hpAddConstXGates hn c j₀) s₃
  have hs₁_nonconv : ∀ i : Fin (hornerPolyQubits n T),
      i.val < n + (T + 1) * n → s₁ i = s₀ i := by
    intro i hi
    refine evalClassicalList_targetOutside_preserve (hpConvToffoliGates n T j₀)
      (R := fun q => q.val < n + (T + 1) * n) (fun g hg => ?_) s₀ i hi
    simp only [hpConvToffoliGates, List.mem_flatMap, List.mem_map] at hg
    rcases hg with ⟨r₁, _, r₂, _, rfl⟩; dsimp only [RealGate.targetOutside, hpConv]; omega
  have hs₂_nonacc : ∀ i : Fin (hornerPolyQubits n T),
      (i.val < n + (m + 1) * n ∨ n + (m + 1) * n + n ≤ i.val) → s₂ i = s₁ i := by
    intro i hi
    refine evalClassicalList_targetOutside_preserve (hpReduceCNOTGates hn T j₀)
      (R := fun q => q.val < n + (m + 1) * n ∨ n + (m + 1) * n + n ≤ q.val) (fun g hg => ?_) s₁ i hi
    simp only [hpReduceCNOTGates, List.mem_flatMap, List.mem_map] at hg
    rcases hg with ⟨t, _, r, _, rfl⟩; dsimp only [RealGate.targetOutside, hpAcc, j₀]; omega
  have hs₃_nonconv : ∀ i : Fin (hornerPolyQubits n T),
      i.val < n + (T + 1) * n → s₃ i = s₂ i := by
    intro i hi
    refine evalClassicalList_targetOutside_preserve (hpConvToffoliGates n T j₀).reverse
      (R := fun q => q.val < n + (T + 1) * n) (fun g hg => ?_) s₂ i hi
    rw [List.mem_reverse] at hg
    simp only [hpConvToffoliGates, List.mem_flatMap, List.mem_map] at hg
    rcases hg with ⟨r₁, _, r₂, _, rfl⟩; dsimp only [RealGate.targetOutside, hpConv]; omega
  have hs₄_nonacc : ∀ i : Fin (hornerPolyQubits n T),
      (i.val < n + (m + 1) * n ∨ n + (m + 1) * n + n ≤ i.val) → s₄ i = s₃ i := by
    intro i hi
    refine evalClassicalList_targetOutside_preserve (hpAddConstXGates hn c j₀)
      (R := fun q => q.val < n + (m + 1) * n ∨ n + (m + 1) * n + n ≤ q.val) (fun g hg => ?_) s₃ i hi
    simp only [hpAddConstXGates, List.mem_map] at hg
    rcases hg with ⟨r, _, rfl⟩; dsimp only [RealGate.targetOutside, hpAcc, j₀]; omega
  let accm : GaloisField 2 n := hornerPolyPartial c x m (Nat.le_of_lt hm)
  -- (1) Convolution `s₁` on `hpConv`:
  have hs₁_conv : ∀ t : Fin (2 * n - 1),
      zmod2EquivBool.symm (s₁ (hpConv n T t)) =
        ∑ p : Fin n × Fin n, if p.1.val + p.2.val = t.val then
          galoisCoords hn x p.1 * galoisCoords hn accm p.2 else 0 := by
    intro t
    let pairs : List (Fin n × Fin n) :=
      (List.finRange n).flatMap fun r₁ => (List.finRange n).map fun r₂ => (r₁, r₂)
    let mkConv : Fin n × Fin n → RealGate (hornerPolyQubits n T) := fun p =>
      RealGate.gateToffoli (hpData n T p.1) (hpAcc n T ⟨j₀.val, by omega⟩ p.2)
        (hpConv n T ⟨p.1.val + p.2.val, by omega⟩)
        (by intro h; have := congrArg Fin.val h; dsimp [hpData, hpConv] at this; omega)
        (by
          intro h; have := congrArg Fin.val h; dsimp [hpAcc, hpConv, j₀] at this
          have h1 : m * n + p.2.val < (T + 1) * n := by
            calc m * n + p.2.val < m * n + n := Nat.add_lt_add_left p.2.isLt _
              _ = (m + 1) * n := by ring
              _ ≤ (T + 1) * n := Nat.mul_le_mul_right n (by omega)
          omega)
    have hconv_eq : hpConvToffoliGates n T j₀ = pairs.map mkConv := by
      dsimp only [hpConvToffoliGates, pairs, mkConv]; rw [List.map_flatMap]
      congr 1; funext r₁; rw [List.map_map]; rfl
    have hstep_fold : ∀ (ps : List (Fin n × Fin n)) (s : Fin (hornerPolyQubits n T) → Bool),
        (∀ r : Fin n, s (hpData n T r) = galoisToBits hn x r) →
        (∀ r : Fin n, s (hpAcc n T ⟨j₀.val, by omega⟩ r) = galoisToBits hn accm r) →
        zmod2EquivBool.symm (evalClassicalList (ps.map mkConv) s (hpConv n T t)) =
        zmod2EquivBool.symm (s (hpConv n T t)) +
          ((ps.filter (fun p => decide (p.1.val + p.2.val = t.val))).map
            (fun p => galoisCoords hn x p.1 * galoisCoords hn accm p.2)).sum := by
      intro ps
      induction ps with
      | nil => intro s _ _; simp [evalClassicalList]
      | cons p ps' ihp =>
          intro s hsd hsa
          simp only [List.map_cons, evalClassicalList, List.filter_cons]
          have hsd' : ∀ r : Fin n, (mkConv p).classicalAct s (hpData n T r) = galoisToBits hn x r := by
            intro r
            have hne : hpData n T r ≠ hpConv n T ⟨p.1.val + p.2.val, by omega⟩ := by
              intro h; have := congrArg Fin.val h; dsimp [hpData, hpConv] at this; omega
            simp [mkConv, RealGate.classicalAct, hne, hsd r]
          have hsa' : ∀ r : Fin n, (mkConv p).classicalAct s (hpAcc n T ⟨j₀.val, by omega⟩ r) =
              galoisToBits hn accm r := by
            intro r
            have hne : hpAcc n T ⟨j₀.val, by omega⟩ r ≠ hpConv n T ⟨p.1.val + p.2.val, by omega⟩ := by
              intro h; have := congrArg Fin.val h; dsimp [hpAcc, hpConv, j₀] at this
              have h1 : m * n + r.val < (T + 1) * n := by
                calc m * n + r.val < m * n + n := Nat.add_lt_add_left r.isLt _
                  _ = (m + 1) * n := by ring
                  _ ≤ (T + 1) * n := Nat.mul_le_mul_right n (by omega)
              omega
            simp [mkConv, RealGate.classicalAct, hne, hsa r]
          rw [ihp _ hsd' hsa']
          by_cases hp : p.1.val + p.2.val = t.val
          · simp only [hp, decide_true, ↓reduceIte, List.map_cons, List.sum_cons, mkConv,
              RealGate.classicalAct, Function.update_self, hsd p.1, hsa p.2,
              zmod2EquivBool_symm_xor, zmod2EquivBool_symm_and, galoisToBits_apply,
              Equiv.symm_apply_apply]
            ring
          · have hqne : hpConv n T t ≠ hpConv n T ⟨p.1.val + p.2.val, by omega⟩ := by
              intro h; have := congrArg Fin.val h; dsimp [hpConv] at this; omega
            simp only [hp, decide_false, Bool.false_eq_true, ↓reduceIte, mkConv,
              RealGate.classicalAct, Function.update_of_ne hqne]
    have h0 : zmod2EquivBool.symm (s₀ (hpConv n T t)) = 0 := by rw [hconv0 t]; rfl
    change zmod2EquivBool.symm (evalClassicalList (hpConvToffoliGates n T j₀) s₀ (hpConv n T t)) = _
    rw [hconv_eq, hstep_fold pairs s₀ hdata (fun r => hacc_le ⟨m, by omega⟩ le_rfl r), h0, zero_add]
    have hpairs_nodup : pairs.Nodup :=
      nodup_flatMap_pair_pool (List.finRange n) (fun _ => List.finRange n)
        (List.nodup_finRange n) (fun _ _ => List.nodup_finRange n)
    rw [← List.sum_toFinset _ (hpairs_nodup.filter _)]
    have htoF : (pairs.filter (fun p => decide (p.1.val + p.2.val = t.val))).toFinset =
        Finset.univ.filter (fun p : Fin n × Fin n => p.1.val + p.2.val = t.val) := by
      ext ⟨r₁, r₂⟩; simp [pairs]
    rw [htoF, Finset.sum_filter]
  -- (2) Reduction `s₂` on `hpAcc (m + 1)`:
  have hs₂_accm1 : ∀ r : Fin n, s₂ (hpAcc n T ⟨m + 1, by omega⟩ r) = galoisToBits hn (x * accm) r := by
    intro r
    have h0 : zmod2EquivBool.symm (s₁ (hpAcc n T ⟨m + 1, by omega⟩ r)) = 0 := by
      have hlt : (hpAcc n T ⟨m + 1, by omega⟩ r).val < n + (T + 1) * n := by
        dsimp only [hpAcc]
        have h1 : (m + 1) * n + r.val < (T + 1) * n := by
          calc (m + 1) * n + r.val < (m + 1) * n + n := Nat.add_lt_add_left r.isLt _
            _ = (m + 2) * n := by ring
            _ ≤ (T + 1) * n := Nat.mul_le_mul_right n (by omega)
        omega
      rw [hs₁_nonconv _ hlt, hacc_gt ⟨m + 1, by omega⟩ (Nat.lt_succ_self m) r]; rfl
    let redPairs : List (Fin (2 * n - 1) × Fin n) :=
      (List.finRange (2 * n - 1)).flatMap fun t =>
        ((List.finRange n).filter (fun r' =>
          zmod2EquivBool (galoisCoords hn ((galoisPowerBasis hn).gen ^ t.val) r'))).map
          fun r' => (t, r')
    let mkRed : Fin (2 * n - 1) × Fin n → RealGate (hornerPolyQubits n T) := fun tr =>
      RealGate.gateCNOT (hpConv n T tr.1) (hpAcc n T ⟨j₀.val + 1, by omega⟩ tr.2)
        (by
          intro h; have := congrArg Fin.val h; dsimp [hpConv, hpAcc, j₀] at this
          have h1 : (m + 1) * n + tr.2.val < (T + 1) * n := by
            calc (m + 1) * n + tr.2.val < (m + 1) * n + n := Nat.add_lt_add_left tr.2.isLt _
              _ = (m + 2) * n := by ring
              _ ≤ (T + 1) * n := Nat.mul_le_mul_right n (by omega)
          omega)
    have hred_eq : hpReduceCNOTGates hn T j₀ = redPairs.map mkRed := by
      dsimp only [hpReduceCNOTGates, redPairs, mkRed]; rw [List.map_flatMap]
      congr 1; funext t; rw [List.map_map]; rfl
    have hred_fold : ∀ (ps : List (Fin (2 * n - 1) × Fin n)) (s : Fin (hornerPolyQubits n T) → Bool),
        (∀ t : Fin (2 * n - 1), s (hpConv n T t) = s₁ (hpConv n T t)) →
        zmod2EquivBool.symm (evalClassicalList (ps.map mkRed) s (hpAcc n T ⟨m + 1, by omega⟩ r)) =
        zmod2EquivBool.symm (s (hpAcc n T ⟨m + 1, by omega⟩ r)) +
          ((ps.filter (fun tr => decide (tr.2 = r))).map
            (fun tr => zmod2EquivBool.symm (s₁ (hpConv n T tr.1)))).sum := by
      intro ps
      induction ps with
      | nil => intro s _; simp [evalClassicalList]
      | cons tr ps' ihp =>
          intro s hsc
          simp only [List.map_cons, evalClassicalList, List.filter_cons]
          have hsc' : ∀ t : Fin (2 * n - 1), ((mkRed tr).classicalAct s) (hpConv n T t) = s₁ (hpConv n T t) := by
            intro t
            have hne : hpConv n T t ≠ hpAcc n T ⟨j₀.val + 1, by omega⟩ tr.2 := by
              intro h; have := congrArg Fin.val h; dsimp [hpConv, hpAcc, j₀] at this
              have h1 : (m + 1) * n + tr.2.val < (T + 1) * n := by
                calc (m + 1) * n + tr.2.val < (m + 1) * n + n := Nat.add_lt_add_left tr.2.isLt _
                  _ = (m + 2) * n := by ring
                  _ ≤ (T + 1) * n := Nat.mul_le_mul_right n (by omega)
              omega
            simp [mkRed, RealGate.classicalAct, hne, hsc t]
          rw [ihp _ hsc']
          by_cases htr : tr.2 = r
          · subst htr
            simp only [decide_true, ↓reduceIte, List.map_cons, List.sum_cons, mkRed,
              RealGate.classicalAct, j₀, Function.update_self, hsc tr.1, zmod2EquivBool_symm_xor]
            ring
          · have hqne : hpAcc n T ⟨m + 1, by omega⟩ r ≠ hpAcc n T ⟨j₀.val + 1, by omega⟩ tr.2 := by
              intro h; have := congrArg Fin.val h; dsimp [hpAcc, j₀] at this
              exact htr (Fin.ext (by omega))
            simp only [htr, decide_false, Bool.false_eq_true, ↓reduceIte, mkRed,
              RealGate.classicalAct, Function.update_of_ne hqne]
    apply zmod2EquivBool.symm.injective
    rw [galoisToBits_apply, Equiv.symm_apply_apply]
    change zmod2EquivBool.symm (evalClassicalList (hpReduceCNOTGates hn T j₀) s₁
      (hpAcc n T ⟨m + 1, by omega⟩ r)) = galoisCoords hn (x * accm) r
    rw [hred_eq, hred_fold redPairs s₁ (fun _ => rfl), h0, zero_add, galoisCoords_mul hn x accm r]
    have hnodup : redPairs.Nodup :=
      nodup_flatMap_pair_pool (List.finRange (2 * n - 1))
        (fun t => (List.finRange n).filter (fun r' =>
          zmod2EquivBool (galoisCoords hn ((galoisPowerBasis hn).gen ^ t.val) r')))
        (List.nodup_finRange (2 * n - 1)) (fun _ _ => (List.nodup_finRange n).filter _)
    rw [← List.sum_toFinset _ (hnodup.filter _)]
    have htoF : (redPairs.filter (fun tr => decide (tr.2 = r))).toFinset =
        (Finset.univ.filter (fun t : Fin (2 * n - 1) =>
          galoisCoords hn ((galoisPowerBasis hn).gen ^ t.val) r ≠ 0)).image (fun t => (t, r)) := by
      ext ⟨t, r'⟩
      simp only [List.mem_toFinset, List.mem_filter, redPairs, List.mem_flatMap,
        List.mem_finRange, true_and, List.mem_map, Prod.mk.injEq, decide_eq_true_eq,
        Finset.mem_image, Finset.mem_filter, Finset.mem_univ]
      constructor
      · rintro ⟨⟨t', ⟨r'', hr'', ht', hr'⟩⟩, rfl⟩; subst ht'; subst hr'
        exact ⟨t', by simpa [zmod2EquivBool] using hr'', rfl, rfl⟩
      · rintro ⟨t', ht', rfl, rfl⟩
        exact ⟨⟨t', ⟨r, by simpa [zmod2EquivBool] using ht', rfl, rfl⟩⟩, rfl⟩
    rw [htoF, Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).1), Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hs₁_conv t]
    have haux : ∀ (a b : ZMod 2), (if b ≠ 0 then a else 0) = a * b := by
      intro a b; fin_cases a <;> fin_cases b <;> decide
    exact haux _ _
  -- (3) Uncompute `conv` via `evalClassicalList_disjoint_conjugate`!
  have hs₃_conv : ∀ t : Fin (2 * n - 1), s₃ (hpConv n T t) = false := by
    let R_conv : Fin (hornerPolyQubits n T) → Prop := fun q =>
      q.val < n + (m + 1) * n ∨ n + (m + 1) * n + n ≤ q.val
    have hL_rw : ∀ g ∈ hpConvToffoliGates n T j₀, g.readsWrites R_conv := by
      intro g hg
      simp only [hpConvToffoliGates, List.mem_flatMap, List.mem_map] at hg
      rcases hg with ⟨r₁, _, r₂, _, rfl⟩
      refine ⟨Or.inl (by dsimp [hpData]; omega), Or.inl ?_, Or.inr ?_⟩
      · dsimp only [hpAcc, j₀]
        have : m * n + r₂.val < (m + 1) * n := by
          calc m * n + r₂.val < m * n + n := Nat.add_lt_add_left r₂.isLt _
            _ = (m + 1) * n := by ring
        omega
      · dsimp only [hpConv]
        have : (m + 1) * n + n ≤ (T + 1) * n := by
          calc (m + 1) * n + n = (m + 2) * n := by ring
            _ ≤ (T + 1) * n := Nat.mul_le_mul_right n (by omega)
        omega
    have hM_out : ∀ g ∈ hpReduceCNOTGates hn T j₀, g.targetOutside R_conv := by
      intro g hg
      simp only [hpReduceCNOTGates, List.mem_flatMap, List.mem_map] at hg
      rcases hg with ⟨t, _, r, _, rfl⟩
      dsimp only [RealGate.targetOutside, R_conv, hpAcc, j₀]; omega
    intro t
    have hR_t : R_conv (hpConv n T t) := Or.inr (by
      dsimp only [hpConv]
      have : (m + 1) * n + n ≤ (T + 1) * n := by
        calc (m + 1) * n + n = (m + 2) * n := by ring
          _ ≤ (T + 1) * n := Nat.mul_le_mul_right n (by omega)
      omega)
    have hconj := (evalClassicalList_disjoint_conjugate _ _ hL_rw hM_out s₀).1 (hpConv n T t) hR_t
    rw [evalClassicalList_append, evalClassicalList_append] at hconj
    exact hconj.trans (hconv0 t)
  -- (4) Add constant `c[T - 1 - m]` into `acc[m + 1]`:
  have hs₄_accm1 : ∀ r : Fin n, s₄ (hpAcc n T ⟨m + 1, by omega⟩ r) =
      galoisToBits hn (hornerPolyPartial c x (m + 1) hm) r := by
    intro r
    have hs₃_eq : s₃ (hpAcc n T ⟨m + 1, by omega⟩ r) = galoisToBits hn (x * accm) r := by
      have hlt : (hpAcc n T ⟨m + 1, by omega⟩ r).val < n + (T + 1) * n := by
        dsimp only [hpAcc]
        have : (m + 1) * n + r.val < (T + 1) * n := by
          calc (m + 1) * n + r.val < (m + 1) * n + n := Nat.add_lt_add_left r.isLt _
            _ = (m + 2) * n := by ring
            _ ≤ (T + 1) * n := Nat.mul_le_mul_right n (by omega)
        omega
      rw [hs₃_nonconv _ hlt, hs₂_accm1 r]
    let xs := (List.finRange n).filter (fun r' => galoisToBits hn (c ⟨T - 1 - m, by omega⟩) r')
    have hfold := evalClassicalList_xor_fold_pool xs
      (fun r' => hpAcc n T ⟨m + 1, by omega⟩ r')
      (fun _ => true)
      (fun r' => RealGate.gateX (hpAcc n T ⟨m + 1, by omega⟩ r'))
      (fun r' _ s => by
        funext i; dsimp only [RealGate.classicalAct]
        by_cases hi : i = hpAcc n T ⟨m + 1, by omega⟩ r'
        · subst hi; simp
        · simp [hi])
      s₃ (hpAcc n T ⟨m + 1, by omega⟩ r)
    apply zmod2EquivBool.symm.injective
    rw [galoisToBits_apply, Equiv.symm_apply_apply, hornerPolyPartial_succ c x m hm]
    change zmod2EquivBool.symm (evalClassicalList (xs.map fun r' =>
      RealGate.gateX (hpAcc n T ⟨m + 1, by omega⟩ r')) s₃ (hpAcc n T ⟨m + 1, by omega⟩ r)) =
      galoisCoords hn (x * accm + c ⟨T - 1 - m, by omega⟩) r
    rw [hfold, hs₃_eq, galoisToBits_apply, Equiv.symm_apply_apply, galoisCoords_add]
    congr 1
    have hnodup : xs.Nodup := (List.nodup_finRange n).filter _
    rw [← List.sum_toFinset _ (hnodup.filter _)]
    have htoF : (xs.filter (fun r' => decide (hpAcc n T ⟨m + 1, by omega⟩ r' = hpAcc n T ⟨m + 1, by omega⟩ r))).toFinset =
        if galoisToBits hn (c ⟨T - 1 - m, by omega⟩) r then {r} else ∅ := by
      ext r'
      simp only [List.mem_toFinset, List.mem_filter, xs, List.mem_finRange, true_and, decide_eq_true_eq]
      have hqinj : hpAcc n T ⟨m + 1, by omega⟩ r' = hpAcc n T ⟨m + 1, by omega⟩ r ↔ r' = r :=
        ⟨fun h => Fin.ext (by have := congrArg Fin.val h; dsimp [hpAcc] at this; omega),
         fun h => by subst h; rfl⟩
      rw [hqinj]
      by_cases hb : galoisToBits hn (c ⟨T - 1 - m, by omega⟩) r
      · rw [ite_eq_left hb]; simp only [Finset.mem_singleton]
        exact ⟨fun h => h.2, fun h => by subst h; exact ⟨hb, rfl⟩⟩
      · rw [ite_eq_right hb]; simp only [Finset.notMem_empty, iff_false]
        rintro ⟨h1, rfl⟩; exact hb h1
    rw [htoF]
    dsimp only [galoisToBits_apply]
    have haux : ∀ (cc : ZMod 2),
        (∑ _a ∈ (if zmod2EquivBool cc = true then ({r} : Finset (Fin n)) else ∅),
          zmod2EquivBool.symm true) = cc := by
      intro cc; fin_cases cc
      · change (∑ _a ∈ (if zmod2EquivBool 0 = true then ({r} : Finset (Fin n)) else ∅),
          zmod2EquivBool.symm true) = 0; simp [zmod2EquivBool_zero]
      · change (∑ _a ∈ (if zmod2EquivBool 1 = true then ({r} : Finset (Fin n)) else ∅),
          zmod2EquivBool.symm true) = 1; simp [zmod2EquivBool]
    exact haux _
  -- Combine all 4 invariants!
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r
    rw [hs₄_nonacc _ (Or.inl (by dsimp [hpData]; omega)),
      hs₃_nonconv _ (by dsimp [hpData]; omega),
      hs₂_nonacc _ (Or.inl (by dsimp [hpData]; omega)),
      hs₁_nonconv _ (by dsimp [hpData]; omega), hdata r]
  · intro j hj r
    by_cases hjm : j.val ≤ m
    · have h1 : (hpAcc n T j r).val < n + (m + 1) * n := by
        dsimp only [hpAcc]
        have : j.val * n + r.val < (m + 1) * n := by
          calc j.val * n + r.val < j.val * n + n := Nat.add_lt_add_left r.isLt _
            _ = (j.val + 1) * n := by ring
            _ ≤ (m + 1) * n := Nat.mul_le_mul_right n (by omega)
        omega
      have h2 : (hpAcc n T j r).val < n + (T + 1) * n := by
        dsimp only [hpAcc]
        have : j.val * n + r.val < (T + 1) * n := by
          calc j.val * n + r.val < j.val * n + n := Nat.add_lt_add_left r.isLt _
            _ = (j.val + 1) * n := by ring
            _ ≤ (T + 1) * n := Nat.mul_le_mul_right n (by omega)
        omega
      rw [hs₄_nonacc _ (Or.inl h1), hs₃_nonconv _ h2, hs₂_nonacc _ (Or.inl h1),
        hs₁_nonconv _ h2, hacc_le j hjm r]
    · rcases j with ⟨jv, hjv⟩; dsimp only at hj hjm ⊢
      have hjval : jv = m + 1 := by omega
      subst hjval; exact hs₄_accm1 r
  · intro j hj r
    have h1 : n + (m + 1) * n + n ≤ (hpAcc n T j r).val := by
      dsimp only [hpAcc]
      have : (m + 1) * n + n ≤ j.val * n := by
        calc (m + 1) * n + n = (m + 2) * n := by ring
          _ ≤ j.val * n := Nat.mul_le_mul_right n (by omega)
      omega
    have h2 : (hpAcc n T j r).val < n + (T + 1) * n := by
      dsimp only [hpAcc]
      have : j.val * n + r.val < (T + 1) * n := by
        calc j.val * n + r.val < j.val * n + n := Nat.add_lt_add_left r.isLt _
          _ = (j.val + 1) * n := by ring
          _ ≤ (T + 1) * n := Nat.mul_le_mul_right n j.isLt
      omega
    rw [hs₄_nonacc _ (Or.inr h1), hs₃_nonconv _ h2, hs₂_nonacc _ (Or.inr h1),
      hs₁_nonconv _ h2, hacc_gt j (by omega) r]
  · intro t
    have h1 : n + (m + 1) * n + n ≤ (hpConv n T t).val := by
      dsimp only [hpConv]
      have : (m + 1) * n + n ≤ (T + 1) * n := by
        calc (m + 1) * n + n = (m + 2) * n := by ring
          _ ≤ (T + 1) * n := Nat.mul_le_mul_right n (by omega)
      omega
    rw [hs₄_nonacc _ (Or.inr h1), hs₃_conv t]

theorem hornerPolyGates_correct {n T : ℕ} (hn : 0 < n) (c : Fin T → GaloisField 2 n)
    (x : GaloisField 2 n) (s : Fin (hornerPolyQubits n T) → Bool)
    (hdata : ∀ r : Fin n, s (hpData n T r) = galoisToBits hn x r)
    (hacc0 : ∀ (j : Fin (T + 1)) (r : Fin n), s (hpAcc n T j r) = false)
    (hconv0 : ∀ t : Fin (2 * n - 1), s (hpConv n T t) = false) :
    ∀ r : Fin n,
      evalClassicalList (hornerPolyGates hn c) s (hpAcc n T ⟨T, Nat.lt_succ_self T⟩ r) =
        galoisToBits hn (polyEval c x) r := by
  have hsteps : ∀ (m : ℕ) (hm : m ≤ T),
      let sm := evalClassicalList
        (((List.finRange m).map (fun j => (⟨j.val, lt_of_lt_of_le j.isLt hm⟩ : Fin T))).flatMap
          (hpStepGates hn c)) s
      (∀ r : Fin n, sm (hpData n T r) = galoisToBits hn x r) ∧
      (∀ (j : Fin (T + 1)), j.val ≤ m → ∀ r : Fin n,
        sm (hpAcc n T j r) = galoisToBits hn (hornerPolyPartial c x j.val (by omega)) r) ∧
      (∀ (j : Fin (T + 1)), m < j.val → ∀ r : Fin n, sm (hpAcc n T j r) = false) ∧
      (∀ t : Fin (2 * n - 1), sm (hpConv n T t) = false) := by
    intro m
    induction m with
    | zero =>
        intro hm
        simp only [List.finRange_zero, List.map_nil, List.flatMap_nil, evalClassicalList]
        refine ⟨hdata, fun j hj r => ?_, fun j _ r => hacc0 j r, hconv0⟩
        have hj0 : j.val = 0 := Nat.eq_zero_of_le_zero hj
        simp only [hj0, hornerPolyPartial_zero, galoisToBits_apply, galoisCoords_zero,
          zmod2EquivBool_zero, hacc0 j r]
    | succ m ih =>
        intro hm
        have hm' : m ≤ T := Nat.le_of_succ_le hm
        obtain ⟨hd, ha_le, ha_gt, hc0⟩ := ih hm'
        have hlist_eq : (((List.finRange (m + 1)).map
              (fun j => (⟨j.val, lt_of_lt_of_le j.isLt hm⟩ : Fin T))).flatMap (hpStepGates hn c)) =
            (((List.finRange m).map
              (fun j => (⟨j.val, lt_of_lt_of_le j.isLt hm'⟩ : Fin T))).flatMap (hpStepGates hn c)) ++
              hpStepGates hn c ⟨m, hm⟩ := by
          rw [List.finRange_succ_last, List.map_append, List.flatMap_append, List.map_map,
            List.map_singleton, List.flatMap_singleton]; rfl
        dsimp only
        rw [hlist_eq, evalClassicalList_append]
        exact hpStepGates_correct hn c x m hm _ hd ha_le ha_gt hc0
  obtain ⟨_, hacc_le, _, _⟩ := hsteps T le_rfl
  have hmap_id : (List.finRange T).map (fun j => (⟨j.val, j.isLt⟩ : Fin T)) = List.finRange T := by simp
  rw [hmap_id] at hacc_le
  intro r
  have h := hacc_le ⟨T, Nat.lt_succ_self T⟩ le_rfl r
  rwa [hornerPolyPartial_full] at h

/-! #### Elementary Multi-Literal AND Chain (`{X, CNOT, Toffoli}`) -/

/-- Reversible AND chain computing `lits.all (fun p => decide (s p.1 = p.2))` into scratch slice
    `off .. off + lits.length - 1` using at most `3 * lits.length` elementary `{X, CNOT, Toffoli}`
    gates, leaving all input qubits `< off` unchanged! -/
def andChainFrom {Q : ℕ} (off : ℕ) :
    (k : ℕ) → (lits : List (Fin Q × Bool)) →
    (hbound : off + k + lits.length ≤ Q) →
    (hdisj : ∀ p ∈ lits, p.1.val < off) →
    List (RealGate Q)
  | _, [], _, _ => []
  | 0, (q, exp) :: rest, hb, hd =>
      let hq : q.val < off := hd (q, exp) (by simp)
      let tgt : Fin Q := ⟨off, by simp at hb; omega⟩
      let hqt : q ≠ tgt := by intro h; have := congrArg Fin.val h; dsimp [tgt] at this; omega
      let step : List (RealGate Q) :=
        if exp then [.gateCNOT q tgt hqt] else [.gateX tgt, .gateCNOT q tgt hqt]
      step ++ andChainFrom off 1 rest (by simp at hb; omega) (fun p hp => hd p (by simp [hp]))
  | k + 1, (q, exp) :: rest, hb, hd =>
      let hq : q.val < off := hd (q, exp) (by simp)
      let prev : Fin Q := ⟨off + k, by simp at hb; omega⟩
      let tgt : Fin Q := ⟨off + (k + 1), by simp at hb; omega⟩
      let h1t : prev ≠ tgt := by intro h; have := congrArg Fin.val h; dsimp [prev, tgt] at this; omega
      let h2t : q ≠ tgt := by intro h; have := congrArg Fin.val h; dsimp [tgt] at this; omega
      let step : List (RealGate Q) :=
        if exp then [.gateToffoli prev q tgt h1t h2t]
        else [.gateX q, .gateToffoli prev q tgt h1t h2t, .gateX q]
      step ++ andChainFrom off (k + 1 + 1) rest (by simp at hb; omega) (fun p hp => hd p (by simp [hp]))

lemma andChainFrom_length_le {Q : ℕ} (off k : ℕ) (lits : List (Fin Q × Bool))
    (hb : off + k + lits.length ≤ Q) (hd : ∀ p ∈ lits, p.1.val < off) :
    (andChainFrom off k lits hb hd).length ≤ 3 * lits.length := by
  induction lits generalizing k with
  | nil => simp [andChainFrom]
  | cons p rest ih =>
      rcases p with ⟨q, exp⟩
      cases k with
      | zero =>
          simp only [andChainFrom, List.length_append, List.length_cons]
          have hrest := ih 1 (by simp at hb; omega) (fun p hp => hd p (by simp [hp]))
          cases exp <;> simp at * <;> omega
      | succ k =>
          simp only [andChainFrom, List.length_append, List.length_cons]
          have hrest := ih (k + 1 + 1) (by simp at hb; omega) (fun p hp => hd p (by simp [hp]))
          cases exp <;> simp at * <;> omega

lemma andChainFrom_readsWrites {Q : ℕ} (off k : ℕ) (lits : List (Fin Q × Bool))
    (hb : off + k + lits.length ≤ Q) (hd : ∀ p ∈ lits, p.1.val < off) :
    ∀ g ∈ andChainFrom off k lits hb hd, g.readsWrites (fun i => i.val < off + k + lits.length) := by
  induction lits generalizing k with
  | nil => intro g hg; simp [andChainFrom] at hg
  | cons p rest ih =>
      rcases p with ⟨q, exp⟩
      have hq : q.val < off := hd (q, exp) (by simp)
      cases k with
      | zero =>
          intro g hg
          simp only [andChainFrom, List.mem_append] at hg
          rcases hg with hstep | hrest
          · cases exp <;> simp only [↓reduceIte, Bool.false_eq_true, List.mem_cons,
              List.not_mem_nil, or_false] at hstep
            · rcases hstep with rfl | rfl
              · simp [RealGate.readsWrites]
              · exact ⟨by simp; omega, by simp⟩
            · rcases hstep with rfl
              exact ⟨by simp; omega, by simp⟩
          · have hr := ih 1 (by simp at hb; omega) (fun p hp => hd p (by simp [hp])) g hrest
            have heq : off + 1 + rest.length = off + 0 + ((q, exp) :: rest).length := by simp; omega
            rwa [heq] at hr
      | succ k =>
          intro g hg
          simp only [andChainFrom, List.mem_append] at hg
          rcases hg with hstep | hrest
          · cases exp <;> simp only [↓reduceIte, Bool.false_eq_true, List.mem_cons,
              List.not_mem_nil, or_false] at hstep
            · rcases hstep with rfl | rfl | rfl
              · simp [RealGate.readsWrites]; omega
              · exact ⟨by simp; omega, by simp; omega, by simp⟩
              · simp [RealGate.readsWrites]; omega
            · rcases hstep with rfl
              exact ⟨by simp; omega, by simp; omega, by simp⟩
          · have hr := ih (k + 1 + 1) (by simp at hb; omega) (fun p hp => hd p (by simp [hp])) g hrest
            have heq : off + (k + 1 + 1) + rest.length = off + (k + 1) + ((q, exp) :: rest).length := by
              simp; omega
            rwa [heq] at hr

private lemma andChainFrom_correct_succ {Q : ℕ} (off : ℕ) :
    ∀ (lits : List (Fin Q × Bool)) (k : ℕ) (hb : off + (k + 1) + lits.length ≤ Q)
      (hd : ∀ p ∈ lits, p.1.val < off) (s : Fin Q → Bool),
      (∀ j : ℕ, (hj : j < lits.length) → s ⟨off + (k + 1) + j, by omega⟩ = false) →
      (evalClassicalList (andChainFrom off (k + 1) lits hb hd) s
        ⟨off + (k + lits.length), by omega⟩ =
        (s ⟨off + k, by omega⟩ && lits.all (fun p => decide (s p.1 = p.2)))) ∧
      (∀ i : Fin Q, i.val < off → evalClassicalList (andChainFrom off (k + 1) lits hb hd) s i = s i) := by
  intro lits
  induction lits with
  | nil =>
      intro k hb hd s _
      simp [andChainFrom, evalClassicalList]
  | cons p rest ih =>
      intro k hb hd s hzero
      rcases p with ⟨q, exp⟩
      have hq : q.val < off := hd (q, exp) (by simp)
      let prev : Fin Q := ⟨off + k, by simp at hb; omega⟩
      let tgt : Fin Q := ⟨off + (k + 1), by simp at hb; omega⟩
      let h1t : prev ≠ tgt := by intro h; have := congrArg Fin.val h; dsimp [prev, tgt] at this; omega
      let h2t : q ≠ tgt := by intro h; have := congrArg Fin.val h; dsimp [tgt] at this; omega
      let step : List (RealGate Q) :=
        if exp then [.gateToffoli prev q tgt h1t h2t]
        else [.gateX q, .gateToffoli prev q tgt h1t h2t, .gateX q]
      have hstep_val : ∀ i : Fin Q,
          evalClassicalList step s i =
            if i = tgt then s prev && decide (s q = exp) else s i := by
        intro i
        have hstgt : s tgt = false := hzero 0 (by simp)
        have hqp : q ≠ prev := by intro h; have := congrArg Fin.val h; dsimp [prev] at this; omega
        cases exp
        · simp only [step, Bool.false_eq_true, ↓reduceIte, evalClassicalList, RealGate.classicalAct]
          by_cases hit : i = tgt
          · subst hit
            simp [h2t.symm, hqp.symm, hstgt]
          · by_cases hiq : i = q
            · subst hiq; simp [h2t]
            · simp [hit, hiq]
        · simp only [step, ↓reduceIte, evalClassicalList, RealGate.classicalAct]
          by_cases hit : i = tgt
          · subst hit; simp [hstgt]
          · simp [hit]
      dsimp only [andChainFrom]
      rw [evalClassicalList_append]
      set s₁ := evalClassicalList step s
      have hzero₁ : ∀ j : ℕ, (hj : j < rest.length) →
          s₁ ⟨off + (k + 1 + 1) + j, by simp at hb; omega⟩ = false := by
        intro j hj
        have hne : (⟨off + (k + 1 + 1) + j, by simp at hb; omega⟩ : Fin Q) ≠ tgt := by
          intro h; have := congrArg Fin.val h; dsimp [tgt] at this; omega
        rw [hstep_val, ite_eq_right hne]
        have heq : (⟨off + (k + 1 + 1) + j, by simp at hb; omega⟩ : Fin Q) =
            ⟨off + (k + 1) + (j + 1), by simp at hb; omega⟩ := Fin.ext (by dsimp; omega)
        rw [heq]
        exact hzero (j + 1) (by simp; omega)
      have hih := ih (k + 1) (by simp at hb; omega) (fun p hp => hd p (by simp [hp])) s₁ hzero₁
      have hidx_eq : (⟨off + (k + ((q, exp) :: rest).length), by omega⟩ : Fin Q) =
          ⟨off + (k + 1 + rest.length), by simp at hb; omega⟩ := by
        ext; simp; omega
      have hs₁_lt : ∀ i : Fin Q, i.val < off → s₁ i = s i := fun i hi => by
        have hne : i ≠ tgt := by intro h; have := congrArg Fin.val h; dsimp [tgt] at this; omega
        rw [hstep_val, ite_eq_right hne]
      constructor
      · rw [hidx_eq, hih.1]
        have hs₁_tgt : s₁ ⟨off + (k + 1), by simp at hb; omega⟩ = (s prev && decide (s q = exp)) := by
          simpa [tgt] using hstep_val tgt
        have hall_eq : rest.all (fun p => decide (s₁ p.1 = p.2)) =
            rest.all (fun p => decide (s p.1 = p.2)) := by
          rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
          refine ⟨fun h a ha => ?_, fun h a ha => ?_⟩
          · simpa [hs₁_lt a.1 (hd a (by simp [ha]))] using h a ha
          · simpa [hs₁_lt a.1 (hd a (by simp [ha]))] using h a ha
        rw [hs₁_tgt, hall_eq, List.all_cons, Bool.and_assoc]
      · intro i hi
        rw [hih.2 i hi, hs₁_lt i hi]

lemma andChainFrom_correct_zero {Q : ℕ} (off : ℕ) (lits : List (Fin Q × Bool))
    (hne : lits ≠ []) (hb : off + 0 + lits.length ≤ Q)
    (hd : ∀ p ∈ lits, p.1.val < off) (s : Fin Q → Bool)
    (hzero : ∀ j : ℕ, (hj : j < lits.length) → s ⟨off + j, by omega⟩ = false) :
    (evalClassicalList (andChainFrom off 0 lits hb hd) s
      ⟨off + (lits.length - 1), by have := List.length_pos_of_ne_nil hne; omega⟩ =
      lits.all (fun p => decide (s p.1 = p.2))) ∧
    (∀ i : Fin Q, i.val < off → evalClassicalList (andChainFrom off 0 lits hb hd) s i = s i) := by
  cases lits with
  | nil => exact False.elim (hne rfl)
  | cons p rest =>
      rcases p with ⟨q, exp⟩
      have hq : q.val < off := hd (q, exp) (by simp)
      let tgt : Fin Q := ⟨off, by simp at hb; omega⟩
      let hqt : q ≠ tgt := by intro h; have := congrArg Fin.val h; dsimp [tgt] at this; omega
      let step : List (RealGate Q) :=
        if exp then [.gateCNOT q tgt hqt] else [.gateX tgt, .gateCNOT q tgt hqt]
      have hstep_val : ∀ i : Fin Q,
          evalClassicalList step s i = if i = tgt then decide (s q = exp) else s i := by
        intro i
        have hstgt : s tgt = false := hzero 0 (by simp)
        cases exp
        · simp only [step, Bool.false_eq_true, ↓reduceIte, evalClassicalList, RealGate.classicalAct]
          by_cases hit : i = tgt
          · subst hit; simp [hqt, hstgt]
          · simp [hit]
        · simp only [step, ↓reduceIte, evalClassicalList, RealGate.classicalAct]
          by_cases hit : i = tgt
          · subst hit; simp [hstgt]
          · simp [hit]
      dsimp only [andChainFrom]
      rw [evalClassicalList_append]
      set s₁ := evalClassicalList step s
      have hzero₁ : ∀ j : ℕ, (hj : j < rest.length) →
          s₁ ⟨off + 1 + j, by simp at hb; omega⟩ = false := by
        intro j hj
        have hne_t : (⟨off + 1 + j, by simp at hb; omega⟩ : Fin Q) ≠ tgt := by
          intro h; have := congrArg Fin.val h; dsimp [tgt] at this; omega
        rw [hstep_val, ite_eq_right hne_t]
        have heq : (⟨off + 1 + j, by simp at hb; omega⟩ : Fin Q) =
            ⟨off + (j + 1), by simp at hb; omega⟩ := Fin.ext (by dsimp; omega)
        rw [heq]
        exact hzero (j + 1) (by simp; omega)
      have hsucc := andChainFrom_correct_succ off rest 0 (by simp at hb; omega)
        (fun p hp => hd p (by simp [hp])) s₁ hzero₁
      have hs₁_lt : ∀ i : Fin Q, i.val < off → s₁ i = s i := fun i hi => by
        have hne_t : i ≠ tgt := by intro h; have := congrArg Fin.val h; dsimp [tgt] at this; omega
        rw [hstep_val, ite_eq_right hne_t]
      have hidx_eq : (⟨off + (((q, exp) :: rest).length - 1), by simp at hb; omega⟩ : Fin Q) =
          ⟨off + (0 + rest.length), by simp at hb; omega⟩ := by ext; simp
      constructor
      · rw [hidx_eq, hsucc.1]
        have hs₁_tgt : s₁ ⟨off + 0, by simp at hb; omega⟩ = decide (s q = exp) := by
          simpa [tgt] using hstep_val tgt
        have hall_eq : rest.all (fun p => decide (s₁ p.1 = p.2)) =
            rest.all (fun p => decide (s p.1 = p.2)) := by
          rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
          refine ⟨fun h a ha => ?_, fun h a ha => ?_⟩
          · simpa [hs₁_lt a.1 (hd a (by simp [ha]))] using h a ha
          · simpa [hs₁_lt a.1 (hd a (by simp [ha]))] using h a ha
        rw [hs₁_tgt, hall_eq, List.all_cons]
      · intro i hi
        rw [hsucc.2 i hi, hs₁_lt i hi]

/-! #### Exact Algebraic Formula for `matchedPhase` as XOR over Active Edges -/

/-- Jordan-Wigner parity modes strictly between `0` and `s.i` or strictly between `s.p` and `s.q`. -/
def edgeSignModes {n : ℕ} (s : StarDouble n) : List (Fin n) :=
  (List.finRange n).filter fun m =>
    decide ((0 < m.val ∧ m.val < s.i.val) ∨ (s.p.val < m.val ∧ m.val < s.q.val))

/-- Boolean XOR parity of `edgeSignModes s` on `x : QubitVec n` (`true` iff `doubleEdgeSign s x = -1`). -/
def edgeSignNegBit {n : ℕ} (s : StarDouble n) (x : QubitVec n) : Bool :=
  (edgeSignModes s).foldl (fun acc m => xor acc (qubitEquivBool (x m))) false

private lemma foldl_xor_init {α : Type*} (l : List α) (f : α → Bool) (init : Bool) :
    l.foldl (fun acc a => xor acc (f a)) init = xor init (l.foldl (fun acc a => xor acc (f a)) false) := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
      simp only [List.foldl_cons, Bool.false_xor]
      rw [ih (xor init (f a)), ih (f a), Bool.xor_assoc]

lemma doubleEdgeSign_eq_negBit {n : ℕ} (s : StarDouble n) (x : QubitVec n) :
    doubleEdgeSign s x = if edgeSignNegBit s x then (-1 : ℝ) else 1 := by
  have hprod_list : ∀ (ms : List (Fin n)), ms.Nodup →
      (∏ m ∈ ms.toFinset, if x m = 0 then (1 : ℝ) else -1) =
        if ms.foldl (fun acc m => xor acc (qubitEquivBool (x m))) false then (-1 : ℝ) else 1 := by
    intro ms
    induction ms with
    | nil => intro _; simp
    | cons m t ih =>
        intro hnd
        rw [List.nodup_cons] at hnd
        have hnot : m ∉ t.toFinset := by simpa using hnd.1
        rw [List.toFinset_cons, Finset.prod_insert hnot, ih hnd.2]
        simp only [List.foldl_cons, Bool.false_xor]
        rw [foldl_xor_init t (fun m => qubitEquivBool (x m)) (qubitEquivBool (x m))]
        generalize t.foldl (fun acc m => xor acc (qubitEquivBool (x m))) false = b
        by_cases hq : x m = 0
        · rw [hq, qubitEquivBool_zero]; cases b <;> norm_num
        · have hq1 : x m = 1 := by generalize x m = q at hq ⊢; fin_cases q <;> simp_all
          rw [hq1, qubitEquivBool_one]; cases b <;> norm_num
  unfold doubleEdgeSign edgeSignNegBit
  have htoF : (edgeSignModes s).toFinset = Finset.univ.filter (fun m : Fin n =>
      (0 < m.val ∧ m.val < s.i.val) ∨ (s.p.val < m.val ∧ m.val < s.q.val)) := by
    ext m; simp [edgeSignModes]
  rw [← htoF]
  exact hprod_list (edgeSignModes s) ((List.nodup_finRange n).filter _)

/-- Extension of `polyMatchRec` to all `QubitVec n`. -/
def polyMatchRecQ {n e_q T : ℕ} (hn : 0 < n) (hb : e_q + 2 ≤ n)
    (c : Fin T → GaloisField 2 n) (x : QubitVec n) : MatchRec e_q :=
  (matchRecEquiv e_q).symm (galoisBitsCoord hn hb (polyEval c (qubitVecToGF n hn x)))

/-- Exact target-edge selection indicator for `s` at `x : QubitVec n`. -/
def edgeTgtHit {n e_q : ℕ} (spec : ColoredMatchingSpec n e_q)
    (rec : QubitVec n → MatchRec e_q) (s : StarDouble n) (x : QubitVec n) : Bool :=
  decide (isEdgeTgt s x) &&
  decide ((rec x).color = spec.colorOf s) &&
  decide ((rec (flip4 s x)).color = spec.colorOf s) &&
  (spec.isDouble s || (rec (flip4 s x)).bit)

/-- Exact sign-flip bit (`true` iff `matchedPhase = -1`) expressed as a flat XOR over `spec.active.toList`. -/
def phaseFlipBit {n e_q : ℕ} (spec : ColoredMatchingSpec n e_q)
    (rec : QubitVec n → MatchRec e_q) (x : QubitVec n) : Bool :=
  spec.active.toList.foldl (fun acc s =>
    xor acc (edgeTgtHit spec rec s x &&
      xor (xor (rec x).sign (rec (flip4 s x)).sign) (edgeSignNegBit s x)))
    (!(rec x).sign)

private lemma foldl_xor_all_false {α : Type*} (l : List α) (f : α → Bool)
    (hf : ∀ a ∈ l, f a = false) (init : Bool) :
    l.foldl (fun acc a => xor acc (f a)) init = init := by
  induction l generalizing init with
  | nil => rfl
  | cons a t ih =>
      simp only [List.foldl_cons, hf a (by simp), Bool.xor_false]
      exact ih (fun b hb => hf b (by simp [hb])) init

private lemma foldl_xor_unique_hit {α : Type*} (l : List α) (hnd : l.Nodup)
    (f : α → Bool) (a₀ : α) (ha₀ : a₀ ∈ l)
    (hother : ∀ a ∈ l, a ≠ a₀ → f a = false) (init : Bool) :
    l.foldl (fun acc a => xor acc (f a)) init = xor init (f a₀) := by
  induction l generalizing init with
  | nil => simp at ha₀
  | cons a t ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.mem_cons] at ha₀
      simp only [List.foldl_cons]
      rcases ha₀ with rfl | hmem
      · exact foldl_xor_all_false t f (fun b hb => hother b (by simp [hb]) (fun h => hnd.1 (h ▸ hb))) _
      · have hne : a ≠ a₀ := fun h => hnd.1 (h ▸ hmem)
        rw [hother a (by simp) hne, Bool.xor_false]
        exact ih hnd.2 hmem (fun b hb hba => hother b (by simp [hb]) hba) init

/-- Exact equivalence: `if phaseFlipBit x.1 then -1 else 1 = matchedPhase x` on every `x : HalfFilled n`! -/
lemma matchedPhase_eq_phaseFlipBit {n e_q T : ℕ} (hn : 0 < n) (hb : e_q + 2 ≤ n)
    (spec : ColoredMatchingSpec n e_q) (c : Fin T → GaloisField 2 n) (x : HalfFilled n) :
    (if phaseFlipBit spec (polyMatchRecQ hn hb c) x.1 then (-1 : ℝ) else 1) =
      matchedPhase spec (polyMatchRec hn hb c) x := by
  set recQ := polyMatchRecQ hn hb c
  set recHF := polyMatchRec hn hb c
  have hrec_eq : ∀ z : HalfFilled n, recQ z.1 = recHF z := fun _ => rfl
  have hhit_iff : ∀ s ∈ spec.active,
      edgeTgtHit spec recQ s x.1 = true ↔ isEdgeTgt s x.1 ∧ edgeSelected spec recHF s x := by
    intro s hs
    unfold edgeTgtHit edgeSelected
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨⟨htgt, hc1⟩, hc2⟩, hbit⟩
      have hfl_val : (flipEdgeHF s x).1 = flip4 s x.1 := flipEdgeHF_val s x (Or.inr htgt)
      have hrec_fl : recHF (flipEdgeHF s x) = recQ (flip4 s x.1) := by
        rw [← hfl_val]; rfl
      rw [hrec_fl]
      exact ⟨htgt, hs, hc1, hc2, Or.inr ⟨htgt, hbit⟩⟩
    · rintro ⟨htgt, _, hc1, hc2, hor⟩
      have hfl_val : (flipEdgeHF s x).1 = flip4 s x.1 := flipEdgeHF_val s x (Or.inr htgt)
      have hrec_fl : recHF (flipEdgeHF s x) = recQ (flip4 s x.1) := by
        rw [← hfl_val]; rfl
      rw [hrec_fl] at hc2 hor
      have hbit : spec.isDouble s = true ∨ (recQ (flip4 s x.1)).bit = true := by
        rcases hor with ⟨hsrc, _⟩ | ⟨_, h2⟩
        · have h01 : x.1 ⟨0, s.zero_lt⟩ = 1 := hsrc.1
          have h00 : x.1 ⟨0, s.zero_lt⟩ = 0 := htgt.1
          rw [h01] at h00; exact absurd h00 (by decide)
        · exact h2
      exact ⟨⟨⟨htgt, hc1⟩, hc2⟩, hbit⟩
  unfold phaseFlipBit matchedPhase matchedRep matchedEdgeFactor
  by_cases hex : ∃ s ∈ spec.active, isEdgeTgt s x.1 ∧ edgeSelected spec recHF s x
  · rw [dite_eq_left hex, dite_eq_left hex]
    set s₀ := Classical.choose hex
    rcases Classical.choose_spec hex with ⟨hs₀, htgt₀, hsel₀⟩
    have hfl_val : (flipEdgeHF s₀ x).1 = flip4 s₀ x.1 := flipEdgeHF_val s₀ x (Or.inr htgt₀)
    have hrec_fl : recHF (flipEdgeHF s₀ x) = recQ (flip4 s₀ x.1) := by rw [← hfl_val]; rfl
    have hhit₀ : edgeTgtHit spec recQ s₀ x.1 = true := (hhit_iff s₀ hs₀).mpr ⟨htgt₀, hsel₀⟩
    have hfold := foldl_xor_unique_hit spec.active.toList (Finset.nodup_toList spec.active)
      (fun s => edgeTgtHit spec recQ s x.1 &&
        xor (xor (recQ x.1).sign (recQ (flip4 s x.1)).sign) (edgeSignNegBit s x.1))
      s₀ (Finset.mem_toList.mpr hs₀)
      (fun s hs hne => by
        have hfalse : edgeTgtHit spec recQ s x.1 = false := by
          cases hh : edgeTgtHit spec recQ s x.1
          · rfl
          · exfalso
            have hs_act : s ∈ spec.active := Finset.mem_toList.mp hs
            have ⟨_, hsel⟩ := (hhit_iff s hs_act).mp hh
            exact hne (edgeSelected_unique spec recHF hsel hsel₀)
        simp [hfalse])
      (!(recQ x.1).sign)
    rw [hfold, hhit₀, Bool.true_and, hrec_fl, doubleEdgeSign_eq_negBit s₀ x.1]
    cases (recQ x.1).sign <;> cases (recQ (flip4 s₀ x.1)).sign <;> cases edgeSignNegBit s₀ x.1 <;>
      norm_num [boolSign]
  · rw [dite_eq_right hex, dite_eq_right hex, mul_one]
    have hfold := foldl_xor_all_false spec.active.toList
      (fun s => edgeTgtHit spec recQ s x.1 &&
        xor (xor (recQ x.1).sign (recQ (flip4 s x.1)).sign) (edgeSignNegBit s x.1))
      (fun s hs => by
        have hfalse : edgeTgtHit spec recQ s x.1 = false := by
          cases hh : edgeTgtHit spec recQ s x.1
          · rfl
          · exfalso
            have hs_act : s ∈ spec.active := Finset.mem_toList.mp hs
            exact hex ⟨s, hs_act, (hhit_iff s hs_act).mp hh⟩
        simp [hfalse])
      (!(recQ x.1).sign)
    rw [hfold, hrec_eq x]
    cases (recHF x).sign <;> norm_num [boolSign]

/-! #### Complete Elementary 1/2/3-Qubit Phase Circuit Compiler (`matchedPhaseCircuit`) -/

/-- Number of clean `|0⟩` work ancillas for `matchedPhaseCircuit`:
    `recX (e_q+2) + hornerWork ((T+1)n + 2n-1) + recY (e_q+2) + andChain (2e_q+5) + diff (1) + phase (1)`. -/
def phaseWorkAncillas (n e_q T : ℕ) : ℕ :=
  (e_q + 2) + ((T + 1) * n + (2 * n - 1)) + (e_q + 2) + (2 * e_q + 5) + 1 + 1

private abbrev pcQubits (n e_q T : ℕ) : ℕ := n + phaseWorkAncillas n e_q T
private def offRecX (n : ℕ) : ℕ := n
private def offHorner (n e_q : ℕ) : ℕ := n + (e_q + 2)
private def offRecY (n e_q T : ℕ) : ℕ := n + (e_q + 2) + ((T + 1) * n + (2 * n - 1))
private def offAnd (n e_q T : ℕ) : ℕ := n + (e_q + 2) + ((T + 1) * n + (2 * n - 1)) + (e_q + 2)
private def offDiff (n e_q T : ℕ) : ℕ := offAnd n e_q T + (2 * e_q + 5)
private def offPhase (n e_q T : ℕ) : ℕ := offDiff n e_q T + 1

private def qDiff (n e_q T : ℕ) : Fin (pcQubits n e_q T) :=
  ⟨offDiff n e_q T, by dsimp [pcQubits, phaseWorkAncillas, offDiff, offAnd]; omega⟩

private def qPhase (n e_q T : ℕ) : Fin (pcQubits n e_q T) :=
  ⟨offPhase n e_q T, by dsimp [pcQubits, phaseWorkAncillas, offPhase, offDiff, offAnd]; omega⟩

private def hornerEmbed (n e_q T : ℕ) (i : Fin (hornerPolyQubits n T)) : Fin (pcQubits n e_q T) :=
  if hi : i.val < n then
    ⟨i.val, by dsimp [pcQubits, phaseWorkAncillas]; omega⟩
  else
    ⟨offHorner n e_q + (i.val - n), by
      have := i.isLt; dsimp [hornerPolyQubits, pcQubits, phaseWorkAncillas, offHorner] at this ⊢; omega⟩

private lemma hornerEmbed_injective (n e_q T : ℕ) : Function.Injective (hornerEmbed n e_q T) := by
  intro i j h
  have hv := congrArg Fin.val h
  dsimp only [hornerEmbed] at hv
  by_cases hi : i.val < n <;> by_cases hj : j.val < n
  · simp only [hi, hj, ↓reduceDIte] at hv; exact Fin.ext hv
  · simp only [hi, hj, ↓reduceDIte, offHorner] at hv; omega
  · simp only [hi, hj, ↓reduceDIte, offHorner] at hv; omega
  · simp only [hi, hj, ↓reduceDIte, offHorner] at hv; exact Fin.ext (by omega)

/-- Reversible subroutine: evaluates `polyEval c (qubitVecToGF data)` using reusable `hornerWork`,
    copies the bottom `e_q + 2` bits into `dstOff .. dstOff + e_q + 1`, and cleanly uncomputes
    `hornerWork` back to `0`! -/
def copyHornerToReg {n e_q T : ℕ} (hn : 0 < n) (hb : e_q + 2 ≤ n)
    (c : Fin T → GaloisField 2 n) (dstOff : ℕ)
    (hdst_bound : dstOff + (e_q + 2) ≤ pcQubits n e_q T)
    (hdst_disj : ∀ r : Fin (e_q + 2), n ≤ dstOff + r.val ∧
      (dstOff + r.val < offHorner n e_q ∨ offRecY n e_q T ≤ dstOff + r.val)) :
    List (RealGate (pcQubits n e_q T)) :=
  let hL := (hornerPolyGates hn c).map (liftRealGate (hornerEmbed n e_q T) (hornerEmbed_injective n e_q T))
  let hCopy : List (RealGate (pcQubits n e_q T)) :=
    (List.finRange (e_q + 2)).map fun r =>
      RealGate.gateCNOT
        (hornerEmbed n e_q T (hpAcc n T ⟨T, Nat.lt_succ_self T⟩ ⟨r.val, lt_of_lt_of_le r.isLt hb⟩))
        ⟨dstOff + r.val, by omega⟩
        (by
          intro h; have hv := congrArg Fin.val h
          have hd := hdst_disj r
          dsimp only [hornerEmbed, hpAcc, offHorner, offRecY] at hv hd
          rw [dite_eq_right (by omega)] at hv
          dsimp only at hv
          have h1 : T * n + r.val < (T + 1) * n := by
            calc T * n + r.val < T * n + n := Nat.add_lt_add_left (lt_of_lt_of_le r.isLt hb) _
              _ = (T + 1) * n := by ring
          omega)
  hL ++ hCopy ++ hL.reverse

private lemma copyHornerToReg_length_le {n e_q T : ℕ} (hn : 0 < n) (hb : e_q + 2 ≤ n)
    (c : Fin T → GaloisField 2 n) (dstOff : ℕ) (hdst_bound hdst_disj) :
    (copyHornerToReg hn hb c dstOff hdst_bound hdst_disj).length ≤
      2 * T * (4 * n * n + n) + (e_q + 2) := by
  dsimp only [copyHornerToReg]
  simp only [List.length_append, List.length_reverse, List.length_map, List.length_finRange]
  have h1 := hornerPolyGates_length_le hn c
  nlinarith

private lemma copyHornerToReg_readsWrites {n e_q T : ℕ} (hn : 0 < n) (hb : e_q + 2 ≤ n)
    (c : Fin T → GaloisField 2 n) (dstOff : ℕ) (hdst_bound hdst_disj)
    (hdst_lt : dstOff + (e_q + 2) ≤ offPhase n e_q T) :
    ∀ g ∈ copyHornerToReg hn hb c dstOff hdst_bound hdst_disj,
      g.readsWrites (fun i => i.val < offPhase n e_q T) := by
  have hE : ∀ i : Fin (hornerPolyQubits n T), (hornerEmbed n e_q T i).val < offPhase n e_q T := by
    intro i; dsimp only [hornerEmbed]
    split_ifs
    · dsimp [offPhase, offDiff, offAnd]; omega
    · have := i.isLt; dsimp [hornerPolyQubits, offHorner, offPhase, offDiff, offAnd] at this ⊢; omega
  intro g hg
  dsimp only [copyHornerToReg] at hg
  simp only [List.mem_append, List.mem_reverse, List.mem_map] at hg
  rcases hg with ((⟨g₀, hg₀, rfl⟩ | ⟨r, _, rfl⟩) | ⟨g₀, hg₀, rfl⟩)
  · exact liftRealGate_readsWrites _ _ hE (hornerPolyGates_classical hn c g₀ hg₀)
  · exact ⟨hE _, by dsimp; omega⟩
  · exact liftRealGate_readsWrites _ _ hE (hornerPolyGates_classical hn c g₀ hg₀)

/-- Exact correctness of `copyHornerToReg`: writes `galoisToBits hn (polyEval c (qubitVecToGF x))`
    on `dstOff .. dstOff + e_q + 1`, restores `hornerWork` cleanly to `false`, and preserves ALL
    other qubits! -/
private lemma copyHornerToReg_correct {n e_q T : ℕ} (hn : 0 < n) (hb : e_q + 2 ≤ n)
    (c : Fin T → GaloisField 2 n) (dstOff : ℕ) (hdst_bound hdst_disj)
    (x : QubitVec n) (s : Fin (pcQubits n e_q T) → Bool)
    (hdata : ∀ r : Fin n, s ⟨r.val, by dsimp [pcQubits, phaseWorkAncillas]; omega⟩ = qubitEquivBool (x r))
    (hwork0 : ∀ i : Fin (pcQubits n e_q T), offHorner n e_q ≤ i.val → i.val < offRecY n e_q T → s i = false)
    (hdst0 : ∀ r : Fin (e_q + 2), s ⟨dstOff + r.val, by omega⟩ = false) :
    let s' := evalClassicalList (copyHornerToReg hn hb c dstOff hdst_bound hdst_disj) s
    (∀ r : Fin (e_q + 2), s' ⟨dstOff + r.val, by omega⟩ =
      galoisToBits hn (polyEval c (qubitVecToGF n hn x)) ⟨r.val, lt_of_lt_of_le r.isLt hb⟩) ∧
    (∀ i : Fin (pcQubits n e_q T), (i.val < dstOff ∨ dstOff + (e_q + 2) ≤ i.val) → s' i = s i) := by
  let R_h : Fin (pcQubits n e_q T) → Prop := fun i =>
    i.val < n ∨ (offHorner n e_q ≤ i.val ∧ i.val < offRecY n e_q T)
  have hE_R : ∀ i : Fin (hornerPolyQubits n T), R_h (hornerEmbed n e_q T i) := by
    intro i; dsimp only [hornerEmbed, R_h]
    split_ifs with hi
    · left; exact hi
    · right; have := i.isLt; dsimp [hornerPolyQubits, offHorner, offRecY] at this ⊢; omega
  let hL := (hornerPolyGates hn c).map (liftRealGate (hornerEmbed n e_q T) (hornerEmbed_injective n e_q T))
  let hCopy : List (RealGate (pcQubits n e_q T)) :=
    (List.finRange (e_q + 2)).map fun r =>
      RealGate.gateCNOT
        (hornerEmbed n e_q T (hpAcc n T ⟨T, Nat.lt_succ_self T⟩ ⟨r.val, lt_of_lt_of_le r.isLt hb⟩))
        ⟨dstOff + r.val, by omega⟩
        (by
          intro h; have hv := congrArg Fin.val h; have hd := hdst_disj r
          dsimp only [hornerEmbed, hpAcc, offHorner, offRecY] at hv hd
          rw [dite_eq_right (by omega)] at hv
          dsimp only at hv
          have h1 : T * n + r.val < (T + 1) * n := by
            calc T * n + r.val < T * n + n := Nat.add_lt_add_left (lt_of_lt_of_le r.isLt hb) _
              _ = (T + 1) * n := by ring
          omega)
  have hL_rw : ∀ g ∈ hL, g.readsWrites R_h := by
    intro g hg; simp only [hL, List.mem_map] at hg
    rcases hg with ⟨g₀, hg₀, rfl⟩
    exact liftRealGate_readsWrites _ _ hE_R (hornerPolyGates_classical hn c g₀ hg₀)
  have hCopy_out : ∀ g ∈ hCopy, g.targetOutside R_h := by
    intro g hg; simp only [hCopy, List.mem_map] at hg
    rcases hg with ⟨r, _, rfl⟩
    have hd := hdst_disj r; dsimp only [RealGate.targetOutside, R_h]; omega
  have hconj := evalClassicalList_disjoint_conjugate hL hCopy hL_rw hCopy_out s
  -- Compute `evalClassicalList hL s` on `hpAcc T`:
  have hsL_acc : ∀ r : Fin n,
      evalClassicalList hL s (hornerEmbed n e_q T (hpAcc n T ⟨T, Nat.lt_succ_self T⟩ r)) =
        galoisToBits hn (polyEval c (qubitVecToGF n hn x)) r := by
    intro r
    rw [evalClassicalList_lift_mem]
    refine hornerPolyGates_correct hn c (qubitVecToGF n hn x) (s ∘ hornerEmbed n e_q T) ?_ ?_ ?_ r
    · intro r'
      dsimp only [Function.comp_def, hornerEmbed, hpData]
      rw [dite_eq_left r'.isLt, hdata r', galoisToBits_qubitVecToGF]
    · intro j r'
      dsimp only [Function.comp_def, hornerEmbed, hpAcc]
      rw [dite_eq_right (by omega)]
      refine hwork0 _ (by dsimp [offHorner]; omega) ?_
      have h1 : j.val * n + r'.val < (T + 1) * n := by
        calc j.val * n + r'.val < j.val * n + n := Nat.add_lt_add_left r'.isLt _
          _ = (j.val + 1) * n := by ring
          _ ≤ (T + 1) * n := Nat.mul_le_mul_right n j.isLt
      dsimp [offHorner, offRecY]; omega
    · intro t
      dsimp only [Function.comp_def, hornerEmbed, hpConv]
      rw [dite_eq_right (by omega)]
      refine hwork0 _ (by dsimp [offHorner]; omega) (by dsimp [offHorner, offRecY]; omega)
  -- Evaluate `hCopy` on `evalClassicalList hL s`:
  set s₁ := evalClassicalList hL s
  have hcopy_eval : ∀ (rs : List (Fin (e_q + 2))), rs.Nodup →
      ∀ (u : Fin (pcQubits n e_q T) → Bool),
        (∀ r : Fin (e_q + 2),
          u (hornerEmbed n e_q T (hpAcc n T ⟨T, Nat.lt_succ_self T⟩ ⟨r.val, lt_of_lt_of_le r.isLt hb⟩)) =
            galoisToBits hn (polyEval c (qubitVecToGF n hn x)) ⟨r.val, lt_of_lt_of_le r.isLt hb⟩) →
        ∀ i : Fin (pcQubits n e_q T),
          evalClassicalList (rs.map fun r => RealGate.gateCNOT
            (hornerEmbed n e_q T (hpAcc n T ⟨T, Nat.lt_succ_self T⟩ ⟨r.val, lt_of_lt_of_le r.isLt hb⟩))
            ⟨dstOff + r.val, by omega⟩
            (by
              intro h; have hv := congrArg Fin.val h; have hd := hdst_disj r
              dsimp only [hornerEmbed, hpAcc, offHorner, offRecY] at hv hd
              rw [dite_eq_right (by omega)] at hv
              dsimp only at hv
              have h1 : T * n + r.val < (T + 1) * n := by
                calc T * n + r.val < T * n + n := Nat.add_lt_add_left (lt_of_lt_of_le r.isLt hb) _
                  _ = (T + 1) * n := by ring
              omega)) u i =
          if h : ∃ r ∈ rs, i = ⟨dstOff + r.val, by omega⟩ then
            xor (u i) (galoisToBits hn (polyEval c (qubitVecToGF n hn x))
              ⟨(Classical.choose h).val, lt_of_lt_of_le (Classical.choose h).isLt hb⟩)
          else u i := by
    intro rs
    induction rs with
    | nil => intro _ u _ i; simp [evalClassicalList]
    | cons r₀ rs' ihr =>
        intro hnd u hu i
        rw [List.nodup_cons] at hnd
        simp only [List.map_cons, evalClassicalList]
        let gC : RealGate (pcQubits n e_q T) := RealGate.gateCNOT
          (hornerEmbed n e_q T (hpAcc n T ⟨T, Nat.lt_succ_self T⟩ ⟨r₀.val, lt_of_lt_of_le r₀.isLt hb⟩))
          ⟨dstOff + r₀.val, by omega⟩
          (by
            intro h; have hv := congrArg Fin.val h; have hd := hdst_disj r₀
            dsimp only [hornerEmbed, hpAcc, offHorner, offRecY] at hv hd
            rw [dite_eq_right (by omega)] at hv
            dsimp only at hv
            have h1 : T * n + r₀.val < (T + 1) * n := by
              calc T * n + r₀.val < T * n + n := Nat.add_lt_add_left (lt_of_lt_of_le r₀.isLt hb) _
                _ = (T + 1) * n := by ring
            omega)
        have hu' : ∀ r : Fin (e_q + 2),
            gC.classicalAct u (hornerEmbed n e_q T (hpAcc n T ⟨T, Nat.lt_succ_self T⟩ ⟨r.val, lt_of_lt_of_le r.isLt hb⟩)) =
              galoisToBits hn (polyEval c (qubitVecToGF n hn x)) ⟨r.val, lt_of_lt_of_le r.isLt hb⟩ := by
          intro r
          have hne : hornerEmbed n e_q T (hpAcc n T ⟨T, Nat.lt_succ_self T⟩ ⟨r.val, lt_of_lt_of_le r.isLt hb⟩) ≠
              ⟨dstOff + r₀.val, by omega⟩ := by
            intro h; have hv := congrArg Fin.val h; have hd := hdst_disj r₀
            dsimp only [hornerEmbed, hpAcc, offHorner, offRecY] at hv hd
            rw [dite_eq_right (by omega)] at hv
            dsimp only at hv
            have h1 : T * n + r.val < (T + 1) * n := by
              calc T * n + r.val < T * n + n := Nat.add_lt_add_left (lt_of_lt_of_le r.isLt hb) _
                _ = (T + 1) * n := by ring
            omega
          simp [gC, RealGate.classicalAct, hne, hu r]
        rw [ihr hnd.2 _ hu' i]
        by_cases hi0 : i = ⟨dstOff + r₀.val, by omega⟩
        · have hnot' : ¬ ∃ r ∈ rs', i = ⟨dstOff + r.val, by omega⟩ := by
            rintro ⟨r, hr, hri⟩
            have hreq : r = r₀ := Fin.ext (by
              have := congrArg Fin.val (hi0.symm.trans hri); dsimp at this; omega)
            exact hnd.1 (hreq ▸ hr)
          have hex : ∃ r ∈ r₀ :: rs', i = ⟨dstOff + r.val, by omega⟩ := ⟨r₀, by simp, hi0⟩
          rw [dite_eq_right hnot', dite_eq_left hex]
          have hch : Classical.choose hex = r₀ := Fin.ext (by
            have := congrArg Fin.val (hi0.symm.trans (Classical.choose_spec hex).2); dsimp at this; omega)
          rw [hch, hi0]
          simp [gC, RealGate.classicalAct, hu r₀]
        · have hiff : (∃ r ∈ r₀ :: rs', i = ⟨dstOff + r.val, by omega⟩) ↔
              (∃ r ∈ rs', i = ⟨dstOff + r.val, by omega⟩) := by
            constructor
            · rintro ⟨r, hr, hri⟩
              rcases List.mem_cons.mp hr with rfl | hr'
              · exact False.elim (hi0 hri)
              · exact ⟨r, hr', hri⟩
            · rintro ⟨r, hr, hri⟩; exact ⟨r, by simp [hr], hri⟩
          by_cases hex' : ∃ r ∈ rs', i = ⟨dstOff + r.val, by omega⟩
          · have hex := hiff.mpr hex'
            rw [dite_eq_left hex', dite_eq_left hex]
            have hch : Classical.choose hex' = Classical.choose hex := Fin.ext (by
              have := congrArg Fin.val ((Classical.choose_spec hex').2.symm.trans (Classical.choose_spec hex).2)
              dsimp at this; omega)
            rw [hch]; simp [gC, RealGate.classicalAct, hi0]
          · rw [dite_eq_right hex', dite_eq_right (mt hiff.mp hex')]
            simp [gC, RealGate.classicalAct, hi0]
  change (∀ r : Fin (e_q + 2), evalClassicalList (hL ++ hCopy ++ hL.reverse) s ⟨dstOff + r.val, by omega⟩ = _) ∧
    (∀ i, _ → evalClassicalList (hL ++ hCopy ++ hL.reverse) s i = s i)
  constructor
  · intro r
    have hnotR : ¬ R_h ⟨dstOff + r.val, by omega⟩ := by
      have hd := hdst_disj r; dsimp only [R_h]; omega
    rw [hconj.2 _ hnotR]
    have hev := hcopy_eval (List.finRange (e_q + 2)) (List.nodup_finRange _) s₁
      (fun r' => hsL_acc _) ⟨dstOff + r.val, by omega⟩
    have hex : ∃ r' ∈ List.finRange (e_q + 2),
        (⟨dstOff + r.val, by omega⟩ : Fin (pcQubits n e_q T)) = ⟨dstOff + r'.val, by omega⟩ :=
      ⟨r, by simp, rfl⟩
    rw [dite_eq_left hex] at hev
    have hch : Classical.choose hex = r := Fin.ext (by
      have := congrArg Fin.val (Classical.choose_spec hex).2; dsimp at this; omega)
    rw [hch] at hev
    have hs₁_dst : s₁ ⟨dstOff + r.val, by omega⟩ = false := by
      dsimp only [s₁]
      rw [evalClassicalList_readsWrites_outside hL hL_rw s _ hnotR, hdst0 r]
    rw [hs₁_dst, Bool.false_xor] at hev
    exact hev
  · intro i hi
    by_cases hRi : R_h i
    · exact hconj.1 i hRi
    · rw [hconj.2 i hRi]
      have hev := hcopy_eval (List.finRange (e_q + 2)) (List.nodup_finRange _) s₁
        (fun r' => hsL_acc _) i
      have hnot : ¬ ∃ r ∈ List.finRange (e_q + 2), i = ⟨dstOff + r.val, by omega⟩ := by
        rintro ⟨r, _, hri⟩; have := congrArg Fin.val hri; dsimp at this; omega
      rw [dite_eq_right hnot] at hev
      rw [hev]
      dsimp only [s₁]
      exact evalClassicalList_readsWrites_outside hL hL_rw s i hRi

/-- Flip the 4 distinct modes `{0, s.i, s.p, s.q}` on the data register using 4 elementary `gateX` gates. -/
private def flip4XGates {n e_q T : ℕ} (s : StarDouble n) : List (RealGate (pcQubits n e_q T)) :=
  [ .gateX ⟨0, by have := s.zero_lt; dsimp [pcQubits, phaseWorkAncillas]; omega⟩,
    .gateX ⟨s.i.val, by have := s.i.isLt; dsimp [pcQubits, phaseWorkAncillas]; omega⟩,
    .gateX ⟨s.p.val, by have := s.p.isLt; dsimp [pcQubits, phaseWorkAncillas]; omega⟩,
    .gateX ⟨s.q.val, by have := s.q.isLt; dsimp [pcQubits, phaseWorkAncillas]; omega⟩ ]

private lemma gateX_act {q : ℕ} (t : Fin q) (f : Fin q → Bool) (i : Fin q) :
    (RealGate.gateX t).classicalAct f i = if i.val = t.val then !(f i) else f i := by
  simp only [RealGate.classicalAct, Function.update_apply]
  by_cases h : i = t
  · subst h; simp
  · have hv : i.val ≠ t.val := fun hv => h (Fin.ext hv)
    simp [h, hv]

private lemma flip4XGates_eval {n e_q T : ℕ} (s : StarDouble n) (st : Fin (pcQubits n e_q T) → Bool)
    (i : Fin (pcQubits n e_q T)) :
    evalClassicalList (flip4XGates (e_q := e_q) (T := T) s) st i =
      if i.val = 0 ∨ i.val = s.i.val ∨ i.val = s.p.val ∨ i.val = s.q.val then !(st i) else st i := by
  have hi0 := s.hi_pos
  have hip : s.i.val < s.p.val := lt_of_lt_of_le s.hi_occ s.hp_virt
  have hpq := s.hpq
  simp only [flip4XGates, evalClassicalList, gateX_act]
  split_ifs <;> first | rfl | omega

/-- Literal list encoding `edgeTgtHit spec rec s x` on `(data, recX, recY)`. -/
private def edgeHitLits {n e_q T : ℕ} (spec : ColoredMatchingSpec n e_q) (s : StarDouble n) :
    List (Fin (pcQubits n e_q T) × Bool) :=
  let baseLits : List (Fin (pcQubits n e_q T) × Bool) :=
    [ (⟨0, by have := s.zero_lt; dsimp [pcQubits, phaseWorkAncillas]; omega⟩, false),
      (⟨s.i.val, by have := s.i.isLt; dsimp [pcQubits, phaseWorkAncillas]; omega⟩, false),
      (⟨s.p.val, by have := s.p.isLt; dsimp [pcQubits, phaseWorkAncillas]; omega⟩, true),
      (⟨s.q.val, by have := s.q.isLt; dsimp [pcQubits, phaseWorkAncillas]; omega⟩, true) ] ++
    ((List.finRange e_q).map fun r =>
      (⟨offRecX n + r.val, by dsimp [pcQubits, phaseWorkAncillas, offRecX]; omega⟩,
       zmod2EquivBool (spec.colorOf s r))) ++
    ((List.finRange e_q).map fun r =>
      (⟨offRecY n e_q T + r.val, by dsimp [pcQubits, phaseWorkAncillas, offRecY]; omega⟩,
       zmod2EquivBool (spec.colorOf s r)))
  if spec.isDouble s then baseLits
  else baseLits ++ [(⟨offRecY n e_q T + e_q, by dsimp [pcQubits, phaseWorkAncillas, offRecY]; omega⟩, true)]

private lemma edgeHitLits_length_bounds {n e_q T : ℕ} (spec : ColoredMatchingSpec n e_q) (s : StarDouble n) :
    4 ≤ (edgeHitLits (T := T) spec s).length ∧ (edgeHitLits (T := T) spec s).length ≤ 2 * e_q + 5 := by
  dsimp only [edgeHitLits]; split_ifs <;> simp <;> omega

private lemma edgeHitLits_disj {n e_q T : ℕ} (spec : ColoredMatchingSpec n e_q) (s : StarDouble n) :
    ∀ p ∈ edgeHitLits (T := T) spec s, p.1.val < offAnd n e_q T := by
  intro p hp
  dsimp only [edgeHitLits] at hp
  have hbase : ∀ p ∈
      ([ (⟨0, by have := s.zero_lt; dsimp [pcQubits, phaseWorkAncillas]; omega⟩, false),
         (⟨s.i.val, by have := s.i.isLt; dsimp [pcQubits, phaseWorkAncillas]; omega⟩, false),
         (⟨s.p.val, by have := s.p.isLt; dsimp [pcQubits, phaseWorkAncillas]; omega⟩, true),
         (⟨s.q.val, by have := s.q.isLt; dsimp [pcQubits, phaseWorkAncillas]; omega⟩, true) ] ++
       ((List.finRange e_q).map fun r =>
         (⟨offRecX n + r.val, by dsimp [pcQubits, phaseWorkAncillas, offRecX]; omega⟩,
          zmod2EquivBool (spec.colorOf s r))) ++
       ((List.finRange e_q).map fun r =>
         (⟨offRecY n e_q T + r.val, by dsimp [pcQubits, phaseWorkAncillas, offRecY]; omega⟩,
          zmod2EquivBool (spec.colorOf s r))) : List (Fin (pcQubits n e_q T) × Bool)),
      p.1.val < offAnd n e_q T := by
    intro q hq
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hq
    rcases hq with (((rfl | rfl | rfl | rfl) | ⟨r, _, rfl⟩) | ⟨r, _, rfl⟩)
    · dsimp [offAnd]; omega
    · have := s.i.isLt; dsimp [offAnd]; omega
    · have := s.p.isLt; dsimp [offAnd]; omega
    · have := s.q.isLt; dsimp [offAnd]; omega
    · have := r.isLt; dsimp [offRecX, offAnd]; omega
    · have := r.isLt; dsimp [offRecY, offAnd]; omega
  split_ifs at hp
  · exact hbase p hp
  · rw [List.mem_append] at hp
    rcases hp with h | h
    · exact hbase p h
    · simp only [List.mem_singleton] at h; subst h
      dsimp [offRecY, offAnd]; omega

private lemma edgeHitLits_and_bound {n e_q T : ℕ} (spec : ColoredMatchingSpec n e_q) (s : StarDouble n) :
    offAnd n e_q T + 0 + (edgeHitLits (T := T) spec s).length ≤ pcQubits n e_q T := by
  have h := (edgeHitLits_length_bounds (T := T) spec s).2
  calc offAnd n e_q T + 0 + (edgeHitLits (T := T) spec s).length
      ≤ offAnd n e_q T + 0 + (2 * e_q + 5) := by omega
    _ ≤ pcQubits n e_q T := by dsimp [pcQubits, phaseWorkAncillas, offAnd]; omega

private lemma edgeHitLits_qHit_lt {n e_q T : ℕ} (spec : ColoredMatchingSpec n e_q) (s : StarDouble n) :
    offAnd n e_q T + ((edgeHitLits (T := T) spec s).length - 1) < pcQubits n e_q T := by
  have h1 := (edgeHitLits_length_bounds (T := T) spec s).1
  have h2 := edgeHitLits_and_bound (T := T) spec s
  omega

/-- Elementary CNOT block computing `diff_s(x) = xor (xor (recX.sign) (recY.sign)) (edgeSignNegBit s x)`
    into `qDiff` (leaving all other qubits untouched). -/
private def edgeDiffCNOTs {n e_q T : ℕ} (s : StarDouble n) : List (RealGate (pcQubits n e_q T)) :=
  [ .gateCNOT ⟨offRecX n + (e_q + 1), by dsimp [pcQubits, phaseWorkAncillas, offRecX]; omega⟩
      (qDiff n e_q T) (by intro h; have := congrArg Fin.val h; dsimp [qDiff, offDiff, offAnd, offRecX] at this; omega),
    .gateCNOT ⟨offRecY n e_q T + (e_q + 1), by dsimp [pcQubits, phaseWorkAncillas, offRecY]; omega⟩
      (qDiff n e_q T) (by intro h; have := congrArg Fin.val h; dsimp [qDiff, offDiff, offAnd, offRecY] at this; omega) ] ++
  ((edgeSignModes s).map fun m =>
    .gateCNOT ⟨m.val, by have := m.isLt; dsimp [pcQubits, phaseWorkAncillas]; omega⟩
      (qDiff n e_q T) (by intro h; have hv := congrArg Fin.val h; have := m.isLt; dsimp [qDiff, offDiff, offAnd] at hv; omega))

/-- Reversible single-edge compute-Toffoli-uncompute circuit: XORs `edgeTgtHit s x && diff_s x`
    into `qPhase`, while restoring EVERY qubit `< offPhase` (`data`, `recX`, `hornerWork`, `recY`,
    `andChain`, `qDiff`) back to its exact initial value! -/
def edgeToggleGates {n e_q T : ℕ} (hn : 0 < n) (hb : e_q + 2 ≤ n)
    (spec : ColoredMatchingSpec n e_q) (c : Fin T → GaloisField 2 n) (s : StarDouble n) :
    List (RealGate (pcQubits n e_q T)) :=
  let lits := edgeHitLits (T := T) spec s
  let copyY := copyHornerToReg hn hb c (offRecY n e_q T)
    (by dsimp [pcQubits, phaseWorkAncillas, offRecY]; omega)
    (fun r => ⟨by dsimp [offRecY]; omega, Or.inr (by dsimp [offRecY]; omega)⟩)
  let andG := andChainFrom (offAnd n e_q T) 0 lits
    (edgeHitLits_and_bound spec s)
    (edgeHitLits_disj spec s)
  let L_edge : List (RealGate (pcQubits n e_q T)) :=
    flip4XGates s ++ copyY ++ flip4XGates s ++ andG ++ edgeDiffCNOTs s
  let qHit : Fin (pcQubits n e_q T) :=
    ⟨offAnd n e_q T + (lits.length - 1), edgeHitLits_qHit_lt spec s⟩
  let gTof : RealGate (pcQubits n e_q T) :=
    .gateToffoli qHit (qDiff n e_q T) (qPhase n e_q T)
      (by intro h; have hv := congrArg Fin.val h; have := (edgeHitLits_length_bounds (T := T) spec s).2; dsimp [qHit, qPhase, offPhase, offDiff, offAnd, lits] at hv ⊢; omega)
      (by intro h; have := congrArg Fin.val h; dsimp [qDiff, qPhase, offPhase, offDiff] at this; omega)
  L_edge ++ [gTof] ++ L_edge.reverse

private lemma edgeToggleGates_length_le {n e_q T : ℕ} (hn : 0 < n) (hb : e_q + 2 ≤ n)
    (spec : ColoredMatchingSpec n e_q) (c : Fin T → GaloisField 2 n) (s : StarDouble n) :
    (edgeToggleGates hn hb spec c s).length ≤
      16 * T * n * n + 4 * T * n + 16 * n + 51 := by
  dsimp only [edgeToggleGates]
  simp only [List.length_append, List.length_reverse, flip4XGates,
    edgeDiffCNOTs, List.length_cons, List.length_nil, List.length_map]
  have hc := copyHornerToReg_length_le hn hb c (offRecY n e_q T)
    (by dsimp [pcQubits, phaseWorkAncillas, offRecY]; omega)
    (fun r => ⟨by dsimp [offRecY]; omega, Or.inr (by dsimp [offRecY]; omega)⟩)
  have ha := andChainFrom_length_le (offAnd n e_q T) 0 (edgeHitLits (T := T) spec s)
    (edgeHitLits_and_bound spec s)
    (edgeHitLits_disj spec s)
  have hl := (edgeHitLits_length_bounds (T := T) spec s).2
  have hm : (edgeSignModes s).length ≤ n := by
    dsimp only [edgeSignModes]; exact (List.length_filter_le _ _).trans (by simp)
  nlinarith

private lemma edgeToggleGates_classical {n e_q T : ℕ} (hn : 0 < n) (hb : e_q + 2 ≤ n)
    (spec : ColoredMatchingSpec n e_q) (c : Fin T → GaloisField 2 n) (s : StarDouble n) :
    ∀ g ∈ edgeToggleGates hn hb spec c s, g.isClassical := by
  have hL_rw : ∀ g ∈ (flip4XGates (e_q := e_q) (T := T) s ++
      copyHornerToReg hn hb c (offRecY n e_q T)
        (by dsimp [pcQubits, phaseWorkAncillas, offRecY]; omega)
        (fun r => ⟨by dsimp [offRecY]; omega, Or.inr (by dsimp [offRecY]; omega)⟩) ++
      flip4XGates s ++
      andChainFrom (offAnd n e_q T) 0 (edgeHitLits (T := T) spec s)
        (edgeHitLits_and_bound spec s)
        (edgeHitLits_disj spec s) ++
      edgeDiffCNOTs s), g.readsWrites (fun i => i.val < offPhase n e_q T) := by
    intro g hg
    simp only [List.mem_append] at hg
    rcases hg with ((((hg | hg) | hg) | hg) | hg)
    · simp only [flip4XGates, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl <;>
        (dsimp only [RealGate.readsWrites, offPhase, offDiff, offAnd]; have := s.i.isLt; have := s.p.isLt; have := s.q.isLt; omega)
    · exact copyHornerToReg_readsWrites hn hb c (offRecY n e_q T) _ _ (by dsimp [offRecY, offPhase, offDiff, offAnd]; omega) g hg
    · simp only [flip4XGates, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl <;>
        (dsimp only [RealGate.readsWrites, offPhase, offDiff, offAnd]; have := s.i.isLt; have := s.p.isLt; have := s.q.isLt; omega)
    · have h1 := andChainFrom_readsWrites (offAnd n e_q T) 0 (edgeHitLits (T := T) spec s) _ _ g hg
      have hl := (edgeHitLits_length_bounds (T := T) spec s).2
      cases g with
      | gateH _ => exact False.elim h1
      | gateZ _ => exact False.elim h1
      | gateX _ => dsimp [RealGate.readsWrites, offPhase, offDiff] at h1 ⊢; omega
      | gateCNOT _ _ _ => dsimp [RealGate.readsWrites, offPhase, offDiff] at h1 ⊢; omega
      | gateToffoli _ _ _ _ _ => dsimp [RealGate.readsWrites, offPhase, offDiff] at h1 ⊢; omega
    · simp only [edgeDiffCNOTs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hg
      rcases hg with (rfl | rfl) | ⟨m, _, rfl⟩
      · exact ⟨by dsimp [offRecX, offPhase, offDiff, offAnd]; omega, by dsimp [qDiff, offPhase, offDiff]; omega⟩
      · exact ⟨by dsimp [offRecY, offPhase, offDiff, offAnd]; omega, by dsimp [qDiff, offPhase, offDiff]; omega⟩
      · exact ⟨by have := m.isLt; dsimp [offPhase, offDiff, offAnd]; omega, by dsimp [qDiff, offPhase, offDiff]; omega⟩
  intro g hg
  dsimp only [edgeToggleGates] at hg
  rw [List.mem_append, List.mem_append, List.mem_singleton, List.mem_reverse] at hg
  rcases hg with (hg | rfl) | hg
  · exact RealGate.readsWrites_isClassical (hL_rw g hg)
  · trivial
  · exact RealGate.readsWrites_isClassical (hL_rw g hg)

/-- Helper: bit `r` of `galoisToBits hn (polyEval c (qubitVecToGF n hn x))` matches `polyMatchRecQ`. -/
private lemma galoisToBits_polyEval_eq_matchRec {n e_q T : ℕ} (hn : 0 < n) (hb : e_q + 2 ≤ n)
    (c : Fin T → GaloisField 2 n) (x : QubitVec n) :
    (∀ r : Fin e_q,
      galoisToBits hn (polyEval c (qubitVecToGF n hn x)) ⟨r.val, by omega⟩ =
        zmod2EquivBool ((polyMatchRecQ hn hb c x).color r)) ∧
    galoisToBits hn (polyEval c (qubitVecToGF n hn x)) ⟨e_q, by omega⟩ = (polyMatchRecQ hn hb c x).bit ∧
    galoisToBits hn (polyEval c (qubitVecToGF n hn x)) ⟨e_q + 1, by omega⟩ = (polyMatchRecQ hn hb c x).sign := by
  have hz : ∀ z : ZMod 2, zmod2EquivBool z = decide (z = 1) := by decide
  refine ⟨fun r => ?_, ?_, ?_⟩
  · rw [galoisToBits_apply]; rfl
  · rw [galoisToBits_apply, hz]; rfl
  · rw [galoisToBits_apply, hz]; rfl

/-- Exact correctness of `edgeToggleGates`: restores all qubits `< offPhase` and XORs
    `edgeTgtHit spec recQ s x && xor (xor (recQ x).sign (recQ (flip4 s x)).sign) (edgeSignNegBit s x)`
    into `qPhase`! -/
private lemma edgeToggleGates_correct {n e_q T : ℕ} (hn : 0 < n) (hb : e_q + 2 ≤ n)
    (spec : ColoredMatchingSpec n e_q) (c : Fin T → GaloisField 2 n) (s : StarDouble n)
    (x : QubitVec n) (st : Fin (pcQubits n e_q T) → Bool)
    (hdata : ∀ r : Fin n, st ⟨r.val, by dsimp [pcQubits, phaseWorkAncillas]; omega⟩ = qubitEquivBool (x r))
    (hrecX : ∀ r : Fin (e_q + 2), st ⟨offRecX n + r.val, by dsimp [pcQubits, phaseWorkAncillas, offRecX]; omega⟩ =
      galoisToBits hn (polyEval c (qubitVecToGF n hn x)) ⟨r.val, lt_of_lt_of_le r.isLt hb⟩)
    (hzero : ∀ i : Fin (pcQubits n e_q T), offHorner n e_q ≤ i.val → i.val < offPhase n e_q T → st i = false) :
    let st' := evalClassicalList (edgeToggleGates hn hb spec c s) st
    (∀ i : Fin (pcQubits n e_q T), i.val < offPhase n e_q T → st' i = st i) ∧
    st' (qPhase n e_q T) = xor (st (qPhase n e_q T))
      (edgeTgtHit spec (polyMatchRecQ hn hb c) s x &&
        xor (xor (polyMatchRecQ hn hb c x).sign (polyMatchRecQ hn hb c (flip4 s x)).sign) (edgeSignNegBit s x)) := by
  let lits := edgeHitLits (T := T) spec s
  have hlen : 4 ≤ lits.length ∧ lits.length ≤ 2 * e_q + 5 := edgeHitLits_length_bounds (T := T) spec s
  let copyY := copyHornerToReg hn hb c (offRecY n e_q T)
    (by dsimp [pcQubits, phaseWorkAncillas, offRecY]; omega)
    (fun r => ⟨by dsimp [offRecY]; omega, Or.inr (by dsimp [offRecY]; omega)⟩)
  let andG := andChainFrom (offAnd n e_q T) 0 lits
    (edgeHitLits_and_bound spec s)
    (edgeHitLits_disj spec s)
  let L_edge : List (RealGate (pcQubits n e_q T)) :=
    flip4XGates s ++ copyY ++ flip4XGates s ++ andG ++ edgeDiffCNOTs s
  let qHit : Fin (pcQubits n e_q T) :=
    ⟨offAnd n e_q T + (lits.length - 1), edgeHitLits_qHit_lt spec s⟩
  let gTof : RealGate (pcQubits n e_q T) :=
    .gateToffoli qHit (qDiff n e_q T) (qPhase n e_q T)
      (by intro h; have hv := congrArg Fin.val h; have := (edgeHitLits_length_bounds (T := T) spec s).2; dsimp [qHit, qPhase, offPhase, offDiff, offAnd, lits] at hv ⊢; omega)
      (by intro h; have := congrArg Fin.val h; dsimp [qDiff, qPhase, offPhase, offDiff] at this; omega)
  have hL_rw : ∀ g ∈ L_edge, g.readsWrites (fun i => i.val < offPhase n e_q T) := by
    intro g hg
    simp only [L_edge, List.mem_append] at hg
    rcases hg with ((((hg | hg) | hg) | hg) | hg)
    · simp only [flip4XGates, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl <;>
        (dsimp only [RealGate.readsWrites, offPhase, offDiff, offAnd]; have := s.i.isLt; have := s.p.isLt; have := s.q.isLt; omega)
    · exact copyHornerToReg_readsWrites hn hb c (offRecY n e_q T) _ _ (by dsimp [offRecY, offPhase, offDiff, offAnd]; omega) g hg
    · simp only [flip4XGates, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl <;>
        (dsimp only [RealGate.readsWrites, offPhase, offDiff, offAnd]; have := s.i.isLt; have := s.p.isLt; have := s.q.isLt; omega)
    · have h1 := andChainFrom_readsWrites (offAnd n e_q T) 0 lits _ _ g hg
      have hl : lits.length ≤ 2 * e_q + 5 := hlen.2
      cases g with
      | gateH _ => exact False.elim h1
      | gateZ _ => exact False.elim h1
      | gateX _ => dsimp [RealGate.readsWrites, offPhase, offDiff] at h1 ⊢; omega
      | gateCNOT _ _ _ => dsimp [RealGate.readsWrites, offPhase, offDiff] at h1 ⊢; omega
      | gateToffoli _ _ _ _ _ => dsimp [RealGate.readsWrites, offPhase, offDiff] at h1 ⊢; omega
    · simp only [edgeDiffCNOTs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hg
      rcases hg with (rfl | rfl) | ⟨m, _, rfl⟩
      · exact ⟨by dsimp [offRecX, offPhase, offDiff, offAnd]; omega, by dsimp [qDiff, offPhase, offDiff]; omega⟩
      · exact ⟨by dsimp [offRecY, offPhase, offDiff, offAnd]; omega, by dsimp [qDiff, offPhase, offDiff]; omega⟩
      · exact ⟨by have := m.isLt; dsimp [offPhase, offDiff, offAnd]; omega, by dsimp [qDiff, offPhase, offDiff]; omega⟩
  have hM_out : ∀ g ∈ [gTof], g.targetOutside (fun i => i.val < offPhase n e_q T) := by
    intro g hg; simp only [List.mem_singleton] at hg; subst hg
    dsimp [gTof, RealGate.targetOutside, qPhase]; omega
  have hconj := evalClassicalList_disjoint_conjugate L_edge [gTof] hL_rw hM_out st
  -- Trace `evalClassicalList L_edge st` step by step!
  set st1 := evalClassicalList (flip4XGates s) st
  set st2 := evalClassicalList copyY st1
  set st3 := evalClassicalList (flip4XGates s) st2
  set st4 := evalClassicalList andG st3
  set st5 := evalClassicalList (edgeDiffCNOTs s) st4
  have hL_eq : evalClassicalList L_edge st = st5 := by
    dsimp only [L_edge, st1, st2, st3, st4, st5]
    rw [evalClassicalList_append, evalClassicalList_append, evalClassicalList_append, evalClassicalList_append]
  -- (1) `st1` has `flip4 s x` on `data`, unchanged elsewhere:
  have hst1_data : ∀ r : Fin n, st1 ⟨r.val, by dsimp [pcQubits, phaseWorkAncillas]; omega⟩ =
      qubitEquivBool (flip4 s x r) := by
    intro r
    rw [show st1 _ = _ from flip4XGates_eval s st _]
    unfold flip4
    have hiff : (r.val = 0 ∨ r.val = s.i.val ∨ r.val = s.p.val ∨ r.val = s.q.val) ↔
        (r.val = 0 ∨ r = s.i ∨ r = s.p ∨ r = s.q) := by
      simp only [Fin.ext_iff]
    by_cases hc : r.val = 0 ∨ r.val = s.i.val ∨ r.val = s.p.val ∨ r.val = s.q.val
    · rw [ite_eq_left hc, ite_eq_left (hiff.mp hc), hdata r, qubitEquivBool_add_one]
    · rw [ite_eq_right hc, ite_eq_right (mt hiff.mpr hc), hdata r]
  have hst1_ge : ∀ i : Fin (pcQubits n e_q T), n ≤ i.val → st1 i = st i := by
    intro i hi
    rw [show st1 i = _ from flip4XGates_eval s st i]
    have hnot : ¬ (i.val = 0 ∨ i.val = s.i.val ∨ i.val = s.p.val ∨ i.val = s.q.val) := by
      have := s.i.isLt; have := s.p.isLt; have := s.q.isLt; omega
    rw [ite_eq_right hnot]
  -- (2) `st2` writes `polyEval c (flip4 s x)` into `recY`, preserves everything outside `recY`:
  have hcopyY := copyHornerToReg_correct hn hb c (offRecY n e_q T)
    (by dsimp [pcQubits, phaseWorkAncillas, offRecY]; omega)
    (fun r => ⟨by dsimp [offRecY]; omega, Or.inr (by dsimp [offRecY]; omega)⟩)
    (flip4 s x) st1 hst1_data
    (fun i h1 h2 => by rw [hst1_ge i (by dsimp [offHorner] at h1; omega)]; exact hzero i h1 (by dsimp [offRecY, offPhase, offDiff, offAnd] at h2 ⊢; omega))
    (fun r => by rw [hst1_ge _ (by dsimp [offRecY]; omega)]; exact hzero _ (by dsimp [offHorner, offRecY]; omega) (by dsimp [offRecY, offPhase, offDiff, offAnd]; omega))
  have hcopyY1 : ∀ r : Fin (e_q + 2), st2 ⟨offRecY n e_q T + r.val, by dsimp [pcQubits, phaseWorkAncillas, offRecY]; omega⟩ =
      galoisToBits hn (polyEval c (qubitVecToGF n hn (flip4 s x))) ⟨r.val, lt_of_lt_of_le r.isLt hb⟩ := hcopyY.1
  have hcopyY2 : ∀ i : Fin (pcQubits n e_q T), (i.val < offRecY n e_q T ∨ offRecY n e_q T + (e_q + 2) ≤ i.val) → st2 i = st1 i := hcopyY.2
  -- (3) `st3` restores `data` back to `x`, keeps `recX`, `recY`, and `andChain = 0`, `qDiff = 0`:
  have hst3_data : ∀ r : Fin n, st3 ⟨r.val, by dsimp [pcQubits, phaseWorkAncillas]; omega⟩ = qubitEquivBool (x r) := by
    intro r
    rw [show st3 _ = _ from flip4XGates_eval s st2 _]
    have h21 : st2 ⟨r.val, by dsimp [pcQubits, phaseWorkAncillas]; omega⟩ = st1 ⟨r.val, by dsimp [pcQubits, phaseWorkAncillas]; omega⟩ :=
      hcopyY2 _ (Or.inl (by dsimp [offRecY]; omega))
    rw [h21, show st1 _ = _ from flip4XGates_eval s st _]
    split_ifs <;> simp [hdata r]
  have hst3_ge : ∀ i : Fin (pcQubits n e_q T), n ≤ i.val → st3 i = st2 i := by
    intro i hi
    rw [show st3 i = _ from flip4XGates_eval s st2 i]
    have hnot : ¬ (i.val = 0 ∨ i.val = s.i.val ∨ i.val = s.p.val ∨ i.val = s.q.val) := by
      have := s.i.isLt; have := s.p.isLt; have := s.q.isLt; omega
    rw [ite_eq_right hnot]
  have hst3_recX : ∀ r : Fin (e_q + 2), st3 ⟨offRecX n + r.val, by dsimp [pcQubits, phaseWorkAncillas, offRecX]; omega⟩ =
      galoisToBits hn (polyEval c (qubitVecToGF n hn x)) ⟨r.val, lt_of_lt_of_le r.isLt hb⟩ := by
    intro r
    rw [hst3_ge _ (by dsimp [offRecX]; omega),
      hcopyY2 _ (Or.inl (by have := r.isLt; dsimp [offRecX, offRecY]; omega)),
      hst1_ge _ (by dsimp [offRecX]; omega), hrecX r]
  have hst3_recY : ∀ r : Fin (e_q + 2), st3 ⟨offRecY n e_q T + r.val, by dsimp [pcQubits, phaseWorkAncillas, offRecY]; omega⟩ =
      galoisToBits hn (polyEval c (qubitVecToGF n hn (flip4 s x))) ⟨r.val, lt_of_lt_of_le r.isLt hb⟩ := by
    intro r
    rw [hst3_ge _ (by dsimp [offRecY]; omega)]; exact hcopyY1 r
  have hst3_and0 : ∀ j : ℕ, (hj : j < lits.length) →
      st3 ⟨offAnd n e_q T + j, by
        have hbound : offAnd n e_q T + 0 + lits.length ≤ pcQubits n e_q T := edgeHitLits_and_bound (T := T) spec s
        omega⟩ = false := by
    intro j hj
    rw [hst3_ge _ (by dsimp [offAnd]; omega), hcopyY2 _ (Or.inr (by dsimp [offRecY, offAnd]; omega)),
      hst1_ge _ (by dsimp [offAnd]; omega),
      hzero _ (by dsimp [offHorner, offAnd]; omega) (by have := hlen.2; dsimp [offAnd, offPhase, offDiff]; omega)]
  have hst3_diff0 : st3 (qDiff n e_q T) = false := by
    rw [hst3_ge _ (by dsimp [qDiff, offDiff, offAnd]; omega),
      hcopyY2 _ (Or.inr (by dsimp [qDiff, offDiff, offAnd, offRecY]; omega)),
      hst1_ge _ (by dsimp [qDiff, offDiff, offAnd]; omega),
      hzero _ (by dsimp [qDiff, offDiff, offAnd, offHorner]; omega) (by dsimp [qDiff, offPhase, offDiff]; omega)]
  -- (4) `st4` computes `qHit = edgeTgtHit spec recQ s x`, leaves `< offAnd` and `qDiff` unchanged:
  have hne_lits : lits ≠ [] := by intro h; rw [h] at hlen; simp at hlen
  have hand := andChainFrom_correct_zero (offAnd n e_q T) lits hne_lits
    (edgeHitLits_and_bound spec s)
    (edgeHitLits_disj spec s) st3 hst3_and0
  have hst4_diff0 : st4 (qDiff n e_q T) = false := by
    have hnot : ¬ (qDiff n e_q T).val < offAnd n e_q T + 0 + lits.length := by
      have := hlen.2; dsimp [qDiff, offDiff]; omega
    dsimp only [st4]
    rw [evalClassicalList_readsWrites_outside andG (andChainFrom_readsWrites _ _ _ _ _) st3 _ hnot, hst3_diff0]
  have hlits_eq : lits.all (fun p => decide (st3 p.1 = p.2)) =
      edgeTgtHit spec (polyMatchRecQ hn hb c) s x := by
    have hrx := galoisToBits_polyEval_eq_matchRec hn hb c x
    have hry := galoisToBits_polyEval_eq_matchRec hn hb c (flip4 s x)
    have hcolX : (((List.finRange e_q).map fun r =>
        (⟨offRecX n + r.val, by dsimp [pcQubits, phaseWorkAncillas, offRecX]; omega⟩,
         zmod2EquivBool (spec.colorOf s r))).all fun p => decide (st3 p.1 = p.2)) =
        decide ((polyMatchRecQ hn hb c x).color = spec.colorOf s) := by
      rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_eq]
      simp only [List.mem_map, List.mem_finRange, true_and, decide_eq_true_eq, forall_exists_index]
      constructor
      · intro h; funext r
        have hr := h _ r rfl
        have heq := hst3_recX ⟨r.val, by omega⟩
        rw [hrx.1 r] at heq
        exact zmod2EquivBool.injective (heq.symm.trans hr)
      · intro h _ r rfl
        have heq := hst3_recX ⟨r.val, by omega⟩
        rw [hrx.1 r, h] at heq; exact heq
    have hcolY : (((List.finRange e_q).map fun r =>
        (⟨offRecY n e_q T + r.val, by dsimp [pcQubits, phaseWorkAncillas, offRecY]; omega⟩,
         zmod2EquivBool (spec.colorOf s r))).all fun p => decide (st3 p.1 = p.2)) =
        decide ((polyMatchRecQ hn hb c (flip4 s x)).color = spec.colorOf s) := by
      rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_eq]
      simp only [List.mem_map, List.mem_finRange, true_and, decide_eq_true_eq, forall_exists_index]
      constructor
      · intro h; funext r
        have hr := h _ r rfl
        have heq := hst3_recY ⟨r.val, by omega⟩
        rw [hry.1 r] at heq
        exact zmod2EquivBool.injective (heq.symm.trans hr)
      · intro h _ r rfl
        have heq := hst3_recY ⟨r.val, by omega⟩
        rw [hry.1 r, h] at heq; exact heq
    have htgt_eq : (decide (st3 ⟨0, by have := s.zero_lt; dsimp [pcQubits, phaseWorkAncillas]; omega⟩ = false) &&
        decide (st3 ⟨s.i.val, by have := s.i.isLt; dsimp [pcQubits, phaseWorkAncillas]; omega⟩ = false) &&
        decide (st3 ⟨s.p.val, by have := s.p.isLt; dsimp [pcQubits, phaseWorkAncillas]; omega⟩ = true) &&
        decide (st3 ⟨s.q.val, by have := s.q.isLt; dsimp [pcQubits, phaseWorkAncillas]; omega⟩ = true)) =
        decide (isEdgeTgt s x) := by
      rw [hst3_data ⟨0, s.zero_lt⟩, hst3_data s.i, hst3_data s.p, hst3_data s.q]
      unfold isEdgeTgt
      have h0 : ∀ q : Qubit, decide (qubitEquivBool q = false) = decide (q = 0) := by decide
      have h1 : ∀ q : Qubit, decide (qubitEquivBool q = true) = decide (q = 1) := by decide
      rw [h0, h0, h1, h1]
      rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]
    dsimp only [lits, edgeHitLits, edgeTgtHit]
    cases hdbl : spec.isDouble s
    · simp only [Bool.false_eq_true, ↓reduceIte, List.all_append, List.all_cons, List.all_nil,
        Bool.and_true, Bool.false_or, hcolX, hcolY]
      have hbitY : st3 ⟨offRecY n e_q T + e_q, by dsimp [pcQubits, phaseWorkAncillas, offRecY]; omega⟩ =
          (polyMatchRecQ hn hb c (flip4 s x)).bit := by
        simpa [hry.2.1] using hst3_recY ⟨e_q, by omega⟩
      rw [hbitY]
      simp only [← Bool.and_assoc] at htgt_eq ⊢
      rw [htgt_eq]; cases (polyMatchRecQ hn hb c (flip4 s x)).bit <;> simp
    · simp only [↓reduceIte, List.all_append, List.all_cons, List.all_nil,
        Bool.and_true, Bool.true_or, hcolX, hcolY]
      simp only [← Bool.and_assoc] at htgt_eq ⊢
      rw [htgt_eq]
  -- (5) `st5` keeps `qHit` unchanged and computes `qDiff`:
  have hst5_hit : st5 qHit = edgeTgtHit spec (polyMatchRecQ hn hb c) s x := by
    have hpres := evalClassicalList_targetOutside_preserve (edgeDiffCNOTs s)
      (R := fun i => i ≠ qDiff n e_q T) (fun g hg => by
        simp only [edgeDiffCNOTs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hg
        rcases hg with (rfl | rfl) | ⟨m, _, rfl⟩ <;> simp [RealGate.targetOutside])
      st4 qHit (by intro h; have hv := congrArg Fin.val h; have := hlen.2; dsimp [qHit, qDiff, offDiff] at hv; omega)
    dsimp only [st5]; rw [hpres]; exact hand.1.trans hlits_eq
  have hst5_diff : st5 (qDiff n e_q T) =
      xor (xor (polyMatchRecQ hn hb c x).sign (polyMatchRecQ hn hb c (flip4 s x)).sign) (edgeSignNegBit s x) := by
    have hrx := (galoisToBits_polyEval_eq_matchRec hn hb c x).2.2
    have hry := (galoisToBits_polyEval_eq_matchRec hn hb c (flip4 s x)).2.2
    have hst4_lt : ∀ i : Fin (pcQubits n e_q T), i.val < offAnd n e_q T → st4 i = st3 i := hand.2
    have hfold_modes : ∀ (ms : List (Fin n)) (u : Fin (pcQubits n e_q T) → Bool),
        (∀ m : Fin n, u ⟨m.val, by have := m.isLt; dsimp [pcQubits, phaseWorkAncillas]; omega⟩ = qubitEquivBool (x m)) →
        evalClassicalList (ms.map fun m => RealGate.gateCNOT
          ⟨m.val, by have := m.isLt; dsimp [pcQubits, phaseWorkAncillas]; omega⟩
          (qDiff n e_q T) (by intro h; have hv := congrArg Fin.val h; have := m.isLt; dsimp [qDiff, offDiff, offAnd] at hv; omega))
          u (qDiff n e_q T) =
        ms.foldl (fun acc m => xor acc (qubitEquivBool (x m))) (u (qDiff n e_q T)) := by
      intro ms
      induction ms with
      | nil => intro u _; rfl
      | cons m ms' ihm =>
          intro u hu
          simp only [List.map_cons, evalClassicalList, List.foldl_cons]
          have hu' : ∀ m' : Fin n,
              (RealGate.gateCNOT
                ⟨m.val, by have := m.isLt; dsimp [pcQubits, phaseWorkAncillas]; omega⟩
                (qDiff n e_q T)
                (by intro h; have hv := congrArg Fin.val h; have := m.isLt; dsimp [qDiff, offDiff, offAnd] at hv; omega)).classicalAct u
              ⟨m'.val, by have := m'.isLt; dsimp [pcQubits, phaseWorkAncillas]; omega⟩ = qubitEquivBool (x m') := by
            intro m'
            have hne : (⟨m'.val, by have := m'.isLt; dsimp [pcQubits, phaseWorkAncillas]; omega⟩ : Fin (pcQubits n e_q T)) ≠
                qDiff n e_q T := by intro h; have hv := congrArg Fin.val h; have := m'.isLt; dsimp [qDiff, offDiff, offAnd] at hv; omega
            simp [RealGate.classicalAct, hne, hu m']
          rw [ihm _ hu']
          simp [RealGate.classicalAct, hu m]
    dsimp only [st5, edgeDiffCNOTs]
    rw [evalClassicalList_append]
    simp only [evalClassicalList]
    have hneX : (⟨offRecX n + (e_q + 1), by dsimp [pcQubits, phaseWorkAncillas, offRecX]; omega⟩ : Fin (pcQubits n e_q T)) ≠ qDiff n e_q T := by
      intro h; have := congrArg Fin.val h; dsimp [qDiff, offDiff, offAnd, offRecX] at this; omega
    have hneY : (⟨offRecY n e_q T + (e_q + 1), by dsimp [pcQubits, phaseWorkAncillas, offRecY]; omega⟩ : Fin (pcQubits n e_q T)) ≠ qDiff n e_q T := by
      intro h; have := congrArg Fin.val h; dsimp [qDiff, offDiff, offAnd, offRecY] at this; omega
    have hu_data : ∀ m : Fin n,
        ((RealGate.gateCNOT ⟨offRecY n e_q T + (e_q + 1), _⟩ (qDiff n e_q T) hneY).classicalAct
          ((RealGate.gateCNOT ⟨offRecX n + (e_q + 1), _⟩ (qDiff n e_q T) hneX).classicalAct st4))
          ⟨m.val, by have := m.isLt; dsimp [pcQubits, phaseWorkAncillas]; omega⟩ = qubitEquivBool (x m) := by
      intro m
      have hneM : (⟨m.val, by have := m.isLt; dsimp [pcQubits, phaseWorkAncillas]; omega⟩ : Fin (pcQubits n e_q T)) ≠ qDiff n e_q T := by
        intro h; have hv := congrArg Fin.val h; have := m.isLt; dsimp [qDiff, offDiff, offAnd] at hv; omega
      simp only [RealGate.classicalAct, Function.update_of_ne hneM]
      rw [hst4_lt _ (by have := m.isLt; dsimp [offAnd]; omega), hst3_data m]
    rw [hfold_modes (edgeSignModes s) _ hu_data]
    simp only [RealGate.classicalAct, Function.update_self, Function.update_of_ne hneY, hst4_diff0, Bool.false_xor]
    rw [hst4_lt _ (by dsimp [offRecX, offAnd]; omega), hst4_lt _ (by dsimp [offRecY, offAnd]; omega),
      hst3_recX ⟨e_q + 1, by omega⟩, hst3_recY ⟨e_q + 1, by omega⟩, hrx, hry, foldl_xor_init]
    rfl
  -- Combine via `hconj`!
  change (∀ i, i.val < offPhase n e_q T → evalClassicalList (L_edge ++ [gTof] ++ L_edge.reverse) st i = st i) ∧
    evalClassicalList (L_edge ++ [gTof] ++ L_edge.reverse) st (qPhase n e_q T) = _
  refine ⟨hconj.1, ?_⟩
  rw [hconj.2 (qPhase n e_q T) (by dsimp [qPhase]; omega), hL_eq]
  simp only [evalClassicalList, gTof, RealGate.classicalAct, Function.update_self, hst5_hit, hst5_diff]
  have hst5_ph : st5 (qPhase n e_q T) = st (qPhase n e_q T) := by
    rw [← hL_eq]
    exact evalClassicalList_readsWrites_outside L_edge hL_rw st (qPhase n e_q T) (by dsimp [qPhase]; omega)
  rw [hst5_ph]

/-- Forward classical reversible circuit computing `phaseFlipBit spec (polyMatchRecQ hn hb c) x`
    into `qPhase`, using ONLY elementary `{X, CNOT, Toffoli}` gates! -/
def matchedPhaseComputeGates {n e_q T : ℕ} (hn : 0 < n) (hb : e_q + 2 ≤ n)
    (spec : ColoredMatchingSpec n e_q) (c : Fin T → GaloisField 2 n) :
    List (RealGate (pcQubits n e_q T)) :=
  let copyX := copyHornerToReg hn hb c (offRecX n)
    (by dsimp [pcQubits, phaseWorkAncillas, offRecX]; omega)
    (fun r => ⟨by dsimp [offRecX]; omega, Or.inl (by dsimp [offRecX, offHorner]; omega)⟩)
  let initPhase : List (RealGate (pcQubits n e_q T)) :=
    [ .gateCNOT ⟨offRecX n + (e_q + 1), by dsimp [pcQubits, phaseWorkAncillas, offRecX]; omega⟩
        (qPhase n e_q T) (by intro h; have := congrArg Fin.val h; dsimp [qPhase, offPhase, offDiff, offAnd, offRecX] at this; omega),
      .gateX (qPhase n e_q T) ]
  copyX ++ initPhase ++ spec.active.toList.flatMap (edgeToggleGates hn hb spec c)

lemma matchedPhaseComputeGates_classical {n e_q T : ℕ} (hn : 0 < n) (hb : e_q + 2 ≤ n)
    (spec : ColoredMatchingSpec n e_q) (c : Fin T → GaloisField 2 n) :
    ∀ g ∈ matchedPhaseComputeGates hn hb spec c, g.isClassical := by
  intro g hg
  dsimp only [matchedPhaseComputeGates] at hg
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at hg
  rcases hg with (hg | (rfl | rfl)) | ⟨s, _, hg⟩
  · exact RealGate.readsWrites_isClassical (copyHornerToReg_readsWrites hn hb c (offRecX n) _ _
      (by dsimp [offRecX, offPhase, offDiff, offAnd]; omega) g hg)
  · trivial
  · trivial
  · exact edgeToggleGates_classical hn hb spec c s g hg

/-- **Complete Elementary 1/2/3-Qubit Real Phase Circuit (`WUP.LowerBounds.RealGate`):**
    `L ++ [gateZ qPhase] ++ L.reverse` using ONLY `{X, Z, CNOT, Toffoli}` gates and
    `phaseWorkAncillas n e_q T` clean ancillas (all uncomputed cleanly back to `|0⟩`)! -/
def matchedPhaseCircuit {n e_q T : ℕ} (hn : 0 < n) (hb : e_q + 2 ≤ n)
    (spec : ColoredMatchingSpec n e_q) (c : Fin T → GaloisField 2 n) :
    List (RealGate (n + phaseWorkAncillas n e_q T)) :=
  let L := matchedPhaseComputeGates hn hb spec c
  L ++ [.gateZ (qPhase n e_q T)] ++ L.reverse

lemma phaseWorkAncillas_le {n e_q T : ℕ} (_hn : 1 ≤ n) (hb : e_q + 2 ≤ n) :
    phaseWorkAncillas n e_q T ≤ (T + 14) * n := by
  dsimp only [phaseWorkAncillas]
  have h1 : 2 * n - 1 ≤ 2 * n := Nat.sub_le _ _
  have h2 : e_q ≤ n := by omega
  nlinarith

lemma matchedPhaseCircuit_length_le {n e_q T : ℕ} (hn : 1 ≤ n) (hT : 1 ≤ T) (hb : e_q + 2 ≤ n)
    (spec : ColoredMatchingSpec n e_q) (c : Fin T → GaloisField 2 n) :
    (matchedPhaseCircuit (by omega : 0 < n) hb spec c).length ≤
      180 * (spec.active.card + 1) * T * n ^ 2 := by
  dsimp only [matchedPhaseCircuit, matchedPhaseComputeGates]
  simp only [List.length_append, List.length_reverse, List.length_cons,
    List.length_nil, List.length_flatMap]
  have hc := copyHornerToReg_length_le (by omega : 0 < n) hb c (offRecX n)
    (by dsimp [pcQubits, phaseWorkAncillas, offRecX]; omega)
    (fun r => ⟨by dsimp [offRecX]; omega, Or.inl (by dsimp [offRecX, offHorner]; omega)⟩)
  have hterm : ∀ x ∈ spec.active.toList.map (fun s => (edgeToggleGates (by omega : 0 < n) hb spec c s).length),
      x ≤ 16 * T * n * n + 4 * T * n + 16 * n + 51 := by
    intro x hx; rcases List.mem_map.mp hx with ⟨s, _, rfl⟩
    exact edgeToggleGates_length_le (by omega) hb spec c s
  have hflat := list_sum_le_length_mul _ (16 * T * n * n + 4 * T * n + 16 * n + 51) hterm
  rw [List.length_map, Finset.length_toList] at hflat
  have hTn : T * n ≤ T * n ^ 2 := by rw [sq, ← mul_assoc]; exact Nat.le_mul_of_pos_right _ hn
  have hn2 : n ≤ T * n ^ 2 := by
    calc n ≤ n * n := Nat.le_mul_of_pos_right n hn
      _ = n ^ 2 := (sq n).symm
      _ ≤ T * n ^ 2 := Nat.le_mul_of_pos_left _ hT
  have h1Tn2 : 1 ≤ T * n ^ 2 := by nlinarith
  have hblock : 16 * T * n * n + 4 * T * n + 16 * n + 51 ≤ 87 * (T * n ^ 2) := by
    have hsq : T * n * n = T * n ^ 2 := by rw [sq, mul_assoc]
    nlinarith
  have hflat2 : ((spec.active.toList.map fun s => (edgeToggleGates (by omega : 0 < n) hb spec c s).length).sum) ≤
      spec.active.card * (87 * (T * n ^ 2)) := hflat.trans (Nat.mul_le_mul_left _ hblock)
  have hc2 : 2 * T * (4 * n * n + n) + (e_q + 2) + 2 ≤ 87 * (T * n ^ 2) := by
    have hsq : T * n * n = T * n ^ 2 := by rw [sq, mul_assoc]
    nlinarith
  have h1c : 1 ≤ (spec.active.card + 1) * (T * n ^ 2) := by nlinarith
  nlinarith

/-- **Exact Unitary Correctness of Elementary `matchedPhaseCircuit` (`app_pool_lower.tex` L325–335):**
    Applying `WUP.LowerBounds.evalRealCircuit (matchedPhaseCircuit hn hb spec c)` to any half-filled
    basis state `|x, 0^{a_work}⟩` multiplies it by the **EXACT** real sign `matchedPhase spec rec x ∈ {±1}`
    while cleanly uncomputing all `phaseWorkAncillas n e_q T` ancillas back to `|0⟩`! -/
theorem evalRealCircuit_matchedPhaseCircuit {n e_q T : ℕ} (hn : 0 < n) (hb : e_q + 2 ≤ n)
    (spec : ColoredMatchingSpec n e_q) (c : Fin T → GaloisField 2 n)
    (x : HalfFilled n) (s' : Fin (n + phaseWorkAncillas n e_q T) → Bool) :
    WUP.LowerBounds.evalRealCircuit (matchedPhaseCircuit hn hb spec c) s'
        (embedQubitClean (phaseWorkAncillas n e_q T) x.1) =
      if s' = embedQubitClean (phaseWorkAncillas n e_q T) x.1 then
        (matchedPhase spec (polyMatchRec hn hb c) x : ℂ)
      else 0 := by
  dsimp only [matchedPhaseCircuit]
  rw [WUP.LowerBounds.evalRealCircuit_phase_uncompute _ (matchedPhaseComputeGates_classical hn hb spec c)]
  rw [Matrix.diagonal_apply]
  have hbit : evalClassicalList (matchedPhaseComputeGates hn hb spec c)
      (embedQubitClean (phaseWorkAncillas n e_q T) x.1) (qPhase n e_q T) =
      phaseFlipBit spec (polyMatchRecQ hn hb c) x.1 := by
    set st0 := embedQubitClean (phaseWorkAncillas n e_q T) x.1
    dsimp only [matchedPhaseComputeGates]
    rw [evalClassicalList_append, evalClassicalList_append]
    set st1 := evalClassicalList (copyHornerToReg hn hb c (offRecX n) _ _) st0
    set st2 := evalClassicalList ([RealGate.gateCNOT ⟨offRecX n + (e_q + 1), _⟩ (qPhase n e_q T) _,
      RealGate.gateX (qPhase n e_q T)]) st1
    have hst0_data : ∀ r : Fin n, st0 ⟨r.val, by dsimp [pcQubits, phaseWorkAncillas]; omega⟩ = qubitEquivBool (x.1 r) := by
      intro r; simp [st0, embedQubitClean, r.isLt]
    have hst0_anc : ∀ i : Fin (pcQubits n e_q T), n ≤ i.val → st0 i = false := by
      intro i hi; dsimp only [st0, embedQubitClean]; rw [dite_eq_right (by omega)]
    have hcopyX := copyHornerToReg_correct hn hb c (offRecX n)
      (by dsimp [pcQubits, phaseWorkAncillas, offRecX]; omega)
      (fun r => ⟨by dsimp [offRecX]; omega, Or.inl (by dsimp [offRecX, offHorner]; omega)⟩)
      x.1 st0 hst0_data
      (fun i h1 _ => hst0_anc i (by dsimp [offHorner] at h1; omega))
      (fun r => hst0_anc _ (by dsimp [offRecX]; omega))
    have hcopyX1 : ∀ r : Fin (e_q + 2), st1 ⟨offRecX n + r.val, by dsimp [pcQubits, phaseWorkAncillas, offRecX]; omega⟩ =
        galoisToBits hn (polyEval c (qubitVecToGF n hn x.1)) ⟨r.val, lt_of_lt_of_le r.isLt hb⟩ := hcopyX.1
    have hcopyX2 : ∀ i : Fin (pcQubits n e_q T), (i.val < offRecX n ∨ offRecX n + (e_q + 2) ≤ i.val) → st1 i = st0 i := hcopyX.2
    have hst2_lt : ∀ i : Fin (pcQubits n e_q T), i.val < offPhase n e_q T → st2 i = st1 i := by
      intro i hi
      have hne : i ≠ qPhase n e_q T := by intro h; have := congrArg Fin.val h; dsimp [qPhase] at this; omega
      simp [st2, evalClassicalList, RealGate.classicalAct, hne]
    have hst2_ph : st2 (qPhase n e_q T) = !(polyMatchRecQ hn hb c x.1).sign := by
      simp only [st2, evalClassicalList, RealGate.classicalAct, Function.update_self]
      have hst1_ph : st1 (qPhase n e_q T) = false := by
        rw [hcopyX2 _ (Or.inr (by dsimp [qPhase, offPhase, offDiff, offAnd, offRecX]; omega)),
          hst0_anc _ (by dsimp [qPhase, offPhase, offDiff, offAnd]; omega)]
      rw [hst1_ph, Bool.false_xor, hcopyX1 ⟨e_q + 1, by omega⟩,
        (galoisToBits_polyEval_eq_matchRec hn hb c x.1).2.2]
    -- Induct over `edges : List (StarDouble n)`!
    have hloop : ∀ (edges : List (StarDouble n)) (st : Fin (pcQubits n e_q T) → Bool),
        (∀ r : Fin n, st ⟨r.val, by dsimp [pcQubits, phaseWorkAncillas]; omega⟩ = qubitEquivBool (x.1 r)) →
        (∀ r : Fin (e_q + 2), st ⟨offRecX n + r.val, by dsimp [pcQubits, phaseWorkAncillas, offRecX]; omega⟩ =
          galoisToBits hn (polyEval c (qubitVecToGF n hn x.1)) ⟨r.val, lt_of_lt_of_le r.isLt hb⟩) →
        (∀ i : Fin (pcQubits n e_q T), offHorner n e_q ≤ i.val → i.val < offPhase n e_q T → st i = false) →
        evalClassicalList (edges.flatMap (edgeToggleGates hn hb spec c)) st (qPhase n e_q T) =
          edges.foldl (fun acc s =>
            xor acc (edgeTgtHit spec (polyMatchRecQ hn hb c) s x.1 &&
              xor (xor (polyMatchRecQ hn hb c x.1).sign (polyMatchRecQ hn hb c (flip4 s x.1)).sign)
                (edgeSignNegBit s x.1)))
            (st (qPhase n e_q T)) := by
      intro edges
      induction edges with
      | nil => intro st _ _ _; rfl
      | cons s rest ihe =>
          intro st hd hr hz
          simp only [List.flatMap_cons, List.foldl_cons]
          rw [evalClassicalList_append]
          have hstep := edgeToggleGates_correct hn hb spec c s x.1 st hd hr hz
          rw [ihe _
            (fun r => by rw [hstep.1 _ (by dsimp [offPhase, offDiff, offAnd]; omega)]; exact hd r)
            (fun r => by rw [hstep.1 _ (by dsimp [offRecX, offPhase, offDiff, offAnd]; omega)]; exact hr r)
            (fun i h1 h2 => by rw [hstep.1 i h2]; exact hz i h1 h2),
            hstep.2]
    rw [hloop spec.active.toList st2
      (fun r => by rw [hst2_lt _ (by dsimp [offPhase, offDiff, offAnd]; omega),
        hcopyX2 _ (Or.inl (by dsimp [offRecX]; omega)), hst0_data r])
      (fun r => by rw [hst2_lt _ (by dsimp [offRecX, offPhase, offDiff, offAnd]; omega)]; exact hcopyX1 r)
      (fun i h1 h2 => by rw [hst2_lt i h2,
        hcopyX2 i (Or.inr (by dsimp [offRecX, offHorner] at h1 ⊢; omega)),
        hst0_anc i (by dsimp [offHorner] at h1; omega)]),
      hst2_ph]
    rfl
  by_cases hs : s' = embedQubitClean (phaseWorkAncillas n e_q T) x.1
  · subst hs; simp only [↓reduceIte]
    rw [hbit, ← matchedPhase_eq_phaseFlipBit hn hb spec c x]
    split_ifs <;> simp
  · rw [ite_eq_right hs, ite_eq_right hs]

end ElementaryPhaseCompiler

/-! ## Section 5.5: Master Theorem `pool_short_prep_circuits` (Appendix K.6) -/

section ShortPrepCircuitsMain

/-- Explicit family of half-filled real pure states with **uniform** half-filled occupation
    probabilities `‖ψ_x‖^2 = 1 / C(n, n/2)`, prepared by:
    1. An explicit real-rotation Dicke circuit `dickeCirc : List (DickeGate n)` cleanly uncomputing
       the `⌈log_2(n + 1)⌉`-qubit particle counter to `|0⟩`, AND
    2. An explicit elementary 1/2/3-qubit reversible phase circuit
       `phaseCirc : List (WUP.LowerBounds.RealGate (n + a_work))` (`{H, X, Z, CNOT, Toffoli}`,
       unit gate cost `phaseCirc.length`, `a_work ≤ G_max` clean ancillas, total gate budget
       `totalDickeCost dickeCirc + phaseCirc.length ≤ G_max`) implementing the exact diagonal sign
       `√D · ψ_x ∈ {±1}` on `|x, 0^{a_work}⟩` while cleanly uncomputing all `a_work` ancillas back
       to `|0^{a_work}⟩` (`app_pool_lower.tex` L270–335, Table 3 caption). -/
def ShortCircuitUniformHF (n G_max : ℕ) : Set (Ket (HalfFilled n)) :=
  {ψ : Ket (HalfFilled n) |
    IsRealKet ψ ∧
    (∀ x : HalfFilled n, ‖ψ.vec x‖ ^ 2 = (Fintype.card (HalfFilled n) : ℝ)⁻¹) ∧
    ∃ (dickeCirc : List (DickeGate n)) (a_work : ℕ)
      (phaseCirc : List (WUP.LowerBounds.RealGate (n + a_work))),
      a_work ≤ G_max ∧
      totalDickeCost dickeCirc + phaseCirc.length ≤ G_max ∧
      evalDickeCircuit dickeCirc *ᵥ basisZeroState n =
        (fun ⟨x, r⟩ =>
          if occCount x = n / 2 ∧ r = 0 then
            (((Real.sqrt (Fintype.card (HalfFilled n) : ℝ))⁻¹ : ℝ) : ℂ)
          else 0) ∧
      ∀ x : HalfFilled n, ∀ s' : Fin (n + a_work) → Bool,
        WUP.LowerBounds.evalRealCircuit phaseCirc s' (embedQubitClean a_work x.1) =
          if s' = embedQubitClean a_work x.1 then
            ((Real.sqrt (Fintype.card (HalfFilled n) : ℝ) : ℝ) : ℂ) * ψ.vec x
          else 0}

private lemma short_prep_cost_le {n K d m₀ act : ℕ} {C_poly L δ : ℝ}
    (hn64 : 64 ≤ n) (hCK : C_poly ≤ (K : ℝ)) (hd_n : d ≤ n) (hact : act ≤ d)
    (hL : 192 ≤ L) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 3)
    (hL_poly : L ≤ (n : ℝ) ^ C_poly) (hδ_poly : δ⁻¹ ≤ (n : ℝ) ^ C_poly)
    (hm₀_le : (m₀ : ℝ) ≤ 25 * (n : ℝ) ^ 2 * L ^ 2 * (1 + Real.log ((n : ℝ) / δ)) + 2) :
    (2 * max m₀ 2 * (d + 1) + 14) * n ≤ 100000 * n ^ (3 * K + 8) ∧
    (n + 1) * (n * (n / 2 + 1) + 1) + 180 * (act + 1) * (2 * max m₀ 2 * (d + 1)) * n ^ 2 ≤
      100000 * n ^ (3 * K + 8) := by
  have hn_pos : 0 < n := by omega
  have hnR_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hnR1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hL_le : L ≤ (n : ℝ) ^ K :=
    hL_poly.trans (by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hnR1 hCK)
  have hδi_le : δ⁻¹ ≤ (n : ℝ) ^ K :=
    hδ_poly.trans (by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hnR1 hCK)
  have hlog_le : 1 + Real.log ((n : ℝ) / δ) ≤ 2 * (n : ℝ) ^ (K + 1) := by
    have h1 : Real.log ((n : ℝ) / δ) ≤ (n : ℝ) / δ := by
      have := Real.log_le_sub_one_of_pos (div_pos hnR_pos hδ0); linarith
    have h2 : (n : ℝ) / δ ≤ (n : ℝ) ^ (K + 1) := by
      rw [div_eq_mul_inv, pow_succ']; exact mul_le_mul_of_nonneg_left hδi_le hnR_pos.le
    have h3 : (1 : ℝ) ≤ (n : ℝ) ^ (K + 1) := one_le_pow₀ hnR1
    linarith
  have hM_le : 25 * (n : ℝ) ^ 2 * L ^ 2 * (1 + Real.log ((n : ℝ) / δ)) + 2 ≤ 52 * (n : ℝ) ^ (3 * K + 3) := by
    have hL2 : L ^ 2 ≤ (n : ℝ) ^ (2 * K) := by
      calc L ^ 2 ≤ ((n : ℝ) ^ K) ^ 2 := pow_le_pow_left₀ (by linarith) hL_le 2
        _ = (n : ℝ) ^ (2 * K) := by rw [← pow_mul]; ring_nf
    have h1 : 25 * (n : ℝ) ^ 2 * L ^ 2 * (1 + Real.log ((n : ℝ) / δ)) ≤ 50 * (n : ℝ) ^ (3 * K + 3) := by
      have hnn : 0 ≤ 1 + Real.log ((n : ℝ) / δ) := by
        have : 1 ≤ (n : ℝ) / δ := by rw [one_le_div hδ0]; linarith
        linarith [Real.log_nonneg this]
      calc _ ≤ 25 * (n : ℝ) ^ 2 * (n : ℝ) ^ (2 * K) * (2 * (n : ℝ) ^ (K + 1)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hL2 (by positivity)) hlog_le hnn (by positivity)
        _ = 50 * (n : ℝ) ^ (3 * K + 3) := by
            rw [show (n : ℝ) ^ (3 * K + 3) = (n : ℝ) ^ 2 * (n : ℝ) ^ (2 * K) * (n : ℝ) ^ (K + 1) by
              rw [← pow_add, ← pow_add]; congr 1; omega]; ring
    have h2 : (2 : ℝ) ≤ 2 * (n : ℝ) ^ (3 * K + 3) := by
      have : (1 : ℝ) ≤ (n : ℝ) ^ (3 * K + 3) := one_le_pow₀ hnR1; linarith
    linarith
  have hmax_le : (max m₀ 2 : ℕ) ≤ 52 * n ^ (3 * K + 3) := by
    have hR : ((max m₀ 2 : ℕ) : ℝ) ≤ ((52 * n ^ (3 * K + 3) : ℕ) : ℝ) := by
      push_cast [Nat.cast_max]
      apply max_le (hm₀_le.trans hM_le)
      have : (1 : ℝ) ≤ (n : ℝ) ^ (3 * K + 3) := one_le_pow₀ hnR1; linarith
    exact_mod_cast hR
  have hT_le : 2 * max m₀ 2 * (d + 1) ≤ 208 * n ^ (3 * K + 4) := by
    have hd1 : d + 1 ≤ 2 * n := by omega
    calc 2 * max m₀ 2 * (d + 1) ≤ 2 * (52 * n ^ (3 * K + 3)) * (2 * n) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 2 hmax_le) hd1
      _ = 208 * (n ^ (3 * K + 3) * n) := by ring
      _ = 208 * n ^ (3 * K + 4) := by rw [← pow_succ]
  have hdicke : (n + 1) * (n * (n / 2 + 1) + 1) ≤ 10 * n ^ 3 := by
    have h1 : n + 1 ≤ 2 * n := by omega
    have hdiv : n / 2 + 1 ≤ n := by omega
    have h2 : n * (n / 2 + 1) + 1 ≤ 2 * n ^ 2 := by
      calc n * (n / 2 + 1) + 1 ≤ n * n + n * n := Nat.add_le_add (Nat.mul_le_mul_left n hdiv) (by nlinarith)
        _ = 2 * n ^ 2 := by ring
    calc (n + 1) * (n * (n / 2 + 1) + 1) ≤ (2 * n) * (2 * n ^ 2) := Nat.mul_le_mul h1 h2
      _ = 4 * n ^ 3 := by ring
      _ ≤ 10 * n ^ 3 := by omega
  have hphase : (act + 1) * (2 * max m₀ 2 * (d + 1)) * n ^ 2 ≤ 416 * n ^ (3 * K + 7) := by
    have hs1 : act + 1 ≤ 2 * n := by omega
    calc (act + 1) * (2 * max m₀ 2 * (d + 1)) * n ^ 2
        ≤ (2 * n) * (208 * n ^ (3 * K + 4)) * n ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul hs1 hT_le)
      _ = 416 * (n ^ (3 * K + 4) * n * n ^ 2) := by ring
      _ = 416 * n ^ (3 * K + 7) := by
          rw [show n ^ (3 * K + 7) = n ^ (3 * K + 4) * n * n ^ 2 by rw [← pow_succ, ← pow_add]]
  have hn1_le : n ≤ n ^ (3 * K + 8) := by
    calc n = n ^ 1 := (pow_one n).symm
      _ ≤ n ^ (3 * K + 8) := Nat.pow_le_pow_right hn_pos (by omega)
  have hn3_le : n ^ 3 ≤ n ^ (3 * K + 8) := Nat.pow_le_pow_right hn_pos (by omega)
  have hn5_le : n ^ (3 * K + 5) ≤ n ^ (3 * K + 8) := Nat.pow_le_pow_right hn_pos (by omega)
  have hn7_le : n ^ (3 * K + 7) ≤ n ^ (3 * K + 8) := Nat.pow_le_pow_right hn_pos (by omega)
  have hanc : (2 * max m₀ 2 * (d + 1) + 14) * n ≤ 208 * n ^ (3 * K + 5) + 14 * n := by
    have hmul : (2 * max m₀ 2 * (d + 1)) * n ≤ 208 * n ^ (3 * K + 5) := by
      calc (2 * max m₀ 2 * (d + 1)) * n ≤ (208 * n ^ (3 * K + 4)) * n := Nat.mul_le_mul_right n hT_le
        _ = 208 * (n ^ (3 * K + 4) * n) := by ring
        _ = 208 * n ^ (3 * K + 5) := by rw [← pow_succ]
    nlinarith
  have h180 : 180 * (act + 1) * (2 * max m₀ 2 * (d + 1)) * n ^ 2 ≤ 180 * (416 * n ^ (3 * K + 7)) := by
    have heq : 180 * (act + 1) * (2 * max m₀ 2 * (d + 1)) * n ^ 2 =
        180 * ((act + 1) * (2 * max m₀ 2 * (d + 1)) * n ^ 2) := by ring
    rw [heq]; exact Nat.mul_le_mul_left 180 hphase
  constructor <;> omega

private lemma short_prep_transfer {n K d m₀ e_q : ℕ} {C_poly lamH ε δ : ℝ}
    (hn64 : 64 ≤ n) (hCK : C_poly ≤ (K : ℝ)) (hd_n : d ≤ n) (hd_q : d ≤ 2 ^ e_q)
    (he_q : e_q + 2 ≤ n) (hlam : 0 < lamH) (hε : 0 < ε) (hL : 192 ≤ lamH / ε)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 3)
    (hL_poly : lamH / ε ≤ (n : ℝ) ^ C_poly) (hδ_poly : δ⁻¹ ≤ (n : ℝ) ^ C_poly)
    (hm₀_le : (m₀ : ℝ) ≤ 25 * (n : ℝ) ^ 2 * (lamH / ε) ^ 2 * (1 + Real.log ((n : ℝ) / δ)) + 2)
    (hcap3 : (25 * (n : ℝ) ^ 2 * (lamH / ε) ^ 2 * (1 + Real.log ((n : ℝ) / δ)) + 2) ^ 2 *
        (5 + (n : ℝ) ^ 2) / (Fintype.card (HalfFilled n) : ℝ) ≤ δ / 64)
    (hcap4 : 16 * ((n : ℝ) ^ 4 + (n : ℝ) ^ 2) * (lamH / ε) ^ 2 *
        ((64 + 16 * (n : ℝ) ^ 2) / (Fintype.card (HalfFilled n) : ℝ)) ≤ δ / 64) :
    PoolEnsembleTransfer n d m₀ lamH ε δ (1 / (2 * ((2 : ℝ) ^ e_q) ^ 2))
      (ShortCircuitUniformHF n (100000 * n ^ (3 * K + 8))) := by
  intro w hadm
  set L : ℝ := lamH / ε
  have hn_pos : 0 < n := by omega
  have hW_lt : ∑ s : StarDouble n, |w s| < 1 := by linarith only [hadm.2.2]
  obtain ⟨spec, hspec_card, hspec_w⟩ := exists_coloredMatchingSpec (e_q := e_q) hd_q w hadm.1 hadm.2.1
  set M_cap : ℝ := 25 * (n : ℝ) ^ 2 * L ^ 2 * (1 + Real.log ((n : ℝ) / δ)) + 2
  set D : ℝ := (Fintype.card (HalfFilled n) : ℝ)
  have hD_pos : 0 < D := Nat.cast_pos.mpr (card_halfFilled_pos n)
  set T : ℕ := 2 * max m₀ 2 * (d + 1)
  have hT1 : 1 ≤ T := by
    have : 2 ≤ max m₀ 2 := le_max_right m₀ 2
    dsimp only [T]; nlinarith
  have hTm : 2 * m₀ * (spec.active.card + 1) ≤ T :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 2 (le_max_left m₀ 2)) (Nat.add_le_add_right hspec_card 1)
  have hT2 : 4 * (spec.active.card + 1) ≤ T := by
    have h1 : 4 ≤ 2 * max m₀ 2 := by have := le_max_right m₀ 2; omega
    exact Nat.mul_le_mul h1 (Nat.add_le_add_right hspec_card 1)
  have hcosts := short_prep_cost_le hn64 hCK hd_n hspec_card hL hδ0 hδ1 hL_poly hδ_poly hm₀_le
  have hanc_bound : phaseWorkAncillas n e_q T ≤ 100000 * n ^ (3 * K + 8) :=
    (phaseWorkAncillas_le (by omega) he_q).trans hcosts.1
  have hgate_bound : ∀ c : Fin T → GaloisField 2 n,
      totalDickeCost (dickePrepCircuit n) + (matchedPhaseCircuit hn_pos he_q spec c).length ≤
        100000 * n ^ (3 * K + 8) := fun c =>
    (Nat.add_le_add (dickePrepCircuit_cost_le n)
      (matchedPhaseCircuit_length_le (by omega) hT1 he_q spec c)).trans hcosts.2
  have hW_spec38 : ∑ s : StarDouble n, |spec.weight s| ≤ 3 / 8 := by rw [hspec_w]; exact hadm.2.2
  have hW_spec_lt : ∑ s : StarDouble n, |spec.weight s| < 1 := by rw [hspec_w]; exact hW_lt
  refine ⟨Fin T → GaloisField 2 n, inferInstance, ProbDistribution.uniform,
    fun c => matchedPhaseKet spec (polyMatchRec hn_pos he_q c), ?_, ?_, ?_⟩
  · intro c
    refine ⟨matchedPhaseKet_isReal spec _, matchedPhaseKet_uniform_prob spec _,
      dickePrepCircuit n, phaseWorkAncillas n e_q T, matchedPhaseCircuit hn_pos he_q spec c,
      hanc_bound, hgate_bound c, ?_, ?_⟩
    · simpa only [card_halfFilled] using evalDickeCircuit_dickePrep n
    · intro x s'
      rw [evalRealCircuit_matchedPhaseCircuit hn_pos he_q spec c x s']
      split_ifs
      · dsimp only [matchedPhaseKet]
        rw [← Complex.ofReal_mul]
        congr 1
        have hsqrt_ne : Real.sqrt D ≠ 0 := (Real.sqrt_pos.mpr hD_pos).ne'
        field_simp [hsqrt_ne]
      · rfl
  · let ρ := perturbState n w hW_lt (card_halfFilled_pos n)
    have hρ_eq : ρ = perturbState n spec.weight hW_spec_lt (card_halfFilled_pos n) := by
      apply MState.ext; ext x y; simp [ρ, perturbState, hspec_w]
    have hper_g : ∀ g : PoolGate n,
        probEvent (ProbDistribution.uniform (α := Fin T → GaloisField 2 n)) (fun c =>
          ε < |poolDeriv n lamH g (MState.pure (embedHalfFilledKet (matchedPhaseKet spec (polyMatchRec hn_pos he_q c)))) -
            poolDeriv n lamH g (embedHalfFilledState ρ)|) ≤
        16 * L ^ 2 * ((64 + 16 * (n : ℝ) ^ 2) / D) := by
      intro g
      let A_raw : HermitianMat (HalfFilled n) ℂ := sectorRestrictHerm n (poolGradOp n lamH g)
      let A : HermitianMat (HalfFilled n) ℂ := (2 * lamH)⁻¹ • A_raw
      have hA_norm : ‖A.mat‖ ≤ 1 := by
        have hraw := (poolGradOp_norm_le hn_pos lamH g).2
        rw [abs_of_pos hlam] at hraw
        change ‖((2 * lamH)⁻¹ : ℝ) • A_raw.mat‖ ≤ 1
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by positivity))]
        have := mul_le_mul_of_nonneg_left hraw (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 2 * lamH))
        rwa [inv_mul_cancel₀ (by positivity : (2 * lamH : ℝ) ≠ 0)] at this
      have hvarA := matchedPhase_exp_val_var_le hn_pos he_q spec hT2 hW_spec38 A hA_norm
      have hexp_diff : ∀ c : Fin T → GaloisField 2 n,
          poolDeriv n lamH g (MState.pure (embedHalfFilledKet (matchedPhaseKet spec (polyMatchRec hn_pos he_q c)))) -
            poolDeriv n lamH g (embedHalfFilledState ρ) =
          (2 * lamH) * ((MState.pure (matchedPhaseKet spec (polyMatchRec hn_pos he_q c))).exp_val A -
            (perturbState n spec.weight hW_spec_lt (card_halfFilled_pos n)).exp_val A) := by
        intro c
        unfold poolDeriv; rw [exp_val_embedHalfFilledKet, exp_val_embedHalfFilledState, hρ_eq]
        have h1 : ∀ σ : MState (HalfFilled n), σ.exp_val A = (2 * lamH)⁻¹ * σ.exp_val A_raw := fun σ => by
          change ⟪σ.M, (2 * lamH)⁻¹ • A_raw⟫_ℝ = _; rw [real_inner_smul_right]; rfl
        rw [h1, h1, ← mul_sub, ← mul_assoc, mul_inv_cancel₀ (by positivity : (2 * lamH : ℝ) ≠ 0), one_mul]
      have hvar : probExpect (ProbDistribution.uniform (α := Fin T → GaloisField 2 n)) (fun c =>
          (poolDeriv n lamH g (MState.pure (embedHalfFilledKet (matchedPhaseKet spec (polyMatchRec hn_pos he_q c)))) -
            poolDeriv n lamH g (embedHalfFilledState ρ)) ^ 2) ≤
          4 * lamH ^ 2 * ((32 + 8 * (n : ℝ) ^ 2) / D) := by
        simp_rw [hexp_diff, mul_pow, probExpect_smul]
        have hsc : (spec.active.card : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (hspec_card.trans hd_n)) 2
        calc 2 ^ 2 * lamH ^ 2 * _ ≤ 2 ^ 2 * lamH ^ 2 * ((32 + 8 * (spec.active.card : ℝ) ^ 2) / D) :=
              mul_le_mul_of_nonneg_left hvarA (by positivity)
          _ ≤ 2 ^ 2 * lamH ^ 2 * ((32 + 8 * (n : ℝ) ^ 2) / D) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith only [hsc]) hD_pos.le) (by positivity)
          _ = 4 * lamH ^ 2 * ((32 + 8 * (n : ℝ) ^ 2) / D) := by ring
      have hmarkov := markov_nonneg (ProbDistribution.uniform (α := Fin T → GaloisField 2 n))
        (f := fun c => (poolDeriv n lamH g (MState.pure (embedHalfFilledKet (matchedPhaseKet spec (polyMatchRec hn_pos he_q c)))) -
          poolDeriv n lamH g (embedHalfFilledState ρ)) ^ 2)
        (fun _ => sq_nonneg _) (sq_pos_of_pos hε)
      have hsub : probEvent (ProbDistribution.uniform (α := Fin T → GaloisField 2 n)) (fun c =>
            ε < |poolDeriv n lamH g (MState.pure (embedHalfFilledKet (matchedPhaseKet spec (polyMatchRec hn_pos he_q c)))) -
              poolDeriv n lamH g (embedHalfFilledState ρ)|) ≤
          probEvent (ProbDistribution.uniform (α := Fin T → GaloisField 2 n)) (fun c =>
            ε ^ 2 ≤ (poolDeriv n lamH g (MState.pure (embedHalfFilledKet (matchedPhaseKet spec (polyMatchRec hn_pos he_q c)))) -
              poolDeriv n lamH g (embedHalfFilledState ρ)) ^ 2) := by
        refine probEvent_mono _ fun c hc => ?_
        have hsq := pow_le_pow_left₀ hε.le hc.le 2; rwa [sq_abs] at hsq
      calc probEvent _ _ ≤ _ := hsub.trans hmarkov
        _ ≤ (4 * lamH ^ 2 * ((32 + 8 * (n : ℝ) ^ 2) / D)) / ε ^ 2 := div_le_div_of_nonneg_right hvar (sq_nonneg ε)
        _ = 4 * L ^ 2 * ((32 + 8 * (n : ℝ) ^ 2) / D) := by dsimp only [L]; rw [div_pow]; ring
        _ ≤ 16 * L ^ 2 * ((32 + 8 * (n : ℝ) ^ 2) / D) :=
            mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg L]) (by positivity)
        _ ≤ 16 * L ^ 2 * ((64 + 16 * (n : ℝ) ^ 2) / D) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith only [sq_nonneg (n : ℝ)]) hD_pos.le) (by positivity)
    calc probEvent (ProbDistribution.uniform (α := Fin T → GaloisField 2 n)) (fun c =>
            ∃ g : PoolGate n, ε < |poolDeriv n lamH g (MState.pure (embedHalfFilledKet (matchedPhaseKet spec (polyMatchRec hn_pos he_q c)))) -
              poolDeriv n lamH g (embedHalfFilledState ρ)|)
        ≤ probEvent (ProbDistribution.uniform (α := Fin T → GaloisField 2 n)) (fun c =>
            ∃ g ∈ (Finset.univ : Finset (PoolGate n)),
              ε < |poolDeriv n lamH g (MState.pure (embedHalfFilledKet (matchedPhaseKet spec (polyMatchRec hn_pos he_q c)))) -
                poolDeriv n lamH g (embedHalfFilledState ρ)|) :=
          probEvent_mono _ fun _ ⟨g, hg⟩ => ⟨g, Finset.mem_univ g, hg⟩
      _ ≤ ∑ g : PoolGate n, probEvent (ProbDistribution.uniform (α := Fin T → GaloisField 2 n)) (fun c =>
            ε < |poolDeriv n lamH g (MState.pure (embedHalfFilledKet (matchedPhaseKet spec (polyMatchRec hn_pos he_q c)))) -
              poolDeriv n lamH g (embedHalfFilledState ρ)|) :=
          probEvent_biUnion_le _ Finset.univ _
      _ ≤ ∑ _g : PoolGate n, (16 * L ^ 2 * ((64 + 16 * (n : ℝ) ^ 2) / D)) :=
          Finset.sum_le_sum fun g _ => hper_g g
      _ = (Fintype.card (PoolGate n) : ℝ) * (16 * L ^ 2 * ((64 + 16 * (n : ℝ) ^ 2) / D)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ((n : ℝ) ^ 4 + (n : ℝ) ^ 2) * (16 * L ^ 2 * ((64 + 16 * (n : ℝ) ^ 2) / D)) := by
          have hc : (Fintype.card (PoolGate n) : ℝ) ≤ (n : ℝ) ^ 4 + (n : ℝ) ^ 2 := by
            exact_mod_cast card_poolGate_le n
          exact mul_le_mul_of_nonneg_right hc (by positivity)
      _ = 16 * ((n : ℝ) ^ 4 + (n : ℝ) ^ 2) * L ^ 2 * ((64 + 16 * (n : ℝ) ^ 2) / D) := by ring
      _ ≤ δ / 64 := hcap4
  · intro B_any Out Q hle
    let ρ := perturbState n w hW_lt (card_halfFilled_pos n)
    have hρ_eq : ρ = perturbState n spec.weight hW_spec_lt (card_halfFilled_pos n) := by
      apply MState.ext; ext x y; simp [ρ, perturbState, hspec_w]
    have htr := sym_transfer_of_moment_traceNorm ρ
      (ProbDistribution.uniform (α := Fin T → GaloisField 2 n))
      (fun c => matchedPhaseKet spec (polyMatchRec hn_pos he_q c)) Q hle
    have htn := matchedPhase_moment_traceNorm (t := m₀) hn_pos he_q spec hTm hW_spec_lt
    dsimp only at htn
    rw [← hρ_eq] at htn
    have hρ_norm : ‖ρ.m‖ ≤ 2 / D :=
      (perturbState_opNorm_le n w hW_lt (card_halfFilled_pos n)).trans
        (div_le_div_of_nonneg_right (by linarith only [hadm.2.2]) hD_pos.le)
    have hm2_le : (m₀ : ℝ) ^ 2 ≤ M_cap ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg m₀) hm₀_le 2
    have hZ_le : symPartition m₀ ρ - 1 ≤ 2 * (m₀ : ℝ) ^ 2 / D := by
      have h1 : symPartition m₀ ρ ≤ Real.exp ((m₀ : ℝ) ^ 2 / D) := by
        have hcyc := (sym_cycle_count_bound m₀ ρ).2.1.trans (sym_cycle_count_bound m₀ ρ).2.2
        exact hcyc.trans (Real.exp_le_exp.mpr (by
          have h2 : (m₀ : ℝ) ^ 2 * ‖ρ.m‖ / 2 ≤ (m₀ : ℝ) ^ 2 * (2 / D) / 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hρ_norm (sq_nonneg _)) (by norm_num)
          linarith only [h2, show (m₀ : ℝ) ^ 2 * (2 / D) / 2 = (m₀ : ℝ) ^ 2 / D by ring]))
      have hsmall : (m₀ : ℝ) ^ 2 / D ≤ 1 / 2 := by
        have h1 : (m₀ : ℝ) ^ 2 / D ≤ M_cap ^ 2 / D := div_le_div_of_nonneg_right hm2_le hD_pos.le
        have h2 : M_cap ^ 2 / D ≤ M_cap ^ 2 * (5 + (n : ℝ) ^ 2) / D :=
          div_le_div_of_nonneg_right (by nlinarith only [sq_nonneg M_cap, sq_nonneg (n : ℝ)]) hD_pos.le
        linarith only [h1, h2, hcap3, hδ1]
      have hpos : 0 < 1 - (m₀ : ℝ) ^ 2 / D := by linarith only [hsmall]
      have hneg := Real.add_one_le_exp (-((m₀ : ℝ) ^ 2 / D))
      rw [Real.exp_neg] at hneg
      have hinv : Real.exp ((m₀ : ℝ) ^ 2 / D) ≤ (1 - (m₀ : ℝ) ^ 2 / D)⁻¹ := by
        simpa [inv_inv] using (inv_le_inv₀ (inv_pos.mpr (Real.exp_pos _)) hpos).mpr (by linarith only [hneg])
      have halg : (1 - (m₀ : ℝ) ^ 2 / D)⁻¹ ≤ 1 + 2 * ((m₀ : ℝ) ^ 2 / D) := by
        rw [inv_le_iff_one_le_mul₀' hpos]
        nlinarith only [sq_nonneg ((m₀ : ℝ) ^ 2 / D), show (0 : ℝ) ≤ (m₀ : ℝ) ^ 2 / D by positivity, hsmall]
      linarith only [h1.trans (hinv.trans halg), show 2 * ((m₀ : ℝ) ^ 2 / D) = 2 * (m₀ : ℝ) ^ 2 / D by ring]
    have hsc_le : (spec.active.card : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (hspec_card.trans hd_n)) 2
    have hmm1 : (m₀ : ℝ) * ((m₀ : ℝ) - 1) ≤ (m₀ : ℝ) ^ 2 := by nlinarith only [Nat.cast_nonneg (α := ℝ) m₀]
    have hbound : (1 / 2 : ℝ) * (((m₀ : ℝ) * ((m₀ : ℝ) - 1) * (1 + (spec.active.card : ℝ) ^ 2) / D +
          (symPartition m₀ ρ - 1)) + (symPartition m₀ ρ - 1)) ≤ δ / 64 := by
      have h1 : (m₀ : ℝ) * ((m₀ : ℝ) - 1) * (1 + (spec.active.card : ℝ) ^ 2) / D ≤
          (m₀ : ℝ) ^ 2 * (1 + (n : ℝ) ^ 2) / D := by
        apply div_le_div_of_nonneg_right _ hD_pos.le
        calc (m₀ : ℝ) * ((m₀ : ℝ) - 1) * (1 + (spec.active.card : ℝ) ^ 2)
            ≤ (m₀ : ℝ) ^ 2 * (1 + (spec.active.card : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hmm1 (by positivity)
          _ ≤ (m₀ : ℝ) ^ 2 * (1 + (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_left (by linarith only [hsc_le]) (sq_nonneg _)
      calc _ ≤ (1 / 2 : ℝ) * ((m₀ : ℝ) ^ 2 * (1 + (n : ℝ) ^ 2) / D + 4 * (m₀ : ℝ) ^ 2 / D) := by
              linarith only [h1, hZ_le, show 4 * (m₀ : ℝ) ^ 2 / D = 2 * (2 * (m₀ : ℝ) ^ 2 / D) by ring]
        _ = (1 / 2 : ℝ) * ((m₀ : ℝ) ^ 2 * (5 + (n : ℝ) ^ 2) / D) := by ring
        _ ≤ (m₀ : ℝ) ^ 2 * (5 + (n : ℝ) ^ 2) / D := by
            have : 0 ≤ (m₀ : ℝ) ^ 2 * (5 + (n : ℝ) ^ 2) / D := by positivity
            linarith only [this]
        _ ≤ M_cap ^ 2 * (5 + (n : ℝ) ^ 2) / D :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hm2_le (by positivity)) hD_pos.le
        _ ≤ δ / 64 := hcap3
    linarith only [htr, htn, hbound]

/-- **Appendix K.6 (`pool_short_prep_circuits`, `app_pool_lower.tex` L270–335, Table 3 caption):**
    For any polynomial-regime exponent `C_poly ≥ 0`, there exist explicit polynomial circuit-size
    parameters `(C_circ, K_circ)`, a threshold `n₀`, and a universal constant `c_pool > 0` such that
    ALL lower bounds of Proposition K.2 (`prop_pool_batches`, Table 3, and `eq:block-converse`)
    persist on the explicit family `ShortCircuitUniformHF n (C_circ * n ^ K_circ)` of real pure
    states with **uniform** half-filled occupation probabilities, explicit real-rotation Dicke
    preparation, and explicit polynomial-size elementary 1/2/3-qubit `{H, X, Z, CNOT, Toffoli}`
    phase circuits! -/
theorem pool_short_prep_circuits (C_poly : ℝ) (hC : 0 ≤ C_poly) :
    ∃ (n₀ C_circ K_circ : ℕ) (c_pool : ℝ), 0 < c_pool ∧
      ∀ {n B : ℕ}, n₀ ≤ n → Even n → 1 ≤ B →
        ∀ {lamH ε δ N : ℝ},
          0 < lamH → 0 < ε → 192 ≤ lamH / ε → 0 < δ → δ ≤ 1 / 3 →
          lamH / ε ≤ (n : ℝ) ^ C_poly → δ⁻¹ ≤ (n : ℝ) ^ C_poly → 0 ≤ N →
          let L := lamH / ε
          let s := min (n : ℝ) L
          let ShortFam := ShortCircuitUniformHF n (C_circ * n ^ K_circ)
          (∀ P : AdaptiveBatchProtocol (QubitVec n) (PoolGate n → ℝ) B,
            IsPoolListMagProtocol n B lamH ε δ N ShortFam P →
            c_pool * L ^ 2 * Real.log ((n : ℝ) / δ) ≤ N ∧
            (B = 1 → c_pool * (n : ℝ) ^ 2 * L ^ 2 * Real.log (s / δ) ≤ N) ∧
            c_pool * (L ^ 2 * Real.log ((n : ℝ) / δ) + s ^ 2 * L ^ 2 * Real.log ((n : ℝ) / δ) / (B : ℝ)) ≤ N) ∧
          (∀ P : AdaptiveBatchProtocol (QubitVec n) (PoolGate n) B,
            IsPoolGapSelectProtocol n B lamH ε δ N ShortFam P →
            c_pool * L ^ 2 * Real.log ((n : ℝ) / δ) ≤ N ∧
            (B = 1 → c_pool * (n : ℝ) ^ 2 * L ^ 2 * Real.log (1 / δ) ≤ N) ∧
            c_pool * (L ^ 2 * Real.log ((n : ℝ) / δ) + s ^ 2 * L ^ 2 * Real.log ((n : ℝ) / (s * δ)) / (B : ℝ)) ≤ N) := by
  obtain ⟨n₀, hn₀64, hn₀⟩ := exists_n0_pool_poly C_poly hC
  set K : ℕ := Nat.ceil C_poly
  have hCK : C_poly ≤ (K : ℝ) := Nat.le_ceil C_poly
  -- Explicit polynomial budget `100000 * n ^ (3 * K + 8)` covers BOTH clean ancillas and total
  -- Dicke + elementary 1/2/3-qubit `RealGate` phase gates!
  refine ⟨n₀, 100000, 3 * K + 8, (1 : ℝ) / (10 : ℝ) ^ 22, by positivity, ?_⟩
  intro n B hn heven hB1 lamH ε δ N hlam hε hL hδ0 hδ1 hL_poly hδ_poly hN_nn
  set L := lamH / ε
  have hn64 : 64 ≤ n := le_trans hn₀64 hn
  rcases hn₀ n hn L δ hL hδ0 hδ1 hL_poly hδ_poly with ⟨hcap1, _, hcap3, hcap4, hcap5, hcap6⟩
  set e_q : ℕ := Nat.log 2 (Nat.floor (Real.sqrt (L / 48)))
  set q : ℕ := 2 ^ e_q
  set u : ℝ := 1 / (2 * ((2 : ℝ) ^ e_q) ^ 2)
  set d : ℕ := min n q
  have hfl2 : 2 ≤ Nat.floor (Real.sqrt (L / 48)) := Nat.le_floor (sqrt_div_48_ge_two hL)
  have hq_le_fl : q ≤ Nat.floor (Real.sqrt (L / 48)) := Nat.pow_log_le_self 2 (by omega)
  have hfl_lt_2q : Nat.floor (Real.sqrt (L / 48)) < 2 * q := by
    have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (Nat.floor (Real.sqrt (L / 48)))
    simpa [q, e_q, pow_succ, mul_comm] using h
  have hq_ge2 : 2 ≤ q := by
    have he1 : 1 ≤ e_q := by
      have h := Nat.log_mono_right (b := 2) hfl2
      have hlog2 : Nat.log 2 2 = 1 := by decide
      rw [hlog2] at h
      exact h
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ e_q := Nat.pow_le_pow_right (by norm_num) he1
  have hq_le_sqrt : ((2 : ℝ) ^ e_q) ≤ Real.sqrt (L / 48) := by
    calc ((2 : ℝ) ^ e_q) = (q : ℝ) := by norm_cast
      _ ≤ (Nat.floor (Real.sqrt (L / 48)) : ℝ) := by exact_mod_cast hq_le_fl
      _ ≤ Real.sqrt (L / 48) := Nat.floor_le (Real.sqrt_nonneg _)
  have hsqrt_lt_2q : Real.sqrt (L / 48) < 2 * ((2 : ℝ) ^ e_q) := by
    have h1 : Real.sqrt (L / 48) < (Nat.floor (Real.sqrt (L / 48)) : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : (Nat.floor (Real.sqrt (L / 48)) : ℝ) + 1 ≤ 2 * (q : ℝ) := by exact_mod_cast hfl_lt_2q
    have h3 : (q : ℝ) = (2 : ℝ) ^ e_q := by norm_cast
    linarith
  have hu_lo : 24 / L ≤ u := by
    have hq2 : ((2 : ℝ) ^ e_q) ^ 2 ≤ L / 48 := by
      calc ((2 : ℝ) ^ e_q) ^ 2 ≤ (Real.sqrt (L / 48)) ^ 2 := pow_le_pow_left₀ (by positivity) hq_le_sqrt 2
        _ = L / 48 := Real.sq_sqrt (by linarith)
    dsimp only [u]
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    linarith
  have hu_hi : u ≤ 96 / L := by
    have hq2 : L / 48 < 4 * ((2 : ℝ) ^ e_q) ^ 2 := by
      have h1 : (Real.sqrt (L / 48)) ^ 2 < (2 * ((2 : ℝ) ^ e_q)) ^ 2 :=
        pow_lt_pow_left₀ hsqrt_lt_2q (Real.sqrt_nonneg _) (by norm_num)
      rw [Real.sq_sqrt (by linarith)] at h1
      linarith [show (2 * ((2 : ℝ) ^ e_q)) ^ 2 = 4 * ((2 : ℝ) ^ e_q) ^ 2 by ring]
    dsimp only [u]
    rw [div_le_div_iff₀ (by positivity) (by linarith)]
    linarith
  have hu8 : u ≤ 1 / 8 := by
    have hq2R : (2 : ℝ) ≤ (2 : ℝ) ^ e_q := by exact_mod_cast hq_ge2
    dsimp only [u]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hd2 : 2 ≤ d := le_min (by omega) hq_ge2
  have hd_n : d ≤ n := min_le_left _ _
  have hd_q : d ≤ q := min_le_right _ _
  have hdu : (d : ℝ) * u ≤ 1 / 4 := by
    have hdR : (d : ℝ) ≤ (2 : ℝ) ^ e_q := by exact_mod_cast hd_q
    have hq2R : (2 : ℝ) ≤ (2 : ℝ) ^ e_q := by exact_mod_cast hq_ge2
    dsimp only [u]
    calc (d : ℝ) * (1 / (2 * ((2 : ℝ) ^ e_q) ^ 2))
        ≤ ((2 : ℝ) ^ e_q) * (1 / (2 * ((2 : ℝ) ^ e_q) ^ 2)) :=
          mul_le_mul_of_nonneg_right hdR (by positivity)
      _ = 1 / (2 * (2 : ℝ) ^ e_q) := by field_simp [show ((2 : ℝ) ^ e_q) ≠ 0 by positivity]
      _ ≤ 1 / 4 := div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
  have hd_cond : d = n ∨ L / 192 ≤ (d : ℝ) ^ 2 := by
    by_cases h : n ≤ q
    · left; exact min_eq_left h
    · right
      have hdeq : d = q := min_eq_right (le_of_not_ge h)
      rw [hdeq]
      have hqR : (q : ℝ) = (2 : ℝ) ^ e_q := by norm_cast
      rw [hqR]
      have h1 : (Real.sqrt (L / 48)) ^ 2 < (2 * ((2 : ℝ) ^ e_q)) ^ 2 :=
        pow_lt_pow_left₀ hsqrt_lt_2q (Real.sqrt_nonneg _) (by norm_num)
      rw [Real.sq_sqrt (by linarith)] at h1
      linarith [show (2 * ((2 : ℝ) ^ e_q)) ^ 2 = 4 * ((2 : ℝ) ^ e_q) ^ 2 by ring]
  have htrans_all : ∀ m₀ : ℕ, (m₀ : ℝ) ≤ 25 * (n : ℝ) ^ 2 * L ^ 2 * (1 + Real.log ((n : ℝ) / δ)) + 2 →
      PoolEnsembleTransfer n d m₀ lamH ε δ u (ShortCircuitUniformHF n (100000 * n ^ (3 * K + 8))) :=
    fun _ hm₀_le =>
      short_prep_transfer hn64 hCK hd_n hd_q hcap6 hlam hε hL hδ0 hδ1 hL_poly hδ_poly hm₀_le hcap3 hcap4
  exact pool_batches_of_transfer heven hn64 hB1 rfl hL hlam hε hδ0 hδ1
    hu_lo hu_hi hu8 hd2 hd_n hdu hd_cond hN_nn ⟨hcap1, hcap5⟩ htrans_all

end ShortPrepCircuitsMain

end WUP.FermionicPool
