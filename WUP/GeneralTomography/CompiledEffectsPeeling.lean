import WUP.GeneralTomography.CompiledCircuitInput
import WUP.Foundations.FiniteSolovayKitaev

/-!
# Realized Compiled Effects, Address-Indexed Samplers, & Adaptive-History Peeling (`WUP.GeneralTomography.CompiledEffectsPeeling`)

Completes **Item 05** (`H.1 · H.5–H.7 · Main 2`, `app_general_circuits.tex:10–117`):

1. **Section 1 — Unconditional `FiniteSynthSpec` Bridge (`unconditionalFiniteSynthSpec`):**
   - Instantiates `WUP.GeneralTomography.FiniteSynthSpec` unconditionally from the certified
     uniform finite-input multi-qubit Solovay–Kitaev compiler
     `WUP.Foundations.uniformSolovayKitaevInstance` (ZERO external oracle assumptions!).
2. **Section 2 — Exact Realized Compiled-Effect Clifford+T Word (`compiledEffectWord`):**
   - Given ANY concrete Clifford+T projective-phase sampler word `w_samp`, constructs concrete
     Clifford+T words `compiledEffectWord ... true` and `compiledEffectWord ... false` reusing
     that **EXACT SAME** `w_samp` (`adjointCliffordTWord w_F ++ effFlipWord ++ w_F`), proving
     exact (`scale = 1, error = 0`) `IsBlockEncoding` of both `compiledEffect` (`E`) and
     `1 - compiledEffect` (`I - E`) with explicit gate length and `3 * b_acc + q_D + 6` clean
     ancillas!
3. **Section 3 — Address-Controlled `Fin M` Common-Clock Block Encoding:**
   - `compiledCtrl2CircuitWord` & `ctrlSelectCircuitWord` (arbitrary non-power-of-two `M`, exact
     identity on `en = 0` or padding `addr ≥ M`),
   - `idxCommonClockGroupEncWord` & `evalCliffordTWord_idxCommonClockGroupEnc` (shared
     address-indexed common-clock group block encoding serving ALL `i : Fin M` simultaneously,
     consumed by `WUP.GeneralTomography.CompiledPeelingRealized` for the shared projective-phase
     sampler, realized single-pass peeling, and unconditional regression!).
-/

noncomputable section

namespace WUP.GeneralTomography

open BigOperators Matrix WUP.Foundations WUP.BlockEncoding
open scoped Matrix.Norms.L2Operator

private lemma ite_pos'' {α : Type} {p : Prop} [Decidable p] (h : p) (a b : α) :
    (if p then a else b) = a := by
  split_ifs; rfl

private lemma ite_neg'' {α : Type} {p : Prop} [Decidable p] (h : ¬p) (a b : α) :
    (if p then a else b) = b := by
  split_ifs; rfl

private lemma qbit_cases'' (b : Qubit) : b = 0 ∨ b = 1 := by
  fin_cases b <;> simp

/-! ## Section 1: Unconditional `FiniteSynthSpec` Bridge -/

section UnconditionalSynthBridge

lemma decodeFiniteEntry_eq_decodeDyadicEntry (b : ℕ) (z : ℤ × ℤ) :
    decodeFiniteEntry b z = decodeDyadicEntry b z := by
  apply Complex.ext
  · simp only [decodeFiniteEntry, decodeDyadicEntry, dyadic, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im]
    ring
  · simp only [decodeFiniteEntry, decodeDyadicEntry, dyadic, Complex.add_im, Complex.ofReal_im,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re]
    ring

lemma decodeFiniteMat_eq_decodeDyadicMat {q : ℕ} (b : ℕ) (U_hat : DyadicMat q) :
    decodeFiniteMat q b U_hat = decodeDyadicMat b U_hat := by
  ext x y
  exact decodeFiniteEntry_eq_decodeDyadicEntry b (U_hat x y)

/-- Convert ANY certified `UniformSolovayKitaevSpec` into a `FiniteSynthSpec` with zero overhead. -/
def finiteSynthSpecOfUniform (usk : UniformSolovayKitaevSpec) :
    FiniteSynthSpec where
  polyDeg := usk.polyDeg
  constC := usk.constC
  constC_pos := usk.constC_pos
  entryBits := usk.entryBits
  gateCount := usk.gateCount
  bitOps := usk.bitOps
  synth q p U_hat := (usk.synthComp q p U_hat).val
  synthSteps q p U_hat := (usk.synthComp q p U_hat).steps
  entryBits_linear := usk.entryBits_linear
  gateCount_poly := usk.gateCount_poly
  bitOps_poly := usk.bitOps_poly
  synth_length_le q p U_hat hp := usk.synth_len_le q p hp U_hat
  synth_steps_le q p U_hat hp := usk.synth_steps_le q p hp U_hat
  synth_uniform_approx q p U_hat hp U hU happrox := by
    refine usk.synth_uniform_approx q p hp U_hat U hU (fun x y => ?_)
    rw [decodeFiniteMat_eq_decodeDyadicMat]
    exact happrox x y

/-- **Completely unconditional `FiniteSynthSpec` instance** backed by certified
    `WUP.Foundations.uniformSolovayKitaevInstance` (Item 01, Lemma G.1). -/
def unconditionalFiniteSynthSpec : FiniteSynthSpec :=
  finiteSynthSpecOfUniform uniformSolovayKitaevInstance

lemma unconditionalFiniteSynthSpec_len_le_steps (q p : ℕ) (hp : 1 ≤ p) (U_hat : DyadicMat q) :
    (unconditionalFiniteSynthSpec.synth q p U_hat).length ≤
      unconditionalFiniteSynthSpec.synthSteps q p U_hat :=
  uniformSolovayKitaevInstance.synth_len_le_steps q p hp U_hat

end UnconditionalSynthBridge

/-! ## Section 2: Exact Realized Compiled-Effect Clifford+T Word (`compiledEffectWord`) -/

section RealizedCompiledEffects

/-- Extra clean ancilla width for `compiledEffectWord`:
    `b_acc` (uniform `uReg`) + `1` (`effFlag`) + `q_D` (`yAnc`) + `1` (`yMatch`)
    + `b_acc` (`kReg`) + `1` (`cmpOut`) + `(b_acc + 1)` (`bor`) + `2` (`s1, s2`). -/
def effExtraWidth (q_D b_acc : ℕ) : ℕ :=
  b_acc + 1 + q_D + 1 + b_acc + 1 + (b_acc + 1) + 2

lemma effExtraWidth_formula (q_D b_acc : ℕ) :
    effExtraWidth q_D b_acc = 3 * b_acc + q_D + 6 := by
  unfold effExtraWidth; omega

/-- Total qubit count of `compiledEffectWord` (`N_s + effExtraWidth q_D b_acc`). -/
abbrev effTotal (N_s q_D b_acc : ℕ) : ℕ :=
  N_s + effExtraWidth q_D b_acc

abbrev effSampEmb (N_s q_D b_acc : ℕ) : Fin N_s ↪ Fin (effTotal N_s q_D b_acc) :=
  offsetEmb _ 0 N_s (by unfold effTotal effExtraWidth; omega)

abbrev effURegEmb (N_s q_D b_acc : ℕ) : Fin b_acc ↪ Fin (effTotal N_s q_D b_acc) :=
  offsetEmb _ N_s b_acc (by unfold effTotal effExtraWidth; omega)

abbrev effFlag (N_s q_D b_acc : ℕ) : Fin (effTotal N_s q_D b_acc) :=
  ⟨N_s + b_acc, by unfold effTotal effExtraWidth; omega⟩

abbrev effYAncEmb (N_s q_D b_acc : ℕ) : Fin q_D ↪ Fin (effTotal N_s q_D b_acc) :=
  offsetEmb _ (N_s + b_acc + 1) q_D (by unfold effTotal effExtraWidth; omega)

abbrev effYMatch (N_s q_D b_acc : ℕ) : Fin (effTotal N_s q_D b_acc) :=
  ⟨N_s + b_acc + 1 + q_D, by unfold effTotal effExtraWidth; omega⟩

abbrev effKRegEmb (N_s q_D b_acc : ℕ) : Fin b_acc ↪ Fin (effTotal N_s q_D b_acc) :=
  offsetEmb _ (N_s + b_acc + 1 + q_D + 1) b_acc (by unfold effTotal effExtraWidth; omega)

abbrev effCmpOut (N_s q_D b_acc : ℕ) : Fin (effTotal N_s q_D b_acc) :=
  ⟨N_s + b_acc + 1 + q_D + 1 + b_acc, by unfold effTotal effExtraWidth; omega⟩

abbrev effBorEmb (N_s q_D b_acc : ℕ) : Fin (b_acc + 1) ↪ Fin (effTotal N_s q_D b_acc) :=
  offsetEmb _ (N_s + b_acc + 1 + q_D + 1 + b_acc + 1) (b_acc + 1)
    (by unfold effTotal effExtraWidth; omega)

abbrev effS1 (N_s q_D b_acc : ℕ) : Fin (effTotal N_s q_D b_acc) :=
  ⟨N_s + b_acc + 1 + q_D + 1 + b_acc + 1 + (b_acc + 1), by unfold effTotal effExtraWidth; omega⟩

abbrev effS2 (N_s q_D b_acc : ℕ) : Fin (effTotal N_s q_D b_acc) :=
  ⟨N_s + b_acc + 1 + q_D + 1 + b_acc + 1 + (b_acc + 1) + 1, by unfold effTotal effExtraWidth; omega⟩

/-- Basis equivalence separating all clean effect ancillas from the system register `d_sys`. -/
def effSplitEquiv {w_anc q_D N_s b_acc : ℕ} {d_sys : Type}
    (e_s : (QubitVec w_anc × Fin (2 ^ q_D)) × d_sys ≃ QubitVec N_s) :
    ((QubitVec w_anc × Fin (2 ^ q_D)) × QubitVec (effExtraWidth q_D b_acc)) × d_sys ≃
      QubitVec (effTotal N_s q_D b_acc) :=
  { toFun := fun p => splitAddEquiv N_s (effExtraWidth q_D b_acc) (e_s (p.1.1, p.2), p.1.2)
    invFun := fun v =>
      let sv := (splitAddEquiv N_s (effExtraWidth q_D b_acc)).symm v
      let s := e_s.symm sv.1
      ((s.1, sv.2), s.2)
    left_inv := fun ⟨⟨wy, ex⟩, x⟩ => by simp
    right_inv := fun v => by simp }

/-- Single-outcome acceptance/rejection flip word for `y : Fin (2 ^ q_D)`. -/
def effFlipYWord {N_s q_D b_acc : ℕ} (yEmb : Fin q_D ↪ Fin N_s)
    (acc : Fin (2 ^ q_D) → ℕ) (flipOnReject : Bool) (y : Fin (2 ^ q_D)) :
    List (CliffordTGate (effTotal N_s q_D b_acc)) :=
  let yReg : Fin q_D ↪ Fin (effTotal N_s q_D b_acc) := yEmb.trans (effSampEmb N_s q_D b_acc)
  let w_y := mcxPatternWord q_D yReg (effYAncEmb N_s q_D b_acc) (effYMatch N_s q_D b_acc)
    (fun r s h => by
      have hv := congrArg Fin.val h
      simp only [Function.Embedding.trans_apply, offsetEmb_apply, yReg] at hv
      have hr := (yEmb r).isLt; omega)
    (effYAncEmb N_s q_D b_acc).injective
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    ((qubitVecEquivFin q_D).symm y)
  let w_u : List (CliffordTGate (effTotal N_s q_D b_acc)) :=
    if acc y < 2 ^ b_acc then
      let w_k := xorPatternWord (effKRegEmb N_s q_D b_acc) (natToQubitVec b_acc (acc y))
      w_k ++ ltCmpWord b_acc (effURegEmb N_s q_D b_acc) (effKRegEmb N_s q_D b_acc)
        (effCmpOut N_s q_D b_acc) (effBorEmb N_s q_D b_acc)
        (effS1 N_s q_D b_acc) (effS2 N_s q_D b_acc)
        (effBorEmb N_s q_D b_acc).injective
        (offsetEmb_disj _ _ (Or.inl (by omega)))
        (offsetEmb_disj _ _ (Or.inl (by omega)))
        (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
        (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
        (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
        (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
        (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
        (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
        (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega)
        (offsetEmb_ne_wire _ _ (Or.inl (by omega))) ++ w_k
    else
      pauliXWord (effCmpOut N_s q_D b_acc)
  let w_t : List (CliffordTGate (effTotal N_s q_D b_acc)) :=
    if flipOnReject then
      pauliXWord (effCmpOut N_s q_D b_acc) ++
        toffoliWord (effYMatch N_s q_D b_acc) (effCmpOut N_s q_D b_acc) (effFlag N_s q_D b_acc)
          (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega)
          (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega)
          (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega) ++
        pauliXWord (effCmpOut N_s q_D b_acc)
    else
      toffoliWord (effYMatch N_s q_D b_acc) (effCmpOut N_s q_D b_acc) (effFlag N_s q_D b_acc)
        (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega)
        (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega)
        (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega)
  adjointCliffordTWord w_y ++ adjointCliffordTWord w_u ++ w_t ++ w_u ++ w_y

lemma effFlipYWord_length_le {N_s q_D b_acc : ℕ} (yEmb : Fin q_D ↪ Fin N_s)
    (acc : Fin (2 ^ q_D) → ℕ) (flipOnReject : Bool) (y : Fin (2 ^ q_D)) :
    (effFlipYWord (b_acc := b_acc) yEmb acc flipOnReject y).length ≤
      108 * q_D + 120 * b_acc + 51 := by
  dsimp only [effFlipYWord]
  simp only [List.length_append, adjointCliffordTWord_length]
  have hy := mcxPatternWord_length_le q_D (yEmb.trans (effSampEmb N_s q_D b_acc))
    (effYAncEmb N_s q_D b_acc) (effYMatch N_s q_D b_acc)
    (fun r s h => by
      have hv := congrArg Fin.val h
      simp only [Function.Embedding.trans_apply, offsetEmb_apply] at hv
      have hr := (yEmb r).isLt; omega)
    (effYAncEmb N_s q_D b_acc).injective
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    ((qubitVecEquivFin q_D).symm y)
  have hu : (if acc y < 2 ^ b_acc then
      xorPatternWord (effKRegEmb N_s q_D b_acc) (natToQubitVec b_acc (acc y)) ++
        ltCmpWord b_acc (effURegEmb N_s q_D b_acc) (effKRegEmb N_s q_D b_acc)
          (effCmpOut N_s q_D b_acc) (effBorEmb N_s q_D b_acc)
          (effS1 N_s q_D b_acc) (effS2 N_s q_D b_acc)
          (effBorEmb N_s q_D b_acc).injective
          (offsetEmb_disj _ _ (Or.inl (by omega)))
          (offsetEmb_disj _ _ (Or.inl (by omega)))
          (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
          (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
          (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
          (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
          (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
          (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
          (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega)
          (offsetEmb_ne_wire _ _ (Or.inl (by omega))) ++
        xorPatternWord (effKRegEmb N_s q_D b_acc) (natToQubitVec b_acc (acc y))
    else pauliXWord (effCmpOut N_s q_D b_acc)).length ≤ 60 * b_acc + 6 := by
    split_ifs
    · simp only [List.length_append, ltCmpWord_length]
      have hk := xorPatternWord_length_le (effKRegEmb N_s q_D b_acc) (natToQubitVec b_acc (acc y))
      omega
    · simp [pauliXWord_length]
  have ht : (if flipOnReject then
      pauliXWord (effCmpOut N_s q_D b_acc) ++
        toffoliWord (effYMatch N_s q_D b_acc) (effCmpOut N_s q_D b_acc) (effFlag N_s q_D b_acc)
          (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega)
          (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega)
          (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega) ++
        pauliXWord (effCmpOut N_s q_D b_acc)
    else
      toffoliWord (effYMatch N_s q_D b_acc) (effCmpOut N_s q_D b_acc) (effFlag N_s q_D b_acc)
        (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega)
        (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega)
        (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega)).length ≤ 27 := by
    split_ifs
    · simp [pauliXWord_length, toffoliWord_length]
    · simp [toffoliWord_length]
  omega

/-- **Exact Realized Compiled-Effect Clifford+T Word (`compiledEffectWord`):**
    Reuses ANY realized sampler Clifford+T word `w_samp` (`F = embed w_samp ++ H^{\otimes b_acc}`)
    to build the exact (`scale = 1, error = 0`) block-encoding Clifford+T circuit for
    `compiledEffect` (`flipOnReject = true`) or `1 - compiledEffect` (`flipOnReject = false`)! -/
def compiledEffectWord {N_s q_D b_acc : ℕ} (yEmb : Fin q_D ↪ Fin N_s)
    (w_samp : List (CliffordTGate N_s))
    (acc : Fin (2 ^ q_D) → ℕ) (flipOnReject : Bool) :
    List (CliffordTGate (effTotal N_s q_D b_acc)) :=
  let w_F := embedCliffordTWord (effSampEmb N_s q_D b_acc) w_samp ++
    hadamardLayerWord (effURegEmb N_s q_D b_acc)
  let w_flip := (List.finRange (2 ^ q_D)).flatMap (effFlipYWord (b_acc := b_acc) yEmb acc flipOnReject)
  adjointCliffordTWord w_F ++ w_flip ++ w_F

lemma compiledEffectWord_length_le {N_s q_D b_acc : ℕ} (yEmb : Fin q_D ↪ Fin N_s)
    (w_samp : List (CliffordTGate N_s))
    (acc : Fin (2 ^ q_D) → ℕ) (flipOnReject : Bool) :
    (compiledEffectWord (b_acc := b_acc) yEmb w_samp acc flipOnReject).length ≤
      2 * w_samp.length + 2 * b_acc + 2 ^ q_D * (108 * q_D + 120 * b_acc + 51) := by
  dsimp only [compiledEffectWord]
  simp only [List.length_append, adjointCliffordTWord_length, embedCliffordTWord_length,
    hadamardLayerWord_length]
  have hflip : ((List.finRange (2 ^ q_D)).flatMap
      (effFlipYWord (b_acc := b_acc) yEmb acc flipOnReject)).length ≤
      2 ^ q_D * (108 * q_D + 120 * b_acc + 51) := by
    have hgen : ∀ (L : List (Fin (2 ^ q_D))),
        (L.flatMap (effFlipYWord (b_acc := b_acc) yEmb acc flipOnReject)).length ≤
          L.length * (108 * q_D + 120 * b_acc + 51) := by
      intro L; induction L with
      | nil => simp
      | cons y rest ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_cons]
          have h1 := effFlipYWord_length_le (b_acc := b_acc) yEmb acc flipOnReject y
          calc _ ≤ (108 * q_D + 120 * b_acc + 51) + rest.length * (108 * q_D + 120 * b_acc + 51) :=
                Nat.add_le_add h1 ih
            _ = (rest.length + 1) * (108 * q_D + 120 * b_acc + 51) := by ring
    simpa using hgen (List.finRange (2 ^ q_D))
  omega

/-- Clean-scratch predicate on `QubitVec (effTotal N_s q_D b_acc)` for `effFlipYWord`:
    all 7 reversible scratch registers (`yAnc, yMatch, kReg, cmpOut, bor, s1, s2`) are `0`. -/
abbrev effScratchClean {N_s q_D b_acc : ℕ} (x : QubitVec (effTotal N_s q_D b_acc)) : Prop :=
  (∀ r : Fin q_D, x (effYAncEmb N_s q_D b_acc r) = 0) ∧
  x (effYMatch N_s q_D b_acc) = 0 ∧
  (∀ r : Fin b_acc, x (effKRegEmb N_s q_D b_acc r) = 0) ∧
  x (effCmpOut N_s q_D b_acc) = 0 ∧
  (∀ r : Fin (b_acc + 1), x (effBorEmb N_s q_D b_acc r) = 0) ∧
  x (effS1 N_s q_D b_acc) = 0 ∧
  x (effS2 N_s q_D b_acc) = 0

private lemma evalCliffordTWord_effFlipYWord {N_s q_D b_acc : ℕ} (yEmb : Fin q_D ↪ Fin N_s)
    (acc : Fin (2 ^ q_D) → ℕ) (hacc : ∀ y, acc y ≤ 2 ^ b_acc) (flipOnReject : Bool) (y : Fin (2 ^ q_D)) :
    ∃ π : QubitVec (effTotal N_s q_D b_acc) ≃ QubitVec (effTotal N_s q_D b_acc),
      evalCliffordTWord (effFlipYWord (b_acc := b_acc) yEmb acc flipOnReject y) = permMat π ∧
      ∀ x : QubitVec (effTotal N_s q_D b_acc), effScratchClean x →
        let cond_y : Prop := qubitVecEquivFin q_D (fun r => x ((yEmb.trans (effSampEmb N_s q_D b_acc)) r)) = y
        let u_val : ℕ := qubitVecToNat (fun r => x (effURegEmb N_s q_D b_acc r))
        let cond_u : Prop := if flipOnReject then acc y ≤ u_val else u_val < acc y
        π x = Function.update x (effFlag N_s q_D b_acc)
          (if cond_y ∧ cond_u then 1 - x (effFlag N_s q_D b_acc) else x (effFlag N_s q_D b_acc)) := by
  let yReg : Fin q_D ↪ Fin (effTotal N_s q_D b_acc) := yEmb.trans (effSampEmb N_s q_D b_acc)
  -- Step 1: `w_y` sets `yMatch := 1_{yReg = y}`
  obtain ⟨π_y, hπy_eval, hπy_clean⟩ := evalCliffordTWord_mcxPattern q_D yReg
    (effYAncEmb N_s q_D b_acc) (effYMatch N_s q_D b_acc)
    (fun r s h => by
      have hv := congrArg Fin.val h
      simp only [Function.Embedding.trans_apply, offsetEmb_apply, yReg] at hv
      have hr := (yEmb r).isLt; omega)
    (effYAncEmb N_s q_D b_acc).injective
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (fun r h => by
      have hv := congrArg Fin.val h
      simp only [Function.Embedding.trans_apply, offsetEmb_apply, yReg] at hv
      have hr := (yEmb r).isLt; omega)
    ((qubitVecEquivFin q_D).symm y)
  -- Step 2: `w_u` sets `cmpOut := 1_{u < acc y}`
  have hw_u : ∃ π_u : QubitVec (effTotal N_s q_D b_acc) ≃ QubitVec (effTotal N_s q_D b_acc),
      evalCliffordTWord (if acc y < 2 ^ b_acc then
        let w_k := xorPatternWord (effKRegEmb N_s q_D b_acc) (natToQubitVec b_acc (acc y))
        w_k ++ ltCmpWord b_acc (effURegEmb N_s q_D b_acc) (effKRegEmb N_s q_D b_acc)
          (effCmpOut N_s q_D b_acc) (effBorEmb N_s q_D b_acc)
          (effS1 N_s q_D b_acc) (effS2 N_s q_D b_acc)
          (effBorEmb N_s q_D b_acc).injective
          (offsetEmb_disj _ _ (Or.inl (by omega)))
          (offsetEmb_disj _ _ (Or.inl (by omega)))
          (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
          (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
          (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
          (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
          (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
          (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
          (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega)
          (offsetEmb_ne_wire _ _ (Or.inl (by omega))) ++ w_k
      else pauliXWord (effCmpOut N_s q_D b_acc)) = permMat π_u ∧
      ∀ z : QubitVec (effTotal N_s q_D b_acc),
        (∀ r, z (effKRegEmb N_s q_D b_acc r) = 0) →
        (∀ r, z (effBorEmb N_s q_D b_acc r) = 0) →
        z (effS1 N_s q_D b_acc) = 0 → z (effS2 N_s q_D b_acc) = 0 →
        π_u z = Function.update z (effCmpOut N_s q_D b_acc)
          (if qubitVecToNat (fun r => z (effURegEmb N_s q_D b_acc r)) < acc y then
            1 - z (effCmpOut N_s q_D b_acc) else z (effCmpOut N_s q_D b_acc)) := by
    by_cases hlt : acc y < 2 ^ b_acc
    · rw [ite_pos'' hlt]
      let pat := natToQubitVec b_acc (acc y)
      let π_k := xorPatternEquiv (effKRegEmb N_s q_D b_acc) pat
      obtain ⟨π_c, hπc_eval, hπc_clean⟩ := evalCliffordTWord_ltCmp b_acc
        (effURegEmb N_s q_D b_acc) (effKRegEmb N_s q_D b_acc)
        (effCmpOut N_s q_D b_acc) (effBorEmb N_s q_D b_acc)
        (effS1 N_s q_D b_acc) (effS2 N_s q_D b_acc)
        (effBorEmb N_s q_D b_acc).injective
        (offsetEmb_disj _ _ (Or.inl (by omega)))
        (offsetEmb_disj _ _ (Or.inl (by omega)))
        (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
        (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
        (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
        (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
        (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
        (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
        (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega)
        (offsetEmb_ne_wire _ _ (Or.inl (by omega)))
        (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
        (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
        (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega)
        (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega)
      refine ⟨(π_k.trans π_c).trans π_k, ?_, ?_⟩
      · simp only [evalCliffordTWord_append, evalCliffordTWord_xorPattern _ (effKRegEmb N_s q_D b_acc).injective,
          hπc_eval, permMat_mul]
        rfl
      · intro z hk hbor hs1 hs2
        have hkz_u : ∀ r, π_k z (effURegEmb N_s q_D b_acc r) = z (effURegEmb N_s q_D b_acc r) := fun r =>
          xorPatternEquiv_apply_out _ _ z fun ⟨s, hs⟩ =>
            offsetEmb_disj _ _ (Or.inl (by omega)) r s hs.symm
        have hkz_k : ∀ r, π_k z (effKRegEmb N_s q_D b_acc r) = pat r := fun r => by
          rw [xorPatternEquiv_apply_reg _ (effKRegEmb N_s q_D b_acc).injective, hk r]
          rcases qbit_cases'' (pat r) with h | h <;> simp [h]
        have hkz_bor : ∀ r, π_k z (effBorEmb N_s q_D b_acc r) = 0 := fun r => by
          rw [xorPatternEquiv_apply_out _ _ z (fun ⟨s, hs⟩ =>
            offsetEmb_disj _ _ (Or.inl (by omega)) s r hs), hbor r]
        have hkz_s1 : π_k z (effS1 N_s q_D b_acc) = 0 := by
          rw [xorPatternEquiv_apply_out _ _ z (fun ⟨s, hs⟩ =>
            offsetEmb_ne_wire _ _ (Or.inr (by omega)) s hs.symm), hs1]
        have hkz_s2 : π_k z (effS2 N_s q_D b_acc) = 0 := by
          rw [xorPatternEquiv_apply_out _ _ z (fun ⟨s, hs⟩ =>
            offsetEmb_ne_wire _ _ (Or.inr (by omega)) s hs.symm), hs2]
        have hkz_cmp : π_k z (effCmpOut N_s q_D b_acc) = z (effCmpOut N_s q_D b_acc) :=
          xorPatternEquiv_apply_out _ _ z (fun ⟨s, hs⟩ =>
            offsetEmb_ne_wire _ _ (Or.inr (by omega)) s hs.symm)
        have hnat_k : qubitVecToNat (fun r => π_k z (effKRegEmb N_s q_D b_acc r)) = acc y := by
          simp_rw [hkz_k]
          dsimp only [pat]
          rw [qubitVecToNat_natToQubitVec, Nat.mod_eq_of_lt hlt]
        have hstep := hπc_clean (π_k z) hkz_bor hkz_s1 hkz_s2
        dsimp only [Equiv.trans_apply]
        rw [hstep, hnat_k, hkz_cmp]
        simp_rw [hkz_u]
        funext u
        by_cases hu : u = effCmpOut N_s q_D b_acc
        · subst hu
          rw [xorPatternEquiv_apply_out _ _ _ (fun ⟨s, hs⟩ =>
            offsetEmb_ne_wire _ _ (Or.inr (by omega)) s hs.symm)]
          simp
        · rw [Function.update_of_ne hu]
          by_cases huk : u ∈ Set.range (effKRegEmb N_s q_D b_acc)
          · obtain ⟨r, rfl⟩ := huk
            have hne : effKRegEmb N_s q_D b_acc r ≠ effCmpOut N_s q_D b_acc := hu
            rw [xorPatternEquiv_apply_reg _ (effKRegEmb N_s q_D b_acc).injective, Function.update_of_ne hne, hkz_k r, hk r]
            rcases qbit_cases'' (pat r) with h | h <;> simp [h]
          · rw [xorPatternEquiv_apply_out _ _ _ huk, Function.update_of_ne hu,
              xorPatternEquiv_apply_out _ _ _ huk]
    · rw [ite_neg'' hlt]
      have heq : acc y = 2 ^ b_acc := le_antisymm (hacc y) (Nat.le_of_not_lt hlt)
      refine ⟨flipBitEquiv (effCmpOut N_s q_D b_acc), evalCliffordTWord_pauliX _, fun z _ _ _ _ => ?_⟩
      have hlt_u : qubitVecToNat (fun r => z (effURegEmb N_s q_D b_acc r)) < acc y := by
        rw [heq]; exact qubitVecToNat_lt _
      rw [ite_pos'' hlt_u]
      funext u
      by_cases hu : u = effCmpOut N_s q_D b_acc
      · subst hu; simp [flipBitEquiv]
      · simp [flipBitEquiv, hu]
  obtain ⟨π_u, hπu_eval, hπu_clean⟩ := hw_u
  -- Step 3: `w_t` flips `effFlag` iff `yMatch = 1 ∧ (if flipOnReject then cmpOut = 0 else cmpOut = 1)`
  have hw_t : ∃ π_t : QubitVec (effTotal N_s q_D b_acc) ≃ QubitVec (effTotal N_s q_D b_acc),
      evalCliffordTWord (if flipOnReject then
        pauliXWord (effCmpOut N_s q_D b_acc) ++
          toffoliWord (effYMatch N_s q_D b_acc) (effCmpOut N_s q_D b_acc) (effFlag N_s q_D b_acc)
            (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega)
            (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega)
            (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega) ++
          pauliXWord (effCmpOut N_s q_D b_acc)
      else
        toffoliWord (effYMatch N_s q_D b_acc) (effCmpOut N_s q_D b_acc) (effFlag N_s q_D b_acc)
          (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega)
          (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega)
          (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega)) = permMat π_t ∧
      ∀ z : QubitVec (effTotal N_s q_D b_acc),
        π_t z = Function.update z (effFlag N_s q_D b_acc)
          (if z (effYMatch N_s q_D b_acc) = 1 ∧
              (if flipOnReject then z (effCmpOut N_s q_D b_acc) = 0 else z (effCmpOut N_s q_D b_acc) = 1)
           then 1 - z (effFlag N_s q_D b_acc) else z (effFlag N_s q_D b_acc)) := by
    let π_tof := toffoliEquiv (effYMatch N_s q_D b_acc) (effCmpOut N_s q_D b_acc) (effFlag N_s q_D b_acc)
      (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega)
      (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega)
    have hne_ym_cmp : effYMatch N_s q_D b_acc ≠ effCmpOut N_s q_D b_acc := by
      intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
    have hne_fl_cmp : effFlag N_s q_D b_acc ≠ effCmpOut N_s q_D b_acc := by
      intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
    cases flipOnReject with
    | false =>
        refine ⟨π_tof, by simpa using evalCliffordTWord_toffoli _ _ _ _ _ _, fun z => ?_⟩
        funext u
        by_cases hu : u = effFlag N_s q_D b_acc
        · subst hu; simp [π_tof, toffoliEquiv]
        · simp [π_tof, toffoliEquiv, hu]
    | true =>
        let π_x := flipBitEquiv (effCmpOut N_s q_D b_acc)
        refine ⟨(π_x.trans π_tof).trans π_x, ?_, fun z => ?_⟩
        · simp only [↓reduceIte, evalCliffordTWord_append, evalCliffordTWord_pauliX,
            evalCliffordTWord_toffoli, permMat_mul]
          rfl
        · funext u
          dsimp only [Equiv.trans_apply]
          by_cases hu : u = effFlag N_s q_D b_acc
          · subst hu
            simp only [π_x, π_tof, flipBitEquiv, toffoliEquiv, Equiv.coe_fn_mk,
              ↓reduceIte, Function.update_self, Function.update_of_ne hne_ym_cmp,
              Function.update_of_ne hne_fl_cmp]
            rcases qbit_cases'' (z (effCmpOut N_s q_D b_acc)) with h | h <;> simp [h]
          · simp only [Function.update_of_ne hu]
            by_cases huc : u = effCmpOut N_s q_D b_acc
            · subst huc
              simp only [π_x, π_tof, flipBitEquiv, toffoliEquiv, Equiv.coe_fn_mk, hne_fl_cmp.symm,
                ↓reduceIte]
              rcases qbit_cases'' (z (effCmpOut N_s q_D b_acc)) with h | h <;> simp [h]
            · simp [π_x, π_tof, flipBitEquiv, toffoliEquiv, hu, huc]
  obtain ⟨π_t, hπt_eval, hπt_clean⟩ := hw_t
  -- Combine `w_y† ++ w_u† ++ w_t ++ w_u ++ w_y`
  let π := (((π_y.trans π_u).trans π_t).trans π_u.symm).trans π_y.symm
  refine ⟨π, ?_, ?_⟩
  · dsimp only [effFlipYWord]
    rw [evalCliffordTWord_append, evalCliffordTWord_append, evalCliffordTWord_append,
      evalCliffordTWord_append, evalCliffordTWord_adjoint, evalCliffordTWord_adjoint,
      hπy_eval, hπu_eval, hπt_eval, permMat_conjTranspose, permMat_conjTranspose,
      permMat_mul, permMat_mul, permMat_mul, permMat_mul]
    congr 1
  · intro x hcl
    rcases hcl with ⟨hyAnc, hyM, hkR, hcmp, hbor, hs1, hs2⟩
    let cond_y : Prop := qubitVecEquivFin q_D (fun r => x (yReg r)) = y
    let u_val : ℕ := qubitVecToNat (fun r => x (effURegEmb N_s q_D b_acc r))
    let cond_u : Prop := if flipOnReject then acc y ≤ u_val else u_val < acc y
    let x' := Function.update x (effFlag N_s q_D b_acc)
      (if cond_y ∧ cond_u then 1 - x (effFlag N_s q_D b_acc) else x (effFlag N_s q_D b_acc))
    have hmatch_iff : (∀ r : Fin q_D, x (yReg r) = (qubitVecEquivFin q_D).symm y r) ↔ cond_y := by
      constructor
      · intro h; dsimp only [cond_y]
        have heq : (fun r => x (yReg r)) = (qubitVecEquivFin q_D).symm y := funext h
        rw [heq, Equiv.apply_symm_apply]
      · intro h r; rw [← h]
        exact (congrFun ((qubitVecEquivFin q_D).symm_apply_apply (fun r => x (yReg r))) r).symm
    have hne_fl_yAnc : ∀ r, effFlag N_s q_D b_acc ≠ effYAncEmb N_s q_D b_acc r :=
      offsetEmb_ne_wire _ _ (Or.inl (by omega))
    have hne_fl_yM : effFlag N_s q_D b_acc ≠ effYMatch N_s q_D b_acc := by
      intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
    have hne_fl_k : ∀ r, effFlag N_s q_D b_acc ≠ effKRegEmb N_s q_D b_acc r :=
      offsetEmb_ne_wire _ _ (Or.inl (by omega))
    have hne_fl_cmp : effFlag N_s q_D b_acc ≠ effCmpOut N_s q_D b_acc := by
      intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
    have hne_fl_bor : ∀ r, effFlag N_s q_D b_acc ≠ effBorEmb N_s q_D b_acc r :=
      offsetEmb_ne_wire _ _ (Or.inl (by omega))
    have hne_fl_s1 : effFlag N_s q_D b_acc ≠ effS1 N_s q_D b_acc := by
      intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
    have hne_fl_s2 : effFlag N_s q_D b_acc ≠ effS2 N_s q_D b_acc := by
      intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
    have hne_fl_u : ∀ r, effFlag N_s q_D b_acc ≠ effURegEmb N_s q_D b_acc r :=
      offsetEmb_ne_wire _ _ (Or.inr (by omega))
    have hne_fl_yReg : ∀ r, effFlag N_s q_D b_acc ≠ yReg r := fun r h => by
      have hv := congrArg Fin.val h
      simp only [Function.Embedding.trans_apply, offsetEmb_apply, yReg] at hv
      have hr := (yEmb r).isLt; omega
    have hne_yM_k : ∀ r, effYMatch N_s q_D b_acc ≠ effKRegEmb N_s q_D b_acc r :=
      offsetEmb_ne_wire _ _ (Or.inl (by omega))
    have hne_yM_bor : ∀ r, effYMatch N_s q_D b_acc ≠ effBorEmb N_s q_D b_acc r :=
      offsetEmb_ne_wire _ _ (Or.inl (by omega))
    have hne_yM_s1 : effYMatch N_s q_D b_acc ≠ effS1 N_s q_D b_acc := by
      intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
    have hne_yM_s2 : effYMatch N_s q_D b_acc ≠ effS2 N_s q_D b_acc := by
      intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
    have hne_yM_u : ∀ r, effYMatch N_s q_D b_acc ≠ effURegEmb N_s q_D b_acc r :=
      offsetEmb_ne_wire _ _ (Or.inr (by omega))
    have hne_yM_cmp : effYMatch N_s q_D b_acc ≠ effCmpOut N_s q_D b_acc := by
      intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
    -- Compute `π_u (π_y x)` and `π_u (π_y x')`, then show `π_t (π_u (π_y x)) = π_u (π_y x')`!
    have hpy_x : π_y x = Function.update x (effYMatch N_s q_D b_acc) (if cond_y then 1 else 0) := by
      rw [hπy_clean x hyAnc, hyM]
      congr 1; by_cases hc : cond_y
      · rw [ite_pos'' (hmatch_iff.mpr hc), ite_pos'' hc]; decide
      · rw [ite_neg'' (mt hmatch_iff.mp hc), ite_neg'' hc]
    have hpy_x' : π_y x' = Function.update x' (effYMatch N_s q_D b_acc) (if cond_y then 1 else 0) := by
      have hcl' : ∀ r, x' (effYAncEmb N_s q_D b_acc r) = 0 := fun r => by
        simp [x', (hne_fl_yAnc r).symm, hyAnc r]
      have hyM' : x' (effYMatch N_s q_D b_acc) = 0 := by
        simp [x', hne_fl_yM.symm, hyM]
      rw [hπy_clean x' hcl', hyM']
      have hsame_y : (∀ r : Fin q_D, x' (yReg r) = (qubitVecEquivFin q_D).symm y r) ↔ cond_y := by
        have h1 : ∀ r, x' (yReg r) = x (yReg r) := fun r => by simp [x', (hne_fl_yReg r).symm]
        simp_rw [h1]; exact hmatch_iff
      congr 1; by_cases hc : cond_y
      · rw [ite_pos'' (hsame_y.mpr hc), ite_pos'' hc]; decide
      · rw [ite_neg'' (mt hsame_y.mp hc), ite_neg'' hc]
    have hpu_x : π_u (π_y x) = Function.update (π_y x) (effCmpOut N_s q_D b_acc)
        (if u_val < acc y then 1 else 0) := by
      rw [hπu_clean (π_y x)
        (fun r => by rw [hpy_x, Function.update_of_ne (hne_yM_k r).symm, hkR r])
        (fun r => by rw [hpy_x, Function.update_of_ne (hne_yM_bor r).symm, hbor r])
        (by rw [hpy_x, Function.update_of_ne hne_yM_s1.symm, hs1])
        (by rw [hpy_x, Function.update_of_ne hne_yM_s2.symm, hs2])]
      have hu_eq : (fun r => π_y x (effURegEmb N_s q_D b_acc r)) = fun r => x (effURegEmb N_s q_D b_acc r) :=
        funext fun r => by rw [hpy_x, Function.update_of_ne (hne_yM_u r).symm]
      have hcmp_eq : π_y x (effCmpOut N_s q_D b_acc) = 0 := by
        rw [hpy_x, Function.update_of_ne hne_yM_cmp.symm, hcmp]
      rw [hu_eq, hcmp_eq]; rfl
    have hpu_x' : π_u (π_y x') = Function.update (π_y x') (effCmpOut N_s q_D b_acc)
        (if u_val < acc y then 1 else 0) := by
      rw [hπu_clean (π_y x')
        (fun r => by rw [hpy_x', Function.update_of_ne (hne_yM_k r).symm]; simp [x', (hne_fl_k r).symm, hkR r])
        (fun r => by rw [hpy_x', Function.update_of_ne (hne_yM_bor r).symm]; simp [x', (hne_fl_bor r).symm, hbor r])
        (by rw [hpy_x', Function.update_of_ne hne_yM_s1.symm]; simp [x', hne_fl_s1.symm, hs1])
        (by rw [hpy_x', Function.update_of_ne hne_yM_s2.symm]; simp [x', hne_fl_s2.symm, hs2])]
      have hu_eq : (fun r => π_y x' (effURegEmb N_s q_D b_acc r)) = fun r => x (effURegEmb N_s q_D b_acc r) :=
        funext fun r => by rw [hpy_x', Function.update_of_ne (hne_yM_u r).symm]; simp [x', (hne_fl_u r).symm]
      have hcmp_eq : π_y x' (effCmpOut N_s q_D b_acc) = 0 := by
        rw [hpy_x', Function.update_of_ne hne_yM_cmp.symm]; simp [x', hne_fl_cmp.symm, hcmp]
      rw [hu_eq, hcmp_eq]; rfl
    have hact : π_t (π_u (π_y x)) = π_u (π_y x') := by
      rw [hπt_clean (π_u (π_y x)), hpu_x, hpu_x', hpy_x, hpy_x']
      funext u
      by_cases hu : u = effFlag N_s q_D b_acc
      · subst hu
        simp only [Function.update_self, Function.update_of_ne hne_fl_cmp,
          Function.update_of_ne hne_fl_yM, Function.update_of_ne hne_yM_cmp, x']
        have hcond_iff :
            ((if cond_y then (1 : Qubit) else 0) = 1 ∧
              (if flipOnReject then (if u_val < acc y then (1 : Qubit) else 0) = 0
               else (if u_val < acc y then (1 : Qubit) else 0) = 1)) ↔ (cond_y ∧ cond_u) := by
          dsimp only [cond_u]
          cases flipOnReject with
          | true =>
              simp only [↓reduceIte]
              by_cases hc : cond_y <;> by_cases hlt : u_val < acc y
              · simp [hc, hlt, show ¬ acc y ≤ u_val by omega]
              · simp [hc, hlt, show acc y ≤ u_val by omega]
              · simp [hc]
              · simp [hc]
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              by_cases hc : cond_y <;> by_cases hlt : u_val < acc y <;> simp [hc, hlt]
        by_cases hcc : cond_y ∧ cond_u
        · rw [ite_pos'' (hcond_iff.mpr hcc), ite_pos'' hcc]
        · rw [ite_neg'' (mt hcond_iff.mp hcc), ite_neg'' hcc]
      · simp only [Function.update_of_ne hu]
        by_cases huc : u = effCmpOut N_s q_D b_acc
        · subst huc; simp
        · simp only [Function.update_of_ne huc]
          by_cases huy : u = effYMatch N_s q_D b_acc
          · subst huy; simp
          · simp [x', hu, huy]
    change π_y.symm (π_u.symm (π_t (π_u (π_y x)))) = x'
    rw [hact, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- **Exact Realized Compiled-Effect Block-Encoding Theorem (`evalCliffordTWord_compiledEffectWord`):**
    For ANY realized sampler Clifford+T word `w_samp` (`V_samp = reindexMat e_s (evalCliffordTWord w_samp)`),
    ANY `b_acc : ℕ`, and ANY acceptance table `acc : Fin (2 ^ q_D) → ℕ` (`∀ y, acc y ≤ 2 ^ b_acc`):
    1. `compiledEffectWord` has length `≤ 2 * w_samp.length + 2 * b_acc + 2 ^ q_D * (108 * q_D + 120 * b_acc + 51)`,
    2. Uses `effExtraWidth q_D b_acc = 3 * b_acc + q_D + 6` clean extra ancillas,
    3. Reuses THAT EXACT SAME `w_samp` to achieve **EXACT (`scale = 1, error = 0`) `IsBlockEncoding`** of
       - `(compiledEffect (M := 1) (b := b_acc) (fun _ => V_samp) (fun _ => hV_samp) (fun _ => acc) 0).mat`
         when `flipOnReject = true`, and
       - `1 - (compiledEffect (M := 1) (b := b_acc) (fun _ => V_samp) (fun _ => hV_samp) (fun _ => acc) 0).mat`
         when `flipOnReject = false`! -/
theorem evalCliffordTWord_compiledEffectWord {w_anc q_D N_s b_acc : ℕ} {d_sys : Type}
    [Fintype d_sys] [DecidableEq d_sys]
    (e_s : (QubitVec w_anc × Fin (2 ^ q_D)) × d_sys ≃ QubitVec N_s)
    (yEmb : Fin q_D ↪ Fin N_s)
    (hyEmb : ∀ av y x r, e_s ((av, y), x) (yEmb r) = (qubitVecEquivFin q_D).symm y r)
    (w_samp : List (CliffordTGate N_s))
    (acc : Fin (2 ^ q_D) → ℕ) (hacc : ∀ y, acc y ≤ 2 ^ b_acc) (flipOnReject : Bool) :
    let V_samp := reindexMat e_s (evalCliffordTWord w_samp)
    have hV_samp : V_samp ∈ Matrix.unitaryGroup ((QubitVec w_anc × Fin (2 ^ q_D)) × d_sys) ℂ :=
      reindexMat_mem_unitary e_s (evalCliffordTWord_mem_unitary w_samp)
    let w_eff := compiledEffectWord (b_acc := b_acc) yEmb w_samp acc flipOnReject
    let U_eff := reindexMat (effSplitEquiv (b_acc := b_acc) e_s) (evalCliffordTWord w_eff)
    let E_mat : Matrix d_sys d_sys ℂ :=
      (compiledEffect (M := 1) (b := b_acc) (fun _ => V_samp) (fun _ => hV_samp) (fun _ => acc) 0).mat
    w_eff.length ≤ 2 * w_samp.length + 2 * b_acc + 2 ^ q_D * (108 * q_D + 120 * b_acc + 51) ∧
    effExtraWidth q_D b_acc = 3 * b_acc + q_D + 6 ∧
    IsBlockEncoding U_eff (if flipOnReject then E_mat else 1 - E_mat) 1 0 := by
  intro V_samp hV_samp w_eff U_eff E_mat
  refine ⟨compiledEffectWord_length_le yEmb w_samp acc flipOnReject, effExtraWidth_formula q_D b_acc,
    reindexMat_mem_unitary _ (evalCliffordTWord_mem_unitary _), ?_⟩
  suffices hzb : zeroBlock U_eff = if flipOnReject then E_mat else 1 - E_mat by
    rw [hzb, Complex.ofReal_one, one_smul, sub_self, norm_zero]
  -- 1. Compose `effFlipYWord y` over `L : List (Fin (2 ^ q_D))`
  let yReg : Fin q_D ↪ Fin (effTotal N_s q_D b_acc) := yEmb.trans (effSampEmb N_s q_D b_acc)
  have hflip_list : ∀ (L : List (Fin (2 ^ q_D))), L.Nodup →
      ∃ π : QubitVec (effTotal N_s q_D b_acc) ≃ QubitVec (effTotal N_s q_D b_acc),
        evalCliffordTWord (L.flatMap (effFlipYWord (b_acc := b_acc) yEmb acc flipOnReject)) = permMat π ∧
        ∀ x : QubitVec (effTotal N_s q_D b_acc), effScratchClean x →
          let y_x := qubitVecEquivFin q_D (fun r => x (yReg r))
          let u_x := qubitVecToNat (fun r => x (effURegEmb N_s q_D b_acc r))
          let cond_u : Prop := if flipOnReject then acc y_x ≤ u_x else u_x < acc y_x
          π x = Function.update x (effFlag N_s q_D b_acc)
            (if y_x ∈ L ∧ cond_u then 1 - x (effFlag N_s q_D b_acc) else x (effFlag N_s q_D b_acc)) := by
    intro L hnd
    induction L with
    | nil =>
        refine ⟨Equiv.refl _, by simp [evalCliffordTWord, permMat_one], fun x _ => by simp⟩
    | cons y0 rest ih =>
        rw [List.nodup_cons] at hnd
        obtain ⟨π_r, hπr_eval, hπr_clean⟩ := ih hnd.2
        obtain ⟨π_0, hπ0_eval, hπ0_clean⟩ :=
          evalCliffordTWord_effFlipYWord yEmb acc hacc flipOnReject y0
        refine ⟨π_r.trans π_0, ?_, ?_⟩
        · rw [List.flatMap_cons, evalCliffordTWord_append, hπ0_eval, hπr_eval, permMat_mul]
        · intro x hcl
          dsimp only [Equiv.trans_apply]
          have hxr := hπr_clean x hcl
          have hne_fl_yAnc : ∀ r, effFlag N_s q_D b_acc ≠ effYAncEmb N_s q_D b_acc r :=
            offsetEmb_ne_wire _ _ (Or.inl (by omega))
          have hne_fl_yM : effFlag N_s q_D b_acc ≠ effYMatch N_s q_D b_acc := by
            intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
          have hne_fl_k : ∀ r, effFlag N_s q_D b_acc ≠ effKRegEmb N_s q_D b_acc r :=
            offsetEmb_ne_wire _ _ (Or.inl (by omega))
          have hne_fl_cmp : effFlag N_s q_D b_acc ≠ effCmpOut N_s q_D b_acc := by
            intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
          have hne_fl_bor : ∀ r, effFlag N_s q_D b_acc ≠ effBorEmb N_s q_D b_acc r :=
            offsetEmb_ne_wire _ _ (Or.inl (by omega))
          have hne_fl_s1 : effFlag N_s q_D b_acc ≠ effS1 N_s q_D b_acc := by
            intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
          have hne_fl_s2 : effFlag N_s q_D b_acc ≠ effS2 N_s q_D b_acc := by
            intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
          have hne_fl_u : ∀ r, effFlag N_s q_D b_acc ≠ effURegEmb N_s q_D b_acc r :=
            offsetEmb_ne_wire _ _ (Or.inr (by omega))
          have hne_fl_yReg : ∀ r, effFlag N_s q_D b_acc ≠ yReg r := fun r h => by
            have hv := congrArg Fin.val h
            simp only [Function.Embedding.trans_apply, offsetEmb_apply, yReg] at hv
            have hr := (yEmb r).isLt; omega
          have hcl_r : effScratchClean (π_r x) := by
            rcases hcl with ⟨h1, h2, h3, h4, h5, h6, h7⟩
            rw [hxr]
            exact ⟨fun r => by simp [(hne_fl_yAnc r).symm, h1 r],
              by simp [hne_fl_yM.symm, h2],
              fun r => by simp [(hne_fl_k r).symm, h3 r],
              by simp [hne_fl_cmp.symm, h4],
              fun r => by simp [(hne_fl_bor r).symm, h5 r],
              by simp [hne_fl_s1.symm, h6],
              by simp [hne_fl_s2.symm, h7]⟩
          rw [hπ0_clean (π_r x) hcl_r, hxr]
          have hy_same : ∀ v : Qubit, (fun r => Function.update x (effFlag N_s q_D b_acc) v (yReg r)) =
              fun r => x (yReg r) := fun v => funext fun r => Function.update_of_ne (hne_fl_yReg r).symm v x
          have hu_same : ∀ v : Qubit, (fun r => Function.update x (effFlag N_s q_D b_acc) v (effURegEmb N_s q_D b_acc r)) =
              fun r => x (effURegEmb N_s q_D b_acc r) := fun v => funext fun r => Function.update_of_ne (hne_fl_u r).symm v x
          rw [hy_same, hu_same, Function.update_idem, Function.update_self]
          congr 1
          set y_x := qubitVecEquivFin q_D (fun r => x (yReg r))
          set u_x := qubitVecToNat (fun r => x (effURegEmb N_s q_D b_acc r))
          by_cases hy0 : y_x = y0
          · subst hy0
            simp only [hnd.1, false_and, ↓reduceIte, List.mem_cons_self, true_and]
          · simp only [hy0, false_and, ↓reduceIte, List.mem_cons, false_or]
  obtain ⟨π_flip, hπflip_eval, hπflip_clean⟩ := hflip_list (List.finRange (2 ^ q_D)) (List.nodup_finRange _)
  -- 2. Evaluate `zeroBlock U_eff` via `Fᴴ * permMat π_flip * F`!
  let w_F := embedCliffordTWord (effSampEmb N_s q_D b_acc) w_samp ++
    hadamardLayerWord (effURegEmb N_s q_D b_acc)
  let F := evalCliffordTWord w_F
  have hF_col0 : ∀ (x : d_sys) (v : QubitVec (effTotal N_s q_D b_acc)),
      F v (effSplitEquiv (b_acc := b_acc) e_s (((0, 0), 0), x)) =
        if v (effFlag N_s q_D b_acc) = 0 ∧ effScratchClean v then
          let sv := (splitAddEquiv N_s (effExtraWidth q_D b_acc)).symm v
          V_samp (e_s.symm sv.1) ((0, 0), x) * (((Real.sqrt ((2 ^ b_acc : ℕ) : ℝ))⁻¹ : ℝ) : ℂ)
        else 0 := by
    intro x v
    let z0 := effSplitEquiv (b_acc := b_acc) e_s (((0, 0), 0), x)
    have hF_mul : F = liftSubsetMat (effSampEmb N_s q_D b_acc) (evalCliffordTWord w_samp) *
        evalCliffordTWord (hadamardLayerWord (effURegEmb N_s q_D b_acc)) := by
      dsimp only [F, w_F]; rw [evalCliffordTWord_append, evalCliffordTWord_embed]
    rw [hF_mul, Matrix.mul_apply]
    -- Intermediate `w` must match `v` outside `effSampEmb`, and `z0` outside `effURegEmb`!
    let w_mid : QubitVec (effTotal N_s q_D b_acc) :=
      fun u => if u.val < N_s then z0 u else v u
    have hmid_only : ∀ w : QubitVec (effTotal N_s q_D b_acc), w ≠ w_mid →
        liftSubsetMat (effSampEmb N_s q_D b_acc) (evalCliffordTWord w_samp) v w *
          evalCliffordTWord (hadamardLayerWord (effURegEmb N_s q_D b_acc)) w z0 = 0 := by
      intro w hw
      by_cases h1 : ∀ u, u ∉ Set.range (effSampEmb N_s q_D b_acc) → v u = w u
      · by_cases h2 : ∀ u, u ∉ Set.range (effURegEmb N_s q_D b_acc) → w u = z0 u
        · exfalso; apply hw; funext u
          by_cases hlt : u.val < N_s
          · simp only [w_mid, hlt, ↓reduceIte]
            exact h2 u fun ⟨r, hr⟩ => by
              have hv := congrArg Fin.val hr; rw [offsetEmb_apply] at hv; omega
          · simp only [w_mid, hlt, ↓reduceIte]
            exact (h1 u fun ⟨r, hr⟩ => by
              have hv := congrArg Fin.val hr; rw [offsetEmb_apply] at hv; have := r.isLt; omega).symm
        · rw [evalCliffordTWord_hadamardLayer _ (effURegEmb N_s q_D b_acc).injective, ite_neg'' h2, mul_zero]
      · simp only [liftSubsetMat, ite_neg'' h1, zero_mul]
    rw [Finset.sum_eq_single w_mid (fun w _ hw => hmid_only w hw) (by simp)]
    have h1_out : ∀ u, u ∉ Set.range (effSampEmb N_s q_D b_acc) → v u = w_mid u := fun u hu => by
      have hnl : ¬ u.val < N_s := fun hlt => hu ⟨⟨u.val, hlt⟩, Fin.ext (by rw [offsetEmb_apply]; simp)⟩
      simp [w_mid, hnl]
    have h2_out_iff : (∀ u, u ∉ Set.range (effURegEmb N_s q_D b_acc) → w_mid u = z0 u) ↔
        (v (effFlag N_s q_D b_acc) = 0 ∧ effScratchClean v) := by
      have hz0_ge : ∀ u : Fin (effTotal N_s q_D b_acc), ¬ u.val < N_s → z0 u = 0 := fun u hu => by
        simp [z0, effSplitEquiv, splitAddEquiv, hu]
      constructor
      · intro h
        have hget : ∀ u : Fin (effTotal N_s q_D b_acc), N_s + b_acc ≤ u.val → v u = 0 := fun u hu => by
          have hnotu : u ∉ Set.range (effURegEmb N_s q_D b_acc) := fun ⟨r, hr⟩ => by
            have hv := congrArg Fin.val hr; rw [offsetEmb_apply] at hv; have := r.isLt; omega
          have h1 := h u hnotu
          have hnl : ¬ u.val < N_s := by omega
          rw [show w_mid u = v u by simp [w_mid, hnl], hz0_ge u hnl] at h1
          exact h1
        exact ⟨hget _ (by simp),
          ⟨fun r => hget _ (by rw [offsetEmb_apply]; omega),
           hget _ (by simp; omega),
           fun r => hget _ (by rw [offsetEmb_apply]; omega),
           hget _ (by simp; omega),
           fun r => hget _ (by rw [offsetEmb_apply]; omega),
           hget _ (by simp; omega),
           hget _ (by simp; omega)⟩⟩
      · rintro ⟨hfl, ⟨hyA, hyM, hkR, hcmp, hbor, hs1, hs2⟩⟩ u hu
        by_cases hlt : u.val < N_s
        · simp [w_mid, hlt]
        · rw [show w_mid u = v u by simp [w_mid, hlt], hz0_ge u hlt]
          have hge : N_s + b_acc ≤ u.val := by
            by_contra hlt2
            apply hu; refine ⟨⟨u.val - N_s, by omega⟩, Fin.ext ?_⟩
            rw [offsetEmb_apply]; dsimp only; omega
          by_cases h1 : u.val = N_s + b_acc
          · exact (show u = effFlag N_s q_D b_acc from Fin.ext h1) ▸ hfl
          · by_cases h2 : u.val < N_s + b_acc + 1 + q_D
            · exact (show u = effYAncEmb N_s q_D b_acc ⟨u.val - (N_s + b_acc + 1), by omega⟩ from
                Fin.ext (by rw [offsetEmb_apply]; dsimp only; omega)) ▸ hyA _
            · by_cases h3 : u.val = N_s + b_acc + 1 + q_D
              · exact (show u = effYMatch N_s q_D b_acc from Fin.ext h3) ▸ hyM
              · by_cases h4 : u.val < N_s + b_acc + 1 + q_D + 1 + b_acc
                · exact (show u = effKRegEmb N_s q_D b_acc ⟨u.val - (N_s + b_acc + 1 + q_D + 1), by omega⟩ from
                    Fin.ext (by rw [offsetEmb_apply]; dsimp only; omega)) ▸ hkR _
                · by_cases h5 : u.val = N_s + b_acc + 1 + q_D + 1 + b_acc
                  · exact (show u = effCmpOut N_s q_D b_acc from Fin.ext h5) ▸ hcmp
                  · by_cases h6 : u.val < N_s + b_acc + 1 + q_D + 1 + b_acc + 1 + (b_acc + 1)
                    · exact (show u = effBorEmb N_s q_D b_acc ⟨u.val - (N_s + b_acc + 1 + q_D + 1 + b_acc + 1), by omega⟩ from
                        Fin.ext (by rw [offsetEmb_apply]; dsimp only; omega)) ▸ hbor _
                    · by_cases h7 : u.val = N_s + b_acc + 1 + q_D + 1 + b_acc + 1 + (b_acc + 1)
                      · exact (show u = effS1 N_s q_D b_acc from Fin.ext h7) ▸ hs1
                      · have hu_lt := u.isLt; unfold effTotal effExtraWidth at hu_lt
                        exact (show u = effS2 N_s q_D b_acc from Fin.ext (by dsimp only [effS2]; omega)) ▸ hs2
    rw [evalCliffordTWord_hadamardLayer _ (effURegEmb N_s q_D b_acc).injective]
    by_cases hclean : v (effFlag N_s q_D b_acc) = 0 ∧ effScratchClean v
    · rw [ite_pos'' hclean, ite_pos'' (h2_out_iff.mpr hclean)]
      simp only [liftSubsetMat, ite_pos'' h1_out]
      have hz0_u : ∀ r : Fin b_acc, z0 (effURegEmb N_s q_D b_acc r) = 0 := fun r => by
        have hnl : ¬ (effURegEmb N_s q_D b_acc r).val < N_s := by rw [offsetEmb_apply]; omega
        simp [z0, effSplitEquiv, splitAddEquiv, hnl]
      have hpow0 : ∑ r : Fin b_acc, (w_mid (effURegEmb N_s q_D b_acc r)).val *
          (z0 (effURegEmb N_s q_D b_acc r)).val = 0 :=
        Finset.sum_eq_zero fun r _ => by rw [hz0_u r]; simp
      rw [hpow0, pow_zero, mul_one]
      have hv_samp : (fun r : Fin N_s => v (effSampEmb N_s q_D b_acc r)) =
          ((splitAddEquiv N_s (effExtraWidth q_D b_acc)).symm v).1 := funext fun r => by
        dsimp only [splitAddEquiv, Equiv.coe_fn_symm_mk]
        congr 1; exact Fin.ext (by rw [offsetEmb_apply]; simp)
      have hw_samp : (fun r : Fin N_s => w_mid (effSampEmb N_s q_D b_acc r)) = e_s ((0, 0), x) := funext fun r => by
        have hlt : (effSampEmb N_s q_D b_acc r).val < N_s := by rw [offsetEmb_apply]; simp
        simp [w_mid, z0, effSplitEquiv, splitAddEquiv, offsetEmb_apply]
      rw [hv_samp, hw_samp]
      dsimp only [V_samp, reindexMat]; rw [Equiv.apply_symm_apply]
    · rw [ite_neg'' hclean, ite_neg'' (mt h2_out_iff.mp hclean), mul_zero]
  -- 3. Compute `zeroBlock U_eff x₁ x₂` entrywise!
  ext x₁ x₂
  change (evalCliffordTWord w_eff)
    (effSplitEquiv (b_acc := b_acc) e_s (((0, 0), 0), x₁))
    (effSplitEquiv (b_acc := b_acc) e_s (((0, 0), 0), x₂)) = _
  have hw_eval : evalCliffordTWord w_eff = Fᴴ * permMat π_flip * F := by
    dsimp only [w_eff, compiledEffectWord, F, w_F]
    rw [evalCliffordTWord_append, evalCliffordTWord_append, evalCliffordTWord_adjoint, hπflip_eval]
  rw [hw_eval, Matrix.mul_assoc, Matrix.mul_apply]
  have hterm : ∀ v : QubitVec (effTotal N_s q_D b_acc),
      Fᴴ (effSplitEquiv (b_acc := b_acc) e_s (((0, 0), 0), x₁)) v *
        (permMat π_flip * F) v (effSplitEquiv (b_acc := b_acc) e_s (((0, 0), 0), x₂)) =
      if v (effFlag N_s q_D b_acc) = 0 ∧ effScratchClean v ∧
          (let y_v := qubitVecEquivFin q_D (fun r => v (yReg r))
           let u_v := qubitVecToNat (fun r => v (effURegEmb N_s q_D b_acc r))
           if flipOnReject then u_v < acc y_v else acc y_v ≤ u_v) then
        let sv := (splitAddEquiv N_s (effExtraWidth q_D b_acc)).symm v
        star (V_samp (e_s.symm sv.1) ((0, 0), x₁)) * V_samp (e_s.symm sv.1) ((0, 0), x₂) *
          (((2 ^ b_acc : ℕ) : ℝ)⁻¹ : ℂ)
      else 0 := by
    intro v
    rw [Matrix.conjTranspose_apply, hF_col0 x₁ v]
    -- `(permMat π_flip * F) v z₂ = F (π_flip.symm v) z₂`
    have hpf : (permMat π_flip * F) v (effSplitEquiv (b_acc := b_acc) e_s (((0, 0), 0), x₂)) =
        F (π_flip.symm v) (effSplitEquiv (b_acc := b_acc) e_s (((0, 0), 0), x₂)) := by
      rw [Matrix.mul_apply, Finset.sum_eq_single (π_flip.symm v)]
      · simp [permMat]
      · intro w _ hw; have hne : v ≠ π_flip w := fun h => hw (by rw [h, Equiv.symm_apply_apply])
        simp [permMat, hne]
      · simp
    rw [hpf]
    by_cases hcl : v (effFlag N_s q_D b_acc) = 0 ∧ effScratchClean v
    · rw [ite_pos'' hcl]
      have hflip_v := hπflip_clean v hcl.2
      simp only [List.mem_finRange, true_and] at hflip_v
      set y_v := qubitVecEquivFin q_D (fun r => v (yReg r))
      set u_v := qubitVecToNat (fun r => v (effURegEmb N_s q_D b_acc r))
      by_cases hkeep : if flipOnReject then u_v < acc y_v else acc y_v ≤ u_v
      · have hnot_flip : ¬ (if flipOnReject then acc y_v ≤ u_v else u_v < acc y_v) := by
          cases flipOnReject <;> simp_all
        have hfix : π_flip v = v := by
          rw [hflip_v, ite_neg'' hnot_flip]; exact Function.update_eq_self _ _
        have hsymm_fix : π_flip.symm v = v := by
          conv_lhs => rw [← hfix]
          exact Equiv.symm_apply_apply π_flip v
        rw [hsymm_fix, hF_col0 x₂ v, ite_pos'' hcl, ite_pos'' ⟨hcl.1, hcl.2, hkeep⟩]
        have hsq : star ((((Real.sqrt ((2 ^ b_acc : ℕ) : ℝ))⁻¹ : ℝ) : ℂ)) *
            (((Real.sqrt ((2 ^ b_acc : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) = (((2 ^ b_acc : ℕ) : ℝ)⁻¹ : ℂ) := by
          rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
            Real.mul_self_sqrt (by positivity), Complex.ofReal_inv]
        rw [star_mul, ← hsq]; ring
      · have hdo_flip : if flipOnReject then acc y_v ≤ u_v else u_v < acc y_v := by
          cases flipOnReject <;> simp_all
        -- `π_flip` flips `effFlag` of `v` from `0` to `1`, and is involutive on `effScratchClean`, so `π_flip.symm v` has `effFlag = 1`!
        let v1 := Function.update v (effFlag N_s q_D b_acc) 1
        have hv1_cl : effScratchClean v1 := by
          rcases hcl.2 with ⟨h1, h2, h3, h4, h5, h6, h7⟩
          have hne_yAnc : ∀ r, effFlag N_s q_D b_acc ≠ effYAncEmb N_s q_D b_acc r :=
            offsetEmb_ne_wire _ _ (Or.inl (by omega))
          have hne_yM : effFlag N_s q_D b_acc ≠ effYMatch N_s q_D b_acc := by
            intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
          have hne_k : ∀ r, effFlag N_s q_D b_acc ≠ effKRegEmb N_s q_D b_acc r :=
            offsetEmb_ne_wire _ _ (Or.inl (by omega))
          have hne_cmp : effFlag N_s q_D b_acc ≠ effCmpOut N_s q_D b_acc := by
            intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
          have hne_bor : ∀ r, effFlag N_s q_D b_acc ≠ effBorEmb N_s q_D b_acc r :=
            offsetEmb_ne_wire _ _ (Or.inl (by omega))
          have hne_s1 : effFlag N_s q_D b_acc ≠ effS1 N_s q_D b_acc := by
            intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
          have hne_s2 : effFlag N_s q_D b_acc ≠ effS2 N_s q_D b_acc := by
            intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
          exact ⟨fun r => by simp [v1, (hne_yAnc r).symm, h1 r],
            by simp [v1, hne_yM.symm, h2],
            fun r => by simp [v1, (hne_k r).symm, h3 r],
            by simp [v1, hne_cmp.symm, h4],
            fun r => by simp [v1, (hne_bor r).symm, h5 r],
            by simp [v1, hne_s1.symm, h6],
            by simp [v1, hne_s2.symm, h7]⟩
        have hflip_v1 : π_flip v1 = v := by
          have hf1 := hπflip_clean v1 hv1_cl
          simp only [List.mem_finRange, true_and] at hf1
          have hy1 : (fun r => v1 (yReg r)) = fun r => v (yReg r) := funext fun r => by
            have hne : effFlag N_s q_D b_acc ≠ yReg r := fun h => by
              have hv := congrArg Fin.val h
              simp only [Function.Embedding.trans_apply, offsetEmb_apply, yReg] at hv
              have hr := (yEmb r).isLt; omega
            simp [v1, hne.symm]
          have hu1 : (fun r => v1 (effURegEmb N_s q_D b_acc r)) = fun r => v (effURegEmb N_s q_D b_acc r) :=
            funext fun r => by
              have hne : effFlag N_s q_D b_acc ≠ effURegEmb N_s q_D b_acc r := fun h => by
                have hv := congrArg Fin.val h; rw [offsetEmb_apply] at hv; dsimp only at hv
                have := r.isLt; omega
              simp [v1, hne.symm]
          rw [hf1, hy1, hu1, ite_pos'' hdo_flip]
          dsimp only [v1]
          rw [Function.update_self, Function.update_idem, show (1 : Qubit) - 1 = 0 by decide, ← hcl.1]
          exact Function.update_eq_self _ _
        have hsymm_v : π_flip.symm v = v1 := by
          conv_lhs => rw [← hflip_v1]
          exact Equiv.symm_apply_apply π_flip v1
        have hfl1 : v1 (effFlag N_s q_D b_acc) ≠ 0 := by simp [v1]
        rw [hsymm_v, hF_col0 x₂ v1, ite_neg'' (fun h => hfl1 h.1),
          ite_neg'' (fun h => hkeep h.2.2), mul_zero]
    · rw [ite_neg'' hcl, ite_neg'' (fun h => hcl ⟨h.1, h.2.1⟩), star_zero, zero_mul]
  refine (Finset.sum_congr rfl fun v _ => hterm v).trans ?_
  -- Reindex sum over `v : QubitVec (effTotal ...)` via `effSplitEquiv e_s`!
  rw [← Equiv.sum_comp (effSplitEquiv (b_acc := b_acc) e_s)]
  simp only [Fintype.sum_prod_type]
  -- Extract the exact clean-`ex` fiber (only `u : Fin (2 ^ b_acc)` varies, all other bits of `ex` are `0`!)
  let mkEx : QubitVec b_acc → QubitVec (effExtraWidth q_D b_acc) :=
    fun uv r => if h : r.val < b_acc then uv ⟨r.val, h⟩ else 0
  have hclean_ex_iff : ∀ (av : QubitVec w_anc) (y : Fin (2 ^ q_D)) (ex : QubitVec (effExtraWidth q_D b_acc)) (z : d_sys),
      let v := effSplitEquiv (b_acc := b_acc) e_s (((av, y), ex), z)
      (v (effFlag N_s q_D b_acc) = 0 ∧ effScratchClean v) ↔
        ex = mkEx (fun r => ex ⟨r.val, by unfold effExtraWidth; have := r.isLt; omega⟩) := by
    intro av y ex z v
    have hv_ex : ∀ r : Fin (effExtraWidth q_D b_acc),
        v ⟨N_s + r.val, by unfold effTotal; omega⟩ = ex r := fun r => by
      change (if h : (N_s + r.val) < N_s then _ else ex ⟨N_s + r.val - N_s, _⟩) = ex r
      have hnl : ¬ (N_s + r.val) < N_s := by omega
      simp only [hnl, ↓reduceDIte]
      congr 1; exact Fin.ext (by dsimp only; omega)
    constructor
    · rintro ⟨hfl, ⟨hyA, hyM, hkR, hcmp, hbor, hs1, hs2⟩⟩
      funext r
      by_cases hlt : r.val < b_acc
      · simp only [mkEx, hlt, ↓reduceDIte]
      · simp only [mkEx, hlt, ↓reduceDIte]
        rw [← hv_ex r]
        by_cases h1 : r.val = b_acc
        · exact (show (⟨N_s + r.val, _⟩ : Fin (effTotal N_s q_D b_acc)) = effFlag N_s q_D b_acc from
            Fin.ext (by dsimp only; omega)) ▸ hfl
        · by_cases h2 : r.val < b_acc + 1 + q_D
          · exact (show (⟨N_s + r.val, _⟩ : Fin (effTotal N_s q_D b_acc)) =
              effYAncEmb N_s q_D b_acc ⟨r.val - (b_acc + 1), by omega⟩ from
              Fin.ext (by rw [offsetEmb_apply]; dsimp only; omega)) ▸ hyA _
          · by_cases h3 : r.val = b_acc + 1 + q_D
            · exact (show (⟨N_s + r.val, _⟩ : Fin (effTotal N_s q_D b_acc)) = effYMatch N_s q_D b_acc from
                Fin.ext (by dsimp only; omega)) ▸ hyM
            · by_cases h4 : r.val < b_acc + 1 + q_D + 1 + b_acc
              · exact (show (⟨N_s + r.val, _⟩ : Fin (effTotal N_s q_D b_acc)) =
                  effKRegEmb N_s q_D b_acc ⟨r.val - (b_acc + 1 + q_D + 1), by omega⟩ from
                  Fin.ext (by rw [offsetEmb_apply]; dsimp only; omega)) ▸ hkR _
              · by_cases h5 : r.val = b_acc + 1 + q_D + 1 + b_acc
                · exact (show (⟨N_s + r.val, _⟩ : Fin (effTotal N_s q_D b_acc)) = effCmpOut N_s q_D b_acc from
                    Fin.ext (by dsimp only; omega)) ▸ hcmp
                · by_cases h6 : r.val < b_acc + 1 + q_D + 1 + b_acc + 1 + (b_acc + 1)
                  · exact (show (⟨N_s + r.val, _⟩ : Fin (effTotal N_s q_D b_acc)) =
                      effBorEmb N_s q_D b_acc ⟨r.val - (b_acc + 1 + q_D + 1 + b_acc + 1), by omega⟩ from
                      Fin.ext (by rw [offsetEmb_apply]; dsimp only; omega)) ▸ hbor _
                  · by_cases h7 : r.val = b_acc + 1 + q_D + 1 + b_acc + 1 + (b_acc + 1)
                    · exact (show (⟨N_s + r.val, _⟩ : Fin (effTotal N_s q_D b_acc)) = effS1 N_s q_D b_acc from
                        Fin.ext (by dsimp only; omega)) ▸ hs1
                    · have hr_lt := r.isLt; unfold effExtraWidth at hr_lt
                      exact (show (⟨N_s + r.val, _⟩ : Fin (effTotal N_s q_D b_acc)) = effS2 N_s q_D b_acc from
                        Fin.ext (by dsimp only; omega)) ▸ hs2
    · intro hex
      have hget : ∀ (u : Fin (effTotal N_s q_D b_acc)), N_s + b_acc ≤ u.val → v u = 0 := fun u hu => by
        have hk : u.val - N_s < effExtraWidth q_D b_acc := by
          have := u.isLt; unfold effTotal at this; omega
        have heq_u : u = ⟨N_s + (u.val - N_s), by unfold effTotal; omega⟩ := Fin.ext (by dsimp only; omega)
        rw [heq_u, hv_ex ⟨u.val - N_s, hk⟩, hex]
        simp [mkEx, show ¬ u.val - N_s < b_acc by omega]
      exact ⟨hget _ (by simp),
        ⟨fun r => hget _ (by rw [offsetEmb_apply]; omega),
         hget _ (by simp; omega),
         fun r => hget _ (by rw [offsetEmb_apply]; omega),
         hget _ (by simp; omega),
         fun r => hget _ (by rw [offsetEmb_apply]; omega),
         hget _ (by simp; omega),
         hget _ (by simp; omega)⟩⟩
  have hmkEx_inj : Function.Injective mkEx := fun u1 u2 h => funext fun r => by
    have hr := congrFun h ⟨r.val, by unfold effExtraWidth; have := r.isLt; omega⟩
    simpa [mkEx, r.isLt] using hr
  -- Collapse the `ex` sum into a sum over `u : Fin (2 ^ b_acc)`!
  have hcollapse : ∀ (av : QubitVec w_anc) (y : Fin (2 ^ q_D)),
      (∑ ex : QubitVec (effExtraWidth q_D b_acc), ∑ z : d_sys,
        let v := effSplitEquiv (b_acc := b_acc) e_s (((av, y), ex), z)
        if v (effFlag N_s q_D b_acc) = 0 ∧ effScratchClean v ∧
            (let y_v := qubitVecEquivFin q_D (fun r => v (yReg r))
             let u_v := qubitVecToNat (fun r => v (effURegEmb N_s q_D b_acc r))
             if flipOnReject then u_v < acc y_v else acc y_v ≤ u_v) then
          let sv := (splitAddEquiv N_s (effExtraWidth q_D b_acc)).symm v
          star (V_samp (e_s.symm sv.1) ((0, 0), x₁)) * V_samp (e_s.symm sv.1) ((0, 0), x₂) *
            (((2 ^ b_acc : ℕ) : ℝ)⁻¹ : ℂ)
        else 0) =
      (((if flipOnReject then (acc y : ℝ) else ((2 ^ b_acc - acc y : ℕ) : ℝ)) / ((2 ^ b_acc : ℕ) : ℝ) : ℝ) : ℂ) *
        ∑ z : d_sys, star (V_samp ((av, y), z) ((0, 0), x₁)) * V_samp ((av, y), z) ((0, 0), x₂) := by
    intro av y
    rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    -- Only `ex ∈ Finset.univ.image mkEx` contribute!
    have hsub : ∀ ex ∈ Finset.univ, ex ∉ Finset.univ.image mkEx →
        (let v := effSplitEquiv (b_acc := b_acc) e_s (((av, y), ex), z)
         if v (effFlag N_s q_D b_acc) = 0 ∧ effScratchClean v ∧
             (let y_v := qubitVecEquivFin q_D (fun r => v (yReg r))
              let u_v := qubitVecToNat (fun r => v (effURegEmb N_s q_D b_acc r))
              if flipOnReject then u_v < acc y_v else acc y_v ≤ u_v) then
           let sv := (splitAddEquiv N_s (effExtraWidth q_D b_acc)).symm v
           star (V_samp (e_s.symm sv.1) ((0, 0), x₁)) * V_samp (e_s.symm sv.1) ((0, 0), x₂) *
             (((2 ^ b_acc : ℕ) : ℝ)⁻¹ : ℂ)
         else 0) = 0 := by
      intro ex _ hnot
      have hnc : ¬ ((effSplitEquiv (b_acc := b_acc) e_s (((av, y), ex), z)) (effFlag N_s q_D b_acc) = 0 ∧
          effScratchClean (effSplitEquiv (b_acc := b_acc) e_s (((av, y), ex), z))) := fun hc => by
        apply hnot
        rw [Finset.mem_image]
        exact ⟨fun r => ex ⟨r.val, by unfold effExtraWidth; have := r.isLt; omega⟩, Finset.mem_univ _,
          ((hclean_ex_iff av y ex z).mp hc).symm⟩
      exact ite_neg'' (fun h => hnc ⟨h.1, h.2.1⟩) _ _
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image mkEx)) hsub,
      Finset.sum_image (fun a _ b _ h => hmkEx_inj h),
      ← Equiv.sum_comp (qubitVecEquivFin b_acc).symm]
    have hterm_u : ∀ u : Fin (2 ^ b_acc),
        (let v := effSplitEquiv (b_acc := b_acc) e_s (((av, y), mkEx ((qubitVecEquivFin b_acc).symm u)), z)
         if v (effFlag N_s q_D b_acc) = 0 ∧ effScratchClean v ∧
             (let y_v := qubitVecEquivFin q_D (fun r => v (yReg r))
              let u_v := qubitVecToNat (fun r => v (effURegEmb N_s q_D b_acc r))
              if flipOnReject then u_v < acc y_v else acc y_v ≤ u_v) then
           let sv := (splitAddEquiv N_s (effExtraWidth q_D b_acc)).symm v
           star (V_samp (e_s.symm sv.1) ((0, 0), x₁)) * V_samp (e_s.symm sv.1) ((0, 0), x₂) *
             (((2 ^ b_acc : ℕ) : ℝ)⁻¹ : ℂ)
         else 0) =
        if (if flipOnReject then u.val < acc y else acc y ≤ u.val) then
          star (V_samp ((av, y), z) ((0, 0), x₁)) * V_samp ((av, y), z) ((0, 0), x₂) *
            (((2 ^ b_acc : ℕ) : ℝ)⁻¹ : ℂ)
        else 0 := fun u => by
      dsimp only
      have hcl_u : effSplitEquiv (b_acc := b_acc) e_s (((av, y), mkEx ((qubitVecEquivFin b_acc).symm u)), z)
          (effFlag N_s q_D b_acc) = 0 ∧
          effScratchClean (effSplitEquiv (b_acc := b_acc) e_s (((av, y), mkEx ((qubitVecEquivFin b_acc).symm u)), z)) :=
        (hclean_ex_iff av y (mkEx ((qubitVecEquivFin b_acc).symm u)) z).mpr (funext fun r => by
          by_cases hlt : r.val < b_acc <;> simp [mkEx, hlt])
      have hy_u : qubitVecEquivFin q_D (fun r => effSplitEquiv (b_acc := b_acc) e_s
          (((av, y), mkEx ((qubitVecEquivFin b_acc).symm u)), z) (yReg r)) = y := by
        have hvec : (fun r => effSplitEquiv (b_acc := b_acc) e_s
            (((av, y), mkEx ((qubitVecEquivFin b_acc).symm u)), z) (yReg r)) = (qubitVecEquivFin q_D).symm y := by
          funext r
          have hlt : (yReg r).val < N_s := by simp [yReg, offsetEmb_apply]
          change (if h : (yReg r).val < N_s then e_s ((av, y), z) ⟨(yReg r).val, h⟩ else _) = _
          simp only [hlt, ↓reduceDIte]
          have hfin : (⟨(yReg r).val, hlt⟩ : Fin N_s) = yEmb r := Fin.ext (by simp [yReg, offsetEmb_apply])
          rw [hfin, hyEmb]
        rw [hvec, Equiv.apply_symm_apply]
      have hu_u : qubitVecToNat (fun r => effSplitEquiv (b_acc := b_acc) e_s
          (((av, y), mkEx ((qubitVecEquivFin b_acc).symm u)), z) (effURegEmb N_s q_D b_acc r)) = u.val := by
        have hvec : (fun r => effSplitEquiv (b_acc := b_acc) e_s
            (((av, y), mkEx ((qubitVecEquivFin b_acc).symm u)), z) (effURegEmb N_s q_D b_acc r)) =
            (qubitVecEquivFin b_acc).symm u := by
          funext r
          have hnl : ¬ (effURegEmb N_s q_D b_acc r).val < N_s := by rw [offsetEmb_apply]; omega
          change (if h : (effURegEmb N_s q_D b_acc r).val < N_s then _ else
            mkEx ((qubitVecEquivFin b_acc).symm u) ⟨(effURegEmb N_s q_D b_acc r).val - N_s, _⟩) = _
          simp only [hnl, ↓reduceDIte, mkEx]
          have hsub : (effURegEmb N_s q_D b_acc r).val - N_s = r.val := by
            rw [offsetEmb_apply]; exact Nat.add_sub_cancel_left N_s r.val
          have hlt : (effURegEmb N_s q_D b_acc r).val - N_s < b_acc := hsub ▸ r.isLt
          simp only [hlt, ↓reduceDIte]
          exact congrArg ((qubitVecEquivFin b_acc).symm u) (Fin.ext hsub)
        rw [hvec]
        exact congrArg Fin.val ((qubitVecEquivFin b_acc).apply_symm_apply u)
      have hsv : e_s.symm ((splitAddEquiv N_s (effExtraWidth q_D b_acc)).symm
          (effSplitEquiv (b_acc := b_acc) e_s (((av, y), mkEx ((qubitVecEquivFin b_acc).symm u)), z))).1 =
          ((av, y), z) := by
        simp [effSplitEquiv]
      rw [hy_u, hu_u, hsv]
      by_cases hc : if flipOnReject then u.val < acc y else acc y ≤ u.val
      · rw [ite_pos'' ⟨hcl_u.1, hcl_u.2, hc⟩, ite_pos'' hc]
      · rw [ite_neg'' (fun h => hc h.2.2), ite_neg'' hc]
    simp_rw [hterm_u]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter (fun u : Fin (2 ^ b_acc) =>
        if flipOnReject then u.val < acc y else acc y ≤ u.val)).card =
        if flipOnReject then acc y else 2 ^ b_acc - acc y := by
      have hlt_card : (Finset.univ.filter (fun u : Fin (2 ^ b_acc) => u.val < acc y)).card = acc y := by
        have hbij : (Finset.univ.filter (fun u : Fin (2 ^ b_acc) => u.val < acc y)).image Fin.val =
            Finset.range (acc y) := by
          ext m; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
          constructor
          · rintro ⟨u, hu, rfl⟩; exact hu
          · intro hm; exact ⟨⟨m, lt_of_lt_of_le hm (hacc y)⟩, hm, rfl⟩
        rw [← Finset.card_image_of_injective _ Fin.val_injective, hbij, Finset.card_range]
      cases flipOnReject with
      | true => simpa using hlt_card
      | false =>
          have hpart := Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin (2 ^ b_acc)))) (p := fun u => u.val < acc y)
          have heq_f : Finset.univ.filter (fun u : Fin (2 ^ b_acc) => ¬ u.val < acc y) =
              Finset.univ.filter (fun u : Fin (2 ^ b_acc) => acc y ≤ u.val) := by
            ext u; simp
          rw [heq_f, hlt_card, Finset.card_univ, Fintype.card_fin] at hpart
          simp only [Bool.false_eq_true, ↓reduceIte]; omega
    rw [hcard]
    cases flipOnReject <;> simp [div_eq_mul_inv] <;> ring
  have hsum_eq :
      (∑ av : QubitVec w_anc, ∑ y : Fin (2 ^ q_D), ∑ ex : QubitVec (effExtraWidth q_D b_acc), ∑ z : d_sys,
        let v := effSplitEquiv (b_acc := b_acc) e_s (((av, y), ex), z)
        if v (effFlag N_s q_D b_acc) = 0 ∧ effScratchClean v ∧
            (let y_v := qubitVecEquivFin q_D (fun r => v (yReg r))
             let u_v := qubitVecToNat (fun r => v (effURegEmb N_s q_D b_acc r))
             if flipOnReject then u_v < acc y_v else acc y_v ≤ u_v) then
          let sv := (splitAddEquiv N_s (effExtraWidth q_D b_acc)).symm v
          star (V_samp (e_s.symm sv.1) ((0, 0), x₁)) * V_samp (e_s.symm sv.1) ((0, 0), x₂) *
            (((2 ^ b_acc : ℕ) : ℝ)⁻¹ : ℂ)
        else 0) =
      ∑ y : Fin (2 ^ q_D),
        (((if flipOnReject then (acc y : ℝ) else ((2 ^ b_acc - acc y : ℕ) : ℝ)) / ((2 ^ b_acc : ℕ) : ℝ) : ℝ) : ℂ) *
        samplerPOVMMat V_samp y x₁ x₂ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp_rw [hcollapse _ y, ← Finset.mul_sum]
    congr 1
    simp only [samplerPOVMMat, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      samplerKraus, Matrix.of_apply]
  rw [hsum_eq]
  have hE_entry : E_mat x₁ x₂ =
      ∑ y : Fin (2 ^ q_D), ((((acc y : ℝ) / ((2 ^ b_acc : ℕ) : ℝ)) : ℝ) : ℂ) *
        samplerPOVMMat V_samp y x₁ x₂ := by
    change (∑ y : Fin (2 ^ q_D),
      ((acc y : ℝ) / ((2 ^ b_acc : ℕ) : ℝ)) • (samplerPOVM V_samp hV_samp).mats y).mat x₁ x₂ = _
    rw [HermitianMat.mat_finset_sum, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun y _ => ?_
    change (((acc y : ℝ) / ((2 ^ b_acc : ℕ) : ℝ)) • samplerPOVMMat V_samp y) x₁ x₂ = _
    simp [Matrix.smul_apply, Complex.real_smul]
  cases flipOnReject with
  | true =>
      simp only [↓reduceIte]
      exact hE_entry.symm
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Matrix.sub_apply, Matrix.one_apply]
      have hnorm : ∑ y : Fin (2 ^ q_D), samplerPOVMMat V_samp y x₁ x₂ =
          if x₁ = x₂ then 1 else 0 := by
        have h1 := (samplerPOVM V_samp hV_samp).normalized
        have h2 : (∑ x : Fin (2 ^ q_D), (samplerPOVM V_samp hV_samp).mats x).mat x₁ x₂ =
            (1 : HermitianMat d_sys ℂ).mat x₁ x₂ := congrFun₂ (congrArg Subtype.val h1) x₁ x₂
        rw [HermitianMat.mat_finset_sum, Matrix.sum_apply] at h2
        exact h2.trans (by simp [Matrix.one_apply])
      rw [hE_entry, ← hnorm, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hsubR : (((2 ^ b_acc - acc y : ℕ) : ℝ) / ((2 ^ b_acc : ℕ) : ℝ)) =
          1 - (acc y : ℝ) / ((2 ^ b_acc : ℕ) : ℝ) := by
        have h2pos : (0 : ℝ) < ((2 ^ b_acc : ℕ) : ℝ) := by positivity
        rw [Nat.cast_sub (hacc y), sub_div, div_self h2pos.ne']
      rw [hsubR, Complex.ofReal_sub, Complex.ofReal_one]; ring

end RealizedCompiledEffects

/-! ## Section 3: Address-Controlled `Fin M` Common-Clock & Projective-Phase Sampler -/

section IndexedProjectivePhase

/-- 4-wire injection `(a, b, c, d) ↪ Fin N` for pairwise distinct wires. -/
def quadEmb {N : ℕ} (a b c d : Fin N)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : Fin 4 ↪ Fin N where
  toFun := ![a, b, c, d]
  inj' := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]

/-- Per-gate Clifford+T gate cap for doubly-controlled 1- or 2-qubit gates. -/
def ctrl2LocalGateCount (fsk : FiniteSynthSpec) (p_g : ℕ) : ℕ :=
  max (fsk.gateCount 3 p_g) (fsk.gateCount 4 p_g)

/-- Per-gate classical synthesis step cap for doubly-controlled 1- or 2-qubit gates. -/
def ctrl2LocalBitOps (fsk : FiniteSynthSpec) (p_g : ℕ) : ℕ :=
  max (fsk.bitOps 3 p_g) (fsk.bitOps 4 p_g)

/-- Doubly-controlled embedded unitary on `QubitVec N`: applies `liftSubsetMat emb U` when
    both `c1 = 1` and `c2 = 1`, and acts as exact identity otherwise. -/
def ctrl2EmbeddedMat {d N : ℕ} (c1 c2 : Fin N) (emb : Fin d ↪ Fin N)
    (U : Matrix (QubitVec d) (QubitVec d) ℂ) : Matrix (QubitVec N) (QubitVec N) ℂ :=
  fun x y =>
    if x c1 = 1 ∧ y c1 = 1 ∧ x c2 = 1 ∧ y c2 = 1 then liftSubsetMat emb U x y
    else if x = y then 1
    else 0

lemma ctrl2EmbeddedMat_eq_nested {d d_full N : ℕ}
    (c1 : Fin N) (emb_full : Fin d_full ↪ Fin N) (_hc1 : ∀ r, c1 ≠ emb_full r)
    (c2 : Fin d_full) (emb_obs : Fin d ↪ Fin d_full) (_hc2 : ∀ r, c2 ≠ emb_obs r)
    (U : Matrix (QubitVec d) (QubitVec d) ℂ) :
    ctrl2EmbeddedMat c1 (emb_full c2) (emb_obs.trans emb_full) U =
      ctrlEmbeddedMat c1 emb_full (ctrlEmbeddedMat c2 emb_obs U) := by
  ext x y
  simp only [ctrl2EmbeddedMat, ctrlEmbeddedMat, liftSubsetMat]
  by_cases h1 : x c1 = 1 ∧ y c1 = 1
  · by_cases h2 : x (emb_full c2) = 1 ∧ y (emb_full c2) = 1
    · rw [ite_pos'' ⟨h1.1, h1.2, h2.1, h2.2⟩, ite_pos'' h1]
      have hiff : (∀ j, j ∉ Set.range (emb_obs.trans emb_full) → x j = y j) ↔
          ((∀ j, j ∉ Set.range emb_full → x j = y j) ∧
           (∀ r, r ∉ Set.range emb_obs → x (emb_full r) = y (emb_full r))) := by
        constructor
        · intro h
          refine ⟨fun j hj => h j (fun ⟨r, hr⟩ => hj ⟨emb_obs r, hr⟩),
            fun r hr => h (emb_full r) (fun ⟨s, hs⟩ => hr ⟨s, emb_full.injective hs⟩)⟩
        · rintro ⟨ho, hi⟩ j hj
          by_cases hje : j ∈ Set.range emb_full
          · obtain ⟨r, rfl⟩ := hje
            exact hi r (fun ⟨s, hs⟩ => hj ⟨s, congrArg emb_full hs⟩)
          · exact ho j hje
      by_cases hcond : ∀ j, j ∉ Set.range (emb_obs.trans emb_full) → x j = y j
      · have hp := hiff.mp hcond
        rw [ite_pos'' hcond, ite_pos'' hp.1, ite_pos'' h2, ite_pos'' hp.2]; rfl
      · rw [ite_neg'' hcond]
        by_cases ho : ∀ j, j ∉ Set.range emb_full → x j = y j
        · rw [ite_pos'' ho, ite_pos'' h2, ite_neg'' (fun hi => hcond (hiff.mpr ⟨ho, hi⟩))]
        · rw [ite_neg'' ho]
    · rw [ite_neg'' (fun h => h2 ⟨h.2.2.1, h.2.2.2⟩), ite_pos'' h1]
      by_cases hxy : x = y
      · subst hxy; rw [ite_pos'' rfl, ite_pos'' (fun _ _ => rfl), ite_neg'' h2, ite_pos'' rfl]
      · rw [ite_neg'' hxy]
        by_cases ho : ∀ j, j ∉ Set.range emb_full → x j = y j
        · rw [ite_pos'' ho, ite_neg'' h2]
          have hne : (fun r => x (emb_full r)) ≠ (fun r => y (emb_full r)) := fun h => hxy (funext fun j =>
            if hj : j ∈ Set.range emb_full then let ⟨r, hr⟩ := hj; hr ▸ congrFun h r else ho j hj)
          rw [ite_neg'' hne]
        · rw [ite_neg'' ho]
  · rw [ite_neg'' (fun h => h1 ⟨h.1, h.2.1⟩), ite_neg'' h1]

private lemma ctrl1Mat_ctrl1Mat_apply {q : ℕ} (U : Matrix (QubitVec q) (QubitVec q) ℂ)
    (x y : QubitVec (q + 2)) :
    ctrl1Mat (ctrl1Mat U) x y =
      if x 0 = 1 ∧ y 0 = 1 ∧ x 1 = 1 ∧ y 1 = 1 then
        U (fun j => x j.succ.succ) (fun j => y j.succ.succ)
      else if x = y then 1 else 0 := by
  have h1s : (0 : Fin (q + 1)).succ = (1 : Fin (q + 2)) := rfl
  simp only [ctrl1Mat, h1s]
  by_cases h0 : x 0 = 1 ∧ y 0 = 1
  · rw [ite_pos'' h0]
    by_cases h1 : x 1 = 1 ∧ y 1 = 1
    · have h01 : x 0 = 1 ∧ y 0 = 1 ∧ x 1 = 1 ∧ y 1 = 1 := ⟨h0.1, h0.2, h1.1, h1.2⟩
      rw [ite_pos'' h1, ite_pos'' h01]
    · have h01 : ¬ (x 0 = 1 ∧ y 0 = 1 ∧ x 1 = 1 ∧ y 1 = 1) := fun h => h1 ⟨h.2.2.1, h.2.2.2⟩
      rw [ite_neg'' h1, ite_neg'' h01]
      have hiff : (fun j : Fin (q + 1) => x j.succ) = (fun j => y j.succ) ↔ x = y := by
        constructor
        · intro h; funext k; cases k using Fin.cases with
          | zero => exact h0.1.trans h0.2.symm
          | succ j => exact congrFun h j
        · intro h; subst h; rfl
      by_cases hxy : x = y
      · rw [ite_pos'' (hiff.mpr hxy), ite_pos'' hxy]
      · rw [ite_neg'' (mt hiff.mp hxy), ite_neg'' hxy]
  · have h01 : ¬ (x 0 = 1 ∧ y 0 = 1 ∧ x 1 = 1 ∧ y 1 = 1) := fun h => h0 ⟨h.1, h.2.1⟩
    rw [ite_neg'' h0, ite_neg'' h01]

/-- Compile a single doubly-controlled `LocalGate` using ONLY its finite dyadic oracle `g.approx`. -/
def compiledCtrl2LocalGateWord {d N : ℕ} (fsk : FiniteSynthSpec) (p_g : ℕ)
    (c1 c2 : Fin N) (emb : Fin d ↪ Fin N)
    (hc12 : c1 ≠ c2) (hc1 : ∀ r, c1 ≠ emb r) (hc2 : ∀ r, c2 ≠ emb r) :
    LocalGate d → List (CliffordTGate N)
  | .one i _ _ approx _ =>
      let b := fsk.entryBits 3 p_g
      embedCliffordTWord (tripleEmb c1 c2 (emb i) hc12 (hc1 i) (hc2 i))
        (fsk.synth 3 p_g (ctrl1DyadicMat b (ctrl1DyadicMat b (approx b))))
  | .two i j hne _ _ approx _ =>
      let b := fsk.entryBits 4 p_g
      embedCliffordTWord
        (quadEmb c1 c2 (emb i) (emb j) hc12 (hc1 i) (hc1 j) (hc2 i) (hc2 j) (emb.injective.ne hne))
        (fsk.synth 4 p_g (ctrl1DyadicMat b (ctrl1DyadicMat b (approx b))))

def compiledCtrl2LocalGateSteps {d : ℕ} (fsk : FiniteSynthSpec) (p_g : ℕ) : LocalGate d → ℕ
  | .one _ _ _ approx _ =>
      let b := fsk.entryBits 3 p_g
      fsk.synthSteps 3 p_g (ctrl1DyadicMat b (ctrl1DyadicMat b (approx b)))
  | .two _ _ _ _ _ approx _ =>
      let b := fsk.entryBits 4 p_g
      fsk.synthSteps 4 p_g (ctrl1DyadicMat b (ctrl1DyadicMat b (approx b)))

lemma evalCliffordTWord_compiledCtrl2LocalGate {d N : ℕ} (fsk : FiniteSynthSpec) (p_g : ℕ)
    (hp_g : 1 ≤ p_g) (c1 c2 : Fin N) (emb : Fin d ↪ Fin N)
    (hc12 : c1 ≠ c2) (hc1 : ∀ r, c1 ≠ emb r) (hc2 : ∀ r, c2 ≠ emb r) (g : LocalGate d) :
    (compiledCtrl2LocalGateWord fsk p_g c1 c2 emb hc12 hc1 hc2 g).length ≤ ctrl2LocalGateCount fsk p_g ∧
    compiledCtrl2LocalGateSteps fsk p_g g ≤ ctrl2LocalBitOps fsk p_g ∧
    ∃ φ : ℝ,
      ‖Complex.exp (Complex.I * (φ : ℂ)) •
          evalCliffordTWord (compiledCtrl2LocalGateWord fsk p_g c1 c2 emb hc12 hc1 hc2 g) -
        ctrl2EmbeddedMat c1 c2 emb (evalLocalGate g)‖ ≤ (2 : ℝ) ^ (-(p_g : ℝ)) := by
  cases g with
  | one i U hU approx happrox =>
      have hspec := embed_finiteSynth_spec fsk (tripleEmb c1 c2 (emb i) hc12 (hc1 i) (hc2 i)) p_g hp_g
        (ctrl1DyadicMat (fsk.entryBits 3 p_g) (ctrl1DyadicMat (fsk.entryBits 3 p_g) (approx (fsk.entryBits 3 p_g))))
        (ctrl1Mat_mem_unitary (ctrl1Mat_mem_unitary hU))
        (decodeDyadicMat_ctrl1_err (by positivity) (decodeDyadicMat_ctrl1_err (by positivity) (happrox _)))
      have htarget : liftSubsetMat (tripleEmb c1 c2 (emb i) hc12 (hc1 i) (hc2 i)) (ctrl1Mat (ctrl1Mat U)) =
          ctrl2EmbeddedMat c1 c2 emb (liftSubsetMat (singleEmb i) U) := by
        ext x y
        set f := tripleEmb c1 c2 (emb i) hc12 (hc1 i) (hc2 i)
        have hf0 : f 0 = c1 := rfl
        have hf1 : f 1 = c2 := rfl
        have hf2 : f 2 = emb i := rfl
        simp only [liftSubsetMat, ctrl2EmbeddedMat, ctrl1Mat_ctrl1Mat_apply]
        by_cases h12 : x c1 = 1 ∧ y c1 = 1 ∧ x c2 = 1 ∧ y c2 = 1
        · rw [ite_pos'' h12]
          have ho_iff : (∀ u : Fin N, u ∉ Set.range f → x u = y u) ↔
              ((∀ u : Fin N, u ∉ Set.range emb → x u = y u) ∧
                ∀ r : Fin d, r ∉ Set.range (singleEmb i) → x (emb r) = y (emb r)) := by
            constructor
            · intro ho; refine ⟨fun u hu => ?_, fun r hr => ?_⟩
              · by_cases huc1 : u = c1
                · subst huc1; exact h12.1.trans h12.2.1.symm
                · by_cases huc2 : u = c2
                  · subst huc2; exact h12.2.2.1.trans h12.2.2.2.symm
                  · apply ho u; rintro ⟨t, ht⟩; fin_cases t
                    · exact huc1 (ht.symm.trans hf0)
                    · exact huc2 (ht.symm.trans hf1)
                    · exact hu ⟨i, hf2.symm.trans ht⟩
              · have hri : r ≠ i := fun h => hr ⟨0, h.symm⟩
                apply ho (emb r); rintro ⟨t, ht⟩; fin_cases t
                · exact hc1 r (ht.symm.trans hf0).symm
                · exact hc2 r (ht.symm.trans hf1).symm
                · exact hri (emb.injective (ht.symm.trans hf2))
            · rintro ⟨ho1, ho2⟩ u hu
              by_cases hue : u ∈ Set.range emb
              · obtain ⟨r, rfl⟩ := hue
                apply ho2 r; rintro ⟨t, ht⟩
                exact hu ⟨2, by rw [hf2]; exact congrArg emb ht⟩
              · exact ho1 u hue
          by_cases ho : ∀ u : Fin N, u ∉ Set.range f → x u = y u
          · rw [ite_pos'' ho, ite_pos'' (by simpa [hf0, hf1] using h12), ite_pos'' (ho_iff.mp ho).1,
              ite_pos'' (ho_iff.mp ho).2]
            congr 1 <;> (funext t; fin_cases t; rfl)
          · rw [ite_neg'' ho]
            by_cases ho1 : ∀ u : Fin N, u ∉ Set.range emb → x u = y u
            · rw [ite_pos'' ho1, ite_neg'' (fun ho2 => ho (ho_iff.mpr ⟨ho1, ho2⟩))]
            · rw [ite_neg'' ho1]
        · rw [ite_neg'' h12]
          by_cases hxy : x = y
          · subst hxy
            rw [ite_pos'' (fun _ _ => rfl), ite_neg'' (by simpa [hf0, hf1] using h12), ite_pos'' rfl, ite_pos'' rfl]
          · rw [ite_neg'' hxy]
            by_cases ho : ∀ u : Fin N, u ∉ Set.range f → x u = y u
            · rw [ite_pos'' ho, ite_neg'' (by simpa [hf0, hf1] using h12)]
              have hne : (fun t : Fin 3 => x (f t)) ≠ (fun t : Fin 3 => y (f t)) := fun h => hxy (funext fun u =>
                if hu : u ∈ Set.range f then let ⟨t, ht⟩ := hu; ht ▸ congrFun h t else ho u hu)
              rw [ite_neg'' hne]
            · rw [ite_neg'' ho]
      refine ⟨hspec.1.trans (le_max_left _ _), (fsk.synth_steps_le 3 p_g _ hp_g).trans (le_max_left _ _), ?_⟩
      obtain ⟨φ, herr⟩ := hspec.2
      exact ⟨φ, by simpa [compiledCtrl2LocalGateWord, evalLocalGate, htarget] using herr⟩
  | two i j hne U hU approx happrox =>
      have hspec := embed_finiteSynth_spec fsk
        (quadEmb c1 c2 (emb i) (emb j) hc12 (hc1 i) (hc1 j) (hc2 i) (hc2 j) (emb.injective.ne hne)) p_g hp_g
        (ctrl1DyadicMat (fsk.entryBits 4 p_g) (ctrl1DyadicMat (fsk.entryBits 4 p_g) (approx (fsk.entryBits 4 p_g))))
        (ctrl1Mat_mem_unitary (ctrl1Mat_mem_unitary hU))
        (decodeDyadicMat_ctrl1_err (by positivity) (decodeDyadicMat_ctrl1_err (by positivity) (happrox _)))
      have htarget :
          liftSubsetMat (quadEmb c1 c2 (emb i) (emb j) hc12 (hc1 i) (hc1 j) (hc2 i) (hc2 j) (emb.injective.ne hne))
            (ctrl1Mat (ctrl1Mat U)) =
          ctrl2EmbeddedMat c1 c2 emb (liftSubsetMat (pairEmb i j hne) U) := by
        ext x y
        set f := quadEmb c1 c2 (emb i) (emb j) hc12 (hc1 i) (hc1 j) (hc2 i) (hc2 j) (emb.injective.ne hne)
        have hf0 : f 0 = c1 := rfl
        have hf1 : f 1 = c2 := rfl
        have hf2 : f 2 = emb i := rfl
        have hf3 : f 3 = emb j := rfl
        simp only [liftSubsetMat, ctrl2EmbeddedMat, ctrl1Mat_ctrl1Mat_apply]
        by_cases h12 : x c1 = 1 ∧ y c1 = 1 ∧ x c2 = 1 ∧ y c2 = 1
        · rw [ite_pos'' h12]
          have ho_iff : (∀ u : Fin N, u ∉ Set.range f → x u = y u) ↔
              ((∀ u : Fin N, u ∉ Set.range emb → x u = y u) ∧
                ∀ r : Fin d, r ∉ Set.range (pairEmb i j hne) → x (emb r) = y (emb r)) := by
            constructor
            · intro ho; refine ⟨fun u hu => ?_, fun r hr => ?_⟩
              · by_cases huc1 : u = c1
                · subst huc1; exact h12.1.trans h12.2.1.symm
                · by_cases huc2 : u = c2
                  · subst huc2; exact h12.2.2.1.trans h12.2.2.2.symm
                  · apply ho u; rintro ⟨t, ht⟩; fin_cases t
                    · exact huc1 (ht.symm.trans hf0)
                    · exact huc2 (ht.symm.trans hf1)
                    · exact hu ⟨i, hf2.symm.trans ht⟩
                    · exact hu ⟨j, hf3.symm.trans ht⟩
              · have hri : r ≠ i := fun h => hr ⟨0, h.symm⟩
                have hrj : r ≠ j := fun h => hr ⟨1, h.symm⟩
                apply ho (emb r); rintro ⟨t, ht⟩; fin_cases t
                · exact hc1 r (ht.symm.trans hf0).symm
                · exact hc2 r (ht.symm.trans hf1).symm
                · exact hri (emb.injective (ht.symm.trans hf2))
                · exact hrj (emb.injective (ht.symm.trans hf3))
            · rintro ⟨ho1, ho2⟩ u hu
              by_cases hue : u ∈ Set.range emb
              · obtain ⟨r, rfl⟩ := hue
                apply ho2 r; rintro ⟨t, ht⟩; fin_cases t
                · exact hu ⟨2, by rw [hf2]; exact congrArg emb ht⟩
                · exact hu ⟨3, by rw [hf3]; exact congrArg emb ht⟩
              · exact ho1 u hue
          by_cases ho : ∀ u : Fin N, u ∉ Set.range f → x u = y u
          · rw [ite_pos'' ho, ite_pos'' (by simpa [hf0, hf1] using h12), ite_pos'' (ho_iff.mp ho).1,
              ite_pos'' (ho_iff.mp ho).2]
            congr 1 <;> (funext t; fin_cases t <;> rfl)
          · rw [ite_neg'' ho]
            by_cases ho1 : ∀ u : Fin N, u ∉ Set.range emb → x u = y u
            · rw [ite_pos'' ho1, ite_neg'' (fun ho2 => ho (ho_iff.mpr ⟨ho1, ho2⟩))]
            · rw [ite_neg'' ho1]
        · rw [ite_neg'' h12]
          by_cases hxy : x = y
          · subst hxy
            rw [ite_pos'' (fun _ _ => rfl), ite_neg'' (by simpa [hf0, hf1] using h12), ite_pos'' rfl, ite_pos'' rfl]
          · rw [ite_neg'' hxy]
            by_cases ho : ∀ u : Fin N, u ∉ Set.range f → x u = y u
            · rw [ite_pos'' ho, ite_neg'' (by simpa [hf0, hf1] using h12)]
              have hne_s : (fun t : Fin 4 => x (f t)) ≠ (fun t : Fin 4 => y (f t)) := fun h => hxy (funext fun u =>
                if hu : u ∈ Set.range f then let ⟨t, ht⟩ := hu; ht ▸ congrFun h t else ho u hu)
              rw [ite_neg'' hne_s]
            · rw [ite_neg'' ho]
      refine ⟨hspec.1.trans (le_max_right _ _), (fsk.synth_steps_le 4 p_g _ hp_g).trans (le_max_right _ _), ?_⟩
      obtain ⟨φ, herr⟩ := hspec.2
      exact ⟨φ, by simpa [compiledCtrl2LocalGateWord, evalLocalGate, htarget] using herr⟩

/-- Doubly-controlled `LocalGateCircuitDesc` compiler (`compiledCtrl2CircuitWord`). -/
def compiledCtrl2CircuitWord {a n S N : ℕ} (fsk : FiniteSynthSpec) (p_g : ℕ)
    (c1 c2 : Fin N) (emb : Fin (a + n) ↪ Fin N)
    (hc12 : c1 ≠ c2) (hc1 : ∀ r, c1 ≠ emb r) (hc2 : ∀ r, c2 ≠ emb r)
    (C : LocalGateCircuitDesc a n S) : List (CliffordTGate N) :=
  C.gates.flatMap (compiledCtrl2LocalGateWord fsk p_g c1 c2 emb hc12 hc1 hc2)

def compiledCtrl2CircuitSteps {a n S : ℕ} (fsk : FiniteSynthSpec) (p_g : ℕ)
    (C : LocalGateCircuitDesc a n S) : ℕ :=
  (C.gates.map (compiledCtrl2LocalGateSteps fsk p_g)).sum

theorem evalCliffordTWord_compiledCtrl2Circuit {a n S d_full N : ℕ} (fsk : FiniteSynthSpec)
    (p_g : ℕ) (hp_g : 1 ≤ p_g)
    (c1 : Fin N) (emb_full : Fin d_full ↪ Fin N) (hc1 : ∀ r, c1 ≠ emb_full r)
    (c2 : Fin d_full) (emb_obs : Fin (a + n) ↪ Fin d_full) (hc2 : ∀ r, c2 ≠ emb_obs r)
    (C : LocalGateCircuitDesc a n S) :
    let w := compiledCtrl2CircuitWord fsk p_g c1 (emb_full c2) (emb_obs.trans emb_full)
      (hc1 c2) (fun r => hc1 (emb_obs r)) (fun r => emb_full.injective.ne (hc2 r)) C
    w.length ≤ S * ctrl2LocalGateCount fsk p_g ∧
    compiledCtrl2CircuitSteps fsk p_g C ≤ S * ctrl2LocalBitOps fsk p_g ∧
    ∃ φ : ℝ,
      ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w -
        ctrlEmbeddedMat c1 emb_full (ctrlEmbeddedMat c2 emb_obs (evalLocalCircuitFlat C))‖ ≤
        (S : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ)) := by
  have hind : ∀ (gs : List (LocalGate (a + n))),
      (gs.flatMap (compiledCtrl2LocalGateWord fsk p_g c1 (emb_full c2) (emb_obs.trans emb_full)
        (hc1 c2) (fun r => hc1 (emb_obs r)) (fun r => emb_full.injective.ne (hc2 r)))).length ≤
        gs.length * ctrl2LocalGateCount fsk p_g ∧
      (gs.map (compiledCtrl2LocalGateSteps fsk p_g)).sum ≤ gs.length * ctrl2LocalBitOps fsk p_g ∧
      ∃ φ : ℝ,
        ‖Complex.exp (Complex.I * (φ : ℂ)) •
            evalCliffordTWord (gs.flatMap (compiledCtrl2LocalGateWord fsk p_g c1 (emb_full c2) (emb_obs.trans emb_full)
              (hc1 c2) (fun r => hc1 (emb_obs r)) (fun r => emb_full.injective.ne (hc2 r)))) -
          ctrlEmbeddedMat c1 emb_full (ctrlEmbeddedMat c2 emb_obs (gs.map evalLocalGate).prod)‖ ≤
          (gs.length : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ)) := by
    intro gs; induction gs with
    | nil =>
        refine ⟨by simp, by simp, 0, by simp [evalCliffordTWord, ctrlEmbeddedMat_one]⟩
    | cons g rest ih =>
        obtain ⟨hl_r, hs_r, φ_r, herr_r⟩ := ih
        obtain ⟨hl_g, hs_g, φ_g, herr_g⟩ := evalCliffordTWord_compiledCtrl2LocalGate fsk p_g hp_g
          c1 (emb_full c2) (emb_obs.trans emb_full) (hc1 c2) (fun r => hc1 (emb_obs r))
          (fun r => emb_full.injective.ne (hc2 r)) g
        rw [ctrl2EmbeddedMat_eq_nested c1 emb_full hc1 c2 emb_obs hc2] at herr_g
        have hU_rest : (rest.map evalLocalGate).prod ∈ Matrix.unitaryGroup (QubitVec (a + n)) ℂ := by
          clear hl_r hs_r φ_r herr_r hl_g hs_g φ_g herr_g
          induction rest with
          | nil => exact one_mem _
          | cons g' rest' ih' => exact mul_mem (evalLocalGate_mem_unitary g') ih'
        refine ⟨?_, ?_, φ_g + φ_r, ?_⟩
        · simp only [List.flatMap_cons, List.length_append, List.length_cons]
          calc _ ≤ ctrl2LocalGateCount fsk p_g + rest.length * ctrl2LocalGateCount fsk p_g := Nat.add_le_add hl_g hl_r
            _ = (rest.length + 1) * ctrl2LocalGateCount fsk p_g := by ring
        · simp only [List.map_cons, List.sum_cons, List.length_cons]
          calc _ ≤ ctrl2LocalBitOps fsk p_g + rest.length * ctrl2LocalBitOps fsk p_g := Nat.add_le_add hs_g hs_r
            _ = (rest.length + 1) * ctrl2LocalBitOps fsk p_g := by ring
        · simp only [List.flatMap_cons, List.map_cons, List.prod_cons, List.length_cons]
          rw [ctrlEmbeddedMat_mul c2 emb_obs hc2, ctrlEmbeddedMat_mul c1 emb_full hc1]
          have hUr := ctrlEmbeddedMat_mem_unitary c1 emb_full hc1 (ctrlEmbeddedMat_mem_unitary c2 emb_obs hc2 hU_rest)
          calc _ ≤ (2 : ℝ) ^ (-(p_g : ℝ)) + (rest.length : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ)) :=
                (phase_word_mul_sub_le _ _ φ_g φ_r hUr).trans (add_le_add herr_g herr_r)
            _ = ((rest.length + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ)) := by push_cast; ring
  obtain ⟨hl, hs, φ, herr⟩ := hind C.gates
  have hlenR : (C.gates.length : ℝ) ≤ (S : ℝ) := by exact_mod_cast C.hlen
  exact ⟨hl.trans (Nat.mul_le_mul_right _ C.hlen),
    hs.trans (Nat.mul_le_mul_right _ C.hlen),
    φ, herr.trans (mul_le_mul_of_nonneg_right hlenR (by positivity))⟩

/-- Conjugating `ctrlEmbeddedMat ctrl emb M` by a unitary `liftSubsetMat emb P` acting only inside `emb`. -/
private lemma liftSubsetMat_conj_ctrlEmbeddedMat {d N : ℕ}
    (ctrl : Fin N) (emb : Fin d ↪ Fin N) (hctrl : ∀ r, ctrl ≠ emb r)
    {P : Matrix (QubitVec d) (QubitVec d) ℂ} (hP : P ∈ Matrix.unitaryGroup (QubitVec d) ℂ)
    (M : Matrix (QubitVec d) (QubitVec d) ℂ) :
    (liftSubsetMat emb P)ᴴ * ctrlEmbeddedMat ctrl emb M * liftSubsetMat emb P =
      ctrlEmbeddedMat ctrl emb (Pᴴ * M * P) := by
  have hP_comm : ∀ (y x : QubitVec N), y ctrl ≠ x ctrl → liftSubsetMat emb P y x = 0 := fun y x hne => by
    simp only [liftSubsetMat]
    rw [ite_neg'' (fun h => hne (h ctrl (fun ⟨r, hr⟩ => hctrl r hr.symm)))]
  have hP_adj_comm : ∀ (y x : QubitVec N), y ctrl ≠ x ctrl → (liftSubsetMat emb P)ᴴ y x = 0 := fun y x hne => by
    rw [Matrix.conjTranspose_apply, hP_comm x y (Ne.symm hne), star_zero]
  have hPu : (liftSubsetMat emb P)ᴴ * liftSubsetMat emb P = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (liftSubsetMat_mem_unitary emb hP)
  ext y x
  rw [Matrix.mul_apply]
  by_cases h1 : y ctrl = 1 ∧ x ctrl = 1
  · simp only [ctrlEmbeddedMat, h1, and_self, ↓reduceIte]
    rw [← liftSubsetMat_mul, ← liftSubsetMat_mul, ← liftSubsetMat_conjTranspose, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : z ctrl = 1
    · congr 1
      simp only [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases hw : w ctrl = 1
      · simp [ctrlEmbeddedMat, hw, hz]
      · rw [hP_adj_comm y w (by rw [h1.1]; exact Ne.symm hw), zero_mul, zero_mul]
    · rw [hP_comm z x (by rw [h1.2]; exact hz), mul_zero, mul_zero]
  · simp only [ctrlEmbeddedMat, h1, ↓reduceIte]
    by_cases hx1 : x ctrl = 1
    · have hy0 : y ctrl ≠ 1 := fun hy1 => h1 ⟨hy1, hx1⟩
      have hne : y ≠ x := fun h => hy0 (h ▸ hx1)
      rw [ite_neg'' hne]
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases hz : z ctrl = 1
      · rw [Matrix.mul_apply, Finset.sum_eq_zero (fun w _ => ?_), zero_mul]
        by_cases hw : w ctrl = 1
        · rw [hP_adj_comm y w (by rw [hw]; exact hy0), zero_mul]
        · have hne_wz : w ≠ z := fun h => hw (h ▸ hz)
          simp [ctrlEmbeddedMat, hw, hne_wz]
      · rw [hP_comm z x (by rw [hx1]; exact hz), mul_zero]
    · have heq_id : ∑ z : QubitVec N,
          ((liftSubsetMat emb P)ᴴ * ctrlEmbeddedMat ctrl emb M) y z * liftSubsetMat emb P z x =
          ((liftSubsetMat emb P)ᴴ * liftSubsetMat emb P) y x := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun z _ => ?_
        by_cases hz : z ctrl = 1
        · rw [hP_comm z x (fun h => hx1 (h ▸ hz)), mul_zero, mul_zero]
        · congr 1
          rw [Matrix.mul_apply, Finset.sum_eq_single z]
          · simp [ctrlEmbeddedMat, hz]
          · intro w _ hwz; simp [ctrlEmbeddedMat, hz, hwz]
          · simp
      rw [heq_id, hPu, Matrix.one_apply]

/-- **Outer-Controlled Address-Indexed Circuit Selector (`ctrlSelectCircuitWord`):**
    Executes `selectCircuitTarget` on `emb_full` controlled on `en` (exact identity when `en = 0`
    on ALL states dirty or clean!), for arbitrary non-power-of-two `M ≤ 2^{q_M}`! -/
def ctrlSelectCircuitWord {M a n S d_full N : ℕ} (fsk : FiniteSynthSpec) (p_g : ℕ)
    (q_M : ℕ) (hqM : M ≤ 2 ^ q_M)
    (en : Fin N) (emb_full : Fin d_full ↪ Fin N) (hen : ∀ r, en ≠ emb_full r)
    (addr anc : Fin q_M → Fin d_full) (flag : Fin d_full) (emb_obs : Fin (a + n) ↪ Fin d_full)
    (hdisj_aa : ∀ r s, addr r ≠ anc s) (hanc_inj : Function.Injective anc)
    (hf_anc : ∀ s, flag ≠ anc s) (hf_emb : ∀ r, flag ≠ emb_obs r)
    (C : Fin M → LocalGateCircuitDesc a n S) : List (CliffordTGate N) :=
  let _ := hqM
  (List.finRange M).flatMap fun i =>
    let w_m := embedCliffordTWord emb_full
      (mcxPatternWord q_M addr anc flag hdisj_aa hanc_inj hf_anc (natToQubitVec q_M i.val))
    adjointCliffordTWord w_m ++
      compiledCtrl2CircuitWord fsk p_g en (emb_full flag) (emb_obs.trans emb_full)
        (hen flag) (fun r => hen (emb_obs r)) (fun r => emb_full.injective.ne (hf_emb r)) (C i) ++
      w_m

def ctrlSelectCircuitSteps {M a n S : ℕ} (fsk : FiniteSynthSpec) (p_g : ℕ)
    (C : Fin M → LocalGateCircuitDesc a n S) : ℕ :=
  ((List.finRange M).map fun i => compiledCtrl2CircuitSteps fsk p_g (C i)).sum

theorem evalCliffordTWord_ctrlSelectCircuit {M a n S d_full N : ℕ}
    (fsk : FiniteSynthSpec) (p_g : ℕ) (hp_g : 1 ≤ p_g)
    (q_M : ℕ) (hqM : M ≤ 2 ^ q_M)
    (en : Fin N) (emb_full : Fin d_full ↪ Fin N) (hen : ∀ r, en ≠ emb_full r)
    (addr anc : Fin q_M → Fin d_full) (flag : Fin d_full) (emb_obs : Fin (a + n) ↪ Fin d_full)
    (hdisj_aa : ∀ r s, addr r ≠ anc s) (hanc_inj : Function.Injective anc)
    (hf_anc : ∀ s, flag ≠ anc s) (hf_addr : ∀ r, flag ≠ addr r) (hf_emb : ∀ r, flag ≠ emb_obs r)
    (haddr_emb : ∀ r s, addr r ≠ emb_obs s) (hanc_emb : ∀ r s, anc r ≠ emb_obs s)
    (C : Fin M → LocalGateCircuitDesc a n S) :
    let w := ctrlSelectCircuitWord fsk p_g q_M hqM en emb_full hen addr anc flag emb_obs
      hdisj_aa hanc_inj hf_anc hf_emb C
    let U := selectCircuitTarget q_M addr anc flag emb_obs hdisj_aa hanc_inj hf_anc hf_addr C
    w.length ≤ M * (S * ctrl2LocalGateCount fsk p_g + 108 * q_M + 12) ∧
    ctrlSelectCircuitSteps fsk p_g C ≤ M * S * ctrl2LocalBitOps fsk p_g ∧
    U ∈ Matrix.unitaryGroup (QubitVec d_full) ℂ ∧
    (∃ φ : ℝ,
      ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w -
        ctrlEmbeddedMat en emb_full U‖ ≤ (M : ℝ) * (S : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ))) := by
  intro w U
  have hsel := evalCliffordTWord_selectCircuit fsk p_g hp_g q_M hqM addr anc flag emb_obs
    hdisj_aa hanc_inj hf_anc hf_addr hf_emb haddr_emb hanc_emb C
  have hbranch_ok : ∀ i : Fin M,
      let w_m := embedCliffordTWord emb_full
        (mcxPatternWord q_M addr anc flag hdisj_aa hanc_inj hf_anc (natToQubitVec q_M i.val))
      let w_b := adjointCliffordTWord w_m ++
        compiledCtrl2CircuitWord fsk p_g en (emb_full flag) (emb_obs.trans emb_full)
          (hen flag) (fun r => hen (emb_obs r)) (fun r => emb_full.injective.ne (hf_emb r)) (C i) ++ w_m
      let U_b := selectCircuitBranchTarget q_M addr anc flag emb_obs hdisj_aa hanc_inj hf_anc hf_addr C i
      w_b.length ≤ S * ctrl2LocalGateCount fsk p_g + 108 * q_M + 12 ∧
      compiledCtrl2CircuitSteps fsk p_g (C i) ≤ S * ctrl2LocalBitOps fsk p_g ∧
      ctrlEmbeddedMat en emb_full U_b ∈ Matrix.unitaryGroup (QubitVec N) ℂ ∧
      ∃ φ : ℝ,
        ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w_b -
          ctrlEmbeddedMat en emb_full U_b‖ ≤ (S : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ)) := by
    intro i w_m w_b U_b
    have hc2 := evalCliffordTWord_compiledCtrl2Circuit fsk p_g hp_g en emb_full hen flag emb_obs hf_emb (C i)
    have hmcx_len := mcxPatternWord_length_le q_M addr anc flag hdisj_aa hanc_inj hf_anc (natToQubitVec q_M i.val)
    have hlen : w_b.length ≤ S * ctrl2LocalGateCount fsk p_g + 108 * q_M + 12 := by
      simp only [w_b, w_m, List.length_append, adjointCliffordTWord_length, embedCliffordTWord_length]
      have := hc2.1; omega
    let hperm := evalCliffordTWord_mcxPattern q_M addr anc flag hdisj_aa hanc_inj hf_anc hf_addr
      (natToQubitVec q_M i.val)
    let π := Classical.choose hperm
    have hπ_eval : evalCliffordTWord
        (mcxPatternWord q_M addr anc flag hdisj_aa hanc_inj hf_anc (natToQubitVec q_M i.val)) = permMat π :=
      (Classical.choose_spec hperm).1
    have hπ_u : permMat π ∈ Matrix.unitaryGroup (QubitVec d_full) ℂ := by
      rw [← hπ_eval]; exact evalCliffordTWord_mem_unitary _
    have hUb_u : U_b ∈ Matrix.unitaryGroup (QubitVec d_full) ℂ := by
      have hπH_u : (permMat π)ᴴ ∈ Matrix.unitaryGroup (QubitVec d_full) ℂ := by
        rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
        exact (Matrix.mem_unitaryGroup_iff').mp hπ_u
      exact Submonoid.mul_mem _ (Submonoid.mul_mem _ hπH_u
        (ctrlEmbeddedMat_mem_unitary flag emb_obs hf_emb (evalLocalCircuitFlat_mem_unitary (C i)))) hπ_u
    have hwm_eval : evalCliffordTWord w_m = liftSubsetMat emb_full (permMat π) := by
      dsimp only [w_m]; rw [evalCliffordTWord_embed, hπ_eval]
    have hconj : (liftSubsetMat emb_full (permMat π))ᴴ *
        ctrlEmbeddedMat en emb_full (ctrlEmbeddedMat flag emb_obs (evalLocalCircuitFlat (C i))) *
        liftSubsetMat emb_full (permMat π) = ctrlEmbeddedMat en emb_full U_b :=
      liftSubsetMat_conj_ctrlEmbeddedMat en emb_full hen hπ_u _
    obtain ⟨φ, herr⟩ := hc2.2.2
    have herr_b : ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w_b -
        ctrlEmbeddedMat en emb_full U_b‖ ≤ (S : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ)) := by
      rw [← hconj]
      dsimp only [w_b]
      rw [evalCliffordTWord_append, evalCliffordTWord_append, evalCliffordTWord_adjoint, hwm_eval]
      have hrew : Complex.exp (Complex.I * (φ : ℂ)) •
            ((liftSubsetMat emb_full (permMat π))ᴴ *
              evalCliffordTWord (compiledCtrl2CircuitWord fsk p_g en (emb_full flag) (emb_obs.trans emb_full)
                (hen flag) (fun r => hen (emb_obs r)) (fun r => emb_full.injective.ne (hf_emb r)) (C i)) *
              liftSubsetMat emb_full (permMat π)) -
          (liftSubsetMat emb_full (permMat π))ᴴ *
            ctrlEmbeddedMat en emb_full (ctrlEmbeddedMat flag emb_obs (evalLocalCircuitFlat (C i))) *
            liftSubsetMat emb_full (permMat π) =
          (liftSubsetMat emb_full (permMat π))ᴴ *
            (Complex.exp (Complex.I * (φ : ℂ)) •
              evalCliffordTWord (compiledCtrl2CircuitWord fsk p_g en (emb_full flag) (emb_obs.trans emb_full)
                (hen flag) (fun r => hen (emb_obs r)) (fun r => emb_full.injective.ne (hf_emb r)) (C i)) -
             ctrlEmbeddedMat en emb_full (ctrlEmbeddedMat flag emb_obs (evalLocalCircuitFlat (C i)))) *
            liftSubsetMat emb_full (permMat π) := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
      rw [hrew]
      have hLP_u := liftSubsetMat_mem_unitary emb_full hπ_u
      have hLPH_u : (liftSubsetMat emb_full (permMat π))ᴴ ∈ Matrix.unitaryGroup (QubitVec N) ℂ := by
        rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
        exact (Matrix.mem_unitaryGroup_iff').mp hLP_u
      calc ‖(liftSubsetMat emb_full (permMat π))ᴴ * _ * liftSubsetMat emb_full (permMat π)‖
          ≤ ‖(liftSubsetMat emb_full (permMat π))ᴴ * _‖ * ‖liftSubsetMat emb_full (permMat π)‖ :=
            Matrix.l2_opNorm_mul _ _
        _ ≤ (‖(liftSubsetMat emb_full (permMat π))ᴴ‖ * ‖_‖) * 1 :=
            mul_le_mul (Matrix.l2_opNorm_mul _ _) (unitary_l2_opNorm_le_one hLP_u) (norm_nonneg _) (by positivity)
        _ ≤ (1 * ‖_‖) * 1 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (unitary_l2_opNorm_le_one hLPH_u) (norm_nonneg _)) zero_le_one
        _ ≤ (S : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ)) := by linarith [herr]
    exact ⟨hlen, hc2.2.1, ctrlEmbeddedMat_mem_unitary en emb_full hen hUb_u, φ, herr_b⟩
  let steps := (List.finRange M).map fun i =>
    let w_m := embedCliffordTWord emb_full
      (mcxPatternWord q_M addr anc flag hdisj_aa hanc_inj hf_anc (natToQubitVec q_M i.val))
    (adjointCliffordTWord w_m ++
      compiledCtrl2CircuitWord fsk p_g en (emb_full flag) (emb_obs.trans emb_full)
        (hen flag) (fun r => hen (emb_obs r)) (fun r => emb_full.injective.ne (hf_emb r)) (C i) ++ w_m,
     ctrlEmbeddedMat en emb_full
      (selectCircuitBranchTarget q_M addr anc flag emb_obs hdisj_aa hanc_inj hf_anc hf_addr C i),
     (S : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ)))
  have htel := list_word_compile_telescope steps (fun s hs => by
    simp only [steps, List.mem_map] at hs
    obtain ⟨i, _, rfl⟩ := hs
    exact ⟨(hbranch_ok i).2.2.1, (hbranch_ok i).2.2.2⟩)
  have hprod_ctrl : ∀ L : List (Matrix (QubitVec d_full) (QubitVec d_full) ℂ),
      (L.map (ctrlEmbeddedMat en emb_full)).prod = ctrlEmbeddedMat en emb_full L.prod := by
    intro L; induction L with
    | nil => simp [ctrlEmbeddedMat_one]
    | cons A rest ih => simp [ctrlEmbeddedMat_mul en emb_full hen, ih]
  have htarg_eq : (steps.map fun s => s.2.1).prod = ctrlEmbeddedMat en emb_full U := by
    dsimp only [steps, U, selectCircuitTarget]
    rw [List.map_map, ← hprod_ctrl, List.map_map]; rfl
  have hword_eq : steps.flatMap Prod.fst = w := by
    simp [steps, w, ctrlSelectCircuitWord, List.flatMap_map]
  have hlen_w : w.length ≤ M * (S * ctrl2LocalGateCount fsk p_g + 108 * q_M + 12) := by
    dsimp only [w, ctrlSelectCircuitWord]
    have hfl : ∀ (L : List (Fin M)),
        (L.flatMap fun i =>
          let w_m := embedCliffordTWord emb_full
            (mcxPatternWord q_M addr anc flag hdisj_aa hanc_inj hf_anc (natToQubitVec q_M i.val))
          adjointCliffordTWord w_m ++
            compiledCtrl2CircuitWord fsk p_g en (emb_full flag) (emb_obs.trans emb_full)
              (hen flag) (fun r => hen (emb_obs r)) (fun r => emb_full.injective.ne (hf_emb r)) (C i) ++ w_m).length ≤
          L.length * (S * ctrl2LocalGateCount fsk p_g + 108 * q_M + 12) := by
      intro L; induction L with
      | nil => simp
      | cons i rest ih =>
          rw [List.flatMap_cons, List.length_append, List.length_cons]
          exact (Nat.add_le_add (hbranch_ok i).1 ih).trans_eq (by ring)
    simpa [List.length_finRange] using hfl (List.finRange M)
  have hsteps_le : ctrlSelectCircuitSteps fsk p_g C ≤ M * S * ctrl2LocalBitOps fsk p_g := by
    dsimp only [ctrlSelectCircuitSteps]
    have hsum : ∀ (L : List (Fin M)),
        (L.map fun i => compiledCtrl2CircuitSteps fsk p_g (C i)).sum ≤
          L.length * (S * ctrl2LocalBitOps fsk p_g) := by
      intro L; induction L with
      | nil => simp
      | cons i rest ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          have h1 := (hbranch_ok i).2.1
          nlinarith
    simpa [List.length_finRange, Nat.mul_assoc] using hsum (List.finRange M)
  refine ⟨hlen_w, hsteps_le, hsel.2.1, ?_⟩
  obtain ⟨φ, herr⟩ := htel.2
  rw [hword_eq, htarg_eq] at herr
  have hsum_err : (steps.map fun s => s.2.2).sum = (M : ℝ) * (S : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ)) := by
    simp only [steps, List.map_map, Function.comp_def, List.map_const', List.length_finRange,
      List.sum_replicate, nsmul_eq_mul]
    ring
  rw [hsum_err] at herr
  exact ⟨φ, herr⟩

/-! ### Section 3C: Address-Indexed Common-Clock Group Block-Encoding -/

/-- Pad a `Fin M`-indexed observable family to all natural numbers `idx : ℕ` with `1` for `idx ≥ M`. -/
def padObs {M n : ℕ} (O : Fin M → HermitianMat (QubitVec n) ℂ) (idx : ℕ) :
    HermitianMat (QubitVec n) ℂ :=
  if h : idx < M then O ⟨idx, h⟩ else 1

/-- Ancilla width for address-indexed common-clock group encoding (`ccAncWidth` with `a + q_M + 1`). -/
abbrev idxAncWidth (q_M q_b q_D a : ℕ) : ℕ :=
  ccAncWidth q_b q_D (a + q_M + 1)

/-- Data width for address-indexed common-clock group encoding: `q_M` address qubits + `ccDataWidth`. -/
abbrev idxDataWidth (q_M J q_b q_D n : ℕ) : ℕ :=
  q_M + ccDataWidth J q_b q_D n

/-- Total local width `idxAncWidth + idxDataWidth`. -/
abbrev idxLocalTotal (q_M J q_b q_D a n : ℕ) : ℕ :=
  idxAncWidth q_M q_b q_D a + idxDataWidth q_M J q_b q_D n

/-- Embedding of `ccLocalTotal J q_b q_D (a + q_M + 1) n` into `idxLocalTotal q_M J q_b q_D a n`,
    skipping over the `q_M` address wires placed at `[idxAncWidth .. idxAncWidth + q_M)`. -/
def idxCCEmb (q_M J q_b q_D a n : ℕ) :
    Fin (ccLocalTotal J q_b q_D (a + q_M + 1) n) ↪ Fin (idxLocalTotal q_M J q_b q_D a n) where
  toFun r :=
    if h : r.val < idxAncWidth q_M q_b q_D a then
      ⟨r.val, by unfold idxLocalTotal; omega⟩
    else
      ⟨r.val + q_M, by have := r.isLt; unfold ccLocalTotal idxLocalTotal idxDataWidth idxAncWidth at *; omega⟩
  inj' r₁ r₂ h := by
    have hv := congrArg Fin.val h
    dsimp only at hv
    by_cases h1 : r₁.val < idxAncWidth q_M q_b q_D a <;>
      by_cases h2 : r₂.val < idxAncWidth q_M q_b q_D a
    · simp only [h1, h2, ↓reduceDIte] at hv; exact Fin.ext hv
    · simp only [h1, h2, ↓reduceDIte] at hv; exfalso; omega
    · simp only [h1, h2, ↓reduceDIte] at hv; exfalso; omega
    · simp only [h1, h2, ↓reduceDIte] at hv; exact Fin.ext (by omega)

lemma idxCCEmb_val (q_M J q_b q_D a n : ℕ) (r : Fin (ccLocalTotal J q_b q_D (a + q_M + 1) n)) :
    (idxCCEmb q_M J q_b q_D a n r).val =
      if r.val < idxAncWidth q_M q_b q_D a then r.val else r.val + q_M := by
  by_cases h : r.val < idxAncWidth q_M q_b q_D a
  · rw [ite_pos'' h]
    change Fin.val (if h' : r.val < idxAncWidth q_M q_b q_D a then
      ⟨r.val, _⟩ else ⟨r.val + q_M, _⟩) = r.val
    simp only [h, ↓reduceDIte]
  · rw [ite_neg'' h]
    change Fin.val (if h' : r.val < idxAncWidth q_M q_b q_D a then
      ⟨r.val, _⟩ else ⟨r.val + q_M, _⟩) = r.val + q_M
    simp only [h, ↓reduceDIte]

abbrev idxAddrEmb (q_M J q_b q_D a n : ℕ) : Fin q_M ↪ Fin (idxLocalTotal q_M J q_b q_D a n) :=
  offsetEmb _ (idxAncWidth q_M q_b q_D a) q_M (by unfold idxLocalTotal idxDataWidth; omega)

abbrev idxSelAncEmb (q_M J q_b q_D a n : ℕ) : Fin q_M ↪ Fin (idxLocalTotal q_M J q_b q_D a n) :=
  offsetEmb _ a q_M (by unfold idxLocalTotal idxAncWidth ccAncWidth; omega)

abbrev idxSelFlag (q_M J q_b q_D a n : ℕ) : Fin (idxLocalTotal q_M J q_b q_D a n) :=
  ⟨a + q_M, by unfold idxLocalTotal idxAncWidth ccAncWidth; omega⟩

/-- Embedding of `Fin (a + n)` (shared ancillas `0..a-1` + slot `0` of group `g`) into `idxLocalTotal`. -/
def idxObsEmb {q_M J q_b q_D a n : ℕ} (g : Fin J) :
    Fin (a + n) ↪ Fin (idxLocalTotal q_M J q_b q_D a n) where
  toFun r :=
    if h : r.val < a then
      ⟨r.val, by unfold idxLocalTotal idxAncWidth ccAncWidth; omega⟩
    else
      idxCCEmb q_M J q_b q_D a n (ccGroupSlots (a := a + q_M + 1) g 0 ⟨r.val - a, by have := r.isLt; omega⟩)
  inj' r₁ r₂ h := by
    have hv := congrArg Fin.val h
    dsimp only at hv
    by_cases h1 : r₁.val < a <;> by_cases h2 : r₂.val < a
    · simp only [h1, h2, ↓reduceDIte] at hv; exact Fin.ext hv
    · simp only [h1, h2, ↓reduceDIte] at hv
      rw [idxCCEmb_val] at hv
      have hge : ¬ (ccGroupSlots (J := J) (q_b := q_b) (q_D := q_D) (a := a + q_M + 1) (n := n) g 0
          ⟨r₂.val - a, by have := r₂.isLt; omega⟩).val < idxAncWidth q_M q_b q_D a := by
        simp only [ccGroupSlots, offsetEmb_apply, idxAncWidth]; omega
      rw [ite_neg'' hge] at hv
      simp only [ccGroupSlots, offsetEmb_apply, ccAncWidth] at hv; omega
    · simp only [h1, h2, ↓reduceDIte] at hv
      rw [idxCCEmb_val] at hv
      have hge : ¬ (ccGroupSlots (J := J) (q_b := q_b) (q_D := q_D) (a := a + q_M + 1) (n := n) g 0
          ⟨r₁.val - a, by have := r₁.isLt; omega⟩).val < idxAncWidth q_M q_b q_D a := by
        simp only [ccGroupSlots, offsetEmb_apply, idxAncWidth]; omega
      rw [ite_neg'' hge] at hv
      simp only [ccGroupSlots, offsetEmb_apply, ccAncWidth] at hv; omega
    · dsimp only at h
      simp only [h1, h2, ↓reduceDIte] at h
      have hcc := (idxCCEmb q_M J q_b q_D a n).injective h
      have hq := (ccGroupSlots_inj (a := a + q_M + 1) g _ _ _ _ hcc).2
      have hv' := congrArg Fin.val hq; dsimp only at hv'; exact Fin.ext (by omega)

lemma idxObsEmb_val {q_M J q_b q_D a n : ℕ} (g : Fin J) (r : Fin (a + n)) :
    (idxObsEmb (q_M := q_M) (q_b := q_b) (q_D := q_D) (a := a) (n := n) g r).val =
      if h : r.val < a then r.val
      else (idxCCEmb q_M J q_b q_D a n (ccGroupSlots (a := a + q_M + 1) g 0 ⟨r.val - a, by have := r.isLt; omega⟩)).val := by
  by_cases h : r.val < a
  · simp only [h, ↓reduceDIte]
    change Fin.val (if h' : r.val < a then _ else _) = r.val
    simp only [h, ↓reduceDIte]
  · simp only [h, ↓reduceDIte]
    change Fin.val (if h' : r.val < a then _ else _) = _
    simp only [h, ↓reduceDIte]

/-- Equivalence splitting `idxLocalTotal` into `(addr : QubitVec q_M, cc : QubitVec (ccLocalTotal ...))`. -/
def idxSplitAddrEquiv (q_M J q_b q_D a n : ℕ) :
    QubitVec q_M × QubitVec (ccLocalTotal J q_b q_D (a + q_M + 1) n) ≃
      QubitVec (idxLocalTotal q_M J q_b q_D a n) where
  toFun p u :=
    if h1 : u.val < idxAncWidth q_M q_b q_D a then
      p.2 ⟨u.val, by unfold ccLocalTotal idxAncWidth at *; omega⟩
    else if h2 : u.val < idxAncWidth q_M q_b q_D a + q_M then
      p.1 ⟨u.val - idxAncWidth q_M q_b q_D a, by omega⟩
    else
      p.2 ⟨u.val - q_M, by have := u.isLt; unfold idxLocalTotal idxDataWidth ccLocalTotal idxAncWidth at *; omega⟩
  invFun x :=
    (fun r => x (idxAddrEmb q_M J q_b q_D a n r),
     fun r => x (idxCCEmb q_M J q_b q_D a n r))
  left_inv p := by
    apply Prod.ext
    · funext r
      have h1 : ¬ (idxAddrEmb q_M J q_b q_D a n r).val < idxAncWidth q_M q_b q_D a := by
        rw [offsetEmb_apply]; omega
      have h2 : (idxAddrEmb q_M J q_b q_D a n r).val < idxAncWidth q_M q_b q_D a + q_M := by
        rw [offsetEmb_apply]; have := r.isLt; omega
      simp only [h1, h2, ↓reduceDIte]
      exact congrArg p.1 (Fin.ext (by simp [offsetEmb_apply]))
    · funext r
      by_cases h1 : r.val < idxAncWidth q_M q_b q_D a
      · have he : (idxCCEmb q_M J q_b q_D a n r).val = r.val := by rw [idxCCEmb_val, ite_pos'' h1]
        have h1' : (idxCCEmb q_M J q_b q_D a n r).val < idxAncWidth q_M q_b q_D a := he ▸ h1
        simp only [h1', ↓reduceDIte]
        exact congrArg p.2 (Fin.ext he)
      · have he : (idxCCEmb q_M J q_b q_D a n r).val = r.val + q_M := by rw [idxCCEmb_val, ite_neg'' h1]
        have h1' : ¬ (idxCCEmb q_M J q_b q_D a n r).val < idxAncWidth q_M q_b q_D a := by omega
        have h2' : ¬ (idxCCEmb q_M J q_b q_D a n r).val < idxAncWidth q_M q_b q_D a + q_M := by omega
        simp only [h1', h2', ↓reduceDIte]
        exact congrArg p.2 (Fin.ext (by dsimp only; rw [he]; omega))
  right_inv x := by
    funext u
    dsimp only
    by_cases h1 : u.val < idxAncWidth q_M q_b q_D a
    · simp only [h1, ↓reduceDIte]
      exact congrArg x (Fin.ext (by rw [idxCCEmb_val, ite_pos'' h1]))
    · by_cases h2 : u.val < idxAncWidth q_M q_b q_D a + q_M
      · simp only [h1, h2, ↓reduceDIte]
        exact congrArg x (Fin.ext (by rw [offsetEmb_apply]; dsimp only; omega))
      · simp only [h1, h2, ↓reduceDIte]
        exact congrArg x (Fin.ext (by
          rw [idxCCEmb_val]
          have hnot : ¬ (u.val - q_M < idxAncWidth q_M q_b q_D a) := by omega
          rw [ite_neg'' hnot]; dsimp only; omega))

/-- Block-diagonal common-clock Hermitian Hamiltonian across all `a_vec : QubitVec q_M`. -/
def idxCommonClockGroupHerm {M q_M J q_b q_D n : ℕ} (g : Fin J)
    (O : Fin M → HermitianMat (QubitVec n) ℂ) :
    HermitianMat (QubitVec (idxDataWidth q_M J q_b q_D n)) ℂ :=
  ⟨reindexMat (splitAddEquiv q_M (ccDataWidth J q_b q_D n)).symm
    (Matrix.of fun p q : QubitVec q_M × QubitVec (ccDataWidth J q_b q_D n) =>
      if p.1 = q.1 then
        (commonClockGroupHerm (J := J) (q_b := q_b) (q_D := q_D) g (padObs O (qubitVecToNat p.1))).mat p.2 q.2
      else 0), by
    ext u v
    simp only [reindexMat, Matrix.of_apply]
    set p := (splitAddEquiv q_M (ccDataWidth J q_b q_D n)).symm u
    set q := (splitAddEquiv q_M (ccDataWidth J q_b q_D n)).symm v
    change star (if q.1 = p.1 then
        (commonClockGroupHerm g (padObs O (qubitVecToNat q.1))).mat q.2 p.2 else 0) =
      if p.1 = q.1 then
        (commonClockGroupHerm g (padObs O (qubitVecToNat p.1))).mat p.2 q.2 else 0
    by_cases h : p.1 = q.1
    · rw [ite_pos'' h.symm, ite_pos'' h, h]
      exact congrFun₂ (commonClockGroupHerm g (padObs O (qubitVecToNat q.1))).H p.2 q.2
    · rw [ite_neg'' (Ne.symm h), ite_neg'' h, star_zero]⟩

private lemma idxSel_disj_addr (q_M J q_b q_D a n : ℕ) :
    ∀ r s, idxAddrEmb q_M J q_b q_D a n r ≠ idxSelAncEmb q_M J q_b q_D a n s := fun r s h => by
  have hv := congrArg Fin.val h; simp only [offsetEmb_apply, idxAncWidth, ccAncWidth] at hv
  have := s.isLt; omega

private lemma idxSelFlag_ne_selAnc (q_M J q_b q_D a n : ℕ) :
    ∀ s, idxSelFlag q_M J q_b q_D a n ≠ idxSelAncEmb q_M J q_b q_D a n s := fun s h => by
  have hv := congrArg Fin.val h; simp only [offsetEmb_apply] at hv; have := s.isLt; omega

private lemma idxSelFlag_ne_addr (q_M J q_b q_D a n : ℕ) :
    ∀ r, idxSelFlag q_M J q_b q_D a n ≠ idxAddrEmb q_M J q_b q_D a n r := fun r h => by
  have hv := congrArg Fin.val h; simp only [offsetEmb_apply, idxAncWidth, ccAncWidth] at hv; omega

private lemma idxSelFlag_ne_obs {q_M J q_b q_D a n : ℕ} (g : Fin J) :
    ∀ r, idxSelFlag q_M J q_b q_D a n ≠ idxObsEmb (q_M := q_M) (q_b := q_b) (q_D := q_D) (a := a) (n := n) g r :=
  fun r h => by
    have hv := congrArg Fin.val h
    rw [idxObsEmb_val] at hv
    dsimp only at hv
    split_ifs at hv with hr
    · omega
    · rw [idxCCEmb_val] at hv
      have hge : ¬ (ccGroupSlots (J := J) (q_b := q_b) (q_D := q_D) (a := a + q_M + 1) (n := n) g 0
          ⟨r.val - a, by have := r.isLt; omega⟩).val < idxAncWidth q_M q_b q_D a := by
        simp only [ccGroupSlots, offsetEmb_apply, idxAncWidth]; omega
      rw [ite_neg'' hge] at hv
      simp only [ccGroupSlots, offsetEmb_apply, ccAncWidth] at hv; omega

private lemma idxAddr_ne_obs {q_M J q_b q_D a n : ℕ} (g : Fin J) :
    ∀ r s, idxAddrEmb q_M J q_b q_D a n r ≠ idxObsEmb (q_M := q_M) (q_b := q_b) (q_D := q_D) (a := a) (n := n) g s :=
  fun r s h => by
    have hv := congrArg Fin.val h
    rw [offsetEmb_apply, idxObsEmb_val] at hv
    split_ifs at hv with hs
    · unfold idxAncWidth ccAncWidth at hv; omega
    · rw [idxCCEmb_val] at hv
      have hge : ¬ (ccGroupSlots (J := J) (q_b := q_b) (q_D := q_D) (a := a + q_M + 1) (n := n) g 0
          ⟨s.val - a, by have := s.isLt; omega⟩).val < idxAncWidth q_M q_b q_D a := by
        simp only [ccGroupSlots, offsetEmb_apply, idxAncWidth]; omega
      rw [ite_neg'' hge] at hv
      simp only [ccGroupSlots, offsetEmb_apply, idxAncWidth] at hv
      have := r.isLt; omega

private lemma idxSelAnc_ne_obs {q_M J q_b q_D a n : ℕ} (g : Fin J) :
    ∀ r s, idxSelAncEmb q_M J q_b q_D a n r ≠ idxObsEmb (q_M := q_M) (q_b := q_b) (q_D := q_D) (a := a) (n := n) g s :=
  fun r s h => by
    have hv := congrArg Fin.val h
    rw [offsetEmb_apply, idxObsEmb_val] at hv
    split_ifs at hv with hs
    · omega
    · rw [idxCCEmb_val] at hv
      have hge : ¬ (ccGroupSlots (J := J) (q_b := q_b) (q_D := q_D) (a := a + q_M + 1) (n := n) g 0
          ⟨s.val - a, by have := s.isLt; omega⟩).val < idxAncWidth q_M q_b q_D a := by
        simp only [ccGroupSlots, offsetEmb_apply, idxAncWidth]; omega
      rw [ite_neg'' hge] at hv
      simp only [ccGroupSlots, offsetEmb_apply, ccAncWidth] at hv
      have := r.isLt; omega

/-- **Address-Indexed Common-Clock Group Block-Encoding Word (`idxCommonClockGroupEncWord`):**
    Uses `ctrlSelectCircuitWord` inside the common-clock router so the `2^{q_b}`-slot router
    is SHARED across all `M` observables! -/
def idxCommonClockGroupEncWord {M a n S N J q_b q_D : ℕ}
    (fsk : FiniteSynthSpec) (p_g : ℕ) (q_M : ℕ) (hqM : M ≤ 2 ^ q_M)
    (ctrl : Fin N) (emb : Fin (idxLocalTotal q_M J q_b q_D a n) ↪ Fin N)
    (hctrl : ∀ r, ctrl ≠ emb r) (g : Fin J)
    (C : Fin M → LocalGateCircuitDesc a n S) : List (CliffordTGate N) :=
  let embCC := (idxCCEmb q_M J q_b q_D a n).trans emb
  let w_prep := embedCliffordTWord embCC (ccPrepWord (a := a + q_M + 1) g)
  let w_pad := ccCtrlPadWord (J := J) (q_b := q_b) (q_D := q_D) (a := a + q_M + 1) (n := n)
    ctrl embCC (fun r => hctrl (idxCCEmb q_M J q_b q_D a n r))
  let w_sel := ctrlSelectCircuitWord fsk p_g q_M hqM ctrl emb hctrl
    (idxAddrEmb q_M J q_b q_D a n) (idxSelAncEmb q_M J q_b q_D a n) (idxSelFlag q_M J q_b q_D a n)
    (idxObsEmb g) (idxSel_disj_addr q_M J q_b q_D a n) (idxSelAncEmb q_M J q_b q_D a n).injective
    (idxSelFlag_ne_selAnc q_M J q_b q_D a n) (idxSelFlag_ne_obs g) C
  adjointCliffordTWord w_prep ++ (w_pad ++ w_sel) ++ w_prep

/-- Exact local target unitary of `idxCommonClockGroupEncWord` on `QubitVec (idxLocalTotal ...)`. -/
def idxCommonClockGroupEncTarget {M a n S J q_b q_D : ℕ}
    (q_M : ℕ) (g : Fin J) (C : Fin M → LocalGateCircuitDesc a n S) :
    Matrix (QubitVec (idxLocalTotal q_M J q_b q_D a n))
      (QubitVec (idxLocalTotal q_M J q_b q_D a n)) ℂ :=
  let P := liftSubsetMat (idxCCEmb q_M J q_b q_D a n) (evalCliffordTWord (ccPrepWord (a := a + q_M + 1) g))
  let Pad := liftSubsetMat (idxCCEmb q_M J q_b q_D a n) (evalCliffordTWord (ccLocalPadWord J q_b q_D (a + q_M + 1) n))
  let Sel := selectCircuitTarget q_M (idxAddrEmb q_M J q_b q_D a n) (idxSelAncEmb q_M J q_b q_D a n)
    (idxSelFlag q_M J q_b q_D a n) (idxObsEmb g)
    (idxSel_disj_addr q_M J q_b q_D a n) (idxSelAncEmb q_M J q_b q_D a n).injective
    (idxSelFlag_ne_selAnc q_M J q_b q_D a n) (idxSelFlag_ne_addr q_M J q_b q_D a n) C
  Pᴴ * (Pad * Sel) * P

/-- Helper: `ccPrepWord` preserves all `ccShAncEmb` wires when all `ccAncWidth` ancillas start at `0`. -/
private lemma evalCliffordTWord_ccPrep_preserves_shAnc {J q_b q_D a_ext n : ℕ} (g : Fin J)
    (dv : QubitVec (ccDataWidth J q_b q_D n)) (z : QubitVec (ccLocalTotal J q_b q_D a_ext n))
    (hne : evalCliffordTWord (ccPrepWord (a := a_ext) g) z
      (splitAddEquiv (ccAncWidth q_b q_D a_ext) (ccDataWidth J q_b q_D n) (0, dv)) ≠ 0) :
    ∀ r : Fin a_ext, z (ccShAncEmb J q_b q_D a_ext n r) = 0 := by
  set x0 := splitAddEquiv (ccAncWidth q_b q_D a_ext) (ccDataWidth J q_b q_D n) (0, dv)
  obtain ⟨π_rt, hrt_eval, hrt_out, _⟩ := evalCliffordTWord_route q_b n
    (ccURegEmb J q_b q_D a_ext n) (ccGroupSlots g)
    (fun k s q h => by
      have hv := congrArg Fin.val h; simp only [ccGroupSlots, offsetEmb_apply, ccAncWidth] at hv
      have := k.isLt; omega)
    (ccGroupSlots_inj g)
  obtain ⟨π_lt, hlt_eval, hlt_clean⟩ := evalCliffordTWord_ltCmp q_D
    (ccVRegEmb J q_b q_D a_ext n) (ccJRegEmb J q_b q_D a_ext n)
    (ccEnCC J q_b q_D a_ext n) (ccBorEmb J q_b q_D a_ext n)
    (ccS1 J q_b q_D a_ext n) (ccS2 J q_b q_D a_ext n)
    (ccBorEmb J q_b q_D a_ext n).injective
    (offsetEmb_disj _ _ (Or.inl (by omega)))
    (offsetEmb_disj _ _ (Or.inr (by unfold ccAncWidth; omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (offsetEmb_ne_wire _ _ (Or.inl (by unfold ccAncWidth; omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (offsetEmb_ne_wire _ _ (Or.inl (by unfold ccAncWidth; omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (offsetEmb_ne_wire _ _ (Or.inl (by unfold ccAncWidth; omega)))
    (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
    (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
  have hprep_eq : evalCliffordTWord (ccPrepWord (a := a_ext) g) =
      permMat π_rt * permMat π_lt *
        (evalCliffordTWord (hadamardLayerWord (ccVRegEmb J q_b q_D a_ext n)) *
         evalCliffordTWord (hadamardLayerWord (ccURegEmb J q_b q_D a_ext n))) := by
    simp only [ccPrepWord, evalCliffordTWord_append, hrt_eval, hlt_eval, Matrix.mul_assoc]
  rw [hprep_eq, permMat_mul, Matrix.mul_apply] at hne
  have hex : ∃ w : QubitVec (ccLocalTotal J q_b q_D a_ext n),
      permMat (π_lt.trans π_rt) z w ≠ 0 ∧
      (evalCliffordTWord (hadamardLayerWord (ccVRegEmb J q_b q_D a_ext n)) *
       evalCliffordTWord (hadamardLayerWord (ccURegEmb J q_b q_D a_ext n))) w x0 ≠ 0 := by
    by_contra hall; push Not at hall
    apply hne; refine Finset.sum_eq_zero fun w _ => ?_
    by_cases h1 : permMat (π_lt.trans π_rt) z w = 0
    · rw [h1, zero_mul]
    · rw [hall w h1, mul_zero]
  obtain ⟨w, hzw, hwx⟩ := hex
  have hz_eq : z = π_rt (π_lt w) := by
    simp only [permMat] at hzw
    by_contra hne_z; exact hzw (ite_neg'' hne_z _ _)
  rw [Matrix.mul_apply] at hwx
  have hex2 : ∃ w1 : QubitVec (ccLocalTotal J q_b q_D a_ext n),
      evalCliffordTWord (hadamardLayerWord (ccVRegEmb J q_b q_D a_ext n)) w w1 ≠ 0 ∧
      evalCliffordTWord (hadamardLayerWord (ccURegEmb J q_b q_D a_ext n)) w1 x0 ≠ 0 := by
    by_contra hall; push Not at hall
    apply hwx; refine Finset.sum_eq_zero fun w1 _ => ?_
    by_cases h1 : evalCliffordTWord (hadamardLayerWord (ccVRegEmb J q_b q_D a_ext n)) w w1 = 0
    · rw [h1, zero_mul]
    · rw [hall w1 h1, mul_zero]
  obtain ⟨w1, hw_v, hw1_u⟩ := hex2
  rw [evalCliffordTWord_hadamardLayer _ (ccVRegEmb J q_b q_D a_ext n).injective] at hw_v
  rw [evalCliffordTWord_hadamardLayer _ (ccURegEmb J q_b q_D a_ext n).injective] at hw1_u
  have hout_v : ∀ u, u ∉ Set.range (ccVRegEmb J q_b q_D a_ext n) → w u = w1 u := by
    by_contra hn; exact hw_v (ite_neg'' hn _ _)
  have hout_u : ∀ u, u ∉ Set.range (ccURegEmb J q_b q_D a_ext n) → w1 u = x0 u := by
    by_contra hn; exact hw1_u (ite_neg'' hn _ _)
  have hx0_anc : ∀ u : Fin (ccLocalTotal J q_b q_D a_ext n), u.val < ccAncWidth q_b q_D a_ext → x0 u = 0 := fun u hu => by
    simp [x0, splitAddEquiv, hu]
  have hw_anc_eq : ∀ u : Fin (ccLocalTotal J q_b q_D a_ext n),
      u ∉ Set.range (ccVRegEmb J q_b q_D a_ext n) →
      u ∉ Set.range (ccURegEmb J q_b q_D a_ext n) →
      u.val < ccAncWidth q_b q_D a_ext → w u = 0 := fun u hv hu ha => by
    rw [hout_v u hv, hout_u u hu, hx0_anc u ha]
  have hlt_w : π_lt w = Function.update w (ccEnCC J q_b q_D a_ext n)
      (if qubitVecToNat (fun r => w (ccVRegEmb J q_b q_D a_ext n r)) <
          qubitVecToNat (fun r => w (ccJRegEmb J q_b q_D a_ext n r))
        then 1 - w (ccEnCC J q_b q_D a_ext n) else w (ccEnCC J q_b q_D a_ext n)) := by
    apply hlt_clean w
    · intro k; exact hw_anc_eq _
        (fun ⟨r, hr⟩ => offsetEmb_disj _ _ (Or.inl (by omega)) r k hr)
        (fun ⟨r, hr⟩ => offsetEmb_disj _ _ (Or.inl (by omega)) r k hr)
        (by rw [offsetEmb_apply]; unfold ccAncWidth; have := k.isLt; omega)
    · exact hw_anc_eq _
        (fun ⟨r, hr⟩ => offsetEmb_ne_wire _ _ (Or.inr (by omega)) r hr.symm)
        (fun ⟨r, hr⟩ => offsetEmb_ne_wire _ _ (Or.inr (by omega)) r hr.symm)
        (by change a_ext + q_b + q_D + (q_D + 1) < ccAncWidth q_b q_D a_ext; unfold ccAncWidth; omega)
    · exact hw_anc_eq _
        (fun ⟨r, hr⟩ => offsetEmb_ne_wire _ _ (Or.inr (by omega)) r hr.symm)
        (fun ⟨r, hr⟩ => offsetEmb_ne_wire _ _ (Or.inr (by omega)) r hr.symm)
        (by change a_ext + q_b + q_D + (q_D + 1) + 1 < ccAncWidth q_b q_D a_ext; unfold ccAncWidth; omega)
  intro r
  rw [hz_eq, hrt_out _ _ (fun s q h => by
      have hv := congrArg Fin.val h; simp only [ccGroupSlots, offsetEmb_apply, ccAncWidth] at hv
      have := r.isLt; omega),
    hlt_w, Function.update_of_ne (offsetEmb_ne_wire _ _ (Or.inr (by omega)) r).symm]
  exact hw_anc_eq _
    (fun ⟨s, hs⟩ => offsetEmb_disj _ _ (Or.inr (by omega)) s r hs)
    (fun ⟨s, hs⟩ => offsetEmb_disj _ _ (Or.inr (by omega)) s r hs)
    (by rw [offsetEmb_apply]; unfold ccAncWidth; have := r.isLt; omega)

/-- **Main Theorem for Address-Indexed Common-Clock Group Block-Encoding:**
    Proves gate count `M * (S * ctrl2LocalGateCount + 108 * q_M + 12) + 34 * (2^q_b - 1) * n + ...`,
    unitarity, full operator-norm error `≤ M * S * 2^{-p_g}` against `ctrlEmbeddedMat`, and
    **EXACT zero block** equal to `idxCommonClockGroupHerm g O`! -/
theorem evalCliffordTWord_idxCommonClockGroupEnc {M a n S N J q_b q_D : ℕ}
    (fsk : FiniteSynthSpec) (p_g : ℕ) (hp_g : 1 ≤ p_g) (q_M : ℕ) (hqM : M ≤ 2 ^ q_M)
    (ctrl : Fin N) (emb : Fin (idxLocalTotal q_M J q_b q_D a n) ↪ Fin N)
    (hctrl : ∀ r, ctrl ≠ emb r) (g : Fin J)
    (C : Fin M → LocalGateCircuitDesc a n S)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO : ∀ i, zeroBlock (evalLocalCircuit (C i)) = (O i).mat) :
    let w_idx := idxCommonClockGroupEncWord fsk p_g q_M hqM ctrl emb hctrl g C
    let U_idx := idxCommonClockGroupEncTarget (J := J) (q_b := q_b) (q_D := q_D) q_M g C
    w_idx.length ≤ M * (S * ctrl2LocalGateCount fsk p_g + 108 * q_M + 12) +
        34 * (2 ^ q_b - 1) * n + 98 * q_D + 2 * q_b + 29 ∧
    U_idx ∈ Matrix.unitaryGroup (QubitVec (idxLocalTotal q_M J q_b q_D a n)) ℂ ∧
    (∃ φ : ℝ,
      ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w_idx -
        ctrlEmbeddedMat ctrl emb U_idx‖ ≤ (M : ℝ) * (S : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ))) ∧
    zeroBlock (fun p q : QubitVec (idxAncWidth q_M q_b q_D a) × QubitVec (idxDataWidth q_M J q_b q_D n) =>
      U_idx (splitAddEquiv (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n) p)
        (splitAddEquiv (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n) q)) =
      (idxCommonClockGroupHerm g O).mat := by
  intro w_idx U_idx
  set embCC := (idxCCEmb q_M J q_b q_D a n).trans emb
  set P_cc := evalCliffordTWord (ccPrepWord (J := J) (q_b := q_b) (q_D := q_D) (a := a + q_M + 1) (n := n) g)
  set Pad_cc := evalCliffordTWord (ccLocalPadWord J q_b q_D (a + q_M + 1) n)
  set P := liftSubsetMat (idxCCEmb q_M J q_b q_D a n) P_cc
  set Pad := liftSubsetMat (idxCCEmb q_M J q_b q_D a n) Pad_cc
  set Sel := selectCircuitTarget q_M (idxAddrEmb q_M J q_b q_D a n) (idxSelAncEmb q_M J q_b q_D a n)
    (idxSelFlag q_M J q_b q_D a n) (idxObsEmb g)
    (idxSel_disj_addr q_M J q_b q_D a n) (idxSelAncEmb q_M J q_b q_D a n).injective
    (idxSelFlag_ne_selAnc q_M J q_b q_D a n) (idxSelFlag_ne_addr q_M J q_b q_D a n) C
  have hsel := evalCliffordTWord_ctrlSelectCircuit fsk p_g hp_g q_M hqM ctrl emb hctrl
    (idxAddrEmb q_M J q_b q_D a n) (idxSelAncEmb q_M J q_b q_D a n) (idxSelFlag q_M J q_b q_D a n)
    (idxObsEmb g) (idxSel_disj_addr q_M J q_b q_D a n) (idxSelAncEmb q_M J q_b q_D a n).injective
    (idxSelFlag_ne_selAnc q_M J q_b q_D a n) (idxSelFlag_ne_addr q_M J q_b q_D a n) (idxSelFlag_ne_obs g)
    (idxAddr_ne_obs g) (idxSelAnc_ne_obs g) C
  have hP_u : P ∈ Matrix.unitaryGroup (QubitVec (idxLocalTotal q_M J q_b q_D a n)) ℂ :=
    liftSubsetMat_mem_unitary _ (evalCliffordTWord_mem_unitary _)
  have hPH_u : Pᴴ ∈ Matrix.unitaryGroup (QubitVec (idxLocalTotal q_M J q_b q_D a n)) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
    exact (Matrix.mem_unitaryGroup_iff').mp hP_u
  have hPad_u : Pad ∈ Matrix.unitaryGroup (QubitVec (idxLocalTotal q_M J q_b q_D a n)) ℂ :=
    liftSubsetMat_mem_unitary _ (evalCliffordTWord_mem_unitary _)
  have hU_idx_u : U_idx ∈ Matrix.unitaryGroup (QubitVec (idxLocalTotal q_M J q_b q_D a n)) ℂ :=
    Submonoid.mul_mem _ (Submonoid.mul_mem _ hPH_u (Submonoid.mul_mem _ hPad_u hsel.2.2.1)) hP_u
  -- Length bound
  have hprep_len := ccPrepWord_length (J := J) (q_b := q_b) (q_D := q_D) (a := a + q_M + 1) (n := n) g
  have hpad_len := ccCtrlPadWord_length (J := J) (q_b := q_b) (q_D := q_D) (a := a + q_M + 1) (n := n)
      ctrl embCC (fun r => hctrl (idxCCEmb q_M J q_b q_D a n r))
  have hlen : w_idx.length ≤ M * (S * ctrl2LocalGateCount fsk p_g + 108 * q_M + 12) +
      34 * (2 ^ q_b - 1) * n + 98 * q_D + 2 * q_b + 29 := by
    simp only [w_idx, idxCommonClockGroupEncWord, List.length_append, adjointCliffordTWord_length,
      embedCliffordTWord_length]
    have h1 := hsel.1
    change (ccPrepWord (a := a + q_M + 1) g).length +
      ((ccCtrlPadWord ctrl embCC (fun r => hctrl (idxCCEmb q_M J q_b q_D a n r))).length + _) +
      (ccPrepWord (a := a + q_M + 1) g).length ≤ _
    rw [hpad_len, hprep_len]
    have h17 : 2 * (17 * (2 ^ q_b - 1) * n) = 34 * (2 ^ q_b - 1) * n := by ring
    omega
  -- Operator-norm error bound
  have herr : ∃ φ : ℝ,
      ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w_idx -
        ctrlEmbeddedMat ctrl emb U_idx‖ ≤ (M : ℝ) * (S : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ)) := by
    obtain ⟨φ, hφ⟩ := hsel.2.2.2
    refine ⟨φ, ?_⟩
    have hpad_cc_eval : evalCliffordTWord (ccCtrlPadWord (J := J) (q_b := q_b) (q_D := q_D)
        (a := a + q_M + 1) (n := n) ctrl embCC (fun r => hctrl (idxCCEmb q_M J q_b q_D a n r))) =
        ctrlEmbeddedMat ctrl embCC Pad_cc := by
      have henc_ne : ccEnCC J q_b q_D (a + q_M + 1) n ≠ ccPad J q_b q_D (a + q_M + 1) n := by
        intro h; have := congrArg Fin.val h; dsimp only at this; omega
      have hpad_local : Pad_cc =
          permMat (Equiv.mk
            (fun x : QubitVec (ccLocalTotal J q_b q_D (a + q_M + 1) n) =>
              Function.update x (ccPad J q_b q_D (a + q_M + 1) n)
                (if x (ccEnCC J q_b q_D (a + q_M + 1) n) = 0 then
                  1 - x (ccPad J q_b q_D (a + q_M + 1) n) else x (ccPad J q_b q_D (a + q_M + 1) n)))
            (fun x : QubitVec (ccLocalTotal J q_b q_D (a + q_M + 1) n) =>
              Function.update x (ccPad J q_b q_D (a + q_M + 1) n)
                (if x (ccEnCC J q_b q_D (a + q_M + 1) n) = 0 then
                  1 - x (ccPad J q_b q_D (a + q_M + 1) n) else x (ccPad J q_b q_D (a + q_M + 1) n)))
            (fun x => by
              funext u; dsimp only
              by_cases hu : u = ccPad J q_b q_D (a + q_M + 1) n
              · subst hu; simp only [Function.update_self, Function.update_of_ne henc_ne]
                by_cases he : x (ccEnCC J q_b q_D (a + q_M + 1) n) = 0
                · rw [ite_pos'' he, ite_pos'' he]; rcases qbit_cases'' (x (ccPad J q_b q_D (a + q_M + 1) n)) with h | h <;> simp [h]
                · rw [ite_neg'' he, ite_neg'' he]
              · rw [Function.update_of_ne hu, Function.update_of_ne hu])
            (fun x => by
              funext u; dsimp only
              by_cases hu : u = ccPad J q_b q_D (a + q_M + 1) n
              · subst hu; simp only [Function.update_self, Function.update_of_ne henc_ne]
                by_cases he : x (ccEnCC J q_b q_D (a + q_M + 1) n) = 0
                · rw [ite_pos'' he, ite_pos'' he]; rcases qbit_cases'' (x (ccPad J q_b q_D (a + q_M + 1) n)) with h | h <;> simp [h]
                · rw [ite_neg'' he, ite_neg'' he]
              · rw [Function.update_of_ne hu, Function.update_of_ne hu])) := by
        simp only [Pad_cc, ccLocalPadWord, evalCliffordTWord_append, evalCliffordTWord_pauliX,
          evalCliffordTWord, evalCliffordTGate, Matrix.mul_one]
        rw [cnotQubitGate_eq_permMat _ _ henc_ne, permMat_mul, permMat_mul]
        congr 1; ext x u
        dsimp only [Equiv.trans_apply, Equiv.coe_fn_mk, flipBitEquiv, cnotEquiv]
        by_cases hu : u = ccPad J q_b q_D (a + q_M + 1) n
        · subst hu; simp only [Function.update_of_ne henc_ne.symm, Function.update_self, ↓reduceIte]
          rcases qbit_cases'' (x (ccEnCC J q_b q_D (a + q_M + 1) n)) with he | he <;>
            rcases qbit_cases'' (x (ccPad J q_b q_D (a + q_M + 1) n)) with hp | hp <;> simp [he, hp]
        · by_cases he : u = ccEnCC J q_b q_D (a + q_M + 1) n
          · subst he; simp only [Function.update_self, Function.update_of_ne henc_ne, henc_ne, ↓reduceIte]
            rcases qbit_cases'' (x (ccEnCC J q_b q_D (a + q_M + 1) n)) with h | h <;> simp [h]
          · simp only [Function.update_of_ne he, Function.update_of_ne hu, hu, ↓reduceIte]
      have hctrl_cc : ∀ r, ctrl ≠ embCC r := fun r => hctrl (idxCCEmb q_M J q_b q_D a n r)
      have hpad_ctrl : evalCliffordTWord (ccCtrlPadWord (J := J) (q_b := q_b) (q_D := q_D)
          (a := a + q_M + 1) (n := n) ctrl embCC hctrl_cc) =
          permMat (Equiv.mk
            (fun x : QubitVec N =>
              Function.update x (embCC (ccPad J q_b q_D (a + q_M + 1) n))
                (if x ctrl = 1 ∧ x (embCC (ccEnCC J q_b q_D (a + q_M + 1) n)) = 0 then
                  1 - x (embCC (ccPad J q_b q_D (a + q_M + 1) n)) else x (embCC (ccPad J q_b q_D (a + q_M + 1) n))))
            (fun x : QubitVec N =>
              Function.update x (embCC (ccPad J q_b q_D (a + q_M + 1) n))
                (if x ctrl = 1 ∧ x (embCC (ccEnCC J q_b q_D (a + q_M + 1) n)) = 0 then
                  1 - x (embCC (ccPad J q_b q_D (a + q_M + 1) n)) else x (embCC (ccPad J q_b q_D (a + q_M + 1) n))))
            (fun x => by
              funext u; dsimp only
              by_cases hu : u = embCC (ccPad J q_b q_D (a + q_M + 1) n)
              · subst hu
                simp only [Function.update_self, Function.update_of_ne (hctrl_cc _),
                  Function.update_of_ne (embCC.injective.ne henc_ne)]
                by_cases hc : x ctrl = 1 ∧ x (embCC (ccEnCC J q_b q_D (a + q_M + 1) n)) = 0
                · rw [ite_pos'' hc, ite_pos'' hc]; rcases qbit_cases'' (x (embCC (ccPad J q_b q_D (a + q_M + 1) n))) with h | h <;> simp [h]
                · rw [ite_neg'' hc, ite_neg'' hc]
              · rw [Function.update_of_ne hu, Function.update_of_ne hu])
            (fun x => by
              funext u; dsimp only
              by_cases hu : u = embCC (ccPad J q_b q_D (a + q_M + 1) n)
              · subst hu
                simp only [Function.update_self, Function.update_of_ne (hctrl_cc _),
                  Function.update_of_ne (embCC.injective.ne henc_ne)]
                by_cases hc : x ctrl = 1 ∧ x (embCC (ccEnCC J q_b q_D (a + q_M + 1) n)) = 0
                · rw [ite_pos'' hc, ite_pos'' hc]; rcases qbit_cases'' (x (embCC (ccPad J q_b q_D (a + q_M + 1) n))) with h | h <;> simp [h]
                · rw [ite_neg'' hc, ite_neg'' hc]
              · rw [Function.update_of_ne hu, Function.update_of_ne hu])) := by
        simp only [ccCtrlPadWord, evalCliffordTWord_append, evalCliffordTWord_pauliX,
          evalCliffordTWord_toffoli, permMat_mul]
        congr 1; ext x u
        dsimp only [Equiv.trans_apply, Equiv.coe_fn_mk, flipBitEquiv, toffoliEquiv]
        by_cases hu : u = embCC (ccPad J q_b q_D (a + q_M + 1) n)
        · subst hu
          simp only [Function.update_of_ne (embCC.injective.ne henc_ne.symm), Function.update_self,
            Function.update_of_ne (hctrl_cc _), ↓reduceIte]
          rcases qbit_cases'' (x ctrl) with hc | hc <;>
            rcases qbit_cases'' (x (embCC (ccEnCC J q_b q_D (a + q_M + 1) n))) with he | he <;>
            rcases qbit_cases'' (x (embCC (ccPad J q_b q_D (a + q_M + 1) n))) with hp | hp <;> simp [hc, he, hp]
        · by_cases he : u = embCC (ccEnCC J q_b q_D (a + q_M + 1) n)
          · subst he
            simp only [Function.update_self, Function.update_of_ne (embCC.injective.ne henc_ne),
              embCC.injective.ne henc_ne, ↓reduceIte]
            rcases qbit_cases'' (x (embCC (ccEnCC J q_b q_D (a + q_M + 1) n))) with h | h <;> simp [h]
          · simp only [Function.update_of_ne he, Function.update_of_ne hu, hu, ↓reduceIte]
      rw [hpad_ctrl, hpad_local]; ext y x
      simp only [permMat, ctrlEmbeddedMat, liftSubsetMat, Equiv.coe_fn_mk]
      by_cases h1 : y ctrl = 1 ∧ x ctrl = 1
      · rw [ite_pos'' h1]
        have hiff : (y = Function.update x (embCC (ccPad J q_b q_D (a + q_M + 1) n))
            (if x ctrl = 1 ∧ x (embCC (ccEnCC J q_b q_D (a + q_M + 1) n)) = 0 then
              1 - x (embCC (ccPad J q_b q_D (a + q_M + 1) n)) else x (embCC (ccPad J q_b q_D (a + q_M + 1) n)))) ↔
            ((∀ j, j ∉ Set.range embCC → y j = x j) ∧
             (fun i => y (embCC i)) = Function.update (fun i => x (embCC i)) (ccPad J q_b q_D (a + q_M + 1) n)
               (if x (embCC (ccEnCC J q_b q_D (a + q_M + 1) n)) = 0 then
                 1 - x (embCC (ccPad J q_b q_D (a + q_M + 1) n)) else x (embCC (ccPad J q_b q_D (a + q_M + 1) n)))) := by
          constructor
          · intro hy; subst hy
            refine ⟨fun j hj => Function.update_of_ne (fun h => hj ⟨ccPad J q_b q_D (a + q_M + 1) n, h.symm⟩) _ _,
              funext fun i => ?_⟩
            by_cases hi : i = ccPad J q_b q_D (a + q_M + 1) n
            · subst hi; simp [h1.2]
            · rw [Function.update_of_ne (embCC.injective.ne hi), Function.update_of_ne hi]
          · rintro ⟨ho, hin⟩; funext u
            by_cases hu : u ∈ Set.range embCC
            · obtain ⟨i, rfl⟩ := hu; have hi := congrFun hin i
              by_cases hip : i = ccPad J q_b q_D (a + q_M + 1) n
              · subst hip; simpa [h1.2] using hi
              · rw [Function.update_of_ne (embCC.injective.ne hip)]; simpa [hip] using hi
            · rw [Function.update_of_ne (fun h => hu ⟨ccPad J q_b q_D (a + q_M + 1) n, h.symm⟩)]; exact ho u hu
        by_cases hy : y = Function.update x (embCC (ccPad J q_b q_D (a + q_M + 1) n))
            (if x ctrl = 1 ∧ x (embCC (ccEnCC J q_b q_D (a + q_M + 1) n)) = 0 then
              1 - x (embCC (ccPad J q_b q_D (a + q_M + 1) n)) else x (embCC (ccPad J q_b q_D (a + q_M + 1) n)))
        · have h2 := hiff.mp hy; rw [ite_pos'' hy, ite_pos'' h2.1, ite_pos'' h2.2]
        · rw [ite_neg'' hy]
          by_cases ho : ∀ j, j ∉ Set.range embCC → y j = x j
          · rw [ite_pos'' ho, ite_neg'' (fun hin => hy (hiff.mpr ⟨ho, hin⟩))]
          · rw [ite_neg'' ho]
      · rw [ite_neg'' h1]
        by_cases hx1 : x ctrl = 1
        · have hy0 : y ctrl ≠ 1 := fun hy1 => h1 ⟨hy1, hx1⟩
          have hne1 : y ≠ x := fun h => hy0 (h ▸ hx1)
          have hne2 : y ≠ Function.update x (embCC (ccPad J q_b q_D (a + q_M + 1) n))
              (if x ctrl = 1 ∧ x (embCC (ccEnCC J q_b q_D (a + q_M + 1) n)) = 0 then
                1 - x (embCC (ccPad J q_b q_D (a + q_M + 1) n)) else x (embCC (ccPad J q_b q_D (a + q_M + 1) n))) := by
            intro h; apply hy0
            have := congrFun h ctrl; rw [Function.update_of_ne (hctrl_cc _), hx1] at this; exact this
          rw [ite_neg'' hne2, ite_neg'' hne1]
        · simp only [hx1, false_and, ↓reduceIte, Function.update_eq_self]
    have hpad_eval : evalCliffordTWord (ccCtrlPadWord (J := J) (q_b := q_b) (q_D := q_D)
        (a := a + q_M + 1) (n := n) ctrl embCC (fun r => hctrl (idxCCEmb q_M J q_b q_D a n r))) =
        ctrlEmbeddedMat ctrl emb Pad := by
      rw [hpad_cc_eval]
      -- `ctrlEmbeddedMat ctrl (idxCCEmb.trans emb) Pad_cc = ctrlEmbeddedMat ctrl emb (liftSubsetMat idxCCEmb Pad_cc)`
      ext y x
      simp only [ctrlEmbeddedMat, Pad, liftSubsetMat]
      by_cases h1 : y ctrl = 1 ∧ x ctrl = 1
      · rw [ite_pos'' h1, ite_pos'' h1]
        have hiff : (∀ j, j ∉ Set.range embCC → y j = x j) ↔
            ((∀ j, j ∉ Set.range emb → y j = x j) ∧
             (∀ i, i ∉ Set.range (idxCCEmb q_M J q_b q_D a n) → y (emb i) = x (emb i))) := by
          constructor
          · intro h
            refine ⟨fun j hj => h j (fun ⟨r, hr⟩ => hj ⟨idxCCEmb q_M J q_b q_D a n r, hr⟩),
              fun i hi => h (emb i) (fun ⟨r, hr⟩ => hi ⟨r, emb.injective hr⟩)⟩
          · rintro ⟨ho, hi⟩ j hj
            by_cases hje : j ∈ Set.range emb
            · obtain ⟨i, rfl⟩ := hje
              exact hi i (fun ⟨r, hr⟩ => hj ⟨r, congrArg emb hr⟩)
            · exact ho j hje
        by_cases hc : ∀ j, j ∉ Set.range embCC → y j = x j
        · have hp := hiff.mp hc
          rw [ite_pos'' hc, ite_pos'' hp.1, ite_pos'' hp.2]; rfl
        · rw [ite_neg'' hc]
          by_cases ho : ∀ j, j ∉ Set.range emb → y j = x j
          · rw [ite_pos'' ho, ite_neg'' (fun hi => hc (hiff.mpr ⟨ho, hi⟩))]
          · rw [ite_neg'' ho]
      · rw [ite_neg'' h1, ite_neg'' h1]
    have hprep_eval : evalCliffordTWord (embedCliffordTWord embCC (ccPrepWord (a := a + q_M + 1) g)) =
        liftSubsetMat emb P := by
      rw [evalCliffordTWord_embed]
      -- `liftSubsetMat (idxCCEmb.trans emb) P_cc = liftSubsetMat emb (liftSubsetMat idxCCEmb P_cc)`
      ext y x
      simp only [liftSubsetMat, P, embCC]
      have hiff : (∀ j, j ∉ Set.range ((idxCCEmb q_M J q_b q_D a n).trans emb) → y j = x j) ↔
          ((∀ j, j ∉ Set.range emb → y j = x j) ∧
           (∀ i, i ∉ Set.range (idxCCEmb q_M J q_b q_D a n) → y (emb i) = x (emb i))) := by
        constructor
        · intro h
          refine ⟨fun j hj => h j (fun ⟨r, hr⟩ => hj ⟨idxCCEmb q_M J q_b q_D a n r, hr⟩),
            fun i hi => h (emb i) (fun ⟨r, hr⟩ => hi ⟨r, emb.injective hr⟩)⟩
        · rintro ⟨ho, hi⟩ j hj
          by_cases hje : j ∈ Set.range emb
          · obtain ⟨i, rfl⟩ := hje
            exact hi i (fun ⟨r, hr⟩ => hj ⟨r, congrArg emb hr⟩)
          · exact ho j hje
      by_cases hc : ∀ j, j ∉ Set.range ((idxCCEmb q_M J q_b q_D a n).trans emb) → y j = x j
      · have hp := hiff.mp hc; rw [ite_pos'' hc, ite_pos'' hp.1, ite_pos'' hp.2]; rfl
      · rw [ite_neg'' hc]
        by_cases ho : ∀ j, j ∉ Set.range emb → y j = x j
        · rw [ite_pos'' ho, ite_neg'' (fun hi => hc (hiff.mpr ⟨ho, hi⟩))]
        · rw [ite_neg'' ho]
    set w_sel := ctrlSelectCircuitWord fsk p_g q_M hqM ctrl emb hctrl
      (idxAddrEmb q_M J q_b q_D a n) (idxSelAncEmb q_M J q_b q_D a n) (idxSelFlag q_M J q_b q_D a n)
      (idxObsEmb g) (idxSel_disj_addr q_M J q_b q_D a n) (idxSelAncEmb q_M J q_b q_D a n).injective
      (idxSelFlag_ne_selAnc q_M J q_b q_D a n) (idxSelFlag_ne_obs g) C
    have hmid_err : ‖Complex.exp (Complex.I * (φ : ℂ)) •
        evalCliffordTWord (ccCtrlPadWord ctrl embCC (fun r => hctrl (idxCCEmb q_M J q_b q_D a n r)) ++ w_sel) -
        ctrlEmbeddedMat ctrl emb (Pad * Sel)‖ ≤ (M : ℝ) * (S : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ)) := by
      rw [evalCliffordTWord_append, hpad_eval, ctrlEmbeddedMat_mul ctrl emb hctrl]
      have hrew : Complex.exp (Complex.I * (φ : ℂ)) •
            (ctrlEmbeddedMat ctrl emb Pad * evalCliffordTWord w_sel) -
          ctrlEmbeddedMat ctrl emb Pad * ctrlEmbeddedMat ctrl emb Sel =
          ctrlEmbeddedMat ctrl emb Pad *
            (Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w_sel - ctrlEmbeddedMat ctrl emb Sel) := by
        rw [Matrix.mul_sub, Matrix.mul_smul]
      rw [hrew]
      have hPadC := ctrlEmbeddedMat_mem_unitary ctrl emb hctrl hPad_u
      calc ‖ctrlEmbeddedMat ctrl emb Pad * (Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w_sel - ctrlEmbeddedMat ctrl emb Sel)‖
          ≤ ‖ctrlEmbeddedMat ctrl emb Pad‖ * ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w_sel - ctrlEmbeddedMat ctrl emb Sel‖ :=
            Matrix.l2_opNorm_mul _ _
        _ ≤ 1 * ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w_sel - ctrlEmbeddedMat ctrl emb Sel‖ :=
            mul_le_mul_of_nonneg_right (unitary_l2_opNorm_le_one hPadC) (norm_nonneg _)
        _ ≤ (M : ℝ) * (S : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ)) := by linarith [hφ]
    have hU_rew : ctrlEmbeddedMat ctrl emb U_idx =
        (liftSubsetMat emb P)ᴴ * ctrlEmbeddedMat ctrl emb (Pad * Sel) * liftSubsetMat emb P :=
      (liftSubsetMat_conj_ctrlEmbeddedMat ctrl emb hctrl hP_u (Pad * Sel)).symm
    rw [hU_rew]
    dsimp only [w_idx, idxCommonClockGroupEncWord]
    rw [evalCliffordTWord_append, evalCliffordTWord_append, evalCliffordTWord_adjoint, hprep_eval]
    have hrew : Complex.exp (Complex.I * (φ : ℂ)) •
          ((liftSubsetMat emb P)ᴴ *
            evalCliffordTWord (ccCtrlPadWord ctrl embCC (fun r => hctrl (idxCCEmb q_M J q_b q_D a n r)) ++ w_sel) *
            liftSubsetMat emb P) -
        (liftSubsetMat emb P)ᴴ * ctrlEmbeddedMat ctrl emb (Pad * Sel) * liftSubsetMat emb P =
        (liftSubsetMat emb P)ᴴ *
          (Complex.exp (Complex.I * (φ : ℂ)) •
            evalCliffordTWord (ccCtrlPadWord ctrl embCC (fun r => hctrl (idxCCEmb q_M J q_b q_D a n r)) ++ w_sel) -
           ctrlEmbeddedMat ctrl emb (Pad * Sel)) *
          liftSubsetMat emb P := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [hrew]
    have hLP_u := liftSubsetMat_mem_unitary emb hP_u
    have hLPH_u : (liftSubsetMat emb P)ᴴ ∈ Matrix.unitaryGroup (QubitVec N) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
      exact (Matrix.mem_unitaryGroup_iff').mp hLP_u
    calc ‖(liftSubsetMat emb P)ᴴ * _ * liftSubsetMat emb P‖
        ≤ ‖(liftSubsetMat emb P)ᴴ * _‖ * ‖liftSubsetMat emb P‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖(liftSubsetMat emb P)ᴴ‖ * ‖_‖) * 1 :=
          mul_le_mul (Matrix.l2_opNorm_mul _ _) (unitary_l2_opNorm_le_one hLP_u) (norm_nonneg _) (by positivity)
      _ ≤ (1 * ‖_‖) * 1 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (unitary_l2_opNorm_le_one hLPH_u) (norm_nonneg _)) zero_le_one
      _ ≤ (M : ℝ) * (S : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ)) := by linarith [hmid_err]
  -- Exact zero block via reduction to `evalCliffordTWord_commonClockGroupEncOf`!
  have hzb : zeroBlock (fun p q : QubitVec (idxAncWidth q_M q_b q_D a) × QubitVec (idxDataWidth q_M J q_b q_D n) =>
      U_idx (splitAddEquiv (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n) p)
        (splitAddEquiv (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n) q)) =
      (idxCommonClockGroupHerm g O).mat := by
    -- Helper: `liftSubsetMat idxCCEmb A` in `idxSplitAddrEquiv` coordinates is block-diagonal in `a_vec`!
    have hlift_cc : ∀ (A : Matrix (QubitVec (ccLocalTotal J q_b q_D (a + q_M + 1) n))
          (QubitVec (ccLocalTotal J q_b q_D (a + q_M + 1) n)) ℂ)
        (a1 a2 : QubitVec q_M) (z1 z2 : QubitVec (ccLocalTotal J q_b q_D (a + q_M + 1) n)),
        liftSubsetMat (idxCCEmb q_M J q_b q_D a n) A
          (idxSplitAddrEquiv q_M J q_b q_D a n (a1, z1))
          (idxSplitAddrEquiv q_M J q_b q_D a n (a2, z2)) =
        if a1 = a2 then A z1 z2 else 0 := by
      intro A a1 a2 z1 z2
      have hleft1 := (idxSplitAddrEquiv q_M J q_b q_D a n).left_inv (a1, z1)
      have hleft2 := (idxSplitAddrEquiv q_M J q_b q_D a n).left_inv (a2, z2)
      have hz1 : (fun r => idxSplitAddrEquiv q_M J q_b q_D a n (a1, z1) (idxCCEmb q_M J q_b q_D a n r)) = z1 :=
        congrArg Prod.snd hleft1
      have hz2 : (fun r => idxSplitAddrEquiv q_M J q_b q_D a n (a2, z2) (idxCCEmb q_M J q_b q_D a n r)) = z2 :=
        congrArg Prod.snd hleft2
      have ha1 : (fun r => idxSplitAddrEquiv q_M J q_b q_D a n (a1, z1) (idxAddrEmb q_M J q_b q_D a n r)) = a1 :=
        congrArg Prod.fst hleft1
      have ha2 : (fun r => idxSplitAddrEquiv q_M J q_b q_D a n (a2, z2) (idxAddrEmb q_M J q_b q_D a n r)) = a2 :=
        congrArg Prod.fst hleft2
      have hout_iff : (∀ u, u ∉ Set.range (idxCCEmb q_M J q_b q_D a n) →
            idxSplitAddrEquiv q_M J q_b q_D a n (a1, z1) u =
            idxSplitAddrEquiv q_M J q_b q_D a n (a2, z2) u) ↔ a1 = a2 := by
        constructor
        · intro h; rw [← ha1, ← ha2]; funext r
          apply h (idxAddrEmb q_M J q_b q_D a n r); rintro ⟨s, hs⟩
          have hv := congrArg Fin.val hs
          rw [idxCCEmb_val, offsetEmb_apply] at hv
          split_ifs at hv <;> have := r.isLt <;> omega
        · rintro rfl u hu
          by_cases h1 : u.val < idxAncWidth q_M q_b q_D a
          · exfalso
            refine hu ⟨⟨u.val, by unfold ccLocalTotal idxAncWidth at *; omega⟩, Fin.ext ?_⟩
            rw [idxCCEmb_val]; dsimp only; rw [ite_pos'' h1]
          · by_cases h2 : u.val < idxAncWidth q_M q_b q_D a + q_M
            · simp [idxSplitAddrEquiv, h1, h2]
            · exfalso
              have hnot : ¬ (u.val - q_M < idxAncWidth q_M q_b q_D a) := by omega
              refine hu ⟨⟨u.val - q_M, by have := u.isLt; unfold idxLocalTotal idxDataWidth ccLocalTotal idxAncWidth at *; omega⟩,
                Fin.ext ?_⟩
              rw [idxCCEmb_val]; dsimp only; rw [ite_neg'' hnot]; omega
      simp only [liftSubsetMat, hz1, hz2]
      by_cases ha : a1 = a2
      · rw [ite_pos'' (hout_iff.mpr ha), ite_pos'' ha]
      · rw [ite_neg'' (mt hout_iff.mp ha), ite_neg'' ha]
    have hsplit_eq : ∀ (a_v : QubitVec q_M) (dv : QubitVec (ccDataWidth J q_b q_D n)),
        splitAddEquiv (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n)
          (0, splitAddEquiv q_M (ccDataWidth J q_b q_D n) (a_v, dv)) =
        idxSplitAddrEquiv q_M J q_b q_D a n
          (a_v, splitAddEquiv (ccAncWidth q_b q_D (a + q_M + 1)) (ccDataWidth J q_b q_D n) (0, dv)) := by
      intro a_v dv; funext u
      simp only [splitAddEquiv, idxSplitAddrEquiv, Equiv.coe_fn_mk]
      by_cases h1 : u.val < idxAncWidth q_M q_b q_D a
      · simp [h1]
      · by_cases h2 : u.val < idxAncWidth q_M q_b q_D a + q_M
        · have hsub : u.val - idxAncWidth q_M q_b q_D a < q_M := by omega
          simp [h1, h2, hsub]
        · have hsub : ¬ u.val - idxAncWidth q_M q_b q_D a < q_M := by omega
          have hcc : ¬ u.val - q_M < ccAncWidth q_b q_D (a + q_M + 1) := by unfold idxAncWidth at *; omega
          simp only [h1, h2, hsub, hcc, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp only; unfold idxAncWidth; omega
    have hsel_act := (evalCliffordTWord_selectCircuit fsk p_g hp_g q_M hqM
      (idxAddrEmb q_M J q_b q_D a n) (idxSelAncEmb q_M J q_b q_D a n) (idxSelFlag q_M J q_b q_D a n)
      (idxObsEmb g) (idxSel_disj_addr q_M J q_b q_D a n) (idxSelAncEmb q_M J q_b q_D a n).injective
      (idxSelFlag_ne_selAnc q_M J q_b q_D a n) (idxSelFlag_ne_addr q_M J q_b q_D a n) (idxSelFlag_ne_obs g)
      (idxAddr_ne_obs g) (idxSelAnc_ne_obs g) C).2.2.2
    -- Embedding of `Fin (a + n)` into `Fin ((a + q_M + 1) + n)` (maps `< a` to `r`, `≥ a` to `r + q_M + 1`).
    let obsInShEmb : Fin (a + n) ↪ Fin ((a + q_M + 1) + n) :=
      { toFun := fun r => if h : r.val < a then ⟨r.val, by omega⟩ else ⟨r.val + q_M + 1, by have := r.isLt; omega⟩
        inj' := fun r₁ r₂ h => by
          have hv := congrArg Fin.val h; dsimp only at hv
          by_cases h1 : r₁.val < a <;> by_cases h2 : r₂.val < a
          · simp only [h1, h2, ↓reduceDIte] at hv; exact Fin.ext hv
          · simp only [h1, h2, ↓reduceDIte] at hv; exfalso; omega
          · simp only [h1, h2, ↓reduceDIte] at hv; exfalso; omega
          · simp only [h1, h2, ↓reduceDIte] at hv; exact Fin.ext (by omega) }
    have hobs_comp : obsInShEmb.trans ((ccShSlot0Emb (J := J) (q_b := q_b) (q_D := q_D) (a := a + q_M + 1) (n := n) g).trans
        (idxCCEmb q_M J q_b q_D a n)) = idxObsEmb g := by
      ext r
      rw [Function.Embedding.trans_apply, Function.Embedding.trans_apply, idxObsEmb_val]
      by_cases hr : r.val < a
      · have h1 : r.val < a + q_M + 1 := by omega
        have h2 : r.val < idxAncWidth q_M q_b q_D a := by unfold idxAncWidth ccAncWidth; omega
        have hobs_r : obsInShEmb r = ⟨r.val, by omega⟩ := by
          apply Fin.ext; change Fin.val (if h : r.val < a then _ else _) = r.val; simp only [hr, ↓reduceDIte]
        have hcc_r : (ccShSlot0Emb (J := J) (q_b := q_b) (q_D := q_D) (a := a + q_M + 1) (n := n) g (obsInShEmb r)).val = r.val := by
          rw [hobs_r]
          change Fin.val (if h : r.val < a + q_M + 1 then ccShAncEmb J q_b q_D (a + q_M + 1) n ⟨r.val, h⟩ else _) = r.val
          simp only [h1, ↓reduceDIte, offsetEmb_apply, zero_add]
        rw [idxCCEmb_val, hcc_r, ite_pos'' h2]
        simp only [hr, ↓reduceDIte]
      · have hobs_r : obsInShEmb r = ⟨r.val + q_M + 1, by have := r.isLt; omega⟩ := by
          apply Fin.ext; change Fin.val (if h : r.val < a then _ else _) = r.val + q_M + 1; simp only [hr, ↓reduceDIte]
        have h1 : ¬ r.val + q_M + 1 < a + q_M + 1 := by omega
        have hcc_r : ccShSlot0Emb (J := J) (q_b := q_b) (q_D := q_D) (a := a + q_M + 1) (n := n) g (obsInShEmb r) =
            ccGroupSlots (a := a + q_M + 1) g 0 ⟨r.val - a, by have := r.isLt; omega⟩ := by
          rw [hobs_r]
          change (if h : r.val + q_M + 1 < a + q_M + 1 then _ else
            ccGroupSlots (a := a + q_M + 1) g 0 ⟨r.val + q_M + 1 - (a + q_M + 1), by have := r.isLt; omega⟩) = _
          simp only [h1, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp only; omega
        rw [hcc_r]
        simp only [hr, ↓reduceDIte]
    -- Compute `zeroBlock` entrywise at `(u, v)`
    ext u v
    set p_u := (splitAddEquiv q_M (ccDataWidth J q_b q_D n)).symm u
    set p_v := (splitAddEquiv q_M (ccDataWidth J q_b q_D n)).symm v
    have hu_eq : u = splitAddEquiv q_M (ccDataWidth J q_b q_D n) (p_u.1, p_u.2) :=
      ((splitAddEquiv q_M (ccDataWidth J q_b q_D n)).apply_symm_apply u).symm
    have hv_eq : v = splitAddEquiv q_M (ccDataWidth J q_b q_D n) (p_v.1, p_v.2) :=
      ((splitAddEquiv q_M (ccDataWidth J q_b q_D n)).apply_symm_apply v).symm
    change U_idx (splitAddEquiv _ _ (0, u)) (splitAddEquiv _ _ (0, v)) =
      if p_u.1 = p_v.1 then (commonClockGroupHerm g (padObs O (qubitVecToNat p_u.1))).mat p_u.2 p_v.2 else 0
    rw [hu_eq, hv_eq, hsplit_eq, hsplit_eq]
    set y0 := splitAddEquiv (ccAncWidth q_b q_D (a + q_M + 1)) (ccDataWidth J q_b q_D n) (0, p_u.2)
    set x0 := splitAddEquiv (ccAncWidth q_b q_D (a + q_M + 1)) (ccDataWidth J q_b q_D n) (0, p_v.2)
    -- Expand `U_idx = Pᴴ * (Pad * Sel) * P` using `idxSplitAddrEquiv`!
    dsimp only [U_idx, idxCommonClockGroupEncTarget]
    change (Pᴴ * (Pad * Sel) * P) (idxSplitAddrEquiv q_M J q_b q_D a n (p_u.1, y0))
      (idxSplitAddrEquiv q_M J q_b q_D a n (p_v.1, x0)) = _
    rw [Matrix.mul_apply, ← Equiv.sum_comp (idxSplitAddrEquiv q_M J q_b q_D a n), Fintype.sum_prod_type]
    have hP_entry : ∀ a2 z2,
        P (idxSplitAddrEquiv q_M J q_b q_D a n (a2, z2)) (idxSplitAddrEquiv q_M J q_b q_D a n (p_v.1, x0)) =
        if a2 = p_v.1 then P_cc z2 x0 else 0 := fun a2 z2 => hlift_cc P_cc a2 p_v.1 z2 x0
    simp_rw [hP_entry]
    rw [Finset.sum_eq_single p_v.1]
    swap
    · intro a2 _ ha2; refine Finset.sum_eq_zero fun z2 _ => by simp [ha2]
    swap
    · simp
    simp only [↓reduceIte]
    -- Expand `(Pᴴ * (Pad * Sel)) (p_u.1, y0) (p_v.1, z2)`!
    have hstep_z2 : ∀ z2 : QubitVec (ccLocalTotal J q_b q_D (a + q_M + 1) n),
        (Pᴴ * (Pad * Sel)) (idxSplitAddrEquiv q_M J q_b q_D a n (p_u.1, y0))
          (idxSplitAddrEquiv q_M J q_b q_D a n (p_v.1, z2)) * P_cc z2 x0 =
        if p_u.1 = p_v.1 then
          let U_eff : Matrix (QubitVec ((a + q_M + 1) + n)) (QubitVec ((a + q_M + 1) + n)) ℂ :=
            if h : qubitVecToNat p_v.1 < M then
              liftSubsetMat obsInShEmb (evalLocalCircuitFlat (C ⟨qubitVecToNat p_v.1, h⟩))
            else 1
          (P_ccᴴ * (Pad_cc * liftSubsetMat (ccShSlot0Emb (q_b := q_b) (q_D := q_D) (a := a + q_M + 1) (n := n) g) U_eff)) y0 z2 * P_cc z2 x0
        else 0 := by
      intro z2
      by_cases hPz2 : P_cc z2 x0 = 0
      · rw [hPz2, mul_zero]; split_ifs <;> simp
      · have hsh0 := evalCliffordTWord_ccPrep_preserves_shAnc g p_v.2 z2 hPz2
        have hz2_selAnc : ∀ r : Fin q_M, idxSplitAddrEquiv q_M J q_b q_D a n (p_v.1, z2)
            (idxSelAncEmb q_M J q_b q_D a n r) = 0 := fun r => by
          have h1 : (idxSelAncEmb q_M J q_b q_D a n r).val < idxAncWidth q_M q_b q_D a := by
            rw [offsetEmb_apply]; unfold idxAncWidth ccAncWidth; have := r.isLt; omega
          simp only [idxSplitAddrEquiv, Equiv.coe_fn_mk, h1, ↓reduceDIte]
          have hfin : (⟨(idxSelAncEmb q_M J q_b q_D a n r).val, by unfold ccLocalTotal idxAncWidth at *; omega⟩ :
              Fin (ccLocalTotal J q_b q_D (a + q_M + 1) n)) =
              ccShAncEmb J q_b q_D (a + q_M + 1) n ⟨a + r.val, by have := r.isLt; omega⟩ :=
            Fin.ext (by simp [offsetEmb_apply])
          rw [hfin]; exact hsh0 ⟨a + r.val, by have := r.isLt; omega⟩
        have hz2_selFlag : idxSplitAddrEquiv q_M J q_b q_D a n (p_v.1, z2)
            (idxSelFlag q_M J q_b q_D a n) = 0 := by
          have h1 : (idxSelFlag q_M J q_b q_D a n).val < idxAncWidth q_M q_b q_D a := by
            change a + q_M < idxAncWidth q_M q_b q_D a; unfold idxAncWidth ccAncWidth; omega
          simp only [idxSplitAddrEquiv, Equiv.coe_fn_mk, h1, ↓reduceDIte]
          have hfin : (⟨(idxSelFlag q_M J q_b q_D a n).val, by unfold ccLocalTotal idxAncWidth at *; omega⟩ :
              Fin (ccLocalTotal J q_b q_D (a + q_M + 1) n)) =
              ccShAncEmb J q_b q_D (a + q_M + 1) n ⟨a + q_M, by omega⟩ :=
            Fin.ext (by simp [offsetEmb_apply])
          rw [hfin]; exact hsh0 ⟨a + q_M, by omega⟩
        have hz2_addr : (fun r => idxSplitAddrEquiv q_M J q_b q_D a n (p_v.1, z2)
            (idxAddrEmb q_M J q_b q_D a n r)) = p_v.1 :=
          congrArg Prod.fst ((idxSplitAddrEquiv q_M J q_b q_D a n).left_inv (p_v.1, z2))
        -- Expand `Pᴴ * (Pad * Sel)` using `idxSplitAddrEquiv`!
        rw [Matrix.mul_apply, ← Equiv.sum_comp (idxSplitAddrEquiv q_M J q_b q_D a n), Fintype.sum_prod_type]
        have hPH_entry : ∀ a1 z1,
            Pᴴ (idxSplitAddrEquiv q_M J q_b q_D a n (p_u.1, y0))
              (idxSplitAddrEquiv q_M J q_b q_D a n (a1, z1)) =
            if a1 = p_u.1 then P_ccᴴ y0 z1 else 0 := fun a1 z1 => by
          change star (liftSubsetMat (idxCCEmb q_M J q_b q_D a n) P_cc
            (idxSplitAddrEquiv q_M J q_b q_D a n (a1, z1))
            (idxSplitAddrEquiv q_M J q_b q_D a n (p_u.1, y0))) = _
          rw [hlift_cc P_cc a1 p_u.1 z1 y0]
          split_ifs <;> simp [Matrix.conjTranspose_apply]
        simp_rw [hPH_entry]
        rw [Finset.sum_eq_single p_u.1]
        swap
        · intro a1 _ ha1; refine Finset.sum_eq_zero fun z1 _ => by simp [ha1]
        swap
        · simp
        simp only [↓reduceIte]
        -- Expand `(Pad * Sel) (p_u.1, z1) (p_v.1, z2)`!
        have hPadSel : ∀ z1 : QubitVec (ccLocalTotal J q_b q_D (a + q_M + 1) n),
            (Pad * Sel) (idxSplitAddrEquiv q_M J q_b q_D a n (p_u.1, z1))
              (idxSplitAddrEquiv q_M J q_b q_D a n (p_v.1, z2)) =
            if p_u.1 = p_v.1 then
              let U_eff : Matrix (QubitVec ((a + q_M + 1) + n)) (QubitVec ((a + q_M + 1) + n)) ℂ :=
                if h : qubitVecToNat p_v.1 < M then
                  liftSubsetMat obsInShEmb (evalLocalCircuitFlat (C ⟨qubitVecToNat p_v.1, h⟩))
                else 1
              (Pad_cc * liftSubsetMat (ccShSlot0Emb (q_b := q_b) (q_D := q_D) (a := a + q_M + 1) (n := n) g) U_eff) z1 z2
            else 0 := by
          intro z1
          rw [Matrix.mul_apply, ← Equiv.sum_comp (idxSplitAddrEquiv q_M J q_b q_D a n), Fintype.sum_prod_type]
          have hPad_e : ∀ a' z',
              Pad (idxSplitAddrEquiv q_M J q_b q_D a n (p_u.1, z1))
                (idxSplitAddrEquiv q_M J q_b q_D a n (a', z')) =
              if p_u.1 = a' then Pad_cc z1 z' else 0 := fun a' z' => hlift_cc Pad_cc p_u.1 a' z1 z'
          simp_rw [hPad_e]
          rw [Finset.sum_eq_single p_u.1]
          swap
          · intro a' _ ha'; refine Finset.sum_eq_zero fun z' _ => by simp [Ne.symm ha']
          swap
          · simp
          simp only [↓reduceIte]
          have hSel_e : ∀ z' : QubitVec (ccLocalTotal J q_b q_D (a + q_M + 1) n),
              Sel (idxSplitAddrEquiv q_M J q_b q_D a n (p_u.1, z'))
                (idxSplitAddrEquiv q_M J q_b q_D a n (p_v.1, z2)) =
              if p_u.1 = p_v.1 then
                let U_eff : Matrix (QubitVec ((a + q_M + 1) + n)) (QubitVec ((a + q_M + 1) + n)) ℂ :=
                  if h : qubitVecToNat p_v.1 < M then
                    liftSubsetMat obsInShEmb (evalLocalCircuitFlat (C ⟨qubitVecToNat p_v.1, h⟩))
                  else 1
                liftSubsetMat (ccShSlot0Emb (q_b := q_b) (q_D := q_D) (a := a + q_M + 1) (n := n) g) U_eff z' z2
              else 0 := by
            intro z'
            dsimp only [Sel]
            rw [hsel_act _ _ hz2_selAnc hz2_selFlag, hz2_addr]
            by_cases hlt : qubitVecToNat p_v.1 < M
            · simp only [hlt, ↓reduceDIte]
              have hcomp_lift : liftSubsetMat (idxObsEmb g) (evalLocalCircuitFlat (C ⟨qubitVecToNat p_v.1, hlt⟩)) =
                  liftSubsetMat (idxCCEmb q_M J q_b q_D a n)
                    (liftSubsetMat (ccShSlot0Emb (q_b := q_b) (q_D := q_D) (a := a + q_M + 1) (n := n) g)
                      (liftSubsetMat obsInShEmb (evalLocalCircuitFlat (C ⟨qubitVecToNat p_v.1, hlt⟩)))) := by
                have h1 : ∀ {d1 d2 d3 : ℕ} (f : Fin d1 ↪ Fin d2) (h : Fin d2 ↪ Fin d3)
                    (A : Matrix (QubitVec d1) (QubitVec d1) ℂ),
                    liftSubsetMat (f.trans h) A = liftSubsetMat h (liftSubsetMat f A) := by
                  intro d1 d2 d3 f h A; ext y x; simp only [liftSubsetMat]
                  have hiff : (∀ j, j ∉ Set.range (f.trans h) → y j = x j) ↔
                      ((∀ j, j ∉ Set.range h → y j = x j) ∧ ∀ i, i ∉ Set.range f → y (h i) = x (h i)) := by
                    constructor
                    · intro hh; refine ⟨fun j hj => hh j (fun ⟨r, hr⟩ => hj ⟨f r, hr⟩),
                        fun i hi => hh (h i) (fun ⟨r, hr⟩ => hi ⟨r, h.injective hr⟩)⟩
                    · rintro ⟨ho, hi⟩ j hj
                      by_cases hje : j ∈ Set.range h
                      · obtain ⟨i, rfl⟩ := hje; exact hi i (fun ⟨r, hr⟩ => hj ⟨r, congrArg h hr⟩)
                      · exact ho j hje
                  by_cases hc : ∀ j, j ∉ Set.range (f.trans h) → y j = x j
                  · have hp := hiff.mp hc; rw [ite_pos'' hc, ite_pos'' hp.1, ite_pos'' hp.2]; rfl
                  · rw [ite_neg'' hc]
                    by_cases ho : ∀ j, j ∉ Set.range h → y j = x j
                    · rw [ite_pos'' ho, ite_neg'' (fun hi => hc (hiff.mpr ⟨ho, hi⟩))]
                    · rw [ite_neg'' ho]
                rw [← hobs_comp, h1, h1]
              rw [hcomp_lift, hlift_cc]
            · simp only [hlt, ↓reduceDIte]
              have h1eq : (if idxSplitAddrEquiv q_M J q_b q_D a n (p_u.1, z') =
                    idxSplitAddrEquiv q_M J q_b q_D a n (p_v.1, z2) then (1 : ℂ) else 0) =
                  if p_u.1 = p_v.1 then (if z' = z2 then 1 else 0) else 0 := by
                by_cases hau : p_u.1 = p_v.1
                · rw [ite_pos'' hau]
                  by_cases hz : z' = z2
                  · rw [ite_pos'' hz, ite_pos'' (by rw [hau, hz])]
                  · rw [ite_neg'' hz, ite_neg'' (fun h => by
                      have hp := (idxSplitAddrEquiv q_M J q_b q_D a n).injective h
                      exact hz (congrArg Prod.snd hp))]
                · rw [ite_neg'' hau, ite_neg'' (fun h => by
                    have hp := (idxSplitAddrEquiv q_M J q_b q_D a n).injective h
                    exact hau (Prod.mk.inj hp).1)]
              rw [h1eq]
              by_cases hau : p_u.1 = p_v.1
              · rw [ite_pos'' hau, ite_pos'' hau]; simp only [liftSubsetMat_one, Matrix.one_apply]
              · rw [ite_neg'' hau, ite_neg'' hau]
          simp_rw [hSel_e]
          by_cases hau : p_u.1 = p_v.1
          · rw [ite_pos'' hau]; simp only [hau, ↓reduceIte]; rfl
          · rw [ite_neg'' hau]; simp only [hau, ↓reduceIte, mul_zero, Finset.sum_const_zero]
        simp_rw [hPadSel]
        by_cases hau : p_u.1 = p_v.1
        · rw [ite_pos'' hau]; simp only [hau, ↓reduceIte]; rfl
        · rw [ite_neg'' hau]; simp only [hau, ↓reduceIte, mul_zero, Finset.sum_const_zero, zero_mul]
    simp_rw [hstep_z2]
    by_cases hau : p_u.1 = p_v.1
    · simp only [hau, ↓reduceIte]
      set U_eff : Matrix (QubitVec ((a + q_M + 1) + n)) (QubitVec ((a + q_M + 1) + n)) ℂ :=
        if h : qubitVecToNat p_v.1 < M then
          liftSubsetMat obsInShEmb (evalLocalCircuitFlat (C ⟨qubitVecToNat p_v.1, h⟩))
        else 1
      have hU_eff_u : U_eff ∈ Matrix.unitaryGroup (QubitVec ((a + q_M + 1) + n)) ℂ := by
        dsimp only [U_eff]; split_ifs with h
        · exact liftSubsetMat_mem_unitary _ (evalLocalCircuitFlat_mem_unitary _)
        · exact one_mem _
      have hU_eff_zb : zeroBlock (fun p q : QubitVec (a + q_M + 1) × QubitVec n =>
          U_eff (splitAddEquiv (a + q_M + 1) n p) (splitAddEquiv (a + q_M + 1) n q)) =
          (padObs O (qubitVecToNat p_v.1)).mat := by
        ext x1 x2
        dsimp only [U_eff, padObs, zeroBlock]
        by_cases h : qubitVecToNat p_v.1 < M
        · simp only [h, ↓reduceDIte]
          rw [← hO ⟨qubitVecToNat p_v.1, h⟩]
          change liftSubsetMat obsInShEmb (evalLocalCircuitFlat (C ⟨qubitVecToNat p_v.1, h⟩))
              (splitAddEquiv (a + q_M + 1) n (0, x1)) (splitAddEquiv (a + q_M + 1) n (0, x2)) =
            evalLocalCircuitFlat (C ⟨qubitVecToNat p_v.1, h⟩)
              (splitAddEquiv a n (0, x1)) (splitAddEquiv a n (0, x2))
          simp only [liftSubsetMat]
          have hout : ∀ j : Fin ((a + q_M + 1) + n), j ∉ Set.range obsInShEmb →
              splitAddEquiv (a + q_M + 1) n (0, x1) j = splitAddEquiv (a + q_M + 1) n (0, x2) j := by
            intro j hj
            have hlt : j.val < a + q_M + 1 := by
              by_contra hge
              have hna : ¬ (j.val - (q_M + 1) < a) := by omega
              apply hj
              refine ⟨⟨j.val - (q_M + 1), by have := j.isLt; omega⟩, Fin.ext ?_⟩
              change (if h : j.val - (q_M + 1) < a then _ else
                (⟨j.val - (q_M + 1) + q_M + 1, by have := j.isLt; omega⟩ : Fin (a + q_M + 1 + n))).val = j.val
              simp only [hna, ↓reduceDIte]; omega
            simp only [splitAddEquiv, Equiv.coe_fn_mk, hlt, ↓reduceDIte]
          rw [ite_pos'' hout]
          have hin : ∀ x : QubitVec n, (fun r : Fin (a + n) =>
              splitAddEquiv (a + q_M + 1) n (0, x) (obsInShEmb r)) = splitAddEquiv a n (0, x) := by
            intro x; funext r
            by_cases hr : r.val < a
            · have h1 : r.val < a + q_M + 1 := by omega
              have hobs_r : obsInShEmb r = ⟨r.val, by have := r.isLt; omega⟩ := by
                apply Fin.ext; change Fin.val (if h : r.val < a then _ else _) = r.val; simp only [hr, ↓reduceDIte]
              rw [hobs_r]
              simp only [splitAddEquiv, Equiv.coe_fn_mk, hr, h1, ↓reduceDIte]; rfl
            · have h1 : ¬ (r.val + q_M + 1 < a + q_M + 1) := by omega
              have hobs_r : obsInShEmb r = ⟨r.val + q_M + 1, by have := r.isLt; omega⟩ := by
                apply Fin.ext; change Fin.val (if h : r.val < a then _ else _) = r.val + q_M + 1; simp only [hr, ↓reduceDIte]
              rw [hobs_r]
              simp only [splitAddEquiv, Equiv.coe_fn_mk, hr, h1, ↓reduceDIte]
              congr 1; apply Fin.ext; dsimp only; omega
          rw [hin x1, hin x2]
        · simp only [h, ↓reduceDIte]
          change (1 : Matrix _ _ ℂ) (splitAddEquiv (a + q_M + 1) n (0, x1))
            (splitAddEquiv (a + q_M + 1) n (0, x2)) = (1 : Matrix (QubitVec n) (QubitVec n) ℂ) x1 x2
          simp only [Matrix.one_apply]
          by_cases hx : x1 = x2
          · rw [ite_pos'' hx, ite_pos'' (by rw [hx])]
          · rw [ite_neg'' hx, ite_neg'' (fun h => hx (congrArg Prod.snd ((splitAddEquiv _ _).injective h)))]
      -- Invoke Part 4 of `evalCliffordTWord_commonClockGroupEncOf`!
      set N_d := ccLocalTotal J q_b q_D (a + q_M + 1) n + 1
      let ctrl_d : Fin N_d := ⟨ccLocalTotal J q_b q_D (a + q_M + 1) n, by omega⟩
      let emb_d : Fin (ccLocalTotal J q_b q_D (a + q_M + 1) n) ↪ Fin N_d :=
        offsetEmb N_d 0 (ccLocalTotal J q_b q_D (a + q_M + 1) n) (by omega)
      have hctrl_d : ∀ r, ctrl_d ≠ emb_d r := offsetEmb_ne_wire _ _ (Or.inr (by omega))
      have hctrl_sh : ∀ r, ctrl_d ≠
          ((ccShSlot0Emb (J := J) (q_b := q_b) (q_D := q_D) (a := a + q_M + 1) (n := n) g).trans emb_d) r :=
        fun r => hctrl_d (ccShSlot0Emb (J := J) (q_b := q_b) (q_D := q_D) (a := a + q_M + 1) (n := n) g r)
      have hnorm_dummy : ‖(1 : Matrix (QubitVec N_d) (QubitVec N_d) ℂ) -
          ctrlEmbeddedMat ctrl_d
            ((ccShSlot0Emb (J := J) (q_b := q_b) (q_D := q_D) (a := a + q_M + 1) (n := n) g).trans emb_d)
            U_eff‖ ≤ 2 := by
        refine (norm_sub_le _ _).trans ?_
        have h1 : ‖(1 : Matrix (QubitVec N_d) (QubitVec N_d) ℂ)‖ ≤ 1 :=
          unitary_l2_opNorm_le_one (one_mem _)
        have h2 : ‖ctrlEmbeddedMat ctrl_d
            ((ccShSlot0Emb (J := J) (q_b := q_b) (q_D := q_D) (a := a + q_M + 1) (n := n) g).trans emb_d)
            U_eff‖ ≤ 1 :=
          unitary_l2_opNorm_le_one (ctrlEmbeddedMat_mem_unitary ctrl_d _ hctrl_sh hU_eff_u)
        linarith
      have hcc_zb := (evalCliffordTWord_commonClockGroupEncOf (N := N_d)
        (J := J) (q_b := q_b) (q_D := q_D) (a := a + q_M + 1) (n := n)
        ctrl_d emb_d hctrl_d g [] U_eff hU_eff_u
        (padObs O (qubitVecToNat p_v.1)) hU_eff_zb 0 (by simp) 2
        ⟨0, by
          simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul, evalCliffordTWord]
          exact hnorm_dummy⟩).2.2.2
      have hent := congrFun₂ hcc_zb p_u.2 p_v.2
      simpa [zeroBlock, commonClockGroupEncTarget, Matrix.mul_apply, y0, x0, P_cc, Pad_cc] using hent
    · simp only [hau, ↓reduceIte, Finset.sum_const_zero]
  exact ⟨hlen, hU_idx_u, herr, hzb⟩


end IndexedProjectivePhase

end WUP.GeneralTomography

end
