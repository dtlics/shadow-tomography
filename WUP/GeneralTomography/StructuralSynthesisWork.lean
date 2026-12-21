import WUP.GeneralTomography.StructuralPrepSRAM
import WUP.Foundations.StructuralSK
import WUP.GeneralTomography.CompiledPeelingRealized

/-! Finite synthesis costs at the indexed phase sampler.

The existing inverse QFT rounds exact phases. Here the half-angle SRam program
supplies the finite entries instead. The phase target and gate caps are unchanged.
The SK charges below start at the finite matrix input. Separate charges for
generating the QFT entries are included. No bound on generation of arbitrary
real preparation amplitudes is inferred from the SK bound.
-/
noncomputable section
namespace WUP.GeneralTomography.SynthesisWork
open BigOperators Matrix WUP.Foundations WUP.BlockEncoding
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

/-- The actual implementation and step count of the fixed synthesis instance. -/
theorem finiteCall (q p : ℕ) (hp : 1 ≤ p) (u : DyadicMat q) :
    unconditionalFiniteSynthSpec.synth q p u = finiteSynth q p u ∧
    unconditionalFiniteSynthSpec.synthSteps q p u = finiteSynthSteps q p u ∧
    skSramOverhead * unconditionalFiniteSynthSpec.synthSteps q p u ≤ structuralSKBitOps q p ∧
    ∀ U : Matrix (QubitVec q) (QubitVec q) ℂ, U ∈ Matrix.unitaryGroup _ ℂ →
      (∀ x y, ‖decodeDyadicMat (finiteEntryBits q p) u x y - U x y‖ ≤
        (2 : ℝ) ^ (-(finiteEntryBits q p : ℝ))) →
      ∃ φ : ℝ, ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord (finiteSynth q p u) - U‖ ≤
        (2 : ℝ) ^ (-(p : ℝ)) :=
  ⟨rfl, rfl, structuralSKBitOps_ge_mul_steps q p hp u,
    unconditionalFiniteSynthSpec.synth_uniform_approx q p u hp⟩

lemma invEntry_error (k b : ℕ) (x y : QubitVec 1) :
    ‖decodeDyadicMat b (invQFTPhaseEntryMat k b) x y -
      phase1MatQ (2 * Real.pi / (2 : ℝ) ^ (k+2)) x y‖ ≤ (2 : ℝ) ^ (-(b : ℝ)) := by
  rw [← decodeFiniteMat_eq_decodeDyadicMat]
  have hone : decodeFiniteEntry b (fpcOne b) = 1 := by
    apply Complex.ext <;> simp [fpcOne, decodeFiniteEntry, dyadic_one, dyadic_zero]
  have hzero : decodeFiniteEntry b fpcZero = 0 := by
    apply Complex.ext <;> simp [fpcZero, decodeFiniteEntry, dyadic_zero]
  simp only [decodeFiniteMat, invQFTPhaseEntryMat, Matrix.of_apply, phase1MatQ, Matrix.diagonal_apply]
  by_cases h : x = y
  · subst y
    have hx : x 0 = 0 ∨ x 0 = 1 := (show ∀ u : Qubit, u = 0 ∨ u = 1 by intro u; fin_cases u <;> simp) (x 0)
    rcases hx with hx | hx
    · simp [hx, hone]
    · simp only [hx, ↓reduceIte, one_ne_zero]
      exact (invQFTCosSin_err k b).trans (by
        have : 0 ≤ (2 : ℝ) ^ (-(b : ℝ)) := by positivity
        linarith)
  · simp [h, hzero]

private lemma ite_pos {α : Type} {p : Prop} [Decidable p] (h : p) (a b : α) :
    (if p then a else b) = a := by
  split_ifs; rfl

private lemma ite_neg {α : Type} {p : Prop} [Decidable p] (h : ¬p) (a b : α) :
    (if p then a else b) = b := by
  split_ifs; rfl

private lemma dite_pos {α : Type} {p : Prop} [Decidable p] (h : p) (f : p → α) (g : ¬p → α) :
    (if h' : p then f h' else g h') = f h := by
  split_ifs; rfl

private lemma dite_neg {α : Type} {p : Prop} [Decidable p] (h : ¬p) (f : p → α) (g : ¬p → α) :
    (if h' : p then f h' else g h') = g h := by
  split_ifs; rfl

private lemma qbit_cases (b : Qubit) : b = 0 ∨ b = 1 := by
  fin_cases b <;> simp

private lemma list_finRange_map_sum : ∀ {q : ℕ} (f : Fin q → ℝ),
    ((List.finRange q).map f).sum = ∑ k : Fin q, f k
  | 0, _ => by simp
  | q + 1, f => by
      rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map, Fin.sum_univ_succ]
      simp only [Function.comp_def]
      rw [list_finRange_map_sum (fun k : Fin q => f k.succ)]

private lemma list_length_flatMap_le {α β : Type} (L : List α) (f : α → List β) (B : ℕ)
    (hB : ∀ a ∈ L, (f a).length ≤ B) :
    (L.flatMap f).length ≤ L.length * B := by
  induction L with
  | nil => simp
  | cons a rest ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have h1 := hB a List.mem_cons_self
      have h2 := ih (fun x hx => hB x (List.mem_cons_of_mem _ hx))
      calc (f a).length + (rest.flatMap f).length ≤ B + rest.length * B := Nat.add_le_add h1 h2
        _ = (rest.length + 1) * B := by ring

/- The private Cooley–Tukey identities follow CompiledSubroutines, specialized here to the new layer. -/
/-- Controlled-phase layer for QFT step `q + 1`: applies `CP_{k+1, 0}(2π / 2^{k+2})` for `k : Fin q`. -/
def generatedCtrlSteps (fsk : FiniteSynthSpec) (p_g q : ℕ) :
    List (List (CliffordTGate (q + 1)) × Matrix (QubitVec (q + 1)) (QubitVec (q + 1)) ℂ × ℝ) :=
  (List.finRange q).map fun k =>
    let θ := 2 * Real.pi / (2 : ℝ) ^ (k.val + 2)
    let U := ctrl1Mat (phase1MatQ θ)
    let b := fsk.entryBits 2 p_g
    let emb := pairEmb k.succ (0 : Fin (q + 1)) (Fin.succ_ne_zero k)
    (embedCliffordTWord emb (fsk.synth 2 p_g (ctrl1DyadicMat b (invQFTPhaseEntryMat k.val b))),
     liftSubsetMat emb U,
     (2 : ℝ) ^ (-(p_g : ℝ)))

private lemma liftSubsetMat_ctrlPhase_eq {q : ℕ} (k : Fin q) (θ : ℝ) :
    liftSubsetMat (pairEmb k.succ (0 : Fin (q + 1)) (Fin.succ_ne_zero k)) (ctrl1Mat (phase1MatQ θ)) =
    Matrix.diagonal fun y : QubitVec (q + 1) =>
      if y k.succ = 1 ∧ y 0 = 1 then Complex.exp (Complex.I * (θ : ℂ)) else 1 := by
  ext x y
  set f := pairEmb k.succ (0 : Fin (q + 1)) (Fin.succ_ne_zero k)
  have hf0 : f 0 = k.succ := rfl
  have hf1 : f 1 = 0 := rfl
  simp only [liftSubsetMat, ctrl1Mat, phase1MatQ, Matrix.diagonal_apply]
  by_cases hxy : x = y
  · subst hxy
    rw [ite_pos (fun _ _ => rfl)]
    simp only [↓reduceIte, hf0]
    by_cases hk1 : x k.succ = 1
    · rw [ite_pos ⟨hk1, hk1⟩]
      change (if x (f 1) = 1 then Complex.exp (Complex.I * ↑θ) else 1) = _
      rw [hf1]
      by_cases h01 : x 0 = 1 <;> simp [hk1, h01]
    · rw [ite_neg (fun h => hk1 h.1), ite_neg (fun h => hk1 h.1)]
  · rw [ite_neg hxy]
    by_cases ho : ∀ j : Fin (q + 1), j ∉ Set.range f → x j = y j
    · rw [ite_pos ho]
      have hne_sub : (fun i : Fin 2 => x (f i)) ≠ (fun i : Fin 2 => y (f i)) := by
        intro h; apply hxy; funext j
        by_cases hj : j ∈ Set.range f
        · obtain ⟨i, rfl⟩ := hj; exact congrFun h i
        · exact ho j hj
      by_cases hk : x (f 0) = 1 ∧ y (f 0) = 1
      · rw [ite_pos hk]
        have hne1 : (fun i : Fin 1 => x (f i.succ)) ≠ (fun i : Fin 1 => y (f i.succ)) := by
          intro h; apply hne_sub; funext i; fin_cases i
          · exact hk.1.trans hk.2.symm
          · exact congrFun h 0
        rw [ite_neg hne1]
      · rw [ite_neg hk, ite_neg hne_sub]
    · rw [ite_neg ho]

/-- Inductive bit-reversed forward QFT Clifford+T word on `q` qubits (`0` ancillas). -/
def generatedRevWord (fsk : FiniteSynthSpec) (p_g : ℕ) : ∀ (q : ℕ), List (CliffordTGate q)
  | 0 => []
  | q + 1 =>
      [.H (0 : Fin (q + 1))] ++
      (generatedCtrlSteps fsk p_g q).flatMap Prod.fst ++
      embedCliffordTWord ⟨Fin.succ, Fin.succ_injective q⟩ (generatedRevWord fsk p_g q)

/-- **Compiled `q`-qubit inverse QFT Clifford+T word (`generatedInvWord`):**
    Exact adjoint of `bitRevWord q ++ generatedRevWord fsk p_g q`, using `0` ancillas and
    `≤ q^2 * fsk.gateCount 2 p_g + 3 * q` Clifford+T gates! -/
def generatedInvWord (fsk : FiniteSynthSpec) (p_g q : ℕ) : List (CliffordTGate q) :=
  adjointCliffordTWord (bitRevWord q ++ generatedRevWord fsk p_g q)
private lemma generatedRevWord_length_le (fsk : FiniteSynthSpec) (p_g : ℕ) (hp_g : 1 ≤ p_g) :
    ∀ q, (generatedRevWord fsk p_g q).length ≤ q ^ 2 * fsk.gateCount 2 p_g + q
  | 0 => by simp [generatedRevWord]
  | q + 1 => by
      have ih := generatedRevWord_length_le fsk p_g hp_g q
      have hcp : ((generatedCtrlSteps fsk p_g q).flatMap Prod.fst).length ≤ q * fsk.gateCount 2 p_g := by
        have h1 := list_length_flatMap_le (generatedCtrlSteps fsk p_g q) Prod.fst (fsk.gateCount 2 p_g) (by
          intro s hs
          simp only [generatedCtrlSteps, List.mem_map] at hs
          obtain ⟨k, _, rfl⟩ := hs
          simp only [embedCliffordTWord_length]
          exact fsk.synth_length_le 2 p_g _ hp_g)
        simpa [generatedCtrlSteps] using h1
      simp only [generatedRevWord, List.length_append, List.length_singleton, embedCliffordTWord_length]
      have hq : q + q ^ 2 ≤ (q + 1) ^ 2 := by nlinarith
      calc 1 + ((generatedCtrlSteps fsk p_g q).flatMap Prod.fst).length + (generatedRevWord fsk p_g q).length
          ≤ 1 + q * fsk.gateCount 2 p_g + (q ^ 2 * fsk.gateCount 2 p_g + q) := by omega
        _ = (q + q ^ 2) * fsk.gateCount 2 p_g + (q + 1) := by ring
        _ ≤ (q + 1) ^ 2 * fsk.gateCount 2 p_g + (q + 1) :=
            Nat.add_le_add_right (Nat.mul_le_mul_right _ hq) _

lemma generatedInvWord_length_le (fsk : FiniteSynthSpec) (p_g : ℕ) (hp_g : 1 ≤ p_g) (q : ℕ) :
    (generatedInvWord fsk p_g q).length ≤ q ^ 2 * fsk.gateCount 2 p_g + 3 * q := by
  have h1 := bitRevWord_length_le q
  have h2 := generatedRevWord_length_le fsk p_g hp_g q
  simp only [generatedInvWord, adjointCliffordTWord_length, List.length_append]
  omega

private lemma qubitVecToNat_rev_succ {q : ℕ} (y : QubitVec (q + 1)) :
    qubitVecToNat (fun i : Fin (q + 1) => y i.rev) =
      qubitVecToNat (fun i : Fin q => y i.rev.succ) + (y 0).val * 2 ^ q := by
  have hsnoc : ∀ {w : ℕ} (v : QubitVec (w + 1)),
      qubitVecToNat v = qubitVecToNat (fun i : Fin w => v i.castSucc) + (v (Fin.last w)).val * 2 ^ w := by
    intro w
    induction w with
    | zero => intro v; simp [qubitVecToNat]
    | succ w ih =>
        intro v
        have hl : qubitVecToNat v = (v 0).val + 2 * qubitVecToNat (fun i : Fin (w + 1) => v i.succ) := rfl
        have hr : qubitVecToNat (fun i : Fin (w + 1) => v i.castSucc) =
            (v 0).val + 2 * qubitVecToNat (fun i : Fin w => v i.succ.castSucc) := rfl
        have hlast : (v (Fin.last w).succ).val = (v (Fin.last (w + 1))).val := by rw [Fin.succ_last]
        have hcs : (fun i : Fin w => v i.succ.castSucc) = (fun i : Fin w => v i.castSucc.succ) := rfl
        rw [hl, hr, ih (fun i : Fin (w + 1) => v i.succ), hlast, hcs, pow_succ']; ring
  rw [hsnoc]
  have hrev_last : (Fin.last q).rev = (0 : Fin (q + 1)) := by simp
  have hrev_cast : ∀ i : Fin q, i.castSucc.rev = i.rev.succ := fun i => by
    apply Fin.ext; simp [Fin.val_rev]; omega
  simp_rw [hrev_last, hrev_cast]

private lemma qubitVecToNat_rev_sum {q : ℕ} (v : QubitVec q) :
    (qubitVecToNat (fun i : Fin q => v i.rev) : ℝ) / (2 : ℝ) ^ (q + 1) =
      ∑ k : Fin q, ((v k).val : ℝ) / (2 : ℝ) ^ (k.val + 2) := by
  induction q with
  | zero => simp [qubitVecToNat]
  | succ q ih =>
      rw [qubitVecToNat_rev_succ]
      push_cast
      rw [add_div, Fin.sum_univ_succ]
      have hfirst : ((v 0).val : ℝ) * (2 : ℝ) ^ q / (2 : ℝ) ^ (q + 1 + 1) =
          ((v 0).val : ℝ) / (2 : ℝ) ^ 2 := by
        have hpow : (2 : ℝ) ^ (q + 1 + 1) = (2 : ℝ) ^ 2 * (2 : ℝ) ^ q := by ring
        rw [hpow, mul_div_mul_right _ _ (by positivity)]
      have hrest : (qubitVecToNat (fun i : Fin q => v i.rev.succ) : ℝ) / (2 : ℝ) ^ (q + 1 + 1) =
          ∑ k : Fin q, ((v k.succ).val : ℝ) / (2 : ℝ) ^ (k.val + 1 + 2) := by
        have hih := ih (fun i : Fin q => v i.succ)
        have hhalf : (qubitVecToNat (fun i : Fin q => v i.rev.succ) : ℝ) / (2 : ℝ) ^ (q + 1 + 1) =
            ((qubitVecToNat (fun i : Fin q => v i.rev.succ) : ℝ) / (2 : ℝ) ^ (q + 1)) / 2 := by
          rw [div_div, ← pow_succ]
        rw [hhalf, hih, Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [div_div, ← pow_succ]
      rw [hfirst, hrest, add_comm]
      rfl

/-- Exact diagonal controlled-phase product for QFT step `q + 1`. -/
private def qftCtrlPhaseDiag (q : ℕ) : Matrix (QubitVec (q + 1)) (QubitVec (q + 1)) ℂ :=
  Matrix.diagonal fun y =>
    Complex.exp (2 * Real.pi * Complex.I *
      ((qubitVecToNat (fun i : Fin q => y i.rev.succ) : ℕ) : ℂ) * ((y 0).val : ℂ) /
      ((2 ^ (q + 1) : ℕ) : ℂ))

private lemma generatedCtrlSteps_prod_eq (fsk : FiniteSynthSpec) (p_g q : ℕ) :
    ((generatedCtrlSteps fsk p_g q).map (fun s => s.2.1)).prod = qftCtrlPhaseDiag q := by
  have hprod_diag : ∀ (L : List (Fin q)),
      ((L.map fun k => Matrix.diagonal fun y : QubitVec (q + 1) =>
        if y k.succ = 1 ∧ y 0 = 1 then
          Complex.exp (Complex.I * ((2 * Real.pi / (2 : ℝ) ^ (k.val + 2) : ℝ) : ℂ))
        else 1).prod) =
      Matrix.diagonal fun y : QubitVec (q + 1) =>
        Complex.exp (2 * Real.pi * Complex.I *
          (((L.map fun k => ((y k.succ).val : ℝ) * ((y 0).val : ℝ) / (2 : ℝ) ^ (k.val + 2)).sum : ℝ) : ℂ)) := by
    intro L
    induction L with
    | nil =>
        ext x y; simp only [List.map_nil, List.prod_nil, List.sum_nil, Complex.ofReal_zero,
          mul_zero, Complex.exp_zero, Matrix.diagonal_apply, Matrix.one_apply]
    | cons k rest ih =>
        simp only [List.map_cons, List.prod_cons, ih, Matrix.diagonal_mul_diagonal, List.sum_cons]
        congr 1; funext y
        rcases qbit_cases (y k.succ) with hk | hk <;> rcases qbit_cases (y 0) with h0 | h0
        · simp [hk, h0]
        · simp [hk, h0]
        · simp [hk, h0]
        · simp only [hk, h0, Fin.val_one, Nat.cast_one, one_mul, and_self, ↓reduceIte,
            ← Complex.exp_add]
          congr 1; push_cast; ring
  have hmap : (generatedCtrlSteps fsk p_g q).map (fun s => s.2.1) =
      (List.finRange q).map fun k => Matrix.diagonal fun y : QubitVec (q + 1) =>
        if y k.succ = 1 ∧ y 0 = 1 then
          Complex.exp (Complex.I * ((2 * Real.pi / (2 : ℝ) ^ (k.val + 2) : ℝ) : ℂ))
        else 1 := by
    simp only [generatedCtrlSteps, List.map_map, Function.comp_def]
    refine List.map_congr_left fun k _ => liftSubsetMat_ctrlPhase_eq k _
  rw [hmap, hprod_diag (List.finRange q)]
  congr 1; funext y
  have hsum_eq : ((List.finRange q).map fun k =>
      ((y k.succ).val : ℝ) * ((y 0).val : ℝ) / (2 : ℝ) ^ (k.val + 2)).sum =
      (qubitVecToNat (fun i : Fin q => y i.rev.succ) : ℝ) * ((y 0).val : ℝ) / (2 : ℝ) ^ (q + 1) := by
    rw [list_finRange_map_sum]
    have hrev := qubitVecToNat_rev_sum (fun i : Fin q => y i.succ)
    calc ∑ k : Fin q, ((y k.succ).val : ℝ) * ((y 0).val : ℝ) / (2 : ℝ) ^ (k.val + 2)
        = (∑ k : Fin q, ((y k.succ).val : ℝ) / (2 : ℝ) ^ (k.val + 2)) * ((y 0).val : ℝ) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
      _ = ((qubitVecToNat (fun i : Fin q => y i.rev.succ) : ℝ) / (2 : ℝ) ^ (q + 1)) * ((y 0).val : ℝ) := by
            rw [← hrev]
      _ = _ := by ring
  rw [hsum_eq]
  congr 1; push_cast; ring

private lemma qftRevMat_succ_eq (q : ℕ) :
    qftRevMat (q + 1) =
      liftSingleQubitGate (0 : Fin (q + 1)) hadamard1Mat *
      qftCtrlPhaseDiag q *
      liftSubsetMat ⟨Fin.succ, Fin.succ_injective q⟩ (qftRevMat q) := by
  ext y j
  rw [Matrix.mul_assoc, liftSingleQubitGate_mul_left]
  have hstep : ∀ (b : Qubit),
      (qftCtrlPhaseDiag q * liftSubsetMat ⟨Fin.succ, Fin.succ_injective q⟩ (qftRevMat q))
        (Function.update y 0 b) j =
      if b = j 0 then
        Complex.exp (2 * Real.pi * Complex.I *
          ((qubitVecToNat (fun i : Fin q => y i.rev.succ) : ℕ) : ℂ) * ((j 0).val : ℂ) /
          ((2 ^ (q + 1) : ℕ) : ℂ)) *
        qftRevMat q (fun i => y i.succ) (fun i => j i.succ)
      else 0 := by
    intro b
    rw [qftCtrlPhaseDiag, Matrix.diagonal_mul]
    simp only [liftSubsetMat]
    have hnot : ∀ u : Fin (q + 1), u ∉ Set.range (⟨Fin.succ, Fin.succ_injective q⟩ : Fin q ↪ Fin (q + 1)) ↔ u = 0 := by
      intro u; constructor
      · intro hu; cases u using Fin.cases with
        | zero => rfl
        | succ i => exact False.elim (hu ⟨i, rfl⟩)
      · rintro rfl ⟨i, hi⟩; exact Fin.succ_ne_zero i hi
    have hiff : (∀ u : Fin (q + 1),
        u ∉ Set.range (⟨Fin.succ, Fin.succ_injective q⟩ : Fin q ↪ Fin (q + 1)) →
        Function.update y 0 b u = j u) ↔ b = j 0 := by
      constructor
      · intro h; simpa using h 0 ((hnot 0).mpr rfl)
      · intro h u hu; rw [(hnot u).mp hu]; simpa using h
    have htail : (fun i : Fin q => Function.update y 0 b i.succ) = fun i => y i.succ :=
      funext fun i => Function.update_of_ne (Fin.succ_ne_zero i) _ _
    have hrev_tail : (fun i : Fin q => Function.update y 0 b i.rev.succ) = fun i => y i.rev.succ :=
      funext fun i => Function.update_of_ne (Fin.succ_ne_zero _) _ _
    by_cases hbj : b = j 0
    · rw [ite_pos hbj, ite_pos (hiff.mpr hbj), hrev_tail, Function.update_self, hbj]
      congr 1
    · rw [ite_neg hbj, ite_neg (mt hiff.mp hbj), mul_zero]
  rw [hstep 0, hstep 1]
  have hsqrt : (((Real.sqrt (2 : ℝ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt ((2 ^ q : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) =
      (((Real.sqrt ((2 ^ (q + 1) : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← mul_inv, ← Real.sqrt_mul (by norm_num),
      show (2 : ℝ) * ((2 ^ q : ℕ) : ℝ) = ((2 ^ (q + 1) : ℕ) : ℝ) by push_cast; ring]
  have hhad : hadamard1Mat (y 0) (j 0) =
      (((Real.sqrt (2 : ℝ))⁻¹ : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (((y 0).val : ℕ) : ℂ) * (((j 0).val : ℕ) : ℂ) / 2) := by
    rcases qbit_cases (y 0) with hy | hy <;> rcases qbit_cases (j 0) with hj | hj
    · simp [hy, hj, hadamard1Mat]
    · simp [hy, hj, hadamard1Mat]
    · simp [hy, hj, hadamard1Mat]
    · have h11 : hadamard1Mat 1 1 = -(((Real.sqrt (2 : ℝ))⁻¹ : ℝ) : ℂ) := by
        simp [hadamard1Mat]
      rw [hy, hj, h11]
      simp only [Fin.val_one, Nat.cast_one, mul_one]
      have hpi : 2 * ↑Real.pi * Complex.I / 2 = ↑Real.pi * Complex.I := by ring
      rw [hpi, Complex.exp_pi_mul_I]; ring
  have hsum_sel :
      hadamard1Mat (y 0) 0 * (if (0 : Qubit) = j 0 then
          Complex.exp (2 * Real.pi * Complex.I *
            ((qubitVecToNat (fun i : Fin q => y i.rev.succ) : ℕ) : ℂ) * ((j 0).val : ℂ) /
            ((2 ^ (q + 1) : ℕ) : ℂ)) *
          qftRevMat q (fun i => y i.succ) (fun i => j i.succ) else 0) +
      hadamard1Mat (y 0) 1 * (if (1 : Qubit) = j 0 then
          Complex.exp (2 * Real.pi * Complex.I *
            ((qubitVecToNat (fun i : Fin q => y i.rev.succ) : ℕ) : ℂ) * ((j 0).val : ℂ) /
            ((2 ^ (q + 1) : ℕ) : ℂ)) *
          qftRevMat q (fun i => y i.succ) (fun i => j i.succ) else 0) =
      hadamard1Mat (y 0) (j 0) *
        Complex.exp (2 * Real.pi * Complex.I *
          ((qubitVecToNat (fun i : Fin q => y i.rev.succ) : ℕ) : ℂ) * ((j 0).val : ℂ) /
          ((2 ^ (q + 1) : ℕ) : ℂ)) *
        qftRevMat q (fun i => y i.succ) (fun i => j i.succ) := by
    rcases qbit_cases (j 0) with hj | hj <;> simp [hj, mul_assoc]
  rw [hsum_sel, hhad]
  simp only [qftRevMat, qftBitMat, qftMat, Matrix.of_apply, qubitVecEquivFin, Equiv.coe_fn_mk]
  have hA := qubitVecToNat_rev_succ y
  have hB : qubitVecToNat j = (j 0).val + 2 * qubitVecToNat (fun i : Fin q => j i.succ) := rfl
  rw [hA, hB]
  set A : ℕ := qubitVecToNat (fun i : Fin q => y i.rev.succ)
  set B : ℕ := qubitVecToNat (fun i : Fin q => j i.succ)
  set y0 : ℕ := (y 0).val
  set j0 : ℕ := (j 0).val
  have hcomb :
      (((Real.sqrt (2 : ℝ))⁻¹ : ℝ) : ℂ) * Complex.exp (2 * ↑Real.pi * Complex.I * (y0 : ℂ) * (j0 : ℂ) / 2) *
        Complex.exp (2 * ↑Real.pi * Complex.I * (A : ℂ) * (j0 : ℂ) / ((2 ^ (q + 1) : ℕ) : ℂ)) *
        ((((Real.sqrt ((2 ^ q : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) *
          Complex.exp (2 * ↑Real.pi * Complex.I * (A : ℂ) * (B : ℂ) / ((2 ^ q : ℕ) : ℂ))) =
      (((Real.sqrt ((2 ^ (q + 1) : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) *
        Complex.exp (2 * ↑Real.pi * Complex.I * (y0 : ℂ) * (j0 : ℂ) / 2 +
          2 * ↑Real.pi * Complex.I * (A : ℂ) * (j0 : ℂ) / ((2 ^ (q + 1) : ℕ) : ℂ) +
          2 * ↑Real.pi * Complex.I * (A : ℂ) * (B : ℂ) / ((2 ^ q : ℕ) : ℂ)) := by
    rw [← hsqrt, Complex.exp_add, Complex.exp_add]; ring
  rw [hcomb]; congr 1
  have hper : Complex.exp (2 * ↑Real.pi * Complex.I * (((y0 * B : ℕ) : ℂ))) = 1 := by
    have := Complex.exp_nat_mul_two_pi_mul_I (y0 * B)
    convert this using 2; push_cast; ring
  have hexp_diff :
      2 * ↑Real.pi * Complex.I * (((A + y0 * 2 ^ q : ℕ) : ℂ)) * (((j0 + 2 * B : ℕ) : ℂ)) /
        ((2 ^ (q + 1) : ℕ) : ℂ) =
      (2 * ↑Real.pi * Complex.I * (y0 : ℂ) * (j0 : ℂ) / 2 +
        2 * ↑Real.pi * Complex.I * (A : ℂ) * (j0 : ℂ) / ((2 ^ (q + 1) : ℕ) : ℂ) +
        2 * ↑Real.pi * Complex.I * (A : ℂ) * (B : ℂ) / ((2 ^ q : ℕ) : ℂ)) +
      2 * ↑Real.pi * Complex.I * (((y0 * B : ℕ) : ℂ)) := by
    have h2 : (2 : ℂ) ≠ 0 := by norm_num
    have h2q : ((2 ^ q : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
    have h2q' : (2 : ℂ) ^ q ≠ 0 := by simpa only [Nat.cast_pow, Nat.cast_ofNat] using h2q
    have h2q1 : ((2 ^ (q + 1) : ℕ) : ℂ) = 2 * ((2 ^ q : ℕ) : ℂ) := by push_cast; ring
    rw [h2q1]; push_cast
    rw [div_eq_iff (mul_ne_zero h2 h2q')]
    have ha : ∀ x : ℂ, x / (2 : ℂ) * (2 * (2 : ℂ) ^ q) = x * (2 : ℂ) ^ q := fun x => by
      rw [← mul_assoc, div_mul_cancel₀ _ h2]
    have hb : ∀ x : ℂ, x / (2 * (2 : ℂ) ^ q) * (2 * (2 : ℂ) ^ q) = x := fun x =>
      div_mul_cancel₀ _ (mul_ne_zero h2 h2q')
    have hc : ∀ x : ℂ, x / (2 : ℂ) ^ q * (2 * (2 : ℂ) ^ q) = 2 * x := fun x => by
      rw [mul_comm (2 : ℂ), ← mul_assoc, div_mul_cancel₀ _ h2q', mul_comm]
    simp only [add_mul, ha, hb, hc]; ring
  rw [hexp_diff, Complex.exp_add, hper, mul_one]

private lemma evalCliffordTWord_qftRev (fsk : FiniteSynthSpec) (p_g : ℕ) (hp_g : 1 ≤ p_g) :
    ∀ q, ∃ φ : ℝ,
      ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord (generatedRevWord fsk p_g q) - qftRevMat q‖ ≤
        ((q ^ 2 : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ))
  | 0 => ⟨0, by
      have h1 : qftRevMat 0 = 1 := by
        ext x y; have hxy : x = y := funext fun i => Fin.elim0 i
        subst hxy; simp [qftRevMat, qftBitMat, qftMat, qubitVecEquivFin, qubitVecToNat]
      simp [generatedRevWord, evalCliffordTWord, h1]⟩
  | q + 1 => by
      obtain ⟨φ_rec, herr_rec⟩ := evalCliffordTWord_qftRev fsk p_g hp_g q
      have hcp_ok : ∀ s ∈ generatedCtrlSteps fsk p_g q,
          s.2.1 ∈ Matrix.unitaryGroup (QubitVec (q + 1)) ℂ ∧
          ∃ φ : ℝ, ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord s.1 - s.2.1‖ ≤ s.2.2 := by
        intro s hs
        simp only [generatedCtrlSteps, List.mem_map] at hs
        obtain ⟨k, _, rfl⟩ := hs
        have hU := ctrl1Mat_mem_unitary (phase1MatQ_mem_unitary (2 * Real.pi / (2 : ℝ) ^ (k.val + 2)))
        refine ⟨liftSubsetMat_mem_unitary _ hU, ?_⟩
        exact (embed_finiteSynth_spec fsk _ p_g hp_g _ hU
          (decodeDyadicMat_ctrl1_err (by positivity) (invEntry_error k.val _))).2
      have htel := list_word_compile_telescope (generatedCtrlSteps fsk p_g q) hcp_ok
      rw [generatedCtrlSteps_prod_eq] at htel
      obtain ⟨hD_u, φ_cp, herr_cp⟩ := htel
      have hsum_cp : ((generatedCtrlSteps fsk p_g q).map (fun s => s.2.2)).sum =
          (q : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ)) := by
        simp [generatedCtrlSteps, List.map_map, Function.comp_def, List.map_const',
          List.length_finRange, List.sum_replicate, nsmul_eq_mul]
      rw [hsum_cp] at herr_cp
      have hH_eval : evalCliffordTWord ([.H (0 : Fin (q + 1))] : List (CliffordTGate (q + 1))) =
          liftSingleQubitGate (0 : Fin (q + 1)) hadamard1Mat := by
        simp [evalCliffordTWord, evalCliffordTGate]
      have hRec_u : liftSubsetMat ⟨Fin.succ, Fin.succ_injective q⟩ (qftRevMat q) ∈
          Matrix.unitaryGroup (QubitVec (q + 1)) ℂ :=
        liftSubsetMat_mem_unitary _ (qftRevMat_mem_unitary q)
      have hRec_err :
          ‖Complex.exp (Complex.I * (φ_rec : ℂ)) •
              evalCliffordTWord (embedCliffordTWord ⟨Fin.succ, Fin.succ_injective q⟩ (generatedRevWord fsk p_g q)) -
            liftSubsetMat ⟨Fin.succ, Fin.succ_injective q⟩ (qftRevMat q)‖ ≤
          ((q ^ 2 : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ)) := by
        rw [evalCliffordTWord_embed, liftSubsetMat_smul, liftSubsetMat_sub]
        exact (liftSubsetMat_l2_opNorm_le _ _).trans herr_rec
      refine ⟨0 + (φ_cp + φ_rec), ?_⟩
      rw [qftRevMat_succ_eq q, Matrix.mul_assoc]
      have hstep1 := phase_word_mul_sub_le [.H (0 : Fin (q + 1))]
        ((generatedCtrlSteps fsk p_g q).flatMap Prod.fst ++
          embedCliffordTWord ⟨Fin.succ, Fin.succ_injective q⟩ (generatedRevWord fsk p_g q))
        0 (φ_cp + φ_rec)
        (U₁ := liftSingleQubitGate (0 : Fin (q + 1)) hadamard1Mat)
        (mul_mem hD_u hRec_u)
      have hstep2 := phase_word_mul_sub_le ((generatedCtrlSteps fsk p_g q).flatMap Prod.fst)
        (embedCliffordTWord ⟨Fin.succ, Fin.succ_injective q⟩ (generatedRevWord fsk p_g q))
        φ_cp φ_rec
        (U₁ := qftCtrlPhaseDiag q)
        hRec_u
      have hH0 : ‖Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) •
          evalCliffordTWord ([.H (0 : Fin (q + 1))] : List (CliffordTGate (q + 1))) -
          liftSingleQubitGate (0 : Fin (q + 1)) hadamard1Mat‖ = 0 := by
        rw [hH_eval]; simp
      have hword_eq : generatedRevWord fsk p_g (q + 1) =
          [.H (0 : Fin (q + 1))] ++
          ((generatedCtrlSteps fsk p_g q).flatMap Prod.fst ++
            embedCliffordTWord ⟨Fin.succ, Fin.succ_injective q⟩ (generatedRevWord fsk p_g q)) := by
        simp [generatedRevWord]
      rw [hword_eq]
      have h2 := hstep2.trans (add_le_add herr_cp hRec_err)
      have hq : (q : ℝ) + ((q ^ 2 : ℕ) : ℝ) ≤ (((q + 1) ^ 2 : ℕ) : ℝ) := by
        push_cast; nlinarith
      have h3 : (q : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ)) + ((q ^ 2 : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ)) ≤
          (((q + 1) ^ 2 : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ)) := by
        nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (-(p_g : ℝ)) by positivity]
      linarith [hstep1, h2, hH0, h3]

/-- **Main Theorem for Compiled Inverse QFT (`eval_generatedInvWord`):**
    `generatedInvWord fsk p_g q` uses `≤ q^2 * fsk.gateCount 2 p_g + 3 * q` Clifford+T gates,
    `0` ancillas, and approximates `(qftBitMat q)ᴴ` (exact `(qftMat (2^q))ᴴ` under `qubitVecEquivFin q`)
    to operator-norm error `≤ q^2 * 2^{-p_g}` up to global phase! -/
theorem eval_generatedInvWord (fsk : FiniteSynthSpec) (p_g : ℕ) (hp_g : 1 ≤ p_g) (q : ℕ) :
    (∀ y j : QubitVec q, (qftBitMat q)ᴴ y j = (qftMat (2 ^ q))ᴴ (qubitVecEquivFin q y) (qubitVecEquivFin q j)) ∧
    ∃ φ : ℝ,
      ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord (generatedInvWord fsk p_g q) -
        (qftBitMat q)ᴴ‖ ≤ ((q ^ 2 : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ)) := by
  refine ⟨fun y j => rfl, ?_⟩
  obtain ⟨φ, herr⟩ := evalCliffordTWord_qftRev fsk p_g hp_g q
  refine ⟨-φ, ?_⟩
  rw [generatedInvWord, phase_word_adjoint_sub_le, qftBitMat_eq_perm_mul_qftRev]
  have h1 := phase_word_mul_sub_le (bitRevWord q) (generatedRevWord fsk p_g q) 0 φ
    (U₁ := permMat (bitRevEquiv q)) (qftRevMat_mem_unitary q)
  rw [zero_add] at h1
  have h0 : ‖Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) • evalCliffordTWord (bitRevWord q) -
      permMat (bitRevEquiv q)‖ = 0 := by
    rw [evalCliffordTWord_bitRev]; simp
  rw [h0, zero_add] at h1
  exact h1.trans herr

/-- Executable input to a phase call, with its control already attached. -/
def phaseInput (p k : ℕ) : DyadicMat 2 :=
  ctrl1DyadicMat (finiteEntryBits 2 p) (invQFTPhaseEntryMat k (finiteEntryBits 2 p))

/-- The execution path has no exact angle or real-valued oracle. -/
def finiteRev (p : ℕ) : ∀ q, List (CliffordTGate q)
  | 0 => []
  | q+1 =>
    [.H (0 : Fin (q+1))] ++
      (List.finRange q).flatMap (fun k =>
        embedCliffordTWord (pairEmb k.succ 0 (Fin.succ_ne_zero k))
          (finiteSynth 2 p (phaseInput p k.val))) ++
      embedCliffordTWord ⟨Fin.succ, Fin.succ_injective q⟩ (finiteRev p q)

def finiteInv (p q : ℕ) := adjointCliffordTWord (bitRevWord q ++ finiteRev p q)

lemma finiteInv_eq (p q : ℕ) :
    finiteInv p q = generatedInvWord unconditionalFiniteSynthSpec p q := by
  have h : finiteRev p q = generatedRevWord unconditionalFiniteSynthSpec p q := by
    induction q with
    | zero => rfl
    | succ q ih =>
      rw [finiteRev, generatedRevWord, ih]
      have he : unconditionalFiniteSynthSpec.entryBits 2 p = finiteEntryBits 2 p := rfl
      have hs (u : DyadicMat 2) : unconditionalFiniteSynthSpec.synth 2 p u = finiteSynth 2 p u := rfl
      simp only [generatedCtrlSteps, List.flatMap_map, he, hs, phaseInput]
      congr 3
  rw [finiteInv, generatedInvWord, h]

/-- Both entry generation and synthesis for each phase, without sharing. -/
def phaseWork (p k : ℕ) : ℕ :=
  sramWorstBitOps (sramInvQFTPhaseProg k (finiteEntryBits 2 p)) +
    skSramOverhead * finiteSynthSteps 2 p (phaseInput p k)

def invWork (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | q+1 => (∑ k : Fin q, phaseWork p k.val) + invWork p q

theorem invWork_le (p : ℕ) (hp : 1 ≤ p) (q : ℕ) :
    invWork p q ≤ q^2 * (128 * (100*q + 300) * (finiteEntryBits 2 p + 26)^2 +
      structuralSKBitOps 2 p) := by
  let cap := fun m => 128 * (100*m + 300) * (finiteEntryBits 2 p + 26)^2 + structuralSKBitOps 2 p
  have hmono : Monotone cap := by
    intro i j hij
    unfold cap
    gcongr
  have h : ∀ k, phaseWork p k ≤ cap k := fun k =>
    Nat.add_le_add (sramSynthInvQFTCtrlPhase_spec k p hp).2.2.1
      (structuralSKBitOps_ge_mul_steps 2 p hp (phaseInput p k))
  change invWork p q ≤ q^2 * cap q
  induction q with
  | zero => simp [invWork]
  | succ q ih =>
    rw [invWork]
    calc
      _ ≤ (∑ _ : Fin q, cap q) + q^2 * cap q :=
        Nat.add_le_add (Finset.sum_le_sum fun k _ => (h k).trans (hmono k.isLt.le)) ih
      _ = (q+q^2) * cap q := by simp [add_mul]
      _ ≤ _ := Nat.mul_le_mul (by nlinarith) (hmono (Nat.le_succ q))

theorem finiteInv_spec (p q : ℕ) (hp : 1 ≤ p) :
    (finiteInv p q).length ≤ q^2 * finiteGateCount 2 p + 3*q ∧
    invWork p q ≤ q^2 * (128 * (100*q + 300) * (finiteEntryBits 2 p + 26)^2 +
      structuralSKBitOps 2 p) ∧
    ∃ φ : ℝ, ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord (finiteInv p q) -
      (qftBitMat q)ᴴ‖ ≤ ((q^2 : ℕ) : ℝ) * (2 : ℝ) ^ (-(p : ℝ)) := by
  rw [finiteInv_eq]
  exact ⟨generatedInvWord_length_le unconditionalFiniteSynthSpec p hp q, invWork_le p hp q,
    (eval_generatedInvWord unconditionalFiniteSynthSpec p hp q).2⟩


/-- Cost of all finite SK calls of the original indexed sampler. This bound
explicitly retains the size of both vector preparations and the supplied circuits. -/
theorem indexedSynthCalls {M J m_tay q_D a n S : ℕ}
    (p_g m_win c_win r_g : ℕ) (hp_g1 : 1 ≤ p_g)
    (C : Fin M → LocalGateCircuitDesc a n S) :
    skSramOverhead * compiledIndexedPhaseSamplerSteps (J := J) (m_tay := m_tay) (q_D := q_D)
      unconditionalFiniteSynthSpec p_g m_win c_win r_g C ≤
      M * S * max (structuralSKBitOps 3 p_g) (structuralSKBitOps 4 p_g) +
        (2 * (m_tay + 2) + 2^q_D + q_D^2) * structuralSKBitOps 2 p_g := by
  let fsk := unconditionalFiniteSynthSpec
  let D := 2^q_D
  have hsteps : compiledIndexedPhaseSamplerSteps (J := J) (m_tay := m_tay) (q_D := q_D)
      fsk p_g m_win c_win r_g C ≤
      M * S * ctrl2LocalBitOps fsk p_g + (2 * (m_tay + 2) + D + q_D ^ 2) * fsk.bitOps 2 p_g := by
    have h1 : ctrlSelectCircuitSteps fsk p_g C ≤ M * S * ctrl2LocalBitOps fsk p_g := by
      dsimp only [ctrlSelectCircuitSteps]
      have hs : ∀ L : List (Fin M),
          (L.map fun i => compiledCtrl2CircuitSteps fsk p_g (C i)).sum ≤ L.length * (S * ctrl2LocalBitOps fsk p_g) := by
        intro L; induction L with
        | nil => simp
        | cons i rest ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons]
            have hc := (evalCliffordTWord_compiledCtrl2Circuit (d_full := a + n + 1) (N := a + n + 2)
              fsk p_g hp_g1 ⟨0, by omega⟩ (offsetEmb (a + n + 2) 1 (a + n + 1) (by omega))
              (offsetEmb_ne_wire _ _ (Or.inl (by omega)))
              ⟨0, by omega⟩ (offsetEmb (a + n + 1) 1 (a + n) (by omega))
              (offsetEmb_ne_wire _ _ (Or.inl (by omega))) (C i)).2.1
            calc _ ≤ S * ctrl2LocalBitOps fsk p_g + rest.length * (S * ctrl2LocalBitOps fsk p_g) := Nat.add_le_add hc ih
              _ = (rest.length + 1) * (S * ctrl2LocalBitOps fsk p_g) := by ring
      simpa [List.length_finRange, Nat.mul_assoc] using hs (List.finRange M)
    have h2 : binaryTreePrepSteps fsk p_g (taylorAmpVec ((-((2 ^ q_D : ℕ) : ℝ) / (J : ℝ)) / (r_g : ℝ)) m_tay) ≤
        2 * (m_tay + 2) * fsk.bitOps 2 p_g :=
      (binaryTreePrepSteps_le fsk p_g hp_g1 _).trans (Nat.mul_le_mul_right _ (h7QLen_pow_le m_tay))
    have h3 : binaryTreePrepSteps fsk p_g (fejerWindowAmpVec m_win c_win q_D) ≤ D * fsk.bitOps 2 p_g :=
      binaryTreePrepSteps_le fsk p_g hp_g1 _
    have h4 : compiledInvQFTSteps fsk p_g q_D ≤ q_D ^ 2 * fsk.bitOps 2 p_g :=
      compiledInvQFTSteps_le fsk p_g hp_g1 q_D
    dsimp only [compiledIndexedPhaseSamplerSteps]
    calc _ ≤ M * S * ctrl2LocalBitOps fsk p_g + 2 * (m_tay + 2) * fsk.bitOps 2 p_g +
            D * fsk.bitOps 2 p_g + q_D ^ 2 * fsk.bitOps 2 p_g := by omega
      _ = M * S * ctrl2LocalBitOps fsk p_g + (2 * (m_tay + 2) + D + q_D ^ 2) * fsk.bitOps 2 p_g := by ring

  refine (Nat.mul_le_mul_left skSramOverhead hsteps).trans_eq ?_
  change skSramOverhead * (M*S*max (finiteBitOps 3 p_g) (finiteBitOps 4 p_g) +
    (2 * (m_tay + 2) + 2^q_D + q_D^2) * finiteBitOps 2 p_g) = _
  unfold structuralSKBitOps
  rw [Nat.mul_max_mul_left skSramOverhead]
  ring


/-- Integer mass under a prefix, without a normalization square root. -/
def prefixMass {q : ℕ} (w : QubitVec q → ℕ) (k : ℕ) (hk : k ≤ q) (p : QubitVec k) : ℕ :=
  ∑ x : QubitVec q, if (∀ i : Fin k, x ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ = p i) then w x else 0

lemma prefixMass_spec {q : ℕ} {w : QubitVec q → ℕ} {α : QubitVec q → ℝ} {Z : ℝ}
    (hw : ∀ x, (w x : ℝ) = Z * (α x)^2) (k : ℕ) (hk : k ≤ q) (p : QubitVec k) :
    (prefixMass w k hk p : ℝ) = Z * (treeSubWeight α k hk p)^2 := by
  unfold prefixMass treeSubWeight
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity),
    Finset.mul_sum, Nat.cast_sum]
  exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp [hw]

def branchMasses {q : ℕ} (w : QubitVec q → ℕ) (k : ℕ) (hk : k < q) (p : QubitVec k) : ℕ × ℕ :=
  let a := prefixMass w (k+1) hk (Fin.snoc p (0 : Qubit))
  let b := prefixMass w (k+1) hk (Fin.snoc p (1 : Qubit))
  if a + b = 0 then (1,0) else (a,b)

lemma branchMasses_pos {q : ℕ} (w : QubitVec q → ℕ) (k : ℕ) (hk : k < q) (p : QubitVec k) :
    (branchMasses w k hk p).1 + (branchMasses w k hk p).2 > 0 := by
  dsimp only [branchMasses]
  split_ifs <;> dsimp <;> omega


lemma branchMasses_spec {q : ℕ} {w : QubitVec q → ℕ} {α : QubitVec q → ℝ} {Z : ℝ}
    (hZ : 0 < Z) (hw : ∀ x, (w x : ℝ) = Z * (α x)^2) (k : ℕ) (hk : k < q) (p : QubitVec k) :
    let u := branchMasses w k hk p
    treeBranchRot α k hk p =
      realRot2 (Real.sqrt ((u.1 : ℝ) / ((u.1 + u.2 : ℕ) : ℝ)))
        (Real.sqrt ((u.2 : ℝ) / ((u.1 + u.2 : ℕ) : ℝ))) := by
  let m := treeSubWeight α k hk.le p
  let a := prefixMass w (k+1) hk (Fin.snoc p (0 : Qubit))
  let b := prefixMass w (k+1) hk (Fin.snoc p (1 : Qubit))
  have hab : ((a+b : ℕ) : ℝ) = Z * m^2 := by
    rw [Nat.cast_add, show m^2 = _ from treeSubWeight_sq_split α k hk p, mul_add]
    exact congrArg₂ (· + ·) (prefixMass_spec hw _ _ _) (prefixMass_spec hw _ _ _)
  have hz : a+b = 0 ↔ m = 0 := by
    rw [← Nat.cast_eq_zero (R := ℝ), hab, mul_eq_zero]
    simp [hZ.ne']
  dsimp only [treeBranchRot, branchMasses]
  by_cases hm : m = 0
  · rw [ite_eq_left hm, ite_eq_left (hz.mpr hm)]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [realRot2]
  rw [ite_eq_right hm, ite_eq_right (mt hz.mp hm)]
  have hdiv (c : Qubit) :
      Real.sqrt ((prefixMass w (k+1) hk (Fin.snoc p c) : ℝ) / ((a+b : ℕ) : ℝ)) =
      treeSubWeight α (k+1) hk (Fin.snoc p c) / m := by
    rw [prefixMass_spec hw, hab, mul_div_mul_left _ _ hZ.ne',
      Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (show 0 ≤ treeSubWeight α (k+1) hk (Fin.snoc p c) from Real.sqrt_nonneg _),
      Real.sqrt_sq (show 0 ≤ m from Real.sqrt_nonneg _)]
  exact congrArg₂ realRot2 (hdiv 0).symm (hdiv 1).symm


lemma ratio_error (b u v : ℕ) (h : 0 < u+v) (x y : QubitVec 1) :
    ‖decodeDyadicMat b (rySqrtRatioEntryMat b u v) x y -
        mat1OfQubit (realRot2 (Real.sqrt ((u:ℝ)/((u+v:ℕ):ℝ)))
          (Real.sqrt ((v:ℝ)/((u+v:ℕ):ℝ)))) x y‖ ≤ (2:ℝ)^(-(b:ℝ)) := by
  rw [← decodeFiniteMat_eq_decodeDyadicMat]
  have hreal (a : ℤ) (r : ℝ) : ‖decodeFiniteEntry b (a, 0) - (r : ℂ)‖ = |dyadic b a - r| := by
    have h1 : decodeFiniteEntry b (a,0) - (r:ℂ) = ((dyadic b a - r : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [decodeFiniteEntry, dyadic_zero]
    rw [h1, Complex.norm_real, Real.norm_eq_abs]
  have hneg (a : ℤ) (r : ℝ) : ‖decodeFiniteEntry b (-a,0) - (-(r : ℂ))‖ = |dyadic b a - r| := by
    rw [← Complex.ofReal_neg, hreal, dyadic_neg, neg_sub_neg, abs_sub_comm]
  obtain ⟨hc, hs⟩ := rySqrtRatioCosSin_err b u v h
  have hle : (3/4:ℝ) * (2:ℝ)^(-(b:ℝ)) ≤ (2:ℝ)^(-(b:ℝ)) :=
    mul_le_of_le_one_left (by positivity) (by norm_num)
  rcases qbit_cases (x 0) with hx|hx <;> rcases qbit_cases (y 0) with hy|hy <;>
    simp only [decodeFiniteMat, rySqrtRatioEntryMat, mat1OfQubit, realRot2, Matrix.of_apply,
      hx, hy, one_ne_zero, ↓reduceIte, hreal, hneg] <;>
    first | exact hc.trans hle | exact hs.trans hle


def branchEntry {q : ℕ} (w : QubitVec q → ℕ) (b k : ℕ) (hk : k < q) (p : QubitVec k) : DyadicMat 1 :=
  let u := branchMasses w k hk p
  rySqrtRatioEntryMat b u.1 u.2

lemma branchEntry_error {q : ℕ} {w : QubitVec q → ℕ} {α : QubitVec q → ℝ} {Z : ℝ}
    (hZ : 0 < Z) (hw : ∀ x, (w x : ℝ) = Z * (α x)^2) (b k : ℕ) (hk : k < q) (p : QubitVec k)
    (x y : QubitVec 1) :
    ‖decodeDyadicMat b (branchEntry w b k hk p) x y - mat1OfQubit (treeBranchRot α k hk p) x y‖ ≤
      (2:ℝ)^(-(b:ℝ)) := by
  rw [branchMasses_spec hZ hw]
  exact ratio_error b _ _ (branchMasses_pos w k hk p) x y

def weightedBranch {N q : ℕ} (fsk : FiniteSynthSpec) (p_g : ℕ)
    (tgt anc : Fin q → Fin N) (flag : Fin N)
    (_htgt_inj : Function.Injective tgt)
    (hanc_inj : Function.Injective anc)
    (hdisj : ∀ r s, tgt r ≠ anc s)
    (hf_tgt : ∀ r, flag ≠ tgt r)
    (hf_anc : ∀ s, flag ≠ anc s)
    (w : QubitVec q → ℕ) (k : ℕ) (hk : k < q) (p : QubitVec k) : List (CliffordTGate N) :=
  let ctrls : Fin k → Fin N := fun i => tgt ⟨i.val, lt_trans i.isLt hk⟩
  let ancs : Fin k → Fin N := fun i => anc ⟨i.val, lt_trans i.isLt hk⟩
  let w_m := mcxPatternWord k ctrls ancs flag
    (fun r s => hdisj _ _)
    (fun _ _ h => Fin.ext (by simpa using congrArg Fin.val (hanc_inj h)))
    (fun s => hf_anc _) p
  let b := fsk.entryBits 2 p_g
  let U_hat := ctrl1DyadicMat b (branchEntry w b k hk p)
  let w_r := embedCliffordTWord (pairEmb flag (tgt ⟨k, hk⟩) (hf_tgt ⟨k, hk⟩)) (fsk.synth 2 p_g U_hat)
  adjointCliffordTWord w_m ++ w_r ++ w_m

lemma weightedBranch_length_le {N q : ℕ} (fsk : FiniteSynthSpec) (p_g : ℕ) (hp_g : 1 ≤ p_g)
    (tgt anc : Fin q → Fin N) (flag : Fin N)
    (htgt_inj : Function.Injective tgt) (hanc_inj : Function.Injective anc)
    (hdisj : ∀ r s, tgt r ≠ anc s) (hf_tgt : ∀ r, flag ≠ tgt r) (hf_anc : ∀ s, flag ≠ anc s)
    (w : QubitVec q → ℕ) (k : ℕ) (hk : k < q) (p : QubitVec k) :
    (weightedBranch fsk p_g tgt anc flag htgt_inj hanc_inj hdisj hf_tgt hf_anc w k hk p).length ≤
      fsk.gateCount 2 p_g + 108 * q + 12 := by
  have hm := mcxPatternWord_length_le k (fun i : Fin k => tgt ⟨i.val, lt_trans i.isLt hk⟩)
    (fun i : Fin k => anc ⟨i.val, lt_trans i.isLt hk⟩) flag (fun r s => hdisj _ _)
    (fun _ _ h => Fin.ext (by simpa using congrArg Fin.val (hanc_inj h))) (fun s => hf_anc _) p
  have hr := fsk.synth_length_le 2 p_g
    (ctrl1DyadicMat (fsk.entryBits 2 p_g)
      (branchEntry w (fsk.entryBits 2 p_g) k hk p)) hp_g
  simp only [weightedBranch, List.length_append, adjointCliffordTWord_length, embedCliffordTWord_length]
  omega

lemma weightedBranch_spec {N q : ℕ} (fsk : FiniteSynthSpec) (p_g : ℕ) (hp_g : 1 ≤ p_g)
    (tgt anc : Fin q → Fin N) (flag : Fin N)
    (htgt_inj : Function.Injective tgt) (hanc_inj : Function.Injective anc)
    (hdisj : ∀ r s, tgt r ≠ anc s) (hf_tgt : ∀ r, flag ≠ tgt r) (hf_anc : ∀ s, flag ≠ anc s)
    (w : QubitVec q → ℕ) (α : QubitVec q → ℝ) {Z : ℝ} (hZ : 0 < Z) (hw : ∀ x, (w x : ℝ) = Z * (α x)^2) (k : ℕ) (hk : k < q) (p : QubitVec k) :
    treeBranchTarget tgt anc flag hanc_inj hdisj hf_tgt hf_anc α k hk p ∈
      Matrix.unitaryGroup (QubitVec N) ℂ ∧
    (∃ φ : ℝ,
      ‖Complex.exp (Complex.I * (φ : ℂ)) •
          evalCliffordTWord (weightedBranch fsk p_g tgt anc flag htgt_inj hanc_inj hdisj hf_tgt hf_anc w k hk p) -
        treeBranchTarget tgt anc flag hanc_inj hdisj hf_tgt hf_anc α k hk p‖ ≤ (2 : ℝ) ^ (-(p_g : ℝ))) := by
  refine ⟨(treeBranchTarget_spec fsk p_g hp_g tgt anc flag htgt_inj hanc_inj hdisj hf_tgt hf_anc α k hk p).1, ?_⟩
  let ctrls : Fin k → Fin N := fun i => tgt ⟨i.val, lt_trans i.isLt hk⟩
  let ancs : Fin k → Fin N := fun i => anc ⟨i.val, lt_trans i.isLt hk⟩
  let hperm := evalCliffordTWord_mcxPattern k ctrls ancs flag (fun r s => hdisj _ _)
    (fun _ _ h => Fin.ext (by simpa using congrArg Fin.val (hanc_inj h)))
    (fun s => hf_anc _) (fun r => hf_tgt _) p
  set π := Classical.choose hperm
  have hπ_eval : evalCliffordTWord (mcxPatternWord k ctrls ancs flag (fun r s => hdisj _ _)
      (fun _ _ h => Fin.ext (by simpa using congrArg Fin.val (hanc_inj h)))
      (fun s => hf_anc _) p) = permMat π := (Classical.choose_spec hperm).1
  have hU1 : mat1OfQubit (treeBranchRot α k hk p) ∈ Matrix.unitaryGroup (QubitVec 1) ℂ :=
    mat1OfQubit_mem_unitary (treeBranchRot_mem_unitary α k hk p)
  have hsynth := embed_finiteSynth_spec fsk (pairEmb flag (tgt ⟨k, hk⟩) (hf_tgt ⟨k, hk⟩)) p_g hp_g
    (ctrl1DyadicMat (fsk.entryBits 2 p_g)
      (branchEntry w (fsk.entryBits 2 p_g) k hk p))
    (ctrl1Mat_mem_unitary hU1)
    (decodeDyadicMat_ctrl1_err (by positivity) (branchEntry_error hZ hw _ k hk p))
  obtain ⟨φ, herr⟩ := hsynth.2
  exact ⟨φ, (permMat_conj_phase_sub_le π _ _ φ hπ_eval _).trans herr⟩

/-- Level-`k` step list for binary-tree state preparation (all `2^k` prefixes at depth `k < q`). -/
def weightedLevel {N q : ℕ} (fsk : FiniteSynthSpec) (p_g : ℕ)
    (tgt anc : Fin q → Fin N) (flag : Fin N)
    (htgt_inj : Function.Injective tgt) (hanc_inj : Function.Injective anc)
    (hdisj : ∀ r s, tgt r ≠ anc s) (hf_tgt : ∀ r, flag ≠ tgt r) (hf_anc : ∀ s, flag ≠ anc s)
    (w : QubitVec q → ℕ) (α : QubitVec q → ℝ) (k : ℕ) (hk : k < q) :
    List (List (CliffordTGate N) × Matrix (QubitVec N) (QubitVec N) ℂ × ℝ) :=
  (List.finRange (2 ^ k)).map fun j =>
    let p := natToQubitVec k j.val
    (weightedBranch fsk p_g tgt anc flag htgt_inj hanc_inj hdisj hf_tgt hf_anc w k hk p,
     treeBranchTarget tgt anc flag hanc_inj hdisj hf_tgt hf_anc α k hk p,
     (2 : ℝ) ^ (-(p_g : ℝ)))

/-- All steps for levels `0 .. m - 1` (ordered so level `0` is rightmost = applied first!). -/
def weightedSteps {N q : ℕ} (fsk : FiniteSynthSpec) (p_g : ℕ)
    (tgt anc : Fin q → Fin N) (flag : Fin N)
    (htgt_inj : Function.Injective tgt) (hanc_inj : Function.Injective anc)
    (hdisj : ∀ r s, tgt r ≠ anc s) (hf_tgt : ∀ r, flag ≠ tgt r) (hf_anc : ∀ s, flag ≠ anc s)
    (w : QubitVec q → ℕ) (α : QubitVec q → ℝ) :
    ∀ (m : ℕ), m ≤ q →
      List (List (CliffordTGate N) × Matrix (QubitVec N) (QubitVec N) ℂ × ℝ)
  | 0, _ => []
  | m + 1, hm =>
      weightedLevel fsk p_g tgt anc flag htgt_inj hanc_inj hdisj hf_tgt hf_anc w α m hm ++
      weightedSteps fsk p_g tgt anc flag htgt_inj hanc_inj hdisj hf_tgt hf_anc w α m (Nat.le_of_succ_le hm)

/-- **Compiled finite-precision binary-tree state preparation word (`weightedPrep`):**
    Prepares `∑_x α(x) |x⟩` on `tgt : Fin q → Fin N` using `q + 1` clean ancillas (`anc, flag`)
    and `≤ 2^q * (fsk.gateCount 2 p_g + 108 * q + 12)` Clifford+T gates! -/
def weightedPrep {N q : ℕ} (fsk : FiniteSynthSpec) (p_g : ℕ)
    (tgt anc : Fin q → Fin N) (flag : Fin N)
    (htgt_inj : Function.Injective tgt) (hanc_inj : Function.Injective anc)
    (hdisj : ∀ r s, tgt r ≠ anc s) (hf_tgt : ∀ r, flag ≠ tgt r) (hf_anc : ∀ s, flag ≠ anc s)
    (w : QubitVec q → ℕ) (α : QubitVec q → ℝ) : List (CliffordTGate N) :=
  (weightedSteps fsk p_g tgt anc flag htgt_inj hanc_inj hdisj hf_tgt hf_anc w α q le_rfl).flatMap Prod.fst

private lemma weightedSteps_length_le {N q : ℕ} (fsk : FiniteSynthSpec) (p_g : ℕ)
    (tgt anc : Fin q → Fin N) (flag : Fin N)
    (htgt_inj : Function.Injective tgt) (hanc_inj : Function.Injective anc)
    (hdisj : ∀ r s, tgt r ≠ anc s) (hf_tgt : ∀ r, flag ≠ tgt r) (hf_anc : ∀ s, flag ≠ anc s)
    (w : QubitVec q → ℕ) (α : QubitVec q → ℝ) :
    ∀ (m : ℕ) (hm : m ≤ q),
      (weightedSteps fsk p_g tgt anc flag htgt_inj hanc_inj hdisj hf_tgt hf_anc w α m hm).length =
        2 ^ m - 1
  | 0, _ => rfl
  | m + 1, hm => by
      have ih := weightedSteps_length_le fsk p_g tgt anc flag htgt_inj hanc_inj hdisj hf_tgt hf_anc w α
        m (Nat.le_of_succ_le hm)
      simp only [weightedSteps, weightedLevel, List.length_append, List.length_map,
        List.length_finRange, ih]
      have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
      have h2 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
      omega

lemma weightedPrep_length_le {N q : ℕ} (fsk : FiniteSynthSpec) (p_g : ℕ) (hp_g : 1 ≤ p_g)
    (tgt anc : Fin q → Fin N) (flag : Fin N)
    (htgt_inj : Function.Injective tgt) (hanc_inj : Function.Injective anc)
    (hdisj : ∀ r s, tgt r ≠ anc s) (hf_tgt : ∀ r, flag ≠ tgt r) (hf_anc : ∀ s, flag ≠ anc s)
    (w : QubitVec q → ℕ) (α : QubitVec q → ℝ) :
    (weightedPrep fsk p_g tgt anc flag htgt_inj hanc_inj hdisj hf_tgt hf_anc w α).length ≤
      2 ^ q * (fsk.gateCount 2 p_g + 108 * q + 12) := by
  have hlen_each : ∀ (m : ℕ) (hm : m ≤ q),
      ∀ s ∈ weightedSteps fsk p_g tgt anc flag htgt_inj hanc_inj hdisj hf_tgt hf_anc w α m hm,
        s.1.length ≤ fsk.gateCount 2 p_g + 108 * q + 12 := by
    intro m hm
    induction m with
    | zero => intro _ hs; simp [weightedSteps] at hs
    | succ m ih =>
        intro s hs
        simp only [weightedSteps, List.mem_append] at hs
        rcases hs with hs | hs
        · simp only [weightedLevel, List.mem_map] at hs
          obtain ⟨j, _, rfl⟩ := hs
          exact weightedBranch_length_le fsk p_g hp_g tgt anc flag htgt_inj hanc_inj hdisj hf_tgt hf_anc
            w m hm (natToQubitVec m j.val)
        · exact ih (Nat.le_of_succ_le hm) s hs
  have hflat : ∀ (L : List (List (CliffordTGate N) × Matrix (QubitVec N) (QubitVec N) ℂ × ℝ)) (B : ℕ),
      (∀ s ∈ L, s.1.length ≤ B) → (L.flatMap Prod.fst).length ≤ L.length * B := by
    intro L B hB
    induction L with
    | nil => simp
    | cons s rest ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        have h1 := hB s List.mem_cons_self
        have h2 := ih (fun t ht => hB t (List.mem_cons_of_mem _ ht))
        calc s.1.length + (rest.flatMap Prod.fst).length ≤ B + rest.length * B := Nat.add_le_add h1 h2
          _ = (rest.length + 1) * B := by ring
  calc (weightedPrep fsk p_g tgt anc flag htgt_inj hanc_inj hdisj hf_tgt hf_anc w α).length
      ≤ (weightedSteps fsk p_g tgt anc flag htgt_inj hanc_inj hdisj hf_tgt hf_anc w α q le_rfl).length *
          (fsk.gateCount 2 p_g + 108 * q + 12) := hflat _ _ (hlen_each q le_rfl)
    _ = (2 ^ q - 1) * (fsk.gateCount 2 p_g + 108 * q + 12) := by
          rw [weightedSteps_length_le]
    _ ≤ 2 ^ q * (fsk.gateCount 2 p_g + 108 * q + 12) :=
          Nat.mul_le_mul_right _ (Nat.sub_le _ _)
theorem eval_weightedPrep {N q : ℕ} (fsk : FiniteSynthSpec) (p_g : ℕ) (hp_g : 1 ≤ p_g)
    (tgt anc : Fin q → Fin N) (flag : Fin N)
    (htgt_inj : Function.Injective tgt) (hanc_inj : Function.Injective anc)
    (hdisj : ∀ r s, tgt r ≠ anc s) (hf_tgt : ∀ r, flag ≠ tgt r) (hf_anc : ∀ s, flag ≠ anc s)
    (w : QubitVec q → ℕ) (α : QubitVec q → ℝ) {Z : ℝ} (hZ : 0 < Z) (hw : ∀ x, (w x : ℝ) = Z * (α x)^2) :
    binaryTreePrepTarget fsk p_g tgt anc flag htgt_inj hanc_inj hdisj hf_tgt hf_anc α ∈
      Matrix.unitaryGroup (QubitVec N) ℂ ∧
    (∃ φ : ℝ,
      ‖Complex.exp (Complex.I * (φ : ℂ)) •
          evalCliffordTWord (weightedPrep fsk p_g tgt anc flag htgt_inj hanc_inj hdisj hf_tgt hf_anc w α) -
        binaryTreePrepTarget fsk p_g tgt anc flag htgt_inj hanc_inj hdisj hf_tgt hf_anc α‖ ≤
        (2 : ℝ) ^ q * (2 : ℝ) ^ (-(p_g : ℝ))) := by
  have hsteps_ok : ∀ (m : ℕ) (hm : m ≤ q),
      ∀ s ∈ weightedSteps fsk p_g tgt anc flag htgt_inj hanc_inj hdisj hf_tgt hf_anc w α m hm,
        s.2.1 ∈ Matrix.unitaryGroup (QubitVec N) ℂ ∧
        ∃ φ : ℝ, ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord s.1 - s.2.1‖ ≤ s.2.2 := by
    intro m hm
    induction m with
    | zero => intro _ hs; simp [weightedSteps] at hs
    | succ m ih =>
        intro s hs
        simp only [weightedSteps, List.mem_append] at hs
        rcases hs with hs | hs
        · simp only [weightedLevel, List.mem_map] at hs
          obtain ⟨j, _, rfl⟩ := hs
          have hsp := weightedBranch_spec fsk p_g hp_g tgt anc flag htgt_inj hanc_inj hdisj hf_tgt hf_anc
            w α hZ hw m hm (natToQubitVec m j.val)
          exact ⟨hsp.1, hsp.2⟩
        · exact ih (Nat.le_of_succ_le hm) s hs
  have htel := list_word_compile_telescope
    (weightedSteps fsk p_g tgt anc flag htgt_inj hanc_inj hdisj hf_tgt hf_anc w α q le_rfl)
    (hsteps_ok q le_rfl)
  have htarget : ∀ (m : ℕ) (hm : m ≤ q),
      ((weightedSteps fsk p_g tgt anc flag htgt_inj hanc_inj hdisj hf_tgt hf_anc w α m hm).map
        (fun s => s.2.1)) =
      ((binaryTreeAllSteps fsk p_g tgt anc flag htgt_inj hanc_inj hdisj hf_tgt hf_anc α m hm).map
        (fun s => s.2.1)) := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [weightedSteps, binaryTreeAllSteps, List.map_append, ih, weightedLevel,
        treeLevelSteps, List.map_map, Function.comp_def]
  rw [htarget q le_rfl] at htel
  refine ⟨htel.1, ?_⟩
  · obtain ⟨φ, herr⟩ := htel.2
    refine ⟨φ, herr.trans ?_⟩
    have hsum_err : ∀ (m : ℕ) (hm : m ≤ q),
        ((weightedSteps fsk p_g tgt anc flag htgt_inj hanc_inj hdisj hf_tgt hf_anc w α m hm).map
          (fun s => s.2.2)).sum = ((2 ^ m - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ)) := by
      intro m hm
      induction m with
      | zero => simp [weightedSteps]
      | succ m ih =>
          simp only [weightedSteps, weightedLevel, List.map_append, List.sum_append,
            List.map_map, Function.comp_def, List.map_const', List.length_finRange,
            List.sum_replicate, nsmul_eq_mul, ih (Nat.le_of_succ_le hm)]
          have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
          have h2 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow (m + 1) 2 (by norm_num)
          rw [Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
            Nat.cast_one, pow_succ]
          ring
    rw [hsum_err q le_rfl]
    have hle : ((2 ^ q - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ q := by
      have : (2 ^ q - 1 : ℕ) ≤ 2 ^ q := Nat.sub_le _ _
      exact_mod_cast this
    exact mul_le_mul_of_nonneg_right hle (by positivity)

/-- Classical branch costs, starting with the two integer masses. -/
def ratioWork (p u v : ℕ) : ℕ :=
  let b := finiteEntryBits 2 p
  sramWorstBitOps (sramRySqrtRatioProg b u v) +
    skSramOverhead * finiteSynthSteps 2 p (ctrl1DyadicMat b (rySqrtRatioEntryMat b u v))

def prepWork {q : ℕ} (p : ℕ) (w : QubitVec q → ℕ) : ℕ :=
  ∑ k : Fin q, ∑ j : Fin (2 ^ k.val),
    let u := branchMasses w k.val k.isLt (natToQubitVec k.val j.val)
    ratioWork p u.1 u.2

def prepWorkCap (p q L : ℕ) : ℕ :=
  2 ^ q * (128 * 300 * (max (2 * finiteEntryBits 2 p + 16) (L + 7) + 16)^2 +
    structuralSKBitOps 2 p)

lemma prepWork_le {q : ℕ} (p : ℕ) (hp : 1 ≤ p) (w : QubitVec q → ℕ) (L : ℕ)
    (hL : Nat.log 2 (∑ x, w x) ≤ L) :
    prepWork p w ≤ prepWorkCap p q L := by
  have hu : ∑ x, w x < 2 ^ (L+1) :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ hL))
  have hpre (k : ℕ) (hk : k ≤ q) (r : QubitVec k) :
      prefixMass w k hk r ≤ ∑ x, w x :=
    Finset.sum_le_sum fun x _ => by split_ifs <;> omega
  have hsum_pow : ∑ k : Fin q, 2 ^ k.val ≤ 2 ^ q := by
    clear hpre hu hL w
    induction q with
    | zero => simp
    | succ q ih =>
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        have h2 : 2 ^ (q + 1) = 2 ^ q + 2 ^ q := by ring
        omega
  let b := finiteEntryBits 2 p
  let A := 128 * 300 * (max (2*b+16) (L+7) + 16)^2 + structuralSKBitOps 2 p
  calc
    _ ≤ ∑ k : Fin q, ∑ _ : Fin (2 ^ k.val), A := by
      refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun j _ => ?_
      let r := natToQubitVec k.val j.val
      let u := branchMasses w k.val k.isLt r
      have hcl : Nat.clog 2 (u.1 + u.2 + 2) ≤ L + 3 := by
        apply (Nat.clog_le_iff_le_pow one_lt_two).mpr
        have h1 := hpre (k.val+1) k.isLt (Fin.snoc r (0 : Qubit))
        have h2 := hpre (k.val+1) k.isLt (Fin.snoc r (1 : Qubit))
        have h3 : 2^(L+3) = 4 * 2^(L+1) := by ring
        dsimp only [u, branchMasses]
        split_ifs <;> dsimp <;> omega
      have hb : ryWorkBits b u.1 u.2 ≤ max (2*b+16) (L+7) :=
        max_le_max le_rfl (by omega)
      have hpos : 0 < u.1 + u.2 := branchMasses_pos w k.val k.isLt r
      refine Nat.add_le_add ((sramSynthCtrlRySqrtRatio_spec u.1 u.2 p hpos hp).2.2.1.trans ?_)
        (structuralSKBitOps_ge_mul_steps 2 p hp _)
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hb _) 2)
    _ = (∑ k : Fin q, 2 ^ k.val) * A := by simp [Finset.sum_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ hsum_pow


section
variable {N q : ℕ} (p : ℕ)
    (tgt anc : Fin q → Fin N) (flag : Fin N)
    (htgt : Function.Injective tgt) (hanc : Function.Injective anc)
    (hd : ∀ i j, tgt i ≠ anc j) (ht : ∀ i, flag ≠ tgt i) (ha : ∀ j, flag ≠ anc j)
    (w : QubitVec q → ℕ)

/-- The compiled list uses only integer data and the fixed finite compiler. -/
def finiteLevels : ∀ m, m ≤ q → List (CliffordTGate N)
  | 0, _ => []
  | m+1, hm =>
    (List.finRange (2^m)).flatMap (fun j =>
      weightedBranch unconditionalFiniteSynthSpec p tgt anc flag htgt hanc hd ht ha w m hm
        (natToQubitVec m j.val)) ++
      finiteLevels m (Nat.le_of_succ_le hm)

def finitePrep := finiteLevels p tgt anc flag htgt hanc hd ht ha w q le_rfl

theorem finitePrep_length_le (hp : 1 ≤ p) :
    (finitePrep p tgt anc flag htgt hanc hd ht ha w).length ≤
      2^q * (finiteGateCount 2 p + 108*q + 12) := by
  let α : QubitVec q → ℝ := 0
  have he : ∀ m hm, finiteLevels p tgt anc flag htgt hanc hd ht ha w m hm =
      (weightedSteps unconditionalFiniteSynthSpec p tgt anc flag htgt hanc hd ht ha w α m hm).flatMap Prod.fst := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [finiteLevels, weightedSteps, weightedLevel, List.flatMap_append, List.flatMap_map, ih]
  dsimp only [finitePrep]
  rw [he]
  exact weightedPrep_length_le unconditionalFiniteSynthSpec p hp tgt anc flag htgt hanc hd ht ha w α

theorem finitePrep_spec (hp : 1 ≤ p) (α : QubitVec q → ℝ) (L : ℕ)
    (hw : ∃ Z : ℝ, 0 < Z ∧ (∀ x, (w x:ℝ) = Z * (α x)^2) ∧ Nat.log 2 (∑ x, w x) ≤ L) :
    let word := finitePrep p tgt anc flag htgt hanc hd ht ha w
    word.length ≤ 2^q * (finiteGateCount 2 p + 108*q + 12) ∧
    prepWork p w ≤ prepWorkCap p q L ∧
    ∃ φ : ℝ, ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord word -
      binaryTreePrepTarget unconditionalFiniteSynthSpec p tgt anc flag htgt hanc hd ht ha α‖ ≤
      (2:ℝ)^q * (2:ℝ)^(-(p:ℝ)) := by
  obtain ⟨Z,hZ,hrel,hL⟩ := hw
  have he : ∀ m hm, finiteLevels p tgt anc flag htgt hanc hd ht ha w m hm =
      (weightedSteps unconditionalFiniteSynthSpec p tgt anc flag htgt hanc hd ht ha w α m hm).flatMap Prod.fst := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [finiteLevels, weightedSteps, weightedLevel, List.flatMap_append, List.flatMap_map, ih]
  dsimp only [finitePrep]
  rw [he]
  exact ⟨weightedPrep_length_le unconditionalFiniteSynthSpec p hp tgt anc flag htgt hanc hd ht ha w α,
    prepWork_le p hp w L hL, (eval_weightedPrep unconditionalFiniteSynthSpec p hp tgt anc flag htgt
      hanc hd ht ha w α hZ hrel).2⟩
end


/-- A gate substitution measured on the whole register, including dirty inputs. -/
def Replaces {N : ℕ} (v w : List (CliffordTGate N)) (δ : ℝ) : Prop :=
  ∃ φ : ℝ, ‖Complex.exp (Complex.I * (φ:ℂ)) • evalCliffordTWord v - evalCliffordTWord w‖ ≤ δ

namespace Replaces
variable {N : ℕ} {v w v' w' : List (CliffordTGate N)} {δ η : ℝ}

theorem refl (w : List (CliffordTGate N)) : Replaces w w 0 :=
  ⟨0, by simp⟩

theorem approx {U : Matrix (QubitVec N) (QubitVec N) ℂ}
    (hv : ∃ φ : ℝ, ‖Complex.exp (Complex.I * (φ:ℂ)) • evalCliffordTWord v - U‖ ≤ δ)
    (hw : ∃ ψ : ℝ, ‖Complex.exp (Complex.I * (ψ:ℂ)) • evalCliffordTWord w - U‖ ≤ δ) :
    Replaces v w (2 * δ) := by
  obtain ⟨φ,hφ⟩ := hv
  obtain ⟨ψ,hψ⟩ := hw
  refine ⟨φ-ψ, ?_⟩
  have htri := norm_sub_le_norm_sub_add_norm_sub
    (Complex.exp (Complex.I * (φ:ℂ)) • evalCliffordTWord v) U
    (Complex.exp (Complex.I * (ψ:ℂ)) • evalCliffordTWord w)
  rw [norm_sub_rev U] at htri
  have hs : ‖Complex.exp (Complex.I * (ψ:ℂ))‖ = 1 := by simp [Complex.norm_exp]
  rw [← one_mul (‖_‖ : ℝ), ← hs, ← norm_smul, smul_sub, smul_smul, ← Complex.exp_add,
    show Complex.I * (ψ:ℂ) + Complex.I * ((φ-ψ : ℝ):ℂ) = Complex.I * (φ:ℂ) by push_cast; ring]
  linarith only [htri,hφ,hψ]

theorem append (h : Replaces v w δ) (h' : Replaces v' w' η) :
    Replaces (v ++ v') (w ++ w') (δ+η) := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨ψ, hψ⟩ := h'
  refine ⟨φ+ψ, ?_⟩
  rw [evalCliffordTWord_append w w']
  exact (phase_word_mul_sub_le _ _ _ _ (evalCliffordTWord_mem_unitary w')).trans
    (add_le_add hφ hψ)

theorem adj (h : Replaces v w δ) :
    Replaces (adjointCliffordTWord v) (adjointCliffordTWord w) δ := by
  obtain ⟨φ,hφ⟩ := h
  exact ⟨-φ, by rw [evalCliffordTWord_adjoint w, phase_word_adjoint_sub_le]; exact hφ⟩

theorem embed {D : ℕ} (f : Fin N ↪ Fin D) (h : Replaces v w δ) :
    Replaces (embedCliffordTWord f v) (embedCliffordTWord f w) δ := by
  obtain ⟨φ,hφ⟩ := h
  refine ⟨φ, ?_⟩
  rw [evalCliffordTWord_embed, evalCliffordTWord_embed, liftSubsetMat_smul, liftSubsetMat_sub]
  exact (liftSubsetMat_l2_opNorm_le _ _).trans hφ

theorem flatMap {ι : Type} {f g : ι → List (CliffordTGate N)}
    (L : List ι) (h : ∀ i, Replaces (f i) (g i) δ) :
    Replaces (L.flatMap f) (L.flatMap g) (L.length * δ) := by
  induction L with
  | nil => simpa using refl ([] : List (CliffordTGate N))
  | cons i L ih =>
    rw [List.flatMap_cons, List.flatMap_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul, add_comm]
    exact (h i).append ih

theorem repeatWord (h : Replaces v w δ) (r : ℕ) :
    Replaces (List.replicate r v).flatten (List.replicate r w).flatten (r * δ) := by
  induction r with
  | zero => simpa using refl ([] : List (CliffordTGate N))
  | succ r ih =>
    rw [List.replicate_succ, List.replicate_succ, List.flatten_cons, List.flatten_cons,
      Nat.cast_succ, add_mul, one_mul, add_comm]
    exact h.append ih
end Replaces


def finiteTaylor (p m a d num den : ℕ) : List (CliffordTGate (h7CoreTotal m a d)) :=
  finitePrep p
    (h7CoreLenEmb m a d) (h7PrepAncEmb m a d) (h7PrepFlag m a d)
    (h7CoreLenEmb m a d).injective (h7PrepAncEmb m a d).injective
    (offsetEmb_disj _ _ (Or.inl (by unfold h6Total; omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by unfold h6Total; omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (taylorPrepWeight m num den)

lemma finiteTaylor_replaces (p m a d num den : ℕ) (hp : 1 ≤ p) {x : ℝ} (hden : 0 < den)
    (hx : |x| = (num:ℝ) / den) (hle : |x| ≤ 1/2) :
    Replaces (finiteTaylor p m a d num den) (h7PrepWord unconditionalFiniteSynthSpec p m a d x)
      (2 * ((2:ℝ)^h7QLen m * (2:ℝ)^(-(p:ℝ)))) := by
  have h := finitePrep_spec p
    (h7CoreLenEmb m a d) (h7PrepAncEmb m a d) (h7PrepFlag m a d)
    (h7CoreLenEmb m a d).injective (h7PrepAncEmb m a d).injective
    (offsetEmb_disj _ _ (Or.inl (by unfold h6Total; omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by unfold h6Total; omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (taylorPrepWeight m num den) hp (taylorAmpVec x m) _ (taylorPrepWeight_spec m num den hden hx hle)
  have ho := evalCliffordTWord_binaryTreePrep unconditionalFiniteSynthSpec p hp
    (h7CoreLenEmb m a d) (h7PrepAncEmb m a d) (h7PrepFlag m a d)
    (h7CoreLenEmb m a d).injective (h7PrepAncEmb m a d).injective
    (offsetEmb_disj _ _ (Or.inl (by unfold h6Total; omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by unfold h6Total; omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (taylorAmpVec x m) (taylorAmpVec_nonneg x m) (taylorAmpVec_sq_sum hle m)
  exact Replaces.approx h.2.2 ho.2.1

/-- The sampler's step size is negative. The multiplexed sign gate is therefore T². -/
def negativeSignal {m a d : ℕ} (w : List (CliffordTGate (h6Total (h7QLen m) m a d))) :
    List (CliffordTGate (h7CoreTotal m a d)) :=
  embedCliffordTWord (h7CoreH6Emb m a d)
    (compiledCtrlReusableProdWord fun _ : Fin m =>
      [.T (h6En (h7QLen m) m a d), .T (h6En (h7QLen m) m a d)] ++ w)

def finiteSim {m a d : ℕ} (p num J r : ℕ)
    (w : List (CliffordTGate (h6Total (h7QLen m) m a d))) : List (CliffordTGate (h7Total m a d)) :=
  let P := finiteTaylor p m a d num (J*r)
  let V := embedCliffordTWord (h7CoreEmb m a d)
    (adjointCliffordTWord P ++ negativeSignal w ++ h7JunkWord m a d ++ P)
  let R := h7ReflectWord m a d
  (List.replicate r (V ++ R ++ adjointCliffordTWord V ++ R ++ V)).flatten

lemma finiteSim_replaces {m a d : ℕ} (p num J r : ℕ)
    (hp : 1 ≤ p) (hnum : 0 < num) (hJ : 0 < J) (hr : 0 < r)
    (hle : |(-(num:ℝ) / J) / r| ≤ 1/2)
    (w : List (CliffordTGate (h6Total (h7QLen m) m a d))) :
    Replaces (finiteSim p num J r w)
      (compiledCleanSimWord unconditionalFiniteSynthSpec p (-(num:ℝ) / J) r w)
      (r * (12 * ((2:ℝ)^h7QLen m * (2:ℝ)^(-(p:ℝ))))) := by
  let x := (-(num:ℝ) / J) / r
  have hx : x < 0 := by unfold x; rw [neg_div, neg_div]; exact neg_neg_of_pos (by positivity)
  have hx' : |x| = (num:ℝ) / ((J*r:ℕ):ℝ) := by
    rw [abs_of_neg hx]
    unfold x
    rw [neg_div, neg_div, neg_neg, div_div, Nat.cast_mul]
  have hs : negativeSignal w = h7H6Word x w := by
    simp only [negativeSignal, h7H6Word, sgnPhaseWord, ite_eq_right hx.not_ge]
  have hP := finiteTaylor_replaces p m a d num (J*r) hp (by positivity) hx' hle
  have hN : Replaces (negativeSignal w) (h7H6Word x w) 0 := by rw [hs]; exact .refl _
  have hV := (((hP.adj.append hN).append (.refl (h7JunkWord m a d))).append hP).embed (h7CoreEmb m a d)
  have hR := Replaces.refl (h7ReflectWord m a d)
  have hW := ((((hV.append hR).append hV.adj).append hR).append hV).repeatWord r
  convert hW using 1 <;> first | rfl | ring


def finiteIndexedSampler {M J q_b m_tay q_D a n S : ℕ}
    (p_g q_M : ℕ) (hqM : M ≤ 2 ^ q_M) (m_win c_win r_g : ℕ)
    (C : Fin M → LocalGateCircuitDesc a n S) :
    List (CliffordTGate (h1IdxTotal q_M J q_b m_tay q_D a n)) :=
  embedCliffordTWord (h1IdxJRegEmb q_M J q_b m_tay q_D a n) (finiteInv p_g q_D) ++
  (List.finRange J).reverse.flatMap (fun g =>
    finiteSim p_g (2 ^ q_D) J r_g
      (idxCommonClockGroupEncWord unconditionalFiniteSynthSpec p_g q_M hqM
        (h6En (h7QLen m_tay) m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n))
        (h6ShDataEmb (h7QLen m_tay) m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n))
        (offsetEmb_ne_wire _ _ (Or.inr (by unfold idxLocalTotal; omega))) g C)) ++
  finitePrep p_g
    (h1IdxJRegEmb q_M J q_b m_tay q_D a n)
    (h1IdxPrepAncEmb q_M J q_b m_tay q_D a n)
    (h1IdxPrepFlag q_M J q_b m_tay q_D a n)
    (h1IdxJRegEmb q_M J q_b m_tay q_D a n).injective
    (h1IdxPrepAncEmb q_M J q_b m_tay q_D a n).injective
    (h1IdxJReg_disj_prepAnc q_M J q_b m_tay q_D a n)
    (h1IdxPrepFlag_ne_jReg q_M J q_b m_tay q_D a n)
    (h1IdxPrepFlag_ne_prepAnc q_M J q_b m_tay q_D a n)
    (fejerPrepWeight m_win c_win q_D)

theorem finiteIndexedSampler_replaces {M J q_b m_tay q_D a n S : ℕ}
    (p_g q_M : ℕ) (hqM : M ≤ 2 ^ q_M) (m_win c_win r_g : ℕ)
    (C : Fin M → LocalGateCircuitDesc a n S) 
    (hp : 1 ≤ p_g) (hJ : 0 < J) (hr : 0 < r_g)
    (hm : 0 < m_win) (hc : 0 < c_win) (hD : c_win*m_win ≤ 2^q_D)
    (hle : |(-((2^q_D:ℕ):ℝ) / J) / r_g| ≤ 1/2) :
    Replaces (finiteIndexedSampler (J:=J) (q_b:=q_b) (m_tay:=m_tay) (q_D:=q_D)
      p_g q_M hqM m_win c_win r_g C)
      (compiledIndexedPhaseSamplerWord (J:=J) (q_b:=q_b) (m_tay:=m_tay) (q_D:=q_D)
        unconditionalFiniteSynthSpec p_g q_M hqM m_win c_win r_g C)
      (2 * (((q_D^2:ℕ):ℝ) * (2:ℝ)^(-(p_g:ℝ))) +
        J * (r_g * (12 * ((2:ℝ)^h7QLen m_tay * (2:ℝ)^(-(p_g:ℝ))))) +
        2 * ((2:ℝ)^q_D * (2:ℝ)^(-(p_g:ℝ)))) := by
  have hQ := Replaces.approx (finiteInv_spec p_g q_D hp).2.2
    (evalCliffordTWord_compiledInvQFT unconditionalFiniteSynthSpec p_g hp q_D).2
  have hF := finitePrep_spec p_g
    (h1IdxJRegEmb q_M J q_b m_tay q_D a n)
    (h1IdxPrepAncEmb q_M J q_b m_tay q_D a n)
    (h1IdxPrepFlag q_M J q_b m_tay q_D a n)
    (h1IdxJRegEmb q_M J q_b m_tay q_D a n).injective
    (h1IdxPrepAncEmb q_M J q_b m_tay q_D a n).injective
    (h1IdxJReg_disj_prepAnc q_M J q_b m_tay q_D a n)
    (h1IdxPrepFlag_ne_jReg q_M J q_b m_tay q_D a n)
    (h1IdxPrepFlag_ne_prepAnc q_M J q_b m_tay q_D a n)

    (fejerPrepWeight m_win c_win q_D) hp (fejerWindowAmpVec m_win c_win q_D) _
    (fejerPrepWeight_spec hm hc hD)
  have hO := evalCliffordTWord_binaryTreePrep unconditionalFiniteSynthSpec p_g hp
    (h1IdxJRegEmb q_M J q_b m_tay q_D a n)
    (h1IdxPrepAncEmb q_M J q_b m_tay q_D a n)
    (h1IdxPrepFlag q_M J q_b m_tay q_D a n)
    (h1IdxJRegEmb q_M J q_b m_tay q_D a n).injective
    (h1IdxPrepAncEmb q_M J q_b m_tay q_D a n).injective
    (h1IdxJReg_disj_prepAnc q_M J q_b m_tay q_D a n)
    (h1IdxPrepFlag_ne_jReg q_M J q_b m_tay q_D a n)
    (h1IdxPrepFlag_ne_prepAnc q_M J q_b m_tay q_D a n)

    (fejerWindowAmpVec m_win c_win q_D) (fejerWindowAmpVec_nonneg _ _ _)
    (fejerWindowAmpVec_sq_sum hm hc hD)
  unfold finiteIndexedSampler compiledIndexedPhaseSamplerWord
  refine Replaces.append (Replaces.append (hQ.embed _) ?_) (Replaces.approx hF.2.2 hO.2.1)
  conv_rhs => rw [show J = (List.finRange J).reverse.length by simp]
  apply Replaces.flatMap
  intro g
  exact finiteSim_replaces p_g (2^q_D) J r_g hp (by positivity) hJ hr hle _

theorem Replaces.tv {N : ℕ} {v w : List (CliffordTGate N)} {δ : ℝ}
    (h : Replaces v w δ) {Y : Type} [Fintype Y] (M : POVM Y (QubitVec N)) (ρ : MState (QubitVec N)) :
    tvDist ((directUnitaryPOVM (evalCliffordTWord v) (evalCliffordTWord_mem_unitary _) M).measure ρ)
      ((directUnitaryPOVM (evalCliffordTWord w) (evalCliffordTWord_mem_unitary _) M).measure ρ) ≤ δ := by
  obtain ⟨φ,hφ⟩ := h
  exact (directUnitaryPOVM_tvDist_le_opNorm_phase _ _ (evalCliffordTWord_mem_unitary v)
    (evalCliffordTWord_mem_unitary w) M φ ρ).trans hφ

/-- A cache of the local controlled words, Taylor rotations, Fejér rotations,
and QFT phases. The local gates get both controls before synthesis.
This budget covers the calls starting at the supplied gate entries and the
integer subtree masses. It excludes forming masses and the final wiring. -/
def samplerWork {M a n S : ℕ} (p J r m q m_win c_win : ℕ)
    (C : Fin M → LocalGateCircuitDesc a n S) : ℕ :=
  skSramOverhead * ctrlSelectCircuitSteps unconditionalFiniteSynthSpec p C +
    prepWork p (taylorPrepWeight m (2^q) (J*r)) +
    prepWork p (fejerPrepWeight m_win c_win q) + invWork p q

theorem samplerWork_le {M a n S : ℕ} (p J r m q m_win c_win : ℕ)
    (C : Fin M → LocalGateCircuitDesc a n S)
    (hp : 1 ≤ p) (hJ : 0 < J) (hr : 0 < r) (hm : 0 < m_win) (hc : 0 < c_win)
    (hD : c_win*m_win ≤ 2^q) (hle : |(-((2^q:ℕ):ℝ) / J) / r| ≤ 1/2) :
    samplerWork p J r m q m_win c_win C ≤
      M*S * max (structuralSKBitOps 3 p) (structuralSKBitOps 4 p) +
      prepWorkCap p (h7QLen m) (1 + m * (Nat.clog 2 (J*r) + Nat.clog 2 m)) +
      prepWorkCap p q (q + 2*c_win*q) +
      q^2 * (128 * (100*q + 300) * (finiteEntryBits 2 p + 26)^2 + structuralSKBitOps 2 p) := by
  have hx : |(-((2^q:ℕ):ℝ) / J) / r| = ((2^q:ℕ):ℝ) / ((J*r:ℕ):ℝ) := by
    rw [neg_div, neg_div, abs_neg, abs_of_pos (by positivity), div_div, Nat.cast_mul]
  obtain ⟨_, _, _, hT⟩ := taylorPrepWeight_spec m (2^q) (J*r) (by positivity) hx hle
  obtain ⟨_, _, _, hF⟩ := fejerPrepWeight_spec hm hc hD
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ?_ (prepWork_le p hp _ _ hT))
    (prepWork_le p hp _ _ hF)) (invWork_le p hp q)

  let fsk := unconditionalFiniteSynthSpec
  have h1 : ctrlSelectCircuitSteps fsk p C ≤ M * S * ctrl2LocalBitOps fsk p := by
      dsimp only [ctrlSelectCircuitSteps]
      have hs : ∀ L : List (Fin M),
          (L.map fun i => compiledCtrl2CircuitSteps fsk p (C i)).sum ≤ L.length * (S * ctrl2LocalBitOps fsk p) := by
        intro L; induction L with
        | nil => simp
        | cons i rest ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons]
            have hc := (evalCliffordTWord_compiledCtrl2Circuit (d_full := a + n + 1) (N := a + n + 2)
              fsk p hp ⟨0, by omega⟩ (offsetEmb (a + n + 2) 1 (a + n + 1) (by omega))
              (offsetEmb_ne_wire _ _ (Or.inl (by omega)))
              ⟨0, by omega⟩ (offsetEmb (a + n + 1) 1 (a + n) (by omega))
              (offsetEmb_ne_wire _ _ (Or.inl (by omega))) (C i)).2.1
            calc _ ≤ S * ctrl2LocalBitOps fsk p + rest.length * (S * ctrl2LocalBitOps fsk p) := Nat.add_le_add hc ih
              _ = (rest.length + 1) * (S * ctrl2LocalBitOps fsk p) := by ring
      simpa [List.length_finRange, Nat.mul_assoc] using hs (List.finRange M)
  refine (Nat.mul_le_mul_left skSramOverhead h1).trans_eq ?_
  change skSramOverhead * (M*S*max (finiteBitOps 3 p) (finiteBitOps 4 p)) = _
  unfold structuralSKBitOps
  rw [Nat.mul_max_mul_left skSramOverhead]
  ring

lemma finiteSim_length_le {m a d : ℕ} (p_g : ℕ) (hp_g : 1 ≤ p_g)
    (num J : ℕ) (r : ℕ) (w_ctrl : List (CliffordTGate (h6Total (h7QLen m) m a d))) (G_ctrl : ℕ)
    (hG : w_ctrl.length ≤ G_ctrl) :
    (finiteSim p_g num J r w_ctrl).length ≤
      r * (3 * (m * (G_ctrl + 120 * h7QLen m + 108 * a + 31 * counterBits m + 28) +
        2 * (2 ^ h7QLen m * (finiteGateCount 2 p_g + 108 * h7QLen m + 12)) +
        54 * h7QLen m + 8) + 2 * (108 * h7CoreAncCount m a + 16)) := by

  let P := finiteTaylor p_g m a d num (J*r)
  have hP : P.length ≤ 2 ^ h7QLen m * (finiteGateCount 2 p_g + 108 * h7QLen m + 12) := by
    exact finitePrep_length_le p_g
      (h7CoreLenEmb m a d) (h7PrepAncEmb m a d) (h7PrepFlag m a d)
      (h7CoreLenEmb m a d).injective (h7PrepAncEmb m a d).injective
      (offsetEmb_disj _ _ (Or.inl (by unfold h6Total; omega)))
      (offsetEmb_ne_wire _ _ (Or.inr (by unfold h6Total; omega)))
      (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
      (taylorPrepWeight m num (J*r)) hp_g
  have hjunk : (h7JunkWord m a d).length ≤ 54 * h7QLen m + 8 := by
    rw [h7JunkWord]; exact (mcxPatternWord_length_le _ _ _ _ _ _ _ _).trans (by omega)
  have hh6 : (negativeSignal w_ctrl).length ≤
      m * ((G_ctrl + 2) + 120 * h7QLen m + 108 * a + 31 * counterBits m + 26) := by
    rw [negativeSignal, embedCliffordTWord_length]
    exact compiledCtrlReusableProdWord_length_le _ (G_ctrl + 2) fun _ => by
      simp only [List.length_append, List.length_cons, List.length_nil]; omega
  have hmul : m * ((G_ctrl + 2) + 120 * h7QLen m + 108 * a + 31 * counterBits m + 26) =
      m * (G_ctrl + 120 * h7QLen m + 108 * a + 31 * counterBits m + 28) := by ring

  have hR := h7ReflectWord_length_le m a d
  have hflat : ∀ (k : ℕ) (L : List (CliffordTGate (h7Total m a d))),
      (List.replicate k L).flatten.length = k * L.length := by
    intro k L; induction k with
    | zero => simp
    | succ k ih => simp [List.replicate_succ, ih]; ring

  unfold finiteSim
  rw [hflat]
  apply Nat.mul_le_mul_left
  simp only [List.length_append, embedCliffordTWord_length, adjointCliffordTWord_length]
  unfold P at hP
  omega

theorem finiteIndexedSampler_length_le {M J q_b m_tay q_D a n S : ℕ}
    (p_g q_M : ℕ) (hqM : M ≤ 2 ^ q_M) (m_win c_win r_g : ℕ)
    (C : Fin M → LocalGateCircuitDesc a n S) 
    (hp_g1 : 1 ≤ p_g) (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO_zb : ∀ i, zeroBlock (evalLocalCircuit (C i)) = (O i).mat) :
  let fsk := unconditionalFiniteSynthSpec
  let G_cc : ℕ := M * (S * ctrl2LocalGateCount fsk p_g + 108 * q_M + 12) +
    34 * (2 ^ q_b - 1) * n + 98 * q_D + 2 * q_b + 29

  let D := 2^q_D
  let w_idx := finiteIndexedSampler (J:=J) (q_b:=q_b) (m_tay:=m_tay) (q_D:=q_D)
    p_g q_M hqM m_win c_win r_g C
  w_idx.length ≤
      (q_D ^ 2 * fsk.gateCount 2 p_g + 3 * q_D) +
      J * (r_g * (3 * (m_tay * (G_cc + 120 * h7QLen m_tay + 108 * idxAncWidth q_M q_b q_D a +
          31 * counterBits m_tay + 28) +
        2 * (2 ^ h7QLen m_tay * (fsk.gateCount 2 p_g + 108 * h7QLen m_tay + 12)) +
        54 * h7QLen m_tay + 8) + 2 * (108 * h7CoreAncCount m_tay (idxAncWidth q_M q_b q_D a) + 16))) +
      D * (fsk.gateCount 2 p_g + 108 * q_D + 12) := by

  intro fsk G_cc D w_idx
  let w_sim : Fin J → List (CliffordTGate (h1IdxTotal q_M J q_b m_tay q_D a n)) := fun g =>
    finiteSim p_g (2^q_D) J r_g
      (idxCommonClockGroupEncWord fsk p_g q_M hqM
        (h6En (h7QLen m_tay) m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n))
        (h6ShDataEmb (h7QLen m_tay) m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n))
        (offsetEmb_ne_wire _ _ (Or.inr (by unfold idxLocalTotal; omega))) g C)
  have hsim_len : ∀ g : Fin J,
      (w_sim g).length ≤ r_g * (3 * (m_tay * (G_cc + 120 * h7QLen m_tay + 108 * idxAncWidth q_M q_b q_D a +
          31 * counterBits m_tay + 28) +
        2 * (2 ^ h7QLen m_tay * (fsk.gateCount 2 p_g + 108 * h7QLen m_tay + 12)) +
        54 * h7QLen m_tay + 8) + 2 * (108 * h7CoreAncCount m_tay (idxAncWidth q_M q_b q_D a) + 16)) := fun g => by
    have hcc := evalCliffordTWord_idxCommonClockGroupEnc (J := J) (q_b := q_b) (q_D := q_D)
      fsk p_g hp_g1 q_M hqM
      (h6En (h7QLen m_tay) m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n))
      (h6ShDataEmb (h7QLen m_tay) m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n))
      (offsetEmb_ne_wire _ _ (Or.inr (by unfold idxLocalTotal; omega))) g C O hO_zb

    exact finiteSim_length_le p_g hp_g1 _ _ _ _ G_cc hcc.1
  have hqft_len : (finiteInv p_g q_D).length ≤ q_D^2*fsk.gateCount 2 p_g + 3*q_D :=
    (finiteInv_spec p_g q_D hp_g1).1
  have hprep_len := finitePrep_length_le p_g
      (h1IdxJRegEmb q_M J q_b m_tay q_D a n) (h1IdxPrepAncEmb q_M J q_b m_tay q_D a n)
      (h1IdxPrepFlag q_M J q_b m_tay q_D a n)
      (h1IdxJRegEmb q_M J q_b m_tay q_D a n).injective
      (h1IdxPrepAncEmb q_M J q_b m_tay q_D a n).injective
      (h1IdxJReg_disj_prepAnc q_M J q_b m_tay q_D a n)
      (h1IdxPrepFlag_ne_jReg q_M J q_b m_tay q_D a n)
      (h1IdxPrepFlag_ne_prepAnc q_M J q_b m_tay q_D a n)
      (fejerPrepWeight m_win c_win q_D) hp_g1
  have hfl : ∀ L : List (Fin J),
        (L.flatMap w_sim).length ≤
          L.length * (r_g * (3 * (m_tay * (G_cc + 120 * h7QLen m_tay + 108 * idxAncWidth q_M q_b q_D a +
              31 * counterBits m_tay + 28) +
            2 * (2 ^ h7QLen m_tay * (fsk.gateCount 2 p_g + 108 * h7QLen m_tay + 12)) +
            54 * h7QLen m_tay + 8) + 2 * (108 * h7CoreAncCount m_tay (idxAncWidth q_M q_b q_D a) + 16))) := by
      intro L; induction L with
      | nil => simp
      | cons g rest ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_cons]
          have h1 := hsim_len g
          calc (w_sim g).length + (rest.flatMap w_sim).length
              ≤ _ + _ := Nat.add_le_add h1 ih
            _ = _ := by ring
  have hgroups_len := hfl (List.finRange J).reverse
  rw [List.length_reverse, List.length_finRange] at hgroups_len
  simp only [w_idx, finiteIndexedSampler, List.length_append, embedCliffordTWord_length]
  change (finiteInv p_g q_D).length + ((List.finRange J).reverse.flatMap w_sim).length + _ ≤
      (q_D ^ 2 * fsk.gateCount 2 p_g + 3 * q_D) + _ + 2 ^ q_D * (fsk.gateCount 2 p_g + 108 * q_D + 12)
  unfold fsk at *
  change _ + _ + _ ≤ _ + _ + 2^q_D*(finiteGateCount 2 p_g + 108*q_D + 12)
  omega


/-! ### Subtree sums on SRAM
The same code reads either table produced by StructuralPrepSRAM. The schedule
depends on the prefix and register dimensions only. Every load and addition
is charged, and the total includes all nodes rather than one selected path.
-/
open WUP.PauliTomography

def loadSum : List ℕ → NatExpr
  | [] => .const 0
  | j::t => .add (.load j) (loadSum t)

lemma loadSum_spec (mem : ℕ → ℕ) (t : List ℕ) (M : ℕ) (h : ∀ i ∈ t, i < M) :
    (loadSum t).eval mem = (t.map mem).sum ∧
    (loadSum t).peak mem ≤ (t.map mem).sum ∧
    (loadSum t).span ≤ M ∧ (loadSum t).size = 2*t.length+1 := by
  induction t with
  | nil => simp [loadSum, NatExpr.eval, NatExpr.peak, NatExpr.span, NatExpr.size]
  | cons j t ih =>
    obtain ⟨he,hp,hs,hz⟩ := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
    have hj := h j List.mem_cons_self
    simp only [loadSum, NatExpr.eval, NatExpr.peak, NatExpr.span, NatExpr.size, he, hz,
      List.map_cons, List.sum_cons, List.length_cons]
    simp only [max_le_iff]
    repeat' apply And.intro
    all_goals first | trivial | omega

def prefixAddresses {q : ℕ} (base k : ℕ) (hk : k ≤ q) (p : QubitVec k) : List ℕ :=
  ((List.finRange (2^q)).filter (fun j =>
    let x := (qubitVecEquivFin q).symm j
    decide (∀ i : Fin k, x ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ = p i))).map
      fun j => base + qubitVecToNat ((qubitVecEquivFin q).symm j)

lemma prefixAddresses_sum {q : ℕ} (base k : ℕ) (hk : k ≤ q) (p : QubitVec k)
    (mem : ℕ → ℕ) (w : QubitVec q → ℕ) (h : ∀ v, mem (base + qubitVecToNat v) = w v) :
    ((prefixAddresses base k hk p).map mem).sum = prefixMass w k hk p := by
  have hsum : ∀ {n : ℕ} (f : Fin n → ℕ), ((List.finRange n).map f).sum = ∑ i, f i := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro f
      rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map, Fin.sum_univ_succ]
      exact congrArg (f 0 + ·) (ih _)
  have hfilter {ι : Type} (f : ι → ℕ) (P : ι → Bool) (t : List ι) :
      ((t.filter P).map f).sum = (t.map fun i => if P i then f i else 0).sum := by
    induction t with
    | nil => rfl
    | cons i t ih =>
      cases hi : P i <;> simp [hi, ih]
  unfold prefixAddresses prefixMass
  rw [List.map_map, hfilter, hsum, ← Equiv.sum_comp (qubitVecEquivFin q).symm]
  simp only [Function.comp_def, h, decide_eq_true_eq]


def massProg {q : ℕ} (R M W base dst k : ℕ) (hk : k ≤ q) (p : QubitVec k) :=
  (loadSum (prefixAddresses base k hk p)).store R M W dst

theorem massProg_spec {q R M W : ℕ} (base dst k : ℕ) (hk : k ≤ q) (p : QubitVec k)
    (w : QubitVec q → ℕ) (hL : Nat.log 2 (∑ x, w x) < W)
    (hmem : base + 2^q ≤ M) (hd : dst < M) (hM : M < 2^W) (hR : 2*2^q+1 ≤ R)
    (cs : ℕ → Bool) (st : SRamState (R+1) M W)
    (h : ∀ v, (st.readMemNat (base + qubitVecToNat v)).val = w v) :
    let prog := massProg R M W base dst k hk p
    let out := sramFinalState prog cs st
    sramMaxCoins prog = 0 ∧
    sramWorstBitOps prog ≤ (2*2^q+2)*NatExpr.unitCost M W ∧
    ∀ j, j < M → (out.readMemNat j).val =
      if j = dst then prefixMass w k hk p else (st.readMemNat j).val := by
  let t := prefixAddresses base k hk p
  let mem := fun i => (st.readMemNat i).val
  have ht : ∀ i ∈ t, i < M := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (qubitVecToNat_lt _) _) hmem
  have hlen : t.length ≤ 2^q := by
    unfold t prefixAddresses
    rw [List.length_map]
    exact List.length_filter_le _ _ |>.trans List.length_finRange.le
  obtain ⟨he,hp,hs,hz⟩ := loadSum_spec mem t M ht
  have hv : (t.map mem).sum = prefixMass w k hk p := prefixAddresses_sum _ _ _ _ mem w h
  have hpeak : (loadSum t).peak mem < 2^W := by
    refine hp.trans_lt ?_
    rw [hv]
    have h1 : prefixMass w k hk p ≤ ∑ x, w x := Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
    exact h1.trans_lt ((Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).trans_le
      (Nat.pow_le_pow_right (by decide) hL))
  obtain ⟨hc,hb⟩ := (loadSum t).store_cost R M W dst
  refine ⟨hc,hb.trans (Nat.mul_le_mul_right _ (by omega)), ?_⟩
  intro j hj
  exact ((loadSum t).store_spec mem cs st (fun _ _ => rfl) dst (by omega) hs hd hpeak hM j hj).trans
    (by rw [he,hv])


def massWork (R M W base dst q : ℕ) :=
  ∑ k : Fin q, ∑ j : Fin (2^k.val),
    let p := natToQubitVec k.val j.val
    sramWorstBitOps (massProg R M W base dst (k.val+1) k.isLt (Fin.snoc p (0:Qubit))) +
    sramWorstBitOps (massProg R M W base (dst+1) (k.val+1) k.isLt (Fin.snoc p (1:Qubit)))

theorem massWork_le (R M W base dst q : ℕ) :
    massWork R M W base dst q ≤ 2^q * (2 * ((2*2^q+2)*NatExpr.unitCost M W)) := by
  let U := (2*2^q+2)*NatExpr.unitCost M W
  have hcost (k : ℕ) (hk : k ≤ q) (p : QubitVec k) (d : ℕ) :
      sramWorstBitOps (massProg R M W base d k hk p) ≤ U := by
    let t := prefixAddresses base k hk p
    have hlen : t.length ≤ 2^q := by
      unfold t prefixAddresses
      rw [List.length_map]
      exact List.length_filter_le _ _ |>.trans List.length_finRange.le
    have ht : ∀ i ∈ t, i < base + 2^q := by
      intro i hi
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
      exact Nat.add_lt_add_left (qubitVecToNat_lt _) _
    have hz := (loadSum_spec (fun _ => 0) t _ ht).2.2.2
    exact ((loadSum t).store_cost R M W d).2.trans (Nat.mul_le_mul_right _ (by omega))
  have hsum_pow : ∑ k : Fin q, 2 ^ k.val ≤ 2 ^ q := by
    clear hcost U
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      have h2 : 2 ^ (q + 1) = 2 ^ q + 2 ^ q := by ring
      omega
  calc
    _ ≤ ∑ k : Fin q, ∑ _ : Fin (2^k.val), 2*U := by
      refine Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => ?_
      rw [two_mul]
      exact Nat.add_le_add (hcost _ _ _ _) (hcost _ _ _ _)
    _ = (∑ k : Fin q, 2 ^ k.val) * (2*U) := by simp [Finset.sum_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ hsum_pow


/-- Cache preparation at one fixed sampler size, including both table builds,
all prefix sums, all entry-generator calls, and all SK calls. The full
Clifford+T word length is bounded by finiteIndexedSampler_length_le. -/
def cacheCost {M a n S : ℕ} (R B W p J r m q u c : ℕ)
    (C : Fin M → LocalGateCircuitDesc a n S) :=
  sramWorstBitOps ((taylorWeightTable m).compile R B W) +
  sramWorstBitOps ((fejerWeightTable u c (2^q)).compile R B W) +
  massWork R B W 2 (2+2^h7QLen m) (h7QLen m) +
  massWork R B W 0 (2^q) q + samplerWork p J r m q u c C

theorem cacheCost_le {M a n S : ℕ} (R B W p J r m q u c : ℕ)
    (C : Fin M → LocalGateCircuitDesc a n S)
    (hp : 1 ≤ p) (hJ : 0 < J) (hr : 0 < r) (hm : 0 < u) (hc : 0 < c)
    (hD : c*u ≤ 2^q) (hle : |(-((2^q:ℕ):ℝ) / J) / r| ≤ 1/2)
    {b : ℕ} (hb : 0 < b) (hb₁ : m+2 < 2^b) (hb₂ : 2^q < 2^b) (hb₃ : J*r < 2^b)
    (hR : taylorPrepRegs m ≤ R) (hR' : 3 ≤ R)
    (hB : 2 + 2^h7QLen m ≤ B) (hB' : 2*2^q+1 ≤ B)
    (hW : b*taylorPrepRegs m ≤ W) (hW' : 2*c*q < W) :
    cacheCost R B W p J r m q u c C ≤
      2^h7QLen m * ((R+1)*NatExpr.unitCost B W) +
      (2^q + c*(2*2^q+1) + 2^q) * ((R+1)*NatExpr.unitCost B W) +
      2^h7QLen m * (2 * ((2*2^h7QLen m+2)*NatExpr.unitCost B W)) +
      2^q * (2 * ((2*2^q+2)*NatExpr.unitCost B W)) +
      (M*S * max (structuralSKBitOps 3 p) (structuralSKBitOps 4 p) +
      prepWorkCap p (h7QLen m) (1 + m * (Nat.clog 2 (J*r) + Nat.clog 2 m)) +
      prepWorkCap p q (q + 2*c*q) +
      q^2 * (128 * (100*q + 300) * (finiteEntryBits 2 p + 26)^2 + structuralSKBitOps 2 p)) := by
  obtain ⟨_,hT,_⟩ := taylorWeightTable_runs m (fun i => if i = 0 then 2^q else J*r)
    hR hB hb hb₁ (by simpa using hb₂) (by simpa using hb₃) hW
  obtain ⟨_,hF,_⟩ := fejerWeightTable_runs u c q (fun _ => 0) hR' hB' hW'
  have hf := hF.compile_cost.2
  rw [fejerWeightTable_cells] at hf
  exact Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hT.compile_cost.2 hf) (massWork_le _ _ _ _ _ _))
      (massWork_le _ _ _ _ _ _))
    (samplerWork_le _ _ _ _ _ _ _ C hp hJ hr hm hc hD hle)

end WUP.GeneralTomography.SynthesisWork
