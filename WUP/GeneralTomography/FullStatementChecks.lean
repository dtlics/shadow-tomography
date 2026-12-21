import WUP.GeneralTomography.StructuralMain2

/-! # Varying ancillary registers for Theorem 2 and H.8 -/
noncomputable section
namespace WUP.GeneralTomography
open WUP.Foundations WUP.BlockEncoding
open scoped Matrix.Norms.L2Operator

-- Composition of wire embeddings, as in StructuralFreshH5Core.
private lemma pad_ite_pos {α : Type} {p : Prop} [Decidable p] (h : p) (a b : α) :
    (if p then a else b) = a := by
  split_ifs; rfl

private lemma pad_ite_neg {α : Type} {p : Prop} [Decidable p] (h : ¬p) (a b : α) :
    (if p then a else b) = b := by
  split_ifs; rfl

private lemma pad_lift_trans : ∀ {d1 d2 d3 : ℕ} (f : Fin d1 ↪ Fin d2) (h : Fin d2 ↪ Fin d3)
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
  · have hp := hiff.mp hc; rw [pad_ite_pos hc, pad_ite_pos hp.1, pad_ite_pos hp.2]; rfl
  · rw [pad_ite_neg hc]
    by_cases ho : ∀ j, j ∉ Set.range h → y j = x j
    · rw [pad_ite_pos ho, pad_ite_neg (fun hi => hc (hiff.mpr ⟨ho, hi⟩))]
    · rw [pad_ite_neg ho]


/-- Retain the gates and approximation data verbatim, relabeling only wires. -/
def LocalGate.rewire {k N : ℕ} (e : Fin k ↪ Fin N) : LocalGate k → LocalGate N
  | .one i U h g hg => .one (e i) U h g hg
  | .two i j hij U h g hg => .two (e i) (e j) (e.injective.ne hij) U h g hg

lemma evalLocalGate_rewire {k N : ℕ} (e : Fin k ↪ Fin N) (g : LocalGate k) :
    evalLocalGate (g.rewire e) = liftSubsetMat e (evalLocalGate g) := by
  cases g with
  | one i U h g hg => exact pad_lift_trans (singleEmb i) e U
  | two i j hij U h g hg =>
    have eq : pairEmb (e i) (e j) (e.injective.ne hij) = (pairEmb i j hij).trans e := by
      ext r
      fin_cases r <;> rfl
    simp only [LocalGate.rewire, evalLocalGate, eq, pad_lift_trans]

private lemma eval_rewired_list {k N : ℕ} (e : Fin k ↪ Fin N) (gs : List (LocalGate k)) :
    ((gs.map (LocalGate.rewire e)).map evalLocalGate).prod =
      liftSubsetMat e (gs.map evalLocalGate).prod := by
  induction gs with
  | nil => simp [liftSubsetMat_one]
  | cons g gs ih =>
    simp only [List.map_cons, List.prod_cons, ih, evalLocalGate_rewire, liftSubsetMat_mul]

private def idleShift {a S : ℕ} (n : ℕ) (ha : a ≤ S) : Fin (a+n) ↪ Fin (S+n) :=
  offsetEmb (S+n) (S-a) (a+n) (by omega)

/-- Put all spare qubits before the existing ancilla and data registers. -/
def LocalGateCircuitDesc.padToBudget {a n S : ℕ} (c : LocalGateCircuitDesc a n S) :
    LocalGateCircuitDesc S n S where
  gates := c.gates.map (LocalGate.rewire (idleShift n c.haS))
  hlen := by simpa using c.hlen
  haS := le_rfl

private lemma idleShift_input {a n S : ℕ} (ha : a ≤ S) (x : QubitVec n) :
    (fun i => splitAddEquiv S n (0,x) (idleShift n ha i)) = splitAddEquiv a n (0,x) := by
  funext i
  simp only [splitAddEquiv, Equiv.coe_fn_mk, idleShift, offsetEmb_apply, Pi.zero_apply]
  by_cases h : i.val < a
  · have h' : S-a+i.val < S := by omega
    simp [h,h']
  · have h' : ¬ S-a+i.val < S := by omega
    simp only [h,h',↓reduceDIte]
    congr 1
    apply Fin.ext
    simp only
    omega

theorem zeroBlock_padToBudget {a n S : ℕ} (c : LocalGateCircuitDesc a n S) :
    zeroBlock (evalLocalCircuit c.padToBudget) = zeroBlock (evalLocalCircuit c) := by
  ext x y
  have ho : ∀ j, j ∉ Set.range (idleShift n c.haS) →
      splitAddEquiv S n (0,x) j = splitAddEquiv S n (0,y) j := by
    intro j hj
    have h : j.val < S := by
      by_contra hn
      have ha := c.haS
      apply hj
      refine ⟨⟨j.val - (S-a), by omega⟩, Fin.ext ?_⟩
      simp only [idleShift, offsetEmb_apply]
      omega
    simp [splitAddEquiv,h]
  simp only [zeroBlock_apply, evalLocalCircuit, evalLocalCircuitFlat,
    LocalGateCircuitDesc.padToBudget, eval_rewired_list, liftSubsetMat]
  rw [pad_ite_pos ho, idleShift_input, idleShift_input]

theorem thm_main_general_varying_ancillas :
    ∃ (C : ℝ) (d : ℕ), 1 ≤ C ∧
    ∀ {n M : ℕ} {a : Fin M → ℕ} {S : ℕ} {ε δ : ℝ},
      1 ≤ n → 1 ≤ M → 1 ≤ S → 0 < ε → ε ≤ 1 → 0 < δ → δ ≤ 1 →
      ∀ (circs : (i : Fin M) → LocalGateCircuitDesc (a i) n S)
        (O : Fin M → HermitianMat (QubitVec n) ℂ),
      (∀ i, zeroBlock (evalLocalCircuit (circs i)) = (O i).mat) →
      StructuralRetainedResult unconditionalFiniteSynthSpec S O ε δ
        (fun _ P => StructuralRetainedRun (ε := min ε (1/2)) P) ∧
      StructuralFreshResult S O ε δ C d
        (4 * spaceBatchCoeff * paperLog M ^ 2 / ε ^ 2)
        (176 * spaceCopyCoeff * paperLog M ^ 5 * paperLog ((M : ℝ) / δ) / ε ^ 2)
        (C * (4 * ((S : ℝ) + (n : ℝ) * paperLog M ^ 2 / ε ^ 2))) := by
  obtain ⟨C,d,hC,h⟩ := thm_main_general_structural
  refine ⟨C,d,hC,?_⟩
  intro n M a S ε δ hn hM hS he he1 hd hd1 circs O hz
  exact h hn hM hS he he1 hd hd1 (fun i => (circs i).padToBudget) O
    (fun i => (zeroBlock_padToBudget _).trans (hz i))

theorem thm_probe_space_varying_ancillas :
    ∃ (C : ℝ) (d : ℕ), 1 ≤ C ∧
    ∀ {n M : ℕ} {a : Fin M → ℕ} {S k_q : ℕ} {ε δ : ℝ},
    1 ≤ n → 1 ≤ M → 1 ≤ S →
    0 < ε → ε ≤ 1 → 0 < δ → δ ≤ 1 →
    1 ≤ k_q → 2 ^ k_q ≤ max 2 M →
    ∀ (circs : (i : Fin M) → LocalGateCircuitDesc (a i) n S)
      (O : Fin M → HermitianMat (QubitVec n) ℂ),
    (∀ i, zeroBlock (evalLocalCircuit (circs i)) = (O i).mat) →
    let q : ℕ := 2 ^ k_q
    StructuralFreshResult S O ε δ C d (4 * spaceBatchRate M q ε)
      (spaceAmplifiedCopies M q ε δ) (C * (4 * spaceWidthRate n M S q ε)) := by
  obtain ⟨C,d,hC,h⟩ := thm_probe_space_structural
  refine ⟨C,d,hC,?_⟩
  intro n M a S k_q ε δ hn hM hS he he1 hd hd1 hk hq circs O hz
  have hO : ∀ i, ‖(O i).mat‖ ≤ 1 := fun i => by
    rw [← hz i]
    exact zeroBlock_norm_le_one (evalLocalCircuit_mem_unitary (circs i))
  exact h hn hM le_rfl hS he he1 hd hd1 hk hq O hO (fun i => (circs i).padToBudget)
    (fun i => (zeroBlock_padToBudget _).trans (hz i))


-- ε only occurs in the estimates. Enlarging M/ε by a fixed power
-- leaves the compiled word, table and all sampler parameters unchanged.
set_option maxHeartbeats 2000000 in
theorem lem_h1_coherent_indexed_effect_polynomial {M a n S : ℕ} {ε : ℝ}
    (fsk : FiniteSynthSpec) (kExp xExp b_acc c_acc d : ℕ)
    (hM : 1 ≤ M) (haS : a ≤ S) (hS : 1 ≤ S)
    (hk1 : 1 ≤ kExp) (hx1 : 1 ≤ xExp) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (hK_poly : ((2 ^ kExp : ℕ) : ℝ) ≤ ((M : ℝ) / ε) ^ d)
    (hX_poly : ((2 ^ xExp : ℕ) : ℝ) ≤ ((M : ℝ) / ε) ^ d)
    (hb_acc : b_acc ≤ c_acc * xExp)
    (C : Fin M → LocalGateCircuitDesc a n S)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO_norm : ∀ i, ‖(O i).mat‖ ≤ 1)
    (hO_zb : ∀ i, zeroBlock (evalLocalCircuit (C i)) = (O i).mat) :
    let q_M : ℕ := Nat.clog 2 M
    let hqM : M ≤ 2 ^ q_M := Nat.le_pow_clog (by norm_num) M
    let q_J : ℕ := kExp / 2
    let q_b : ℕ := kExp - kExp / 2
    let J : ℕ := 2 ^ q_J
    let K : ℕ := J * 2 ^ q_b
    let X : ℕ := 2 ^ xExp
    let c_win : ℕ := 1 + xExp
    let m_win : ℕ := 2 ^ Nat.clog 2 ⌈64 * Real.sqrt (K : ℝ)⌉₊
    let q_D : ℕ := Nat.clog 2 (c_win * m_win)
    let D : ℕ := 2 ^ q_D
    let r_g : ℕ := max 1 ⌈2 * ((D : ℝ) / (J : ℝ))⌉₊
    let m_tay : ℕ := ⌈2 * Real.logb 2 (16 * (J : ℝ) * (r_g : ℝ) * (X : ℝ))⌉₊
    let p_g : ℕ := max 1 ⌈Real.logb 2 (4 * (X : ℝ) *
      (((q_D ^ 2 + D : ℕ) : ℝ) +
        3 * (J : ℝ) * (r_g : ℝ) * ((m_tay : ℝ) * ((M : ℝ) * (S : ℝ)) + 4 * ((m_tay : ℝ) + 2))))⌉₊
    let w_idx := compiledIndexedPhaseSamplerWord (J := J) (q_b := q_b) (m_tay := m_tay) (q_D := q_D)
      fsk p_g q_M hqM m_win c_win r_g C
    let L_gate : ℝ := paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε))
    ∀ (acc : Fin M → Fin (2 ^ q_D) → ℕ) (flipOnReject : Bool),
      let w_coh := coherentIndexedEffectWord (b_acc := b_acc)
        (h1IdxAddrEmb q_M J q_b m_tay q_D a n) (h1IdxJRegEmb q_M J q_b m_tay q_D a n)
        w_idx (padAccTable M hqM acc) flipOnReject
      (w_coh.length : ℝ) ≤
        (2 : ℝ) ^ (44 : ℕ) * max 1 fsk.constC * ((c_acc + 1 : ℕ) : ℝ) * (1520 : ℝ) ^ fsk.polyDeg *
          ((K : ℝ) * (n : ℝ) + Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) *
          (((d : ℝ) + 1) * L_gate) ^ (fsk.polyDeg + 3) ∧
      ((h1IdxAnc q_M m_tay q_b q_D a + q_M + q_D + effExtraWidth (q_M + q_D) b_acc : ℕ) : ℝ) ≤
        75 * ((S : ℝ) + (452 + 2 * (c_acc : ℝ)) * (((d : ℝ) + 1) * paperLog ((M : ℝ) / ε))) := by
  let x := (M : ℝ) / ε
  let e := ε / x ^ d
  have hx : 1 ≤ x := one_le_two.trans hMeps2
  have hp : 1 ≤ x ^ d := one_le_pow₀ hx
  have he : 0 < e := div_pos hε0 (by linarith)
  have he1 : e ≤ 1 := (div_le_one (by linarith : 0 < x^d)).mpr (hε1.trans hp)
  have hratio : (M : ℝ) / e = x * x^d := by
    unfold e x
    rw [div_div_eq_mul_div, div_mul_eq_mul_div]
  have hr : 2 ≤ (M : ℝ) / e := by
    rw [hratio]
    exact hMeps2.trans (le_mul_of_one_le_right (by linarith : 0 ≤ x) hp)
  have hb : x ^ d ≤ ((M : ℝ) / e) ^ (29 : ℕ) := by
    calc x ^ d ≤ (M : ℝ) / e := by
           rw [hratio]
           exact le_mul_of_one_le_left (by linarith) hx
         _ ≤ _ := le_self_pow₀ (by linarith) (by decide)
  have hl : paperLog ((M : ℝ) / e) ≤ ((d : ℝ) + 1) * paperLog ((M : ℝ) / ε) := by
    rw [hratio, ← pow_succ']
    simpa [x] using paperLog_pow_le hx (k := d+1) (by omega)
  let z := ((n+1 : ℕ) : ℝ) * S
  have hz : 1 ≤ z := one_le_mul_of_one_le_of_one_le (by simp) (by exact_mod_cast hS)
  have hL : paperLog (max 2 ((M : ℝ) * ((n+1 : ℕ) : ℝ) * S / e)) ≤
      ((d : ℝ) + 1) * paperLog (max 2 ((M : ℝ) * ((n+1 : ℕ) : ℝ) * S / ε)) := by
    have eq (t : ℝ) : (M : ℝ) * ((n+1 : ℕ) : ℝ) * S / t = z * ((M : ℝ) / t) := by
      unfold z
      ring
    rw [eq e, eq ε, max_eq_right (hr.trans (le_mul_of_one_le_left (by linarith) hz)),
      max_eq_right (hMeps2.trans (le_mul_of_one_le_left (by linarith) hz)), hratio, ← mul_assoc]
    apply (paperLog_mono (mul_pos (by linarith [one_le_mul_of_one_le_of_one_le hz hx]) (by linarith))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith : 0 ≤ x)
        (le_mul_of_one_le_left (by linarith) hz) d) (by linarith [one_le_mul_of_one_le_of_one_le hz hx]))).trans
    rw [← pow_succ']
    simpa using paperLog_pow_le (one_le_mul_of_one_le_of_one_le hz hx) (k := d+1) (by omega)
  intro q_M hqM q_J q_b J K X c_win m_win q_D D r_g m_tay p_g w_idx L_gate acc flipOnReject w_coh
  obtain ⟨hg, hw⟩ := lem_h1_coherent_indexed_effect_asymptotic fsk kExp xExp b_acc c_acc
    hM haS hS hk1 hx1 he he1 hr (hK_poly.trans hb) (hX_poly.trans hb) hb_acc C O hO_norm hO_zb acc flipOnReject
  constructor
  · refine hg.trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact pow_le_pow_left₀ (paperLog_pos _).le hL _
  · refine hw.trans ?_
    gcongr

end WUP.GeneralTomography
