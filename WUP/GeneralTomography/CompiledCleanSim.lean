import WUP.GeneralTomography.CompiledSubroutines

/-!
# Compiled Reusable Products & Clean-Workspace Simulation (`WUP.GeneralTomography.CompiledCleanSim`)

Realized Clifford+T circuits for Appendix H Lemmas H.6 and H.7 (`app_general_circuits.tex:20–62`),
built directly on finite-precision local-gate circuit inputs (`LocalGateCircuitDesc`) and
generic controlled Clifford+T block-encoding words:

1. **Section 1 — Register Slicing & Exact Reversible Primitives:**
   - `offsetEmb`, `xorPatternWord`, `ltConstWord`, `counterGuardWord`, `sgnPhaseWord`,
     `hadamardLayerWord`, and `matrixReindexEquiv` (exact unitary transport along `Equiv`).
2. **Section 2 — Compiled Lemma H.6 (`compiledCtrlReusableProdWord`, `lem_compiled_reusable_product`):**
   - Counter-guarded coherent-length product of `m` block encodings sharing `a` auxiliary qubits,
     realized as a single concrete `List (CliffordTGate _)` word with proved gate length,
     clean auxiliary qubit width `O(a + log(2m))`, synthesis bit-ops, L2 operator-norm error,
     and EXACT zero-block equality `matFinProd ℓ (fun i => zeroBlock (U i))` for every `ℓ ≤ m`.
3. **Section 3 — Compiled Lemma H.7 (`compiledCleanSimWord`, `lem_compiled_clean_sim`):**
   - Truncated Taylor LCU (`binaryTreePrepWord` + `compiledCtrlReusableProdWord` + `mcxPatternWord`
     zero-padding) boosted by 1-step exact `mczAllZeroWord` Oblivious Amplitude Amplification,
     repeated `r` times to simulate `e^{-i t A}` to vector error `≤ ξ` on clean workspace with
     arbitrary entangled reference system `ref`, with gate count `O(r m (S * gateCount + a + log m))`,
     clean ancillas `O(a + log m)`, and synthesis bit-ops ALL proved on the SAME realized Clifford+T word!
-/

noncomputable section

namespace WUP.GeneralTomography

open BigOperators Matrix WUP.Foundations WUP.BlockEncoding
open scoped Matrix.Norms.L2Operator

/-! ## Section 1: Register Slicing & Exact Reversible Primitives -/

section ReversiblePrimitives

private lemma ite_pos' {α : Type} {p : Prop} [Decidable p] (h : p) (a b : α) :
    (if p then a else b) = a := by
  split_ifs; rfl

private lemma ite_neg' {α : Type} {p : Prop} [Decidable p] (h : ¬p) (a b : α) :
    (if p then a else b) = b := by
  split_ifs; rfl

private lemma qbit_cases' (b : Qubit) : b = 0 ∨ b = 1 := by
  fin_cases b <;> simp

private lemma permMat_mem_unitary'' {N : ℕ} (π : QubitVec N ≃ QubitVec N) :
    permMat π ∈ Matrix.unitaryGroup (QubitVec N) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, permMat_conjTranspose,
    permMat_mul, Equiv.self_trans_symm, permMat_one]

private lemma mem_unitaryGroup_conjTranspose' {α : Type} [Fintype α] [DecidableEq α]
    {U : Matrix α α ℂ} (hU : U ∈ Matrix.unitaryGroup α ℂ) :
    Uᴴ ∈ Matrix.unitaryGroup α ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
  exact Matrix.mem_unitaryGroup_iff.mp hU

private lemma list_length_flatMap_le' {α β : Type} (L : List α) (f : α → List β) (B : ℕ)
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

/-- Contiguous slice embedding `Fin w ↪ Fin N` starting at offset `off` (`off + w ≤ N`). -/
def offsetEmb (N off w : ℕ) (h : off + w ≤ N) : Fin w ↪ Fin N where
  toFun := fun i => ⟨off + i.val, by omega⟩
  inj' := fun a b hab => Fin.ext (by have := congrArg Fin.val hab; simp at this; omega)

lemma offsetEmb_apply (N off w : ℕ) (h : off + w ≤ N) (i : Fin w) :
    (offsetEmb N off w h i).val = off + i.val := rfl

lemma offsetEmb_disj {N off₁ w₁ off₂ w₂ : ℕ} (h₁ : off₁ + w₁ ≤ N) (h₂ : off₂ + w₂ ≤ N)
    (hsep : off₁ + w₁ ≤ off₂ ∨ off₂ + w₂ ≤ off₁) :
    ∀ r s, offsetEmb N off₁ w₁ h₁ r ≠ offsetEmb N off₂ w₂ h₂ s := by
  intro r s heq
  have hv := congrArg Fin.val heq
  rw [offsetEmb_apply, offsetEmb_apply] at hv
  have hr := r.isLt; have hs := s.isLt
  omega

lemma offsetEmb_ne_wire {N off w idx : ℕ} (h : off + w ≤ N) (hidx : idx < N)
    (hsep : idx < off ∨ off + w ≤ idx) (r : Fin w) :
    (⟨idx, hidx⟩ : Fin N) ≠ offsetEmb N off w h r := by
  intro heq
  have hv := congrArg Fin.val heq
  rw [offsetEmb_apply] at hv
  dsimp only at hv
  have := r.isLt; omega

/-- Reindex a square matrix along an equivalence `e : α ≃ β` (exact unitary transport!). -/
def reindexMat {α β : Type} (e : α ≃ β) (M : Matrix β β ℂ) : Matrix α α ℂ :=
  fun x y => M (e x) (e y)

lemma reindexMat_mem_unitary {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) {M : Matrix β β ℂ} (hM : M ∈ Matrix.unitaryGroup β ℂ) :
    reindexMat e M ∈ Matrix.unitaryGroup α ℂ := by
  have hU : Mᴴ * M = 1 := Matrix.mem_unitaryGroup_iff'.mp hM
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, reindexMat, Matrix.one_apply]
  rw [← Equiv.sum_comp e.symm]
  have hsum : ∑ z : β, star (M (e (e.symm z)) (e x)) * M (e (e.symm z)) (e y) =
      ∑ z : β, star (M z (e x)) * M z (e y) :=
    Finset.sum_congr rfl fun z _ => by rw [Equiv.apply_symm_apply]
  rw [hsum]
  have hxy := congrFun (congrFun hU (e x)) (e y)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hxy
  rw [hxy]
  by_cases heq : x = y
  · rw [ite_pos' heq, ite_pos' (congrArg e heq)]
  · rw [ite_neg' heq, ite_neg' (e.injective.ne heq)]

lemma reindexMat_l2_opNorm_le {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (M : Matrix β β ℂ) :
    ‖reindexMat e M‖ ≤ ‖M‖ :=
  reindex_l2_opNorm_le e.symm M

lemma reindexMat_sub {α β : Type} (e : α ≃ β) (A B : Matrix β β ℂ) :
    reindexMat e (A - B) = reindexMat e A - reindexMat e B := rfl

lemma reindexMat_smul {α β : Type} (e : α ≃ β) (c : ℂ) (A : Matrix β β ℂ) :
    reindexMat e (c • A) = c • reindexMat e A := rfl

lemma reindexMat_mul {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) (A B : Matrix β β ℂ) :
    reindexMat e (A * B) = reindexMat e A * reindexMat e B := by
  ext x y
  simp only [reindexMat, Matrix.mul_apply]
  rw [← Equiv.sum_comp e]

lemma reindexMat_conjTranspose {α β : Type} (e : α ≃ β) (A : Matrix β β ℂ) :
    reindexMat e Aᴴ = (reindexMat e A)ᴴ := rfl

/-- Exact XOR-with-constant pattern word on register `reg : Fin w → Fin N` (`≤ 6 * w` gates, 0 ancillas). -/
def xorPatternWord {N w : ℕ} (reg : Fin w → Fin N) (pat : QubitVec w) : List (CliffordTGate N) :=
  (List.finRange w).flatMap fun i => if pat i = 1 then pauliXWord (reg i) else []

lemma xorPatternWord_length_le {N w : ℕ} (reg : Fin w → Fin N) (pat : QubitVec w) :
    (xorPatternWord reg pat).length ≤ 6 * w := by
  have h1 := list_length_flatMap_le' (List.finRange w)
    (fun i => if pat i = 1 then pauliXWord (reg i) else []) 6
    (fun i _ => by split_ifs <;> simp [pauliXWord_length])
  simpa [xorPatternWord, mul_comm] using h1

/-- Exact permutation realized by `xorPatternWord` on an injective register `reg`. -/
def xorPatternEquiv {N w : ℕ} (reg : Fin w → Fin N) (pat : QubitVec w) :
    QubitVec N ≃ QubitVec N where
  toFun := fun x u => if h : ∃ i : Fin w, reg i = u then (if pat h.choose = 1 then 1 - x u else x u) else x u
  invFun := fun x u => if h : ∃ i : Fin w, reg i = u then (if pat h.choose = 1 then 1 - x u else x u) else x u
  left_inv := fun x => funext fun u => by
    by_cases h : ∃ i : Fin w, reg i = u
    · simp only [h, ↓reduceDIte]
      by_cases hp : pat h.choose = 1
      · simp only [hp, ↓reduceIte]; rcases qbit_cases' (x u) with hx | hx <;> simp [hx]
      · simp [hp]
    · simp [h]
  right_inv := fun x => funext fun u => by
    by_cases h : ∃ i : Fin w, reg i = u
    · simp only [h, ↓reduceDIte]
      by_cases hp : pat h.choose = 1
      · simp only [hp, ↓reduceIte]; rcases qbit_cases' (x u) with hx | hx <;> simp [hx]
      · simp [hp]
    · simp [h]

lemma evalCliffordTWord_xorPattern {N w : ℕ} (reg : Fin w → Fin N) (hreg : Function.Injective reg)
    (pat : QubitVec w) :
    evalCliffordTWord (xorPatternWord reg pat) = permMat (xorPatternEquiv reg pat) := by
  have hind : ∀ (L : List (Fin w)), L.Nodup →
      ∃ π : QubitVec N ≃ QubitVec N,
        evalCliffordTWord (L.flatMap fun i => if pat i = 1 then pauliXWord (reg i) else []) = permMat π ∧
        ∀ x u, π x u = if h : ∃ i ∈ L, reg i = u then (if pat h.choose = 1 then 1 - x u else x u) else x u := by
    intro L hnd
    induction L with
    | nil =>
        exact ⟨Equiv.refl _, by simp [evalCliffordTWord, permMat_one], fun _ _ => by simp⟩
    | cons i0 rest ih =>
        rw [List.nodup_cons] at hnd
        obtain ⟨π_r, heval_r, hspec_r⟩ := ih hnd.2
        by_cases hp0 : pat i0 = 1
        · refine ⟨π_r.trans (flipBitEquiv (reg i0)), ?_, ?_⟩
          · simp only [List.flatMap_cons, hp0, ↓reduceIte, evalCliffordTWord_append,
              evalCliffordTWord_pauliX, heval_r, permMat_mul]
          · intro x u
            dsimp only [Equiv.trans_apply, flipBitEquiv, Equiv.coe_fn_mk]
            by_cases hu : u = reg i0
            · subst hu
              have hnot_r : ¬ ∃ i ∈ rest, reg i = reg i0 := fun ⟨i, hi, heq⟩ => hnd.1 (hreg heq ▸ hi)
              have hex_c : ∃ i ∈ i0 :: rest, reg i = reg i0 := ⟨i0, List.mem_cons_self, rfl⟩
              have hch : hex_c.choose = i0 := hreg hex_c.choose_spec.2
              simp only [Function.update_self, hspec_r x (reg i0), hnot_r, ↓reduceDIte, hex_c, hch, hp0, ↓reduceIte]
            · simp only [Function.update_of_ne hu, hspec_r x u]
              by_cases hr : ∃ i ∈ rest, reg i = u
              · obtain ⟨i1, hi1, heq1⟩ := hr
                have hr' : ∃ i ∈ rest, reg i = u := ⟨i1, hi1, heq1⟩
                have hex_c : ∃ i ∈ i0 :: rest, reg i = u := ⟨i1, List.mem_cons_of_mem _ hi1, heq1⟩
                have hch1 : hr'.choose = i1 := hreg (hr'.choose_spec.2.trans heq1.symm)
                have hch2 : hex_c.choose = i1 := hreg (hex_c.choose_spec.2.trans heq1.symm)
                simp only [hr', hex_c, hch1, hch2, ↓reduceDIte]
              · have hnot_c : ¬ ∃ i ∈ i0 :: rest, reg i = u := by
                  rintro ⟨i, hi, heq⟩; rcases List.mem_cons.mp hi with rfl | hi
                  · exact hu heq.symm
                  · exact hr ⟨i, hi, heq⟩
                simp only [hr, hnot_c, ↓reduceDIte]
        · refine ⟨π_r, ?_, ?_⟩
          · simp only [List.flatMap_cons, hp0, ↓reduceIte, List.nil_append, heval_r]
          · intro x u
            rw [hspec_r x u]
            by_cases hu : u = reg i0
            · subst hu
              have hnot_r : ¬ ∃ i ∈ rest, reg i = reg i0 := fun ⟨i, hi, heq⟩ => hnd.1 (hreg heq ▸ hi)
              have hex_c : ∃ i ∈ i0 :: rest, reg i = reg i0 := ⟨i0, List.mem_cons_self, rfl⟩
              have hch : hex_c.choose = i0 := hreg hex_c.choose_spec.2
              simp only [hnot_r, hex_c, hch, hp0, ↓reduceDIte, ↓reduceIte]
            · by_cases hr : ∃ i ∈ rest, reg i = u
              · obtain ⟨i1, hi1, heq1⟩ := hr
                have hr' : ∃ i ∈ rest, reg i = u := ⟨i1, hi1, heq1⟩
                have hex_c : ∃ i ∈ i0 :: rest, reg i = u := ⟨i1, List.mem_cons_of_mem _ hi1, heq1⟩
                have hch1 : hr'.choose = i1 := hreg (hr'.choose_spec.2.trans heq1.symm)
                have hch2 : hex_c.choose = i1 := hreg (hex_c.choose_spec.2.trans heq1.symm)
                simp only [hr', hex_c, hch1, hch2, ↓reduceDIte]
              · have hnot_c : ¬ ∃ i ∈ i0 :: rest, reg i = u := by
                  rintro ⟨i, hi, heq⟩; rcases List.mem_cons.mp hi with rfl | hi
                  · exact hu heq.symm
                  · exact hr ⟨i, hi, heq⟩
                simp only [hr, hnot_c, ↓reduceDIte]
  obtain ⟨π, heval, hspec⟩ := hind (List.finRange w) (List.nodup_finRange w)
  rw [xorPatternWord, heval]
  congr 1; apply Equiv.ext; intro x; funext u
  rw [hspec x u]
  dsimp only [xorPatternEquiv, Equiv.coe_fn_mk]
  by_cases h : ∃ i : Fin w, reg i = u
  · obtain ⟨i1, heq1⟩ := h
    have h1 : ∃ i ∈ List.finRange w, reg i = u := ⟨i1, List.mem_finRange _, heq1⟩
    have h2 : ∃ i : Fin w, reg i = u := ⟨i1, heq1⟩
    have hc1 : h1.choose = i1 := hreg (h1.choose_spec.2.trans heq1.symm)
    have hc2 : h2.choose = i1 := hreg (h2.choose_spec.trans heq1.symm)
    simp only [h1, h2, ↓reduceDIte, hc1, hc2]
  · have h1 : ¬ ∃ i ∈ List.finRange w, reg i = u := fun ⟨i, _, heq⟩ => h ⟨i, heq⟩
    simp only [h, h1, ↓reduceDIte]

lemma xorPatternEquiv_apply_reg {N w : ℕ} (reg : Fin w → Fin N) (hreg : Function.Injective reg)
    (pat : QubitVec w) (x : QubitVec N) (i : Fin w) :
    xorPatternEquiv reg pat x (reg i) = if pat i = 1 then 1 - x (reg i) else x (reg i) := by
  dsimp only [xorPatternEquiv, Equiv.coe_fn_mk]
  have h : ∃ j : Fin w, reg j = reg i := ⟨i, rfl⟩
  have hch : h.choose = i := hreg h.choose_spec
  simp only [h, ↓reduceDIte, hch]

lemma xorPatternEquiv_apply_out {N w : ℕ} (reg : Fin w → Fin N) (pat : QubitVec w)
    (x : QubitVec N) {u : Fin N} (hu : u ∉ Set.range reg) :
    xorPatternEquiv reg pat x u = x u := by
  dsimp only [xorPatternEquiv, Equiv.coe_fn_mk]
  have h : ¬ ∃ j : Fin w, reg j = u := fun ⟨j, hj⟩ => hu ⟨j, hj⟩
  simp [h]

/-- Exact constant-comparison gadget `out ⊕= 1_{k < lenReg}` (`≤ 60 * w + 1` Clifford+T gates). -/
def ltConstWord {N : ℕ} (w : ℕ) (k : ℕ) (kReg lenReg : Fin w → Fin N) (out : Fin N)
    (bor : Fin (w + 1) → Fin N) (s1 s2 : Fin N)
    (hbor_inj : Function.Injective bor)
    (hk_b : ∀ r s, kReg r ≠ bor s) (hl_b : ∀ r s, lenReg r ≠ bor s)
    (hs1_k : ∀ r, s1 ≠ kReg r) (hs1_l : ∀ r, s1 ≠ lenReg r) (hs1_b : ∀ s, s1 ≠ bor s)
    (hs2_k : ∀ r, s2 ≠ kReg r) (hs2_l : ∀ r, s2 ≠ lenReg r) (hs2_b : ∀ s, s2 ≠ bor s)
    (hs12 : s1 ≠ s2) (ho_b : ∀ s, out ≠ bor s) : List (CliffordTGate N) :=
  let w_x := xorPatternWord kReg (natToQubitVec w k)
  let w_cmp := ltCmpWord w kReg lenReg out bor s1 s2 hbor_inj hk_b hl_b hs1_k hs1_l hs1_b
    hs2_k hs2_l hs2_b hs12 ho_b
  w_x ++ w_cmp ++ w_x

lemma ltConstWord_length_le {N : ℕ} (w k : ℕ) (kReg lenReg : Fin w → Fin N) (out : Fin N)
    (bor : Fin (w + 1) → Fin N) (s1 s2 : Fin N)
    (hbor_inj : Function.Injective bor)
    (hk_b : ∀ r s, kReg r ≠ bor s) (hl_b : ∀ r s, lenReg r ≠ bor s)
    (hs1_k : ∀ r, s1 ≠ kReg r) (hs1_l : ∀ r, s1 ≠ lenReg r) (hs1_b : ∀ s, s1 ≠ bor s)
    (hs2_k : ∀ r, s2 ≠ kReg r) (hs2_l : ∀ r, s2 ≠ lenReg r) (hs2_b : ∀ s, s2 ≠ bor s)
    (hs12 : s1 ≠ s2) (ho_b : ∀ s, out ≠ bor s) :
    (ltConstWord w k kReg lenReg out bor s1 s2 hbor_inj hk_b hl_b hs1_k hs1_l hs1_b
      hs2_k hs2_l hs2_b hs12 ho_b).length ≤ 60 * w + 1 := by
  have hx := xorPatternWord_length_le kReg (natToQubitVec w k)
  have hc := ltCmpWord_length w kReg lenReg out bor s1 s2 hbor_inj hk_b hl_b hs1_k hs1_l hs1_b
    hs2_k hs2_l hs2_b hs12 ho_b
  simp only [ltConstWord, List.length_append]
  omega

lemma evalCliffordTWord_ltConst {N : ℕ} (w k : ℕ) (hk_lt : k < 2 ^ w)
    (kReg lenReg : Fin w → Fin N) (out : Fin N)
    (bor : Fin (w + 1) → Fin N) (s1 s2 : Fin N)
    (hk_inj : Function.Injective kReg) (hbor_inj : Function.Injective bor)
    (hk_l : ∀ r s, kReg r ≠ lenReg s) (hk_b : ∀ r s, kReg r ≠ bor s) (hl_b : ∀ r s, lenReg r ≠ bor s)
    (hs1_k : ∀ r, s1 ≠ kReg r) (hs1_l : ∀ r, s1 ≠ lenReg r) (hs1_b : ∀ s, s1 ≠ bor s)
    (hs2_k : ∀ r, s2 ≠ kReg r) (hs2_l : ∀ r, s2 ≠ lenReg r) (hs2_b : ∀ s, s2 ≠ bor s)
    (hs12 : s1 ≠ s2) (ho_b : ∀ s, out ≠ bor s)
    (ho_k : ∀ r, out ≠ kReg r) (ho_l : ∀ r, out ≠ lenReg r) (ho_s1 : out ≠ s1) (ho_s2 : out ≠ s2) :
    ∃ π : QubitVec N ≃ QubitVec N,
      evalCliffordTWord (ltConstWord w k kReg lenReg out bor s1 s2 hbor_inj hk_b hl_b hs1_k hs1_l hs1_b
        hs2_k hs2_l hs2_b hs12 ho_b) = permMat π ∧
      ∀ x : QubitVec N, (∀ r, x (kReg r) = 0) → (∀ s, x (bor s) = 0) → x s1 = 0 → x s2 = 0 →
        π x = Function.update x out
          (if k < qubitVecToNat (fun i => x (lenReg i)) then 1 - x out else x out) := by
  let pat := natToQubitVec w k
  let π_x := xorPatternEquiv kReg pat
  obtain ⟨π_c, heval_c, hclean_c⟩ :=
    evalCliffordTWord_ltCmp w kReg lenReg out bor s1 s2 hbor_inj hk_b hl_b hs1_k hs1_l hs1_b
      hs2_k hs2_l hs2_b hs12 ho_b ho_k ho_l ho_s1 ho_s2
  refine ⟨π_x.trans (π_c.trans π_x), ?_, ?_⟩
  · dsimp only [ltConstWord]
    rw [evalCliffordTWord_append, evalCliffordTWord_append, evalCliffordTWord_xorPattern kReg hk_inj,
      heval_c, permMat_mul, permMat_mul]
  · intro x hk0 hbor0 hs10 hs20
    dsimp only [Equiv.trans_apply]
    have hbor_x : ∀ s, π_x x (bor s) = 0 := fun s => by
      rw [xorPatternEquiv_apply_out kReg pat x (fun ⟨r, hr⟩ => hk_b r s hr), hbor0 s]
    have hs1_x : π_x x s1 = 0 := by
      rw [xorPatternEquiv_apply_out kReg pat x (fun ⟨r, hr⟩ => hs1_k r hr.symm), hs10]
    have hs2_x : π_x x s2 = 0 := by
      rw [xorPatternEquiv_apply_out kReg pat x (fun ⟨r, hr⟩ => hs2_k r hr.symm), hs20]
    rw [hclean_c (π_x x) hbor_x hs1_x hs2_x]
    have hk_val : qubitVecToNat (fun i => π_x x (kReg i)) = k := by
      have hvec : (fun i => π_x x (kReg i)) = pat := funext fun i => by
        rw [xorPatternEquiv_apply_reg kReg hk_inj pat x i, hk0 i]
        rcases qbit_cases' (pat i) with h | h <;> simp [h]
      rw [hvec, qubitVecToNat_natToQubitVec, Nat.mod_eq_of_lt hk_lt]
    have hl_val : (fun i => π_x x (lenReg i)) = fun i => x (lenReg i) := funext fun i =>
      xorPatternEquiv_apply_out kReg pat x (fun ⟨r, hr⟩ => hk_l r i hr)
    have hout_x : π_x x out = x out :=
      xorPatternEquiv_apply_out kReg pat x (fun ⟨r, hr⟩ => ho_k r hr.symm)
    rw [hk_val, hl_val, hout_x]
    funext u
    by_cases hu : u = out
    · subst hu
      rw [xorPatternEquiv_apply_out kReg pat _ (fun ⟨r, hr⟩ => ho_k r hr.symm),
        Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hu]
      by_cases huk : u ∈ Set.range kReg
      · obtain ⟨r, rfl⟩ := huk
        rw [xorPatternEquiv_apply_reg kReg hk_inj pat _ r, Function.update_of_ne hu,
          xorPatternEquiv_apply_reg kReg hk_inj pat x r]
        by_cases hp : pat r = 1
        · simp only [hp, ↓reduceIte]; rcases qbit_cases' (x (kReg r)) with h | h <;> simp [h]
        · simp [hp]
      · rw [xorPatternEquiv_apply_out kReg pat _ huk, Function.update_of_ne hu,
          xorPatternEquiv_apply_out kReg pat x huk]

/-- Exact counter-guard word: increments `cnt` modulo `2^{w_cnt}` iff `∃ r, shAnc r ≠ 0`,
    leaving `anyAnc = 0, carry = 0, nz = 0` and all non-`cnt` wires unchanged (`0` error!). -/
def counterGuardWord {N : ℕ} (a w_cnt : ℕ)
    (shAnc anyAnc : Fin a → Fin N) (cnt carry : Fin w_cnt → Fin N) (nz : Fin N)
    (hsa : ∀ r s, shAnc r ≠ anyAnc s) (hany_inj : Function.Injective anyAnc)
    (hnz_any : ∀ s, nz ≠ anyAnc s)
    (hcnt_inj : Function.Injective cnt) (hcar_inj : Function.Injective carry)
    (hnz_cnt : ∀ r, nz ≠ cnt r) (hnz_car : ∀ r, nz ≠ carry r)
    (hcc : ∀ r s, cnt r ≠ carry s) : List (CliffordTGate N) :=
  let w_nz := anyNonZeroWord a shAnc anyAnc nz hsa hany_inj hnz_any
  let w_inc := incModWord w_cnt nz cnt carry hcnt_inj hcar_inj hnz_cnt hnz_car hcc
  adjointCliffordTWord w_nz ++ w_inc ++ w_nz

lemma counterGuardWord_length_le {N : ℕ} (a w_cnt : ℕ)
    (shAnc anyAnc : Fin a → Fin N) (cnt carry : Fin w_cnt → Fin N) (nz : Fin N)
    (hsa : ∀ r s, shAnc r ≠ anyAnc s) (hany_inj : Function.Injective anyAnc)
    (hnz_any : ∀ s, nz ≠ anyAnc s)
    (hcnt_inj : Function.Injective cnt) (hcar_inj : Function.Injective carry)
    (hnz_cnt : ∀ r, nz ≠ cnt r) (hnz_car : ∀ r, nz ≠ carry r)
    (hcc : ∀ r s, cnt r ≠ carry s) :
    (counterGuardWord a w_cnt shAnc anyAnc cnt carry nz hsa hany_inj hnz_any hcnt_inj hcar_inj
      hnz_cnt hnz_car hcc).length ≤ 108 * a + 31 * w_cnt + 24 := by
  have h1 := anyNonZeroWord_length_le a shAnc anyAnc nz hsa hany_inj hnz_any
  have h2 := incModWord_length_le w_cnt nz cnt carry hcnt_inj hcar_inj hnz_cnt hnz_car hcc
  simp only [counterGuardWord, List.length_append, adjointCliffordTWord_length]
  omega

lemma evalCliffordTWord_counterGuard {N : ℕ} (a w_cnt : ℕ)
    (shAnc anyAnc : Fin a → Fin N) (cnt carry : Fin w_cnt → Fin N) (nz : Fin N)
    (hsa : ∀ r s, shAnc r ≠ anyAnc s) (hany_inj : Function.Injective anyAnc)
    (hnz_any : ∀ s, nz ≠ anyAnc s) (hnz_sh : ∀ r, nz ≠ shAnc r)
    (hcnt_inj : Function.Injective cnt) (hcar_inj : Function.Injective carry)
    (hnz_cnt : ∀ r, nz ≠ cnt r) (hnz_car : ∀ r, nz ≠ carry r)
    (hcc : ∀ r s, cnt r ≠ carry s)
    (hcnt_sh : ∀ r s, cnt r ≠ shAnc s) (hcnt_any : ∀ r s, cnt r ≠ anyAnc s) :
    ∃ π : QubitVec N ≃ QubitVec N,
      evalCliffordTWord (counterGuardWord a w_cnt shAnc anyAnc cnt carry nz hsa hany_inj hnz_any
        hcnt_inj hcar_inj hnz_cnt hnz_car hcc) = permMat π ∧
      ∀ x : QubitVec N, (∀ r, x (anyAnc r) = 0) → (∀ r, x (carry r) = 0) → x nz = 0 →
        (∀ u, u ∉ Set.range cnt → π x u = x u) ∧
        qubitVecToNat (fun r => π x (cnt r)) =
          (qubitVecToNat (fun r => x (cnt r)) + if ∀ r, x (shAnc r) = 0 then 0 else 1) % 2 ^ w_cnt := by
  obtain ⟨π_nz, hev_nz, hcl_nz⟩ := evalCliffordTWord_anyNonZero a shAnc anyAnc nz hsa hany_inj hnz_any hnz_sh
  obtain ⟨π_inc, hev_inc, hcl_inc⟩ := evalCliffordTWord_incMod w_cnt nz cnt carry hcnt_inj hcar_inj
    hnz_cnt hnz_car hcc
  refine ⟨(π_nz.trans π_inc).trans π_nz.symm, ?_, ?_⟩
  · exact evalCliffordTWord_compute_act_uncompute _ _ π_nz π_inc hev_nz hev_inc
  · intro x hany0 hcar0 hnz0
    let nzBit : Qubit := if ¬ ∀ r : Fin a, x (shAnc r) = 0 then 1 else 0
    have hπnz_x : π_nz x = Function.update x nz nzBit := by
      rw [hcl_nz x hany0, hnz0]; rfl
    have hcar_x' : ∀ r, π_nz x (carry r) = 0 := fun r => by
      rw [hπnz_x, Function.update_of_ne (hnz_car r).symm, hcar0 r]
    have hinc_spec := hcl_inc (π_nz x) hcar_x'
    let newCnt := natToQubitVec w_cnt
      ((qubitVecToNat (fun r => x (cnt r)) + if ∀ r, x (shAnc r) = 0 then 0 else 1) % 2 ^ w_cnt)
    let x' : QubitVec N := fun u =>
      if h : ∃ r : Fin w_cnt, cnt r = u then newCnt h.choose else x u
    have hx'_out : ∀ u, u ∉ Set.range cnt → x' u = x u := fun u hu => by
      have h : ¬ ∃ r : Fin w_cnt, cnt r = u := fun ⟨r, hr⟩ => hu ⟨r, hr⟩
      simp [x', h]
    have hx'_cnt : ∀ r, x' (cnt r) = newCnt r := fun r => by
      have h : ∃ s : Fin w_cnt, cnt s = cnt r := ⟨r, rfl⟩
      have hch : h.choose = r := hcnt_inj h.choose_spec
      simp only [x', h, ↓reduceDIte, hch]
    have hx'_any : ∀ r, x' (anyAnc r) = 0 := fun r => by
      rw [hx'_out _ (fun ⟨s, hs⟩ => hcnt_any s r hs), hany0 r]
    have hx'_sh : ∀ r, x' (shAnc r) = x (shAnc r) := fun r =>
      hx'_out _ (fun ⟨s, hs⟩ => hcnt_sh s r hs)
    have hx'_nz : x' nz = 0 := by
      rw [hx'_out _ (fun ⟨s, hs⟩ => hnz_cnt s hs.symm), hnz0]
    have hπnz_x' : π_nz x' = Function.update x' nz nzBit := by
      rw [hcl_nz x' hx'_any, hx'_nz]
      simp_rw [hx'_sh]; rfl
    have hact : π_inc (π_nz x) = π_nz x' := by
      funext u
      rw [hπnz_x']
      by_cases hu : u ∈ Set.range cnt
      · obtain ⟨r, rfl⟩ := hu
        rw [Function.update_of_ne (hnz_cnt r).symm, hx'_cnt r]
        have hvec_eq : (fun s => π_inc (π_nz x) (cnt s)) = newCnt := by
          have h1 := hinc_spec.2
          have hcnt_pre : (fun s => π_nz x (cnt s)) = fun s => x (cnt s) := funext fun s => by
            rw [hπnz_x, Function.update_of_ne (hnz_cnt s).symm]
          have hnz_val : (π_nz x nz).val = if ∀ s, x (shAnc s) = 0 then 0 else 1 := by
            rw [hπnz_x, Function.update_self]
            dsimp only [nzBit]
            by_cases hall : ∀ s, x (shAnc s) = 0 <;> simp [hall]
          rw [hcnt_pre, hnz_val] at h1
          have hinv := natToQubitVec_qubitVecToNat (fun s => π_inc (π_nz x) (cnt s))
          rw [h1] at hinv; exact hinv.symm
        exact congrFun hvec_eq r
      · rw [hinc_spec.1 u hu, hπnz_x]
        by_cases hunz : u = nz
        · subst hunz; simp
        · rw [Function.update_of_ne hunz, Function.update_of_ne hunz, hx'_out u hu]
    have hres : ((π_nz.trans π_inc).trans π_nz.symm) x = x' := by
      dsimp only [Equiv.trans_apply]; rw [hact, Equiv.symm_apply_apply]
    rw [hres]
    refine ⟨hx'_out, ?_⟩
    simp_rw [hx'_cnt]
    rw [qubitVecToNat_natToQubitVec, Nat.mod_mod]

/-- Exact 2-gate Clifford+T controlled phase `(-i * sgn(x))` on enable wire `en` (`0` error!). -/
def sgnPhaseWord {N : ℕ} (x : ℝ) (en : Fin N) : List (CliffordTGate N) :=
  if 0 ≤ x then [.Tdag en, .Tdag en] else [.T en, .T en]

lemma sgnPhaseWord_length {N : ℕ} (x : ℝ) (en : Fin N) : (sgnPhaseWord x en).length = 2 := by
  unfold sgnPhaseWord; split_ifs <;> rfl

lemma evalCliffordTWord_sgnPhase {N : ℕ} (x : ℝ) (en : Fin N) :
    evalCliffordTWord (sgnPhaseWord x en) =
      Matrix.diagonal (fun y : QubitVec N =>
        if y en = 1 then (if 0 ≤ x then -Complex.I else Complex.I) else 1) := by
  have ht2 : tGate1Mat * tGate1Mat = Matrix.diagonal ![1, Complex.I] := by
    rw [tGate1Mat, Matrix.diagonal_mul_diagonal]
    congr 1; funext a; fin_cases a
    · simp
    · change Complex.exp (Complex.I * ↑Real.pi / 4) * Complex.exp (Complex.I * ↑Real.pi / 4) = Complex.I
      rw [← Complex.exp_add]
      have hpi : Complex.I * ↑Real.pi / 4 + Complex.I * ↑Real.pi / 4 = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hpi, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
  have htd2 : tDagGate1Mat * tDagGate1Mat = Matrix.diagonal ![1, -Complex.I] := by
    rw [tDagGate1Mat, Matrix.diagonal_mul_diagonal]
    congr 1; funext a; fin_cases a
    · simp
    · change Complex.exp (-Complex.I * ↑Real.pi / 4) * Complex.exp (-Complex.I * ↑Real.pi / 4) = -Complex.I
      rw [← Complex.exp_add]
      have hpi : -Complex.I * ↑Real.pi / 4 + -Complex.I * ↑Real.pi / 4 = -(((Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      rw [hpi, Complex.exp_neg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
  have hlift : ∀ (c : ℂ),
      liftSingleQubitGate en (Matrix.diagonal ![1, c]) =
      Matrix.diagonal (fun y : QubitVec N => if y en = 1 then c else 1) := by
    intro c; ext u v
    simp only [liftSingleQubitGate, Matrix.diagonal_apply]
    by_cases huv : u = v
    · subst huv
      rw [ite_pos' (fun _ _ => rfl)]
      simp only [↓reduceIte]
      rcases qbit_cases' (u en) with h | h <;> simp [h]
    · rw [ite_neg' huv]
      by_cases ho : ∀ j : Fin N, j ≠ en → u j = v j
      · have hne : u en ≠ v en := fun h => huv (funext fun j => by
          by_cases hj : j = en
          · exact hj ▸ h
          · exact ho j hj)
        rw [ite_pos' ho, ite_neg' hne]
      · rw [ite_neg' ho]
  unfold sgnPhaseWord
  split_ifs with hx
  · simp only [evalCliffordTWord, evalCliffordTGate, Matrix.mul_one]
    rw [liftSingleQubitGate_mul, htd2, hlift (-Complex.I)]
  · simp only [evalCliffordTWord, evalCliffordTGate, Matrix.mul_one]
    rw [liftSingleQubitGate_mul, ht2, hlift Complex.I]

/-- Exact Hadamard layer `H^{⊗ w}` on an injective register `reg : Fin w → Fin N` (`w` gates). -/
def hadamardLayerWord {N w : ℕ} (reg : Fin w → Fin N) : List (CliffordTGate N) :=
  (List.finRange w).map fun i => .H (reg i)

lemma hadamardLayerWord_length {N w : ℕ} (reg : Fin w → Fin N) :
    (hadamardLayerWord reg).length = w := by
  simp [hadamardLayerWord]

lemma evalCliffordTWord_hadamardLayer {N w : ℕ} (reg : Fin w → Fin N) (hreg : Function.Injective reg)
    (y x : QubitVec N) :
    evalCliffordTWord (hadamardLayerWord reg) y x =
      if ∀ u : Fin N, u ∉ Set.range reg → y u = x u then
        (((Real.sqrt ((2 ^ w : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) *
          ((-1 : ℂ) ^ (∑ r : Fin w, (y (reg r)).val * (x (reg r)).val))
      else 0 := by
  have hind : ∀ (L : List (Fin w)), L.Nodup →
      ∀ y x : QubitVec N,
        evalCliffordTWord (L.map fun i => .H (reg i)) y x =
          if ∀ u : Fin N, (∀ i ∈ L, u ≠ reg i) → y u = x u then
            (((Real.sqrt ((2 ^ L.length : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) *
              ((-1 : ℂ) ^ ((L.map fun i => (y (reg i)).val * (x (reg i)).val).sum))
          else 0 := by
    intro L hnd
    induction L with
    | nil =>
        intro y x
        simp only [List.map_nil, evalCliffordTWord, Matrix.one_apply, List.length_nil, pow_zero,
          Nat.cast_one, Real.sqrt_one, inv_one, Complex.ofReal_one, List.sum_nil, mul_one]
        by_cases hyx : y = x
        · subst hyx; simp
        · rw [ite_neg' hyx, ite_neg' (fun h => hyx (funext fun u => h u (fun _ hm => (List.not_mem_nil hm).elim)))]
    | cons i0 rest ih =>
        rw [List.nodup_cons] at hnd
        intro y x
        simp only [List.map_cons, evalCliffordTWord, evalCliffordTGate, List.length_cons, List.sum_cons]
        rw [liftSingleQubitGate_mul_left]
        have hih0 := ih hnd.2 (Function.update y (reg i0) 0) x
        have hih1 := ih hnd.2 (Function.update y (reg i0) 1) x
        rw [hih0, hih1]
        have hcond : ∀ b : Qubit,
            (∀ u : Fin N, (∀ i ∈ rest, u ≠ reg i) → Function.update y (reg i0) b u = x u) ↔
            ((∀ u : Fin N, (∀ i ∈ i0 :: rest, u ≠ reg i) → y u = x u) ∧ b = x (reg i0)) := by
          intro b; constructor
          · intro h
            refine ⟨fun u hu => ?_, ?_⟩
            · have hne0 : u ≠ reg i0 := hu i0 List.mem_cons_self
              simpa [Function.update_of_ne hne0] using h u (fun i hi => hu i (List.mem_cons_of_mem _ hi))
            · have hne_r : ∀ i ∈ rest, reg i0 ≠ reg i := fun i hi heq => hnd.1 (hreg heq.symm ▸ hi)
              simpa using h (reg i0) hne_r
          · rintro ⟨ho, hb⟩ u hu
            by_cases hu0 : u = reg i0
            · subst hu0; simpa using hb
            · rw [Function.update_of_ne hu0]
              exact ho u (fun i hi => by rcases List.mem_cons.mp hi with rfl | hi; exact hu0; exact hu i hi)
        have hsum_upd : ∀ b : Qubit,
            (rest.map fun i => (Function.update y (reg i0) b (reg i)).val * (x (reg i)).val).sum =
            (rest.map fun i => (y (reg i)).val * (x (reg i)).val).sum := fun b => by
          congr 1; refine List.map_congr_left fun i hi => ?_
          have hne : reg i ≠ reg i0 := fun h => hnd.1 (hreg h ▸ hi)
          rw [Function.update_of_ne hne]
        have hhad_val : ∀ a b : Qubit,
            hadamard1Mat a b = (((Real.sqrt (2 : ℝ))⁻¹ : ℝ) : ℂ) * (-1 : ℂ) ^ (a.val * b.val) := by
          intro a b; rcases qbit_cases' a with rfl | rfl <;> rcases qbit_cases' b with rfl | rfl <;>
            simp [hadamard1Mat]
        have hsqrt : (((Real.sqrt (2 : ℝ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt ((2 ^ rest.length : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) =
            (((Real.sqrt ((2 ^ (rest.length + 1) : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, ← mul_inv, ← Real.sqrt_mul (by norm_num)]
          congr 3; push_cast; ring
        by_cases ho : ∀ u : Fin N, (∀ i ∈ i0 :: rest, u ≠ reg i) → y u = x u
        · rw [ite_pos' ho]
          rcases qbit_cases' (x (reg i0)) with hx0 | hx0
          · rw [ite_pos' ((hcond 0).mpr ⟨ho, hx0.symm⟩),
              ite_neg' (fun h => by have := ((hcond 1).mp h).2; rw [hx0] at this; exact absurd this (by decide)),
              mul_zero, add_zero, hsum_upd 0, ← hx0, hhad_val, pow_add (-1 : ℂ)]
            have hrearr :
                (((Real.sqrt (2 : ℝ))⁻¹ : ℝ) : ℂ) * (-1 : ℂ) ^ ((y (reg i0)).val * (x (reg i0)).val) *
                  ((((Real.sqrt ((2 ^ rest.length : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) *
                    (-1 : ℂ) ^ (List.map (fun i => (y (reg i)).val * (x (reg i)).val) rest).sum) =
                ((((Real.sqrt (2 : ℝ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt ((2 ^ rest.length : ℕ) : ℝ))⁻¹ : ℝ) : ℂ)) *
                  ((-1 : ℂ) ^ ((y (reg i0)).val * (x (reg i0)).val) *
                    (-1 : ℂ) ^ (List.map (fun i => (y (reg i)).val * (x (reg i)).val) rest).sum) := by ring
            rw [hrearr, hsqrt]
          · rw [ite_neg' (fun h => by have := ((hcond 0).mp h).2; rw [hx0] at this; exact absurd this (by decide)),
              ite_pos' ((hcond 1).mpr ⟨ho, hx0.symm⟩),
              mul_zero, zero_add, hsum_upd 1, ← hx0, hhad_val, pow_add (-1 : ℂ)]
            have hrearr :
                (((Real.sqrt (2 : ℝ))⁻¹ : ℝ) : ℂ) * (-1 : ℂ) ^ ((y (reg i0)).val * (x (reg i0)).val) *
                  ((((Real.sqrt ((2 ^ rest.length : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) *
                    (-1 : ℂ) ^ (List.map (fun i => (y (reg i)).val * (x (reg i)).val) rest).sum) =
                ((((Real.sqrt (2 : ℝ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt ((2 ^ rest.length : ℕ) : ℝ))⁻¹ : ℝ) : ℂ)) *
                  ((-1 : ℂ) ^ ((y (reg i0)).val * (x (reg i0)).val) *
                    (-1 : ℂ) ^ (List.map (fun i => (y (reg i)).val * (x (reg i)).val) rest).sum) := by ring
            rw [hrearr, hsqrt]
        · rw [ite_neg' ho, ite_neg' (fun h => ho ((hcond 0).mp h).1),
            ite_neg' (fun h => ho ((hcond 1).mp h).1), mul_zero, mul_zero, add_zero]
  rw [hadamardLayerWord, hind (List.finRange w) (List.nodup_finRange w) y x]
  have hiff : (∀ u : Fin N, (∀ i ∈ List.finRange w, u ≠ reg i) → y u = x u) ↔
      (∀ u : Fin N, u ∉ Set.range reg → y u = x u) := by
    constructor
    · intro h u hu; exact h u (fun i _ heq => hu ⟨i, heq.symm⟩)
    · intro h u hu; exact h u (fun ⟨i, hi⟩ => hu i (List.mem_finRange i) hi.symm)
  have hsum_nat : ∀ {k : ℕ} (f : Fin k → ℕ), ((List.finRange k).map f).sum = ∑ r : Fin k, f r := by
    intro k; induction k with
    | zero => intro _; simp
    | succ k ih =>
        intro f; rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map, Fin.sum_univ_succ]
        simp only [Function.comp_def]; rw [ih]
  rw [List.length_finRange, hsum_nat]
  by_cases ho : ∀ u : Fin N, u ∉ Set.range reg → y u = x u
  · rw [ite_pos' ho, ite_pos' (hiff.mpr ho)]
  · rw [ite_neg' ho, ite_neg' (mt hiff.mp ho)]

end ReversiblePrimitives

/-! ## Section 2: Compiled Lemma H.6 — Counter-Guarded Reusable Product (`compiledCtrlReusableProdWord`) -/

section CompiledReusableProduct

/-- Total qubit count for the coherent-length counter-guarded reusable product of `m` factors
    sharing `a` auxiliaries on `d` data qubits with length register of `q_len` bits (`m < 2^q_len`). -/
def h6Total (q_len m a d : ℕ) : ℕ :=
  q_len + counterBits m + a + d + a + counterBits m + q_len + (q_len + 1) + 4

/-- Auxiliary qubit count beyond `(lenReg : q_len, data : d)` in `h6Total`. -/
def h6WorkQubits (q_len m a : ℕ) : ℕ :=
  counterBits m + a + a + counterBits m + q_len + (q_len + 1) + 4

/-- Concrete wire layout for coherent-length H.6 on `N = h6Total q_len m a d` qubits. -/
abbrev h6LenEmb (q_len m a d : ℕ) : Fin q_len ↪ Fin (h6Total q_len m a d) :=
  offsetEmb _ 0 q_len (by unfold h6Total; omega)

abbrev h6CntEmb (q_len m a d : ℕ) : Fin (counterBits m) ↪ Fin (h6Total q_len m a d) :=
  offsetEmb _ q_len (counterBits m) (by unfold h6Total; omega)

abbrev h6ShAncEmb (q_len m a d : ℕ) : Fin a ↪ Fin (h6Total q_len m a d) :=
  offsetEmb _ (q_len + counterBits m) a (by unfold h6Total; omega)

abbrev h6DataEmb (q_len m a d : ℕ) : Fin d ↪ Fin (h6Total q_len m a d) :=
  offsetEmb _ (q_len + counterBits m + a) d (by unfold h6Total; omega)

abbrev h6ShDataEmb (q_len m a d : ℕ) : Fin (a + d) ↪ Fin (h6Total q_len m a d) :=
  offsetEmb _ (q_len + counterBits m) (a + d) (by unfold h6Total; omega)

abbrev h6AnyAncEmb (q_len m a d : ℕ) : Fin a ↪ Fin (h6Total q_len m a d) :=
  offsetEmb _ (q_len + counterBits m + a + d) a (by unfold h6Total; omega)

abbrev h6CarryEmb (q_len m a d : ℕ) : Fin (counterBits m) ↪ Fin (h6Total q_len m a d) :=
  offsetEmb _ (q_len + counterBits m + a + d + a) (counterBits m) (by unfold h6Total; omega)

abbrev h6KRegEmb (q_len m a d : ℕ) : Fin q_len ↪ Fin (h6Total q_len m a d) :=
  offsetEmb _ (q_len + counterBits m + a + d + a + counterBits m) q_len (by unfold h6Total; omega)

abbrev h6BorEmb (q_len m a d : ℕ) : Fin (q_len + 1) ↪ Fin (h6Total q_len m a d) :=
  offsetEmb _ (q_len + counterBits m + a + d + a + counterBits m + q_len) (q_len + 1) (by unfold h6Total; omega)

abbrev h6S1 (q_len m a d : ℕ) : Fin (h6Total q_len m a d) :=
  ⟨q_len + counterBits m + a + d + a + counterBits m + q_len + (q_len + 1), by unfold h6Total; omega⟩

abbrev h6S2 (q_len m a d : ℕ) : Fin (h6Total q_len m a d) :=
  ⟨q_len + counterBits m + a + d + a + counterBits m + q_len + (q_len + 1) + 1, by unfold h6Total; omega⟩

abbrev h6En (q_len m a d : ℕ) : Fin (h6Total q_len m a d) :=
  ⟨q_len + counterBits m + a + d + a + counterBits m + q_len + (q_len + 1) + 2, by unfold h6Total; omega⟩

abbrev h6Nz (q_len m a d : ℕ) : Fin (h6Total q_len m a d) :=
  ⟨q_len + counterBits m + a + d + a + counterBits m + q_len + (q_len + 1) + 3, by unfold h6Total; omega⟩

lemma h6En_ne_shData (q_len m a d : ℕ) (r : Fin (a + d)) :
    h6En q_len m a d ≠ h6ShDataEmb q_len m a d r :=
  offsetEmb_ne_wire _ _ (Or.inr (by omega)) r

/-- Clean-scratch predicate on `QubitVec (h6Total q_len m a d)`: all H.6 temporary ancillas are `0`. -/
abbrev h6ScratchClean {q_len m a d : ℕ} (x : QubitVec (h6Total q_len m a d)) : Prop :=
  (∀ r, x (h6AnyAncEmb q_len m a d r) = 0) ∧
  (∀ r, x (h6CarryEmb q_len m a d r) = 0) ∧
  (∀ r, x (h6KRegEmb q_len m a d r) = 0) ∧
  (∀ r, x (h6BorEmb q_len m a d r) = 0) ∧
  x (h6S1 q_len m a d) = 0 ∧
  x (h6S2 q_len m a d) = 0 ∧
  x (h6En q_len m a d) = 0 ∧
  x (h6Nz q_len m a d) = 0

/-- Exact counter-guard word specialized to the H.6 layout. -/
def h6CounterGuardWord (q_len m a d : ℕ) : List (CliffordTGate (h6Total q_len m a d)) :=
  counterGuardWord a (counterBits m)
    (h6ShAncEmb q_len m a d) (h6AnyAncEmb q_len m a d)
    (h6CntEmb q_len m a d) (h6CarryEmb q_len m a d) (h6Nz q_len m a d)
    (offsetEmb_disj _ _ (Or.inl (by omega)))
    (h6AnyAncEmb q_len m a d).injective
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (h6CntEmb q_len m a d).injective
    (h6CarryEmb q_len m a d).injective
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (offsetEmb_disj _ _ (Or.inl (by omega)))

/-- Exact constant-comparison word `h6En ⊕= 1_{k < h6Len}` specialized to the H.6 layout. -/
def h6LtConstWord (q_len m a d k : ℕ) : List (CliffordTGate (h6Total q_len m a d)) :=
  ltConstWord q_len k (h6KRegEmb q_len m a d) (h6LenEmb q_len m a d) (h6En q_len m a d)
    (h6BorEmb q_len m a d) (h6S1 q_len m a d) (h6S2 q_len m a d)
    (h6BorEmb q_len m a d).injective
    (offsetEmb_disj _ _ (Or.inl (by omega)))
    (offsetEmb_disj _ _ (Or.inl (by omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))

/-- Single step `k : Fin m` of the compiled coherent-length counter-guarded product. -/
def h6StepWord {q_len m a d : ℕ}
    (w_ctrl : Fin m → List (CliffordTGate (h6Total q_len m a d))) (k : Fin m) :
    List (CliffordTGate (h6Total q_len m a d)) :=
  let w_lt := h6LtConstWord q_len m a d k.val
  h6CounterGuardWord q_len m a d ++ adjointCliffordTWord w_lt ++ w_ctrl k ++ w_lt

/-- **Compiled coherent-length counter-guarded reusable product word (`compiledCtrlReusableProdWord`):**
    Executes steps `k = 0, 1, ..., m - 1` (so step `0` is rightmost = applied first!), applying
    `w_ctrl k` iff `k < qubitVecToNat h6Len` and incrementing `h6Cnt` whenever `h6ShAnc ≠ 0`. -/
def compiledCtrlReusableProdWord {q_len m a d : ℕ}
    (w_ctrl : Fin m → List (CliffordTGate (h6Total q_len m a d))) :
    List (CliffordTGate (h6Total q_len m a d)) :=
  (List.finRange m).reverse.flatMap (h6StepWord w_ctrl)

lemma compiledCtrlReusableProdWord_length_le {q_len m a d : ℕ}
    (w_ctrl : Fin m → List (CliffordTGate (h6Total q_len m a d))) (G_ctrl : ℕ)
    (hG : ∀ k, (w_ctrl k).length ≤ G_ctrl) :
    (compiledCtrlReusableProdWord w_ctrl).length ≤
      m * (G_ctrl + 120 * q_len + 108 * a + 31 * counterBits m + 26) := by
  have hstep : ∀ k ∈ (List.finRange m).reverse,
      (h6StepWord w_ctrl k).length ≤ G_ctrl + 120 * q_len + 108 * a + 31 * counterBits m + 26 := by
    intro k _
    have hcg : (h6CounterGuardWord q_len m a d).length ≤ 108 * a + 31 * counterBits m + 24 :=
      counterGuardWord_length_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    have hlt : (h6LtConstWord q_len m a d k.val).length ≤ 60 * q_len + 1 :=
      ltConstWord_length_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    have hwc := hG k
    simp only [h6StepWord, List.length_append, adjointCliffordTWord_length]
    omega
  have h1 := list_length_flatMap_le' (List.finRange m).reverse (h6StepWord w_ctrl) _ hstep
  simpa [compiledCtrlReusableProdWord, List.length_reverse, List.length_finRange] using h1

private lemma h6CounterGuard_eval (q_len m a d : ℕ) :
    ∃ π : QubitVec (h6Total q_len m a d) ≃ QubitVec (h6Total q_len m a d),
      evalCliffordTWord (h6CounterGuardWord q_len m a d) = permMat π ∧
      ∀ x : QubitVec (h6Total q_len m a d),
        (∀ r, x (h6AnyAncEmb q_len m a d r) = 0) →
        (∀ r, x (h6CarryEmb q_len m a d r) = 0) →
        x (h6Nz q_len m a d) = 0 →
        (∀ u, u ∉ Set.range (h6CntEmb q_len m a d) → π x u = x u) ∧
        qubitVecToNat (fun r => π x (h6CntEmb q_len m a d r)) =
          (qubitVecToNat (fun r => x (h6CntEmb q_len m a d r)) +
            if ∀ r, x (h6ShAncEmb q_len m a d r) = 0 then 0 else 1) % 2 ^ counterBits m :=
  evalCliffordTWord_counterGuard a (counterBits m)
    (h6ShAncEmb q_len m a d) (h6AnyAncEmb q_len m a d)
    (h6CntEmb q_len m a d) (h6CarryEmb q_len m a d) (h6Nz q_len m a d)
    (offsetEmb_disj _ _ (Or.inl (by omega)))
    (h6AnyAncEmb q_len m a d).injective
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (h6CntEmb q_len m a d).injective
    (h6CarryEmb q_len m a d).injective
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (offsetEmb_disj _ _ (Or.inl (by omega)))
    (offsetEmb_disj _ _ (Or.inl (by omega)))
    (offsetEmb_disj _ _ (Or.inl (by omega)))

private lemma h6LtConst_eval (q_len m a d k : ℕ) (hk : k < 2 ^ q_len) :
    ∃ π : QubitVec (h6Total q_len m a d) ≃ QubitVec (h6Total q_len m a d),
      evalCliffordTWord (h6LtConstWord q_len m a d k) = permMat π ∧
      ∀ x : QubitVec (h6Total q_len m a d),
        (∀ r, x (h6KRegEmb q_len m a d r) = 0) →
        (∀ s, x (h6BorEmb q_len m a d s) = 0) →
        x (h6S1 q_len m a d) = 0 →
        x (h6S2 q_len m a d) = 0 →
        π x = Function.update x (h6En q_len m a d)
          (if k < qubitVecToNat (fun i => x (h6LenEmb q_len m a d i)) then
            1 - x (h6En q_len m a d) else x (h6En q_len m a d)) :=
  evalCliffordTWord_ltConst q_len k hk
    (h6KRegEmb q_len m a d) (h6LenEmb q_len m a d) (h6En q_len m a d)
    (h6BorEmb q_len m a d) (h6S1 q_len m a d) (h6S2 q_len m a d)
    (h6KRegEmb q_len m a d).injective (h6BorEmb q_len m a d).injective
    (offsetEmb_disj _ _ (Or.inr (by omega)))
    (offsetEmb_disj _ _ (Or.inl (by omega)))
    (offsetEmb_disj _ _ (Or.inl (by omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
    (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)

private lemma h6_wire_cases {q_len m a d : ℕ} (u : Fin (h6Total q_len m a d)) :
    (∃ r, u = h6LenEmb q_len m a d r) ∨
    (∃ r, u = h6CntEmb q_len m a d r) ∨
    (∃ r, u = h6ShAncEmb q_len m a d r) ∨
    (∃ r, u = h6DataEmb q_len m a d r) ∨
    (∃ r, u = h6AnyAncEmb q_len m a d r) ∨
    (∃ r, u = h6CarryEmb q_len m a d r) ∨
    (∃ r, u = h6KRegEmb q_len m a d r) ∨
    (∃ r, u = h6BorEmb q_len m a d r) ∨
    u = h6S1 q_len m a d ∨ u = h6S2 q_len m a d ∨
    u = h6En q_len m a d ∨ u = h6Nz q_len m a d := by
  have hu := u.isLt; unfold h6Total at hu
  by_cases h1 : u.val < q_len
  · left; exact ⟨⟨u.val, h1⟩, Fin.ext (by rw [h6LenEmb, offsetEmb_apply]; simp)⟩
  · right; by_cases h2 : u.val < q_len + counterBits m
    · left; exact ⟨⟨u.val - q_len, by omega⟩, Fin.ext (by rw [h6CntEmb, offsetEmb_apply]; simp; omega)⟩
    · right; by_cases h3 : u.val < q_len + counterBits m + a
      · left; exact ⟨⟨u.val - (q_len + counterBits m), by omega⟩, Fin.ext (by rw [h6ShAncEmb, offsetEmb_apply]; simp; omega)⟩
      · right; by_cases h4 : u.val < q_len + counterBits m + a + d
        · left; exact ⟨⟨u.val - (q_len + counterBits m + a), by omega⟩, Fin.ext (by rw [h6DataEmb, offsetEmb_apply]; simp; omega)⟩
        · right; by_cases h5 : u.val < q_len + counterBits m + a + d + a
          · left; exact ⟨⟨u.val - (q_len + counterBits m + a + d), by omega⟩, Fin.ext (by rw [h6AnyAncEmb, offsetEmb_apply]; simp; omega)⟩
          · right; by_cases h6 : u.val < q_len + counterBits m + a + d + a + counterBits m
            · left; exact ⟨⟨u.val - (q_len + counterBits m + a + d + a), by omega⟩, Fin.ext (by rw [h6CarryEmb, offsetEmb_apply]; simp; omega)⟩
            · right; by_cases h7 : u.val < q_len + counterBits m + a + d + a + counterBits m + q_len
              · left; exact ⟨⟨u.val - (q_len + counterBits m + a + d + a + counterBits m), by omega⟩, Fin.ext (by rw [h6KRegEmb, offsetEmb_apply]; simp; omega)⟩
              · right; by_cases h8 : u.val < q_len + counterBits m + a + d + a + counterBits m + q_len + (q_len + 1)
                · left; exact ⟨⟨u.val - (q_len + counterBits m + a + d + a + counterBits m + q_len), by omega⟩, Fin.ext (by rw [h6BorEmb, offsetEmb_apply]; simp; omega)⟩
                · right
                  by_cases hs1 : u.val = q_len + counterBits m + a + d + a + counterBits m + q_len + (q_len + 1)
                  · left; exact Fin.ext hs1
                  · right; by_cases hs2 : u.val = q_len + counterBits m + a + d + a + counterBits m + q_len + (q_len + 1) + 1
                    · left; exact Fin.ext hs2
                    · right; by_cases hen : u.val = q_len + counterBits m + a + d + a + counterBits m + q_len + (q_len + 1) + 2
                      · left; exact Fin.ext hen
                      · right; exact Fin.ext (by dsimp only; omega)

/-- Exact step target unitary for H.6 step `k : Fin m` given exact unitaries
    `U : Fin m → Matrix (QubitVec (a + d)) (QubitVec (a + d)) ℂ`. -/
def h6StepTarget {q_len m a d : ℕ} (hq : m < 2 ^ q_len)
    (U : Fin m → Matrix (QubitVec (a + d)) (QubitVec (a + d)) ℂ) (k : Fin m) :
    Matrix (QubitVec (h6Total q_len m a d)) (QubitVec (h6Total q_len m a d)) ℂ :=
  let π_cg := Classical.choose (h6CounterGuard_eval q_len m a d)
  let π_lt := Classical.choose (h6LtConst_eval q_len m a d k.val (lt_trans k.isLt hq))
  permMat π_cg *
    ((permMat π_lt)ᴴ *
      ctrlEmbeddedMat (h6En q_len m a d) (h6ShDataEmb q_len m a d) (U k) *
      permMat π_lt)

/-- Exact full target unitary of `compiledCtrlReusableProdWord`. -/
def compiledCtrlReusableProdTarget {q_len m a d : ℕ} (hq : m < 2 ^ q_len)
    (U : Fin m → Matrix (QubitVec (a + d)) (QubitVec (a + d)) ℂ) :
    Matrix (QubitVec (h6Total q_len m a d)) (QubitVec (h6Total q_len m a d)) ℂ :=
  ((List.finRange m).reverse.map (h6StepTarget hq U)).prod

/-- Exact matrix entry of `h6StepTarget hq U k` when input `x` has clean H.6 scratch ancillas! -/
private lemma h6StepTarget_entry_clean {q_len m a d : ℕ} (hq : m < 2 ^ q_len)
    (U : Fin m → Matrix (QubitVec (a + d)) (QubitVec (a + d)) ℂ) (k : Fin m)
    (x y : QubitVec (h6Total q_len m a d)) (hx : h6ScratchClean x) :
    h6StepTarget hq U k y x =
      if h6ScratchClean y ∧
         (∀ r, y (h6LenEmb q_len m a d r) = x (h6LenEmb q_len m a d r)) ∧
         qubitVecToNat (fun r => y (h6CntEmb q_len m a d r)) =
           (qubitVecToNat (fun r => x (h6CntEmb q_len m a d r)) +
             if ∀ r, y (h6ShAncEmb q_len m a d r) = 0 then 0 else 1) % 2 ^ counterBits m then
        if k.val < qubitVecToNat (fun r => x (h6LenEmb q_len m a d r)) then
          U k (fun r => y (h6ShDataEmb q_len m a d r)) (fun r => x (h6ShDataEmb q_len m a d r))
        else if (fun r => y (h6ShDataEmb q_len m a d r)) = fun r => x (h6ShDataEmb q_len m a d r) then 1 else 0
      else 0 := by
  classical
  set π_cg := Classical.choose (h6CounterGuard_eval q_len m a d)
  set π_lt := Classical.choose (h6LtConst_eval q_len m a d k.val (lt_trans k.isLt hq))
  have hcg_cl := (Classical.choose_spec (h6CounterGuard_eval q_len m a d)).2
  have hlt_cl := (Classical.choose_spec (h6LtConst_eval q_len m a d k.val (lt_trans k.isLt hq))).2
  change (permMat π_cg *
    ((permMat π_lt)ᴴ * ctrlEmbeddedMat (h6En q_len m a d) (h6ShDataEmb q_len m a d) (U k) * permMat π_lt)) y x = _
  rw [Matrix.mul_apply, Finset.sum_eq_single (π_cg.symm y)]
  · simp only [permMat, Equiv.apply_symm_apply, ↓reduceIte, one_mul, permMat_conj_apply]
    set z := π_cg.symm y
    have hy_eq : y = π_cg z := (Equiv.apply_symm_apply π_cg y).symm
    have hπlt_x : π_lt x = Function.update x (h6En q_len m a d)
        (if k.val < qubitVecToNat (fun r => x (h6LenEmb q_len m a d r)) then 1 else 0) := by
      rw [hlt_cl x hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2.1 hx.2.2.2.2.2.1, hx.2.2.2.2.2.2.1]; rfl
    have hlt_pres : ∀ v : QubitVec (h6Total q_len m a d),
        ((∀ r, v (h6KRegEmb q_len m a d r) = 0) ∧ (∀ r, v (h6BorEmb q_len m a d r) = 0) ∧
          v (h6S1 q_len m a d) = 0 ∧ v (h6S2 q_len m a d) = 0) →
        ((∀ r, π_lt v (h6KRegEmb q_len m a d r) = 0) ∧ (∀ r, π_lt v (h6BorEmb q_len m a d r) = 0) ∧
          π_lt v (h6S1 q_len m a d) = 0 ∧ π_lt v (h6S2 q_len m a d) = 0) := by
      intro v hv
      rw [hlt_cl v hv.1 hv.2.1 hv.2.2.1 hv.2.2.2]
      refine ⟨fun r => by rw [Function.update_of_ne (offsetEmb_ne_wire _ _ (Or.inr (by omega)) r).symm]; exact hv.1 r,
        fun r => by rw [Function.update_of_ne (offsetEmb_ne_wire _ _ (Or.inr (by omega)) r).symm]; exact hv.2.1 r,
        by rw [Function.update_of_ne (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)]; exact hv.2.2.1,
        by rw [Function.update_of_ne (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)]; exact hv.2.2.2⟩
    have hlt_inv : ∀ v : QubitVec (h6Total q_len m a d),
        ((∀ r, π_lt v (h6KRegEmb q_len m a d r) = 0) ∧ (∀ r, π_lt v (h6BorEmb q_len m a d r) = 0) ∧
          π_lt v (h6S1 q_len m a d) = 0 ∧ π_lt v (h6S2 q_len m a d) = 0) →
        ((∀ r, v (h6KRegEmb q_len m a d r) = 0) ∧ (∀ r, v (h6BorEmb q_len m a d r) = 0) ∧
          v (h6S1 q_len m a d) = 0 ∧ v (h6S2 q_len m a d) = 0) := by
      intro v hv
      let S : Finset (QubitVec (h6Total q_len m a d)) := Finset.univ.filter fun u =>
        (∀ r, u (h6KRegEmb q_len m a d r) = 0) ∧ (∀ r, u (h6BorEmb q_len m a d r) = 0) ∧
        u (h6S1 q_len m a d) = 0 ∧ u (h6S2 q_len m a d) = 0
      have hsub : S.image π_lt ⊆ S := by
        intro u hu; rw [Finset.mem_image] at hu; obtain ⟨w, hw, rfl⟩ := hu
        rw [Finset.mem_filter] at hw ⊢; exact ⟨Finset.mem_univ _, hlt_pres w hw.2⟩
      have heq : S.image π_lt = S := Finset.eq_of_subset_of_card_le hsub
        (Finset.card_image_of_injective S π_lt.injective).ge
      have hmem : π_lt v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
      rw [← heq, Finset.mem_image] at hmem
      obtain ⟨w, hw, hweq⟩ := hmem
      have hvw : w = v := π_lt.injective hweq
      subst hvw; exact (Finset.mem_filter.mp hw).2
    have hout_iff : (∀ u : Fin (h6Total q_len m a d), u ∉ Set.range (h6ShDataEmb q_len m a d) → z u = x u) ↔
        (h6ScratchClean z ∧
          (∀ r, z (h6LenEmb q_len m a d r) = x (h6LenEmb q_len m a d r)) ∧
          (∀ r, z (h6CntEmb q_len m a d r) = x (h6CntEmb q_len m a d r))) := by
      constructor
      · intro ho
        refine ⟨⟨fun r => by rw [ho _ (fun ⟨s, hs⟩ => offsetEmb_disj _ _ (Or.inl (by omega)) s r hs)]; exact hx.1 r,
          fun r => by rw [ho _ (fun ⟨s, hs⟩ => offsetEmb_disj _ _ (Or.inl (by omega)) s r hs)]; exact hx.2.1 r,
          fun r => by rw [ho _ (fun ⟨s, hs⟩ => offsetEmb_disj _ _ (Or.inl (by omega)) s r hs)]; exact hx.2.2.1 r,
          fun r => by rw [ho _ (fun ⟨s, hs⟩ => offsetEmb_disj _ _ (Or.inl (by omega)) s r hs)]; exact hx.2.2.2.1 r,
          by rw [ho _ (fun ⟨s, hs⟩ => offsetEmb_ne_wire _ _ (Or.inr (by omega)) s hs.symm)]; exact hx.2.2.2.2.1,
          by rw [ho _ (fun ⟨s, hs⟩ => offsetEmb_ne_wire _ _ (Or.inr (by omega)) s hs.symm)]; exact hx.2.2.2.2.2.1,
          by rw [ho _ (fun ⟨s, hs⟩ => offsetEmb_ne_wire _ _ (Or.inr (by omega)) s hs.symm)]; exact hx.2.2.2.2.2.2.1,
          by rw [ho _ (fun ⟨s, hs⟩ => offsetEmb_ne_wire _ _ (Or.inr (by omega)) s hs.symm)]; exact hx.2.2.2.2.2.2.2⟩,
          fun r => ho _ (fun ⟨s, hs⟩ => offsetEmb_disj _ _ (Or.inr (by omega)) s r hs),
          fun r => ho _ (fun ⟨s, hs⟩ => offsetEmb_disj _ _ (Or.inr (by omega)) s r hs)⟩
      · rintro ⟨hz, hlen, hcnt⟩ u hu
        rcases h6_wire_cases u with ⟨r, rfl⟩ | ⟨r, rfl⟩ | ⟨r, rfl⟩ | ⟨r, rfl⟩ | ⟨r, rfl⟩ | ⟨r, rfl⟩ |
          ⟨r, rfl⟩ | ⟨r, rfl⟩ | rfl | rfl | rfl | rfl
        · exact hlen r
        · exact hcnt r
        · exact False.elim (hu ⟨⟨r.val, by omega⟩, Fin.ext (by rw [offsetEmb_apply, offsetEmb_apply])⟩)
        · exact False.elim (hu ⟨⟨a + r.val, by omega⟩, Fin.ext (by rw [offsetEmb_apply, offsetEmb_apply]; dsimp only; omega)⟩)
        · rw [hz.1, hx.1]
        · rw [hz.2.1, hx.2.1]
        · rw [hz.2.2.1, hx.2.2.1]
        · rw [hz.2.2.2.1, hx.2.2.2.1]
        · rw [hz.2.2.2.2.1, hx.2.2.2.2.1]
        · rw [hz.2.2.2.2.2.1, hx.2.2.2.2.2.1]
        · rw [hz.2.2.2.2.2.2.1, hx.2.2.2.2.2.2.1]
        · rw [hz.2.2.2.2.2.2.2, hx.2.2.2.2.2.2.2]
    have hy_iff_z :
        (h6ScratchClean y ∧
          (∀ r, y (h6LenEmb q_len m a d r) = x (h6LenEmb q_len m a d r)) ∧
          qubitVecToNat (fun r => y (h6CntEmb q_len m a d r)) =
            (qubitVecToNat (fun r => x (h6CntEmb q_len m a d r)) +
              if ∀ r, y (h6ShAncEmb q_len m a d r) = 0 then 0 else 1) % 2 ^ counterBits m) ↔
        (∀ u : Fin (h6Total q_len m a d), u ∉ Set.range (h6ShDataEmb q_len m a d) → z u = x u) := by
      have hcg_pres : ∀ v : QubitVec (h6Total q_len m a d),
          ((∀ r, v (h6AnyAncEmb q_len m a d r) = 0) ∧ (∀ r, v (h6CarryEmb q_len m a d r) = 0) ∧
            v (h6Nz q_len m a d) = 0) →
          ((∀ r, π_cg v (h6AnyAncEmb q_len m a d r) = 0) ∧ (∀ r, π_cg v (h6CarryEmb q_len m a d r) = 0) ∧
            π_cg v (h6Nz q_len m a d) = 0) := by
        intro v hv
        have hsp := (hcg_cl v hv.1 hv.2.1 hv.2.2).1
        refine ⟨fun r => by rw [hsp _ (fun ⟨s, hs⟩ => offsetEmb_disj _ _ (Or.inl (by omega)) s r hs)]; exact hv.1 r,
          fun r => by rw [hsp _ (fun ⟨s, hs⟩ => offsetEmb_disj _ _ (Or.inl (by omega)) s r hs)]; exact hv.2.1 r,
          by rw [hsp _ (fun ⟨s, hs⟩ => offsetEmb_ne_wire _ _ (Or.inr (by omega)) s hs.symm)]; exact hv.2.2⟩
      have hcg_inv : ∀ v : QubitVec (h6Total q_len m a d),
          ((∀ r, π_cg v (h6AnyAncEmb q_len m a d r) = 0) ∧ (∀ r, π_cg v (h6CarryEmb q_len m a d r) = 0) ∧
            π_cg v (h6Nz q_len m a d) = 0) →
          ((∀ r, v (h6AnyAncEmb q_len m a d r) = 0) ∧ (∀ r, v (h6CarryEmb q_len m a d r) = 0) ∧
            v (h6Nz q_len m a d) = 0) := by
        intro v hv
        let S : Finset (QubitVec (h6Total q_len m a d)) := Finset.univ.filter fun u =>
          (∀ r, u (h6AnyAncEmb q_len m a d r) = 0) ∧ (∀ r, u (h6CarryEmb q_len m a d r) = 0) ∧
          u (h6Nz q_len m a d) = 0
        have hsub : S.image π_cg ⊆ S := by
          intro u hu; rw [Finset.mem_image] at hu; obtain ⟨w, hw, rfl⟩ := hu
          rw [Finset.mem_filter] at hw ⊢; exact ⟨Finset.mem_univ _, hcg_pres w hw.2⟩
        have heq : S.image π_cg = S := Finset.eq_of_subset_of_card_le hsub
          (Finset.card_image_of_injective S π_cg.injective).ge
        have hmem : π_cg v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
        rw [← heq, Finset.mem_image] at hmem
        obtain ⟨w, hw, hweq⟩ := hmem
        have hvw : w = v := π_cg.injective hweq
        subst hvw; exact (Finset.mem_filter.mp hw).2
      rw [hout_iff]
      constructor
      · rintro ⟨hy_cl, hy_len, hy_cnt⟩
        have hz_3 : (∀ r, z (h6AnyAncEmb q_len m a d r) = 0) ∧
            (∀ r, z (h6CarryEmb q_len m a d r) = 0) ∧ z (h6Nz q_len m a d) = 0 :=
          hcg_inv z ⟨by simpa [← hy_eq] using hy_cl.1, by simpa [← hy_eq] using hy_cl.2.1,
            by simpa [← hy_eq] using hy_cl.2.2.2.2.2.2.2⟩
        have hsp := hcg_cl z hz_3.1 hz_3.2.1 hz_3.2.2
        have hnot_cnt : ∀ u : Fin (h6Total q_len m a d), u ∉ Set.range (h6CntEmb q_len m a d) → y u = z u :=
          fun u hu => by rw [hy_eq]; exact hsp.1 u hu
        have hz_sh : ∀ r, z (h6ShAncEmb q_len m a d r) = y (h6ShAncEmb q_len m a d r) := fun r =>
          (hnot_cnt _ (fun ⟨s, hs⟩ => offsetEmb_disj _ _ (Or.inl (by omega)) s r hs)).symm
        have hz_cl : h6ScratchClean z := ⟨hz_3.1, hz_3.2.1,
          fun r => by rw [← hnot_cnt _ (fun ⟨s, hs⟩ => offsetEmb_disj _ _ (Or.inl (by omega)) s r hs)]; exact hy_cl.2.2.1 r,
          fun r => by rw [← hnot_cnt _ (fun ⟨s, hs⟩ => offsetEmb_disj _ _ (Or.inl (by omega)) s r hs)]; exact hy_cl.2.2.2.1 r,
          by rw [← hnot_cnt _ (fun ⟨s, hs⟩ => offsetEmb_ne_wire _ _ (Or.inr (by omega)) s hs.symm)]; exact hy_cl.2.2.2.2.1,
          by rw [← hnot_cnt _ (fun ⟨s, hs⟩ => offsetEmb_ne_wire _ _ (Or.inr (by omega)) s hs.symm)]; exact hy_cl.2.2.2.2.2.1,
          by rw [← hnot_cnt _ (fun ⟨s, hs⟩ => offsetEmb_ne_wire _ _ (Or.inr (by omega)) s hs.symm)]; exact hy_cl.2.2.2.2.2.2.1,
          hz_3.2.2⟩
        have hz_len : ∀ r, z (h6LenEmb q_len m a d r) = x (h6LenEmb q_len m a d r) := fun r => by
          rw [← hnot_cnt _ (fun ⟨s, hs⟩ => offsetEmb_disj _ _ (Or.inr (by omega)) s r hs)]; exact hy_len r
        have hz_cnt_nat : qubitVecToNat (fun r => z (h6CntEmb q_len m a d r)) =
            qubitVecToNat (fun r => x (h6CntEmb q_len m a d r)) := by
          have h1 : qubitVecToNat (fun r => π_cg z (h6CntEmb q_len m a d r)) =
              (qubitVecToNat (fun r => z (h6CntEmb q_len m a d r)) +
                if ∀ r, z (h6ShAncEmb q_len m a d r) = 0 then 0 else 1) % 2 ^ counterBits m := hsp.2
          rw [← hy_eq] at h1
          simp_rw [hz_sh] at h1
          rw [hy_cnt] at h1
          set A := qubitVecToNat (fun r => x (h6CntEmb q_len m a d r))
          set B := qubitVecToNat (fun r => z (h6CntEmb q_len m a d r))
          set c := if ∀ r, y (h6ShAncEmb q_len m a d r) = 0 then 0 else 1
          have hA : A < 2 ^ counterBits m := qubitVecToNat_lt _
          have hB : B < 2 ^ counterBits m := qubitVecToNat_lt _
          have hc_le : c ≤ 1 := by dsimp only [c]; split_ifs <;> omega
          have h2pos : 1 ≤ 2 ^ counterBits m := Nat.one_le_pow _ 2 (by norm_num)
          by_cases hc0 : c = 0
          · rw [hc0, add_zero, add_zero, Nat.mod_eq_of_lt hA, Nat.mod_eq_of_lt hB] at h1; exact h1.symm
          · have hc1 : c = 1 := by omega
            rw [hc1] at h1
            by_cases hA1 : A + 1 < 2 ^ counterBits m <;> by_cases hB1 : B + 1 < 2 ^ counterBits m
            · rw [Nat.mod_eq_of_lt hA1, Nat.mod_eq_of_lt hB1] at h1; omega
            · have hBe : B + 1 = 2 ^ counterBits m := by omega
              rw [Nat.mod_eq_of_lt hA1, hBe, Nat.mod_self] at h1; omega
            · have hAe : A + 1 = 2 ^ counterBits m := by omega
              rw [hAe, Nat.mod_self, Nat.mod_eq_of_lt hB1] at h1; omega
            · omega
        have hz_cnt : ∀ r, z (h6CntEmb q_len m a d r) = x (h6CntEmb q_len m a d r) := fun r => by
          have h1 := natToQubitVec_qubitVecToNat (fun s => z (h6CntEmb q_len m a d s))
          have h2 := natToQubitVec_qubitVecToNat (fun s => x (h6CntEmb q_len m a d s))
          rw [hz_cnt_nat] at h1; exact congrFun (h1.symm.trans h2) r
        exact ⟨hz_cl, hz_len, hz_cnt⟩
      · rintro ⟨hz_cl, hz_len, hz_cnt⟩
        have hsp := hcg_cl z hz_cl.1 hz_cl.2.1 hz_cl.2.2.2.2.2.2.2
        have hnot_cnt : ∀ u : Fin (h6Total q_len m a d), u ∉ Set.range (h6CntEmb q_len m a d) → y u = z u :=
          fun u hu => by rw [hy_eq]; exact hsp.1 u hu
        have hy_sh : ∀ r, y (h6ShAncEmb q_len m a d r) = z (h6ShAncEmb q_len m a d r) := fun r =>
          hnot_cnt _ (fun ⟨s, hs⟩ => offsetEmb_disj _ _ (Or.inl (by omega)) s r hs)
        refine ⟨⟨fun r => by rw [hnot_cnt _ (fun ⟨s, hs⟩ => offsetEmb_disj _ _ (Or.inl (by omega)) s r hs)]; exact hz_cl.1 r,
          fun r => by rw [hnot_cnt _ (fun ⟨s, hs⟩ => offsetEmb_disj _ _ (Or.inl (by omega)) s r hs)]; exact hz_cl.2.1 r,
          fun r => by rw [hnot_cnt _ (fun ⟨s, hs⟩ => offsetEmb_disj _ _ (Or.inl (by omega)) s r hs)]; exact hz_cl.2.2.1 r,
          fun r => by rw [hnot_cnt _ (fun ⟨s, hs⟩ => offsetEmb_disj _ _ (Or.inl (by omega)) s r hs)]; exact hz_cl.2.2.2.1 r,
          by rw [hnot_cnt _ (fun ⟨s, hs⟩ => offsetEmb_ne_wire _ _ (Or.inr (by omega)) s hs.symm)]; exact hz_cl.2.2.2.2.1,
          by rw [hnot_cnt _ (fun ⟨s, hs⟩ => offsetEmb_ne_wire _ _ (Or.inr (by omega)) s hs.symm)]; exact hz_cl.2.2.2.2.2.1,
          by rw [hnot_cnt _ (fun ⟨s, hs⟩ => offsetEmb_ne_wire _ _ (Or.inr (by omega)) s hs.symm)]; exact hz_cl.2.2.2.2.2.2.1,
          by rw [hnot_cnt _ (fun ⟨s, hs⟩ => offsetEmb_ne_wire _ _ (Or.inr (by omega)) s hs.symm)]; exact hz_cl.2.2.2.2.2.2.2⟩,
          fun r => by rw [hnot_cnt _ (fun ⟨s, hs⟩ => offsetEmb_disj _ _ (Or.inr (by omega)) s r hs)]; exact hz_len r,
          by
            have h2 : qubitVecToNat (fun r => π_cg z (h6CntEmb q_len m a d r)) =
                (qubitVecToNat (fun r => z (h6CntEmb q_len m a d r)) +
                  if ∀ r, z (h6ShAncEmb q_len m a d r) = 0 then 0 else 1) % 2 ^ counterBits m := hsp.2
            rw [← hy_eq] at h2
            simp_rw [← hy_sh, hz_cnt] at h2
            exact h2⟩
    by_cases hcond_y : h6ScratchClean y ∧
        (∀ r, y (h6LenEmb q_len m a d r) = x (h6LenEmb q_len m a d r)) ∧
        qubitVecToNat (fun r => y (h6CntEmb q_len m a d r)) =
          (qubitVecToNat (fun r => x (h6CntEmb q_len m a d r)) +
            if ∀ r, y (h6ShAncEmb q_len m a d r) = 0 then 0 else 1) % 2 ^ counterBits m
    · rw [ite_pos' hcond_y]
      have ho_z := hy_iff_z.mp hcond_y
      have hz_part := hout_iff.mp ho_z
      have hsp_cg := hcg_cl z hz_part.1.1 hz_part.1.2.1 hz_part.1.2.2.2.2.2.2.2
      have hsh_yz : (fun r => z (h6ShDataEmb q_len m a d r)) = fun r => y (h6ShDataEmb q_len m a d r) :=
        funext fun r => by rw [hy_eq]; exact (hsp_cg.1 _ (fun ⟨s, hs⟩ => offsetEmb_disj _ _ (Or.inl (by omega)) s r hs)).symm
      have hπlt_z : π_lt z = Function.update z (h6En q_len m a d)
          (if k.val < qubitVecToNat (fun r => x (h6LenEmb q_len m a d r)) then 1 else 0) := by
        rw [hlt_cl z hz_part.1.2.2.1 hz_part.1.2.2.2.1 hz_part.1.2.2.2.2.1 hz_part.1.2.2.2.2.2.1,
          hz_part.1.2.2.2.2.2.2.1]
        simp_rw [hz_part.2.1]; rfl
      have ho_lt : ∀ u : Fin (h6Total q_len m a d), u ∉ Set.range (h6ShDataEmb q_len m a d) →
          π_lt z u = π_lt x u := fun u hu => by
        rw [hπlt_z, hπlt_x]
        by_cases huen : u = h6En q_len m a d
        · subst huen; simp
        · rw [Function.update_of_ne huen, Function.update_of_ne huen, ho_z u hu]
      have hsh_lt_z : (fun r => π_lt z (h6ShDataEmb q_len m a d r)) = fun r => y (h6ShDataEmb q_len m a d r) :=
        funext fun r => by rw [hπlt_z, Function.update_of_ne (h6En_ne_shData q_len m a d r).symm]; exact congrFun hsh_yz r
      have hsh_lt_x : (fun r => π_lt x (h6ShDataEmb q_len m a d r)) = fun r => x (h6ShDataEmb q_len m a d r) :=
        funext fun r => by rw [hπlt_x, Function.update_of_ne (h6En_ne_shData q_len m a d r).symm]
      simp only [ctrlEmbeddedMat, hπlt_z, hπlt_x, Function.update_self]
      by_cases hlt_k : k.val < qubitVecToNat (fun r => x (h6LenEmb q_len m a d r))
      · rw [ite_pos' hlt_k, ite_pos' hlt_k, ite_pos' ⟨rfl, rfl⟩, liftSubsetMat]
        have ho_lt' : ∀ u ∉ Set.range (h6ShDataEmb q_len m a d),
            Function.update z (h6En q_len m a d) 1 u = Function.update x (h6En q_len m a d) 1 u := by
          simpa [hπlt_z, hπlt_x, hlt_k] using ho_lt
        rw [ite_pos' ho_lt']
        have h1 : (fun r => Function.update z (h6En q_len m a d) 1 (h6ShDataEmb q_len m a d r)) =
            fun r => y (h6ShDataEmb q_len m a d r) := by simpa [hπlt_z, hlt_k] using hsh_lt_z
        have h2 : (fun r => Function.update x (h6En q_len m a d) 1 (h6ShDataEmb q_len m a d r)) =
            fun r => x (h6ShDataEmb q_len m a d r) := by simpa [hπlt_x, hlt_k] using hsh_lt_x
        rw [h1, h2]
      · rw [ite_neg' hlt_k, ite_neg' hlt_k, ite_neg' (by decide : ¬ ((0 : Qubit) = 1 ∧ (0 : Qubit) = 1))]
        have heq_iff : Function.update z (h6En q_len m a d) 0 = Function.update x (h6En q_len m a d) 0 ↔
            (fun r => y (h6ShDataEmb q_len m a d r)) = fun r => x (h6ShDataEmb q_len m a d r) := by
          constructor
          · intro h; funext r
            have hr := congrFun h (h6ShDataEmb q_len m a d r)
            rw [Function.update_of_ne (h6En_ne_shData q_len m a d r).symm,
              Function.update_of_ne (h6En_ne_shData q_len m a d r).symm] at hr
            rw [← congrFun hsh_yz r]; exact hr
          · intro h; funext u
            by_cases hu : u ∈ Set.range (h6ShDataEmb q_len m a d)
            · obtain ⟨r, rfl⟩ := hu
              rw [Function.update_of_ne (h6En_ne_shData q_len m a d r).symm,
                Function.update_of_ne (h6En_ne_shData q_len m a d r).symm,
                congrFun hsh_yz r, congrFun h r]
            · by_cases huen : u = h6En q_len m a d
              · subst huen; simp
              · rw [Function.update_of_ne huen, Function.update_of_ne huen, ho_z u hu]
        by_cases hsh_eq : (fun r => y (h6ShDataEmb q_len m a d r)) = fun r => x (h6ShDataEmb q_len m a d r)
        · rw [ite_pos' hsh_eq, ite_pos' (heq_iff.mpr hsh_eq)]
        · rw [ite_neg' hsh_eq, ite_neg' (mt heq_iff.mp hsh_eq)]
    · rw [ite_neg' hcond_y]
      have hnot_z : ¬ ∀ u : Fin (h6Total q_len m a d), u ∉ Set.range (h6ShDataEmb q_len m a d) → z u = x u :=
        fun h => hcond_y (hy_iff_z.mpr h)
      simp only [ctrlEmbeddedMat]
      by_cases hen1 : π_lt z (h6En q_len m a d) = 1 ∧ π_lt x (h6En q_len m a d) = 1
      · rw [ite_pos' hen1, liftSubsetMat]
        have hnot_lt : ¬ ∀ u : Fin (h6Total q_len m a d), u ∉ Set.range (h6ShDataEmb q_len m a d) →
            π_lt z u = π_lt x u := by
          intro ho_lt
          have h4_lt : (∀ r, π_lt z (h6KRegEmb q_len m a d r) = 0) ∧
              (∀ r, π_lt z (h6BorEmb q_len m a d r) = 0) ∧
              π_lt z (h6S1 q_len m a d) = 0 ∧ π_lt z (h6S2 q_len m a d) = 0 := by
            have hx_val : ∀ u, u ≠ h6En q_len m a d → π_lt x u = x u := fun u hu => by
              rw [hπlt_x, Function.update_of_ne hu]
            refine ⟨fun r => by
                rw [ho_lt _ (fun ⟨s, hs⟩ => offsetEmb_disj _ _ (Or.inl (by omega)) s r hs),
                  hx_val _ (offsetEmb_ne_wire _ _ (Or.inr (by omega)) r).symm, hx.2.2.1 r],
              fun r => by
                rw [ho_lt _ (fun ⟨s, hs⟩ => offsetEmb_disj _ _ (Or.inl (by omega)) s r hs),
                  hx_val _ (offsetEmb_ne_wire _ _ (Or.inr (by omega)) r).symm, hx.2.2.2.1 r],
              by rw [ho_lt _ (fun ⟨s, hs⟩ => offsetEmb_ne_wire _ _ (Or.inr (by omega)) s hs.symm),
                hx_val _ (by intro h; have := congrArg Fin.val h; dsimp only at this; omega), hx.2.2.2.2.1],
              by rw [ho_lt _ (fun ⟨s, hs⟩ => offsetEmb_ne_wire _ _ (Or.inr (by omega)) s hs.symm),
                hx_val _ (by intro h; have := congrArg Fin.val h; dsimp only at this; omega), hx.2.2.2.2.2.1]⟩
          have h4_z := hlt_inv z h4_lt
          have hπlt_z := hlt_cl z h4_z.1 h4_z.2.1 h4_z.2.2.1 h4_z.2.2.2
          have hz_ne_en : ∀ u, u ≠ h6En q_len m a d → u ∉ Set.range (h6ShDataEmb q_len m a d) → z u = x u :=
            fun u huen hu => by
              have h1 := ho_lt u hu
              rw [hπlt_z, hπlt_x, Function.update_of_ne huen, Function.update_of_ne huen] at h1
              exact h1
          have hz_len : ∀ r, z (h6LenEmb q_len m a d r) = x (h6LenEmb q_len m a d r) := fun r =>
            hz_ne_en _ (offsetEmb_ne_wire _ _ (Or.inr (by omega)) r).symm
              (fun ⟨s, hs⟩ => offsetEmb_disj _ _ (Or.inr (by omega)) s r hs)
          have hlt_true : k.val < qubitVecToNat (fun r => x (h6LenEmb q_len m a d r)) := by
            have h1 := hen1.2
            rw [hπlt_x, Function.update_self] at h1
            by_contra hlt_f; rw [ite_neg' hlt_f] at h1; exact absurd h1 (by decide)
          have hz_en0 : z (h6En q_len m a d) = 0 := by
            have h1 := hen1.1
            rw [hπlt_z, Function.update_self] at h1
            simp_rw [hz_len] at h1
            rw [ite_pos' hlt_true] at h1
            rcases qbit_cases' (z (h6En q_len m a d)) with h | h
            · exact h
            · rw [h] at h1; exact absurd h1 (by decide)
          apply hnot_z; intro u hu
          by_cases huen : u = h6En q_len m a d
          · subst huen; rw [hz_en0, hx.2.2.2.2.2.2.1]
          · exact hz_ne_en u huen hu
        rw [ite_neg' hnot_lt]
      · rw [ite_neg' hen1]
        have hne : π_lt z ≠ π_lt x := fun h => hnot_z (fun u _ => congrFun (π_lt.injective h) u)
        rw [ite_neg' hne]
  · intro w _ hw
    have hne : y ≠ π_cg w := fun h => hw (by rw [h, Equiv.symm_apply_apply])
    simp [permMat, hne]
  · intro hm; exact False.elim (hm (Finset.mem_univ _))

/-- **Main Theorem for Compiled Coherent-Length Lemma H.6 (`evalCliffordTWord_compiledCtrlReusableProd`):**
    Given `m` controlled Clifford+T subroutines `w_ctrl k` approximating
    `ctrlEmbeddedMat h6En h6ShDataEmb (U k)` within `≤ δ_u`:
    1. `compiledCtrlReusableProdWord w_ctrl` has length
       `≤ m * (G_ctrl + 120 * q_len + 108 * a + 31 * counterBits m + 26)`,
    2. Approximates the exact unitary `compiledCtrlReusableProdTarget hq U` within `≤ m * δ_u`
       in L2 operator norm up to global phase,
    3. For EVERY length `ℓ ≤ m`, EVERY clean input state (`len = ℓ, cnt = 0, shAnc = 0, scratch = 0`),
       and EVERY clean output state (`len = ℓ, cnt = 0, shAnc = 0, scratch = 0`), the matrix entry of
       `compiledCtrlReusableProdTarget hq U` equals the EXACT `ℓ`-fold zero-block product
       `matFinProd ℓ (fun i => zeroBlock (U_prod i))`! -/
theorem evalCliffordTWord_compiledCtrlReusableProd {q_len m a d : ℕ} (hq : m < 2 ^ q_len)
    (w_ctrl : Fin m → List (CliffordTGate (h6Total q_len m a d)))
    (U : Fin m → Matrix (QubitVec (a + d)) (QubitVec (a + d)) ℂ)
    (hU : ∀ k, U k ∈ Matrix.unitaryGroup (QubitVec (a + d)) ℂ)
    (G_ctrl : ℕ) (hG : ∀ k, (w_ctrl k).length ≤ G_ctrl)
    (δ_u : ℝ) (hδ : 0 ≤ δ_u)
    (herr_u : ∀ k, ∃ φ : ℝ,
      ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord (w_ctrl k) -
        ctrlEmbeddedMat (h6En q_len m a d) (h6ShDataEmb q_len m a d) (U k)‖ ≤ δ_u) :
    (compiledCtrlReusableProdWord w_ctrl).length ≤
      m * (G_ctrl + 120 * q_len + 108 * a + 31 * counterBits m + 26) ∧
    compiledCtrlReusableProdTarget hq U ∈ Matrix.unitaryGroup (QubitVec (h6Total q_len m a d)) ℂ ∧
    (∃ φ : ℝ,
      ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord (compiledCtrlReusableProdWord w_ctrl) -
        compiledCtrlReusableProdTarget hq U‖ ≤ (m : ℝ) * δ_u) ∧
    (∀ (x y : QubitVec (h6Total q_len m a d)),
      h6ScratchClean x → h6ScratchClean y →
      (∀ r, x (h6CntEmb q_len m a d r) = 0) → (∀ r, x (h6ShAncEmb q_len m a d r) = 0) →
      (∀ r, y (h6CntEmb q_len m a d r) = 0) → (∀ r, y (h6ShAncEmb q_len m a d r) = 0) →
      (hlen : qubitVecToNat (fun r => x (h6LenEmb q_len m a d r)) ≤ m) →
      compiledCtrlReusableProdTarget hq U y x =
        if ∀ r, y (h6LenEmb q_len m a d r) = x (h6LenEmb q_len m a d r) then
          matFinProd (qubitVecToNat (fun r => x (h6LenEmb q_len m a d r)))
            (fun i => zeroBlock (fun p q : QubitVec a × QubitVec d =>
              U ⟨i.val, lt_of_lt_of_le i.isLt hlen⟩ (splitAddEquiv a d p) (splitAddEquiv a d q)))
            (fun r => y (h6DataEmb q_len m a d r)) (fun r => x (h6DataEmb q_len m a d r))
        else 0) := by
  classical
  let _ := hδ
  have hstep_ok : ∀ k : Fin m,
      h6StepTarget hq U k ∈ Matrix.unitaryGroup (QubitVec (h6Total q_len m a d)) ℂ ∧
      ∃ φ : ℝ,
        ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord (h6StepWord w_ctrl k) -
          h6StepTarget hq U k‖ ≤ δ_u := by
    intro k
    set π_cg := Classical.choose (h6CounterGuard_eval q_len m a d)
    set π_lt := Classical.choose (h6LtConst_eval q_len m a d k.val (lt_trans k.isLt hq))
    have hcg_ev : evalCliffordTWord (h6CounterGuardWord q_len m a d) = permMat π_cg :=
      (Classical.choose_spec (h6CounterGuard_eval q_len m a d)).1
    have hlt_ev : evalCliffordTWord (h6LtConstWord q_len m a d k.val) = permMat π_lt :=
      (Classical.choose_spec (h6LtConst_eval q_len m a d k.val (lt_trans k.isLt hq))).1
    have hU_c := ctrlEmbeddedMat_mem_unitary (h6En q_len m a d) (h6ShDataEmb q_len m a d)
      (h6En_ne_shData q_len m a d) (hU k)
    have hlt_u := permMat_mem_unitary'' π_lt
    have hltH_u := mem_unitaryGroup_conjTranspose' hlt_u
    have hcg_u := permMat_mem_unitary'' π_cg
    have hinner_u := mul_mem (mul_mem hltH_u hU_c) hlt_u
    refine ⟨mul_mem hcg_u hinner_u, ?_⟩
    obtain ⟨φ, hφ⟩ := herr_u k
    refine ⟨0 + φ, ?_⟩
    have hword : h6StepWord w_ctrl k =
        h6CounterGuardWord q_len m a d ++
        (adjointCliffordTWord (h6LtConstWord q_len m a d k.val) ++ w_ctrl k ++ h6LtConstWord q_len m a d k.val) := by
      simp [h6StepWord, List.append_assoc]
    rw [hword]
    have hmul := phase_word_mul_sub_le (h6CounterGuardWord q_len m a d)
      (adjointCliffordTWord (h6LtConstWord q_len m a d k.val) ++ w_ctrl k ++ h6LtConstWord q_len m a d k.val)
      0 φ (U₁ := permMat π_cg) hinner_u
    have hcg0 : ‖Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) • evalCliffordTWord (h6CounterGuardWord q_len m a d) -
        permMat π_cg‖ = 0 := by rw [hcg_ev]; simp
    have hconj := (permMat_conj_phase_sub_le π_lt (h6LtConstWord q_len m a d k.val) (w_ctrl k) φ hlt_ev _).trans hφ
    change ‖Complex.exp (Complex.I * ((0 + φ : ℝ) : ℂ)) • _ - permMat π_cg * _‖ ≤ δ_u
    linarith [hmul, hcg0, hconj]
  -- Telescope over `(List.finRange m).reverse`
  let steps := (List.finRange m).reverse.map fun k => (h6StepWord w_ctrl k, h6StepTarget hq U k, δ_u)
  have htel := list_word_compile_telescope steps (fun s hs => by
    simp only [steps, List.mem_map] at hs
    obtain ⟨k, _, rfl⟩ := hs
    exact hstep_ok k)
  have hword_eq : compiledCtrlReusableProdWord w_ctrl = steps.flatMap Prod.fst := by
    rw [compiledCtrlReusableProdWord]; dsimp only [steps]; rw [List.flatMap_map]
  have htarg_eq : compiledCtrlReusableProdTarget hq U = (steps.map fun s => s.2.1).prod := by
    simp [compiledCtrlReusableProdTarget, steps, List.map_map, Function.comp_def]
  have hsum_err : (steps.map fun s => s.2.2).sum = (m : ℝ) * δ_u := by
    simp [steps, List.map_map, Function.comp_def, List.map_const',
      List.length_finRange, List.sum_replicate, nsmul_eq_mul]
  refine ⟨compiledCtrlReusableProdWord_length_le w_ctrl G_ctrl hG, htarg_eq ▸ htel.1, ?_, ?_⟩
  · obtain ⟨φ, herr⟩ := htel.2
    rw [← hword_eq, ← htarg_eq, hsum_err] at herr
    exact ⟨φ, herr⟩
  · -- Prove prefix-product monotonicity invariant for every `t ≤ m`!
    have hprefix : ∀ (t : ℕ) (ht : t ≤ m) (x y : QubitVec (h6Total q_len m a d)),
        h6ScratchClean x →
        (∀ r, x (h6CntEmb q_len m a d r) = 0) →
        (∀ r, x (h6ShAncEmb q_len m a d r) = 0) →
        qubitVecToNat (fun r => x (h6LenEmb q_len m a d r)) ≤ m →
        -- (a) Counter stays `≤ t` (no wrap-around!), scratch stays clean, len stays fixed,
        --     and `cnt = 0 → shAnc = 0`!
        ((¬ (h6ScratchClean y ∧ (∀ r, y (h6LenEmb q_len m a d r) = x (h6LenEmb q_len m a d r)) ∧
            qubitVecToNat (fun r => y (h6CntEmb q_len m a d r)) ≤ t ∧
            (qubitVecToNat (fun r => y (h6CntEmb q_len m a d r)) = 0 →
              ∀ r, y (h6ShAncEmb q_len m a d r) = 0))) →
          matFinProd t (fun i => h6StepTarget hq U ⟨i.val, lt_of_lt_of_le i.isLt ht⟩) y x = 0) ∧
        -- (b) When `y` has `cnt = 0` and `shAnc = 0` and clean scratch and same `len`, entry = `matFinProd (min t ℓ)`!
        (h6ScratchClean y → (∀ r, y (h6LenEmb q_len m a d r) = x (h6LenEmb q_len m a d r)) →
          (∀ r, y (h6CntEmb q_len m a d r) = 0) → (∀ r, y (h6ShAncEmb q_len m a d r) = 0) →
          matFinProd t (fun i => h6StepTarget hq U ⟨i.val, lt_of_lt_of_le i.isLt ht⟩) y x =
            matFinProd (min t (qubitVecToNat (fun r => x (h6LenEmb q_len m a d r))))
              (fun i => zeroBlock (fun p q : QubitVec a × QubitVec d =>
                U ⟨i.val, lt_of_lt_of_le i.isLt (min_le_of_left_le ht)⟩
                  (splitAddEquiv a d p) (splitAddEquiv a d q)))
              (fun r => y (h6DataEmb q_len m a d r)) (fun r => x (h6DataEmb q_len m a d r))) := by
      intro t
      induction t with
      | zero =>
          intro _ x y hx hxc hxa _
          have hzero_cnt : qubitVecToNat (fun r => x (h6CntEmb q_len m a d r)) = 0 := by
            have : (fun r => x (h6CntEmb q_len m a d r)) = 0 := funext hxc
            rw [this]; exact congrArg Fin.val (qubitVecEquivFin_zero _)
          refine ⟨fun hbad => ?_, fun hy hyl hyc hya => ?_⟩
          · simp only [matFinProd, Matrix.one_apply]
            have hne : y ≠ x := fun h => by
              subst h; exact hbad ⟨hx, fun _ => rfl, by omega, fun _ => hxa⟩
            rw [ite_neg' hne]
          · have hmin0 : ∀ (k : ℕ) (hk : k = 0) (f : Fin k → Matrix (QubitVec d) (QubitVec d) ℂ),
                matFinProd k f = 1 := by rintro _ rfl _; rfl
            rw [hmin0 _ (Nat.zero_min _) _]
            simp only [matFinProd, Matrix.one_apply]
            have hiff : y = x ↔ (fun r => y (h6DataEmb q_len m a d r)) = fun r => x (h6DataEmb q_len m a d r) := by
              constructor
              · intro h; subst h; rfl
              · intro hdata; funext u
                rcases h6_wire_cases u with ⟨r, rfl⟩ | ⟨r, rfl⟩ | ⟨r, rfl⟩ | ⟨r, rfl⟩ | ⟨r, rfl⟩ | ⟨r, rfl⟩ |
                  ⟨r, rfl⟩ | ⟨r, rfl⟩ | rfl | rfl | rfl | rfl
                · exact hyl r
                · rw [hyc, hxc]
                · rw [hya, hxa]
                · exact congrFun hdata r
                · rw [hy.1, hx.1]
                · rw [hy.2.1, hx.2.1]
                · rw [hy.2.2.1, hx.2.2.1]
                · rw [hy.2.2.2.1, hx.2.2.2.1]
                · rw [hy.2.2.2.2.1, hx.2.2.2.2.1]
                · rw [hy.2.2.2.2.2.1, hx.2.2.2.2.2.1]
                · rw [hy.2.2.2.2.2.2.1, hx.2.2.2.2.2.2.1]
                · rw [hy.2.2.2.2.2.2.2, hx.2.2.2.2.2.2.2]
            by_cases hdeq : (fun r => y (h6DataEmb q_len m a d r)) = fun r => x (h6DataEmb q_len m a d r)
            · rw [ite_pos' hdeq, ite_pos' (hiff.mpr hdeq)]
            · rw [ite_neg' hdeq, ite_neg' (mt hiff.mp hdeq)]
      | succ t ih =>
          intro ht x y hx hxc hxa hlen_le
          have ht_le : t ≤ m := Nat.le_of_succ_le ht
          have h2pow : m < 2 ^ counterBits m := lt_two_pow_counterBits m
          refine ⟨fun hbad => ?_, fun hy hyl hyc hya => ?_⟩
          · simp only [matFinProd, Matrix.mul_apply, Fin.val_last, Fin.val_castSucc]
            refine Finset.sum_eq_zero fun z _ => ?_
            by_cases hz_ok : h6ScratchClean z ∧ (∀ r, z (h6LenEmb q_len m a d r) = x (h6LenEmb q_len m a d r)) ∧
                qubitVecToNat (fun r => z (h6CntEmb q_len m a d r)) ≤ t ∧
                (qubitVecToNat (fun r => z (h6CntEmb q_len m a d r)) = 0 →
                  ∀ r, z (h6ShAncEmb q_len m a d r) = 0)
            · rw [h6StepTarget_entry_clean hq U ⟨t, ht⟩ z y hz_ok.1]
              have hnot_step : ¬ (h6ScratchClean y ∧ (∀ r, y (h6LenEmb q_len m a d r) = z (h6LenEmb q_len m a d r)) ∧
                  qubitVecToNat (fun r => y (h6CntEmb q_len m a d r)) =
                    (qubitVecToNat (fun r => z (h6CntEmb q_len m a d r)) +
                      if ∀ r, y (h6ShAncEmb q_len m a d r) = 0 then 0 else 1) % 2 ^ counterBits m) := by
                rintro ⟨hy1, hy2, hy3⟩
                apply hbad
                have hc_le : (if ∀ r, y (h6ShAncEmb q_len m a d r) = 0 then 0 else 1) ≤ 1 := by
                  split_ifs <;> omega
                have hlt_mod : qubitVecToNat (fun r => z (h6CntEmb q_len m a d r)) +
                    (if ∀ r, y (h6ShAncEmb q_len m a d r) = 0 then 0 else 1) < 2 ^ counterBits m := by
                  have := hz_ok.2.2.1; omega
                rw [Nat.mod_eq_of_lt hlt_mod] at hy3
                refine ⟨hy1, fun r => (hy2 r).trans (hz_ok.2.1 r), by omega, fun hy0 => ?_⟩
                by_contra hnot_sh
                rw [ite_neg' hnot_sh] at hy3; omega
              rw [ite_neg' hnot_step, zero_mul]
            · rw [(ih ht_le x z hx hxc hxa hlen_le).1 hz_ok, mul_zero]
          · simp only [matFinProd, Matrix.mul_apply, Fin.val_last, Fin.val_castSucc]
            -- Only intermediate `z` with `h6ScratchClean z`, `len z = len x`, `cnt z = 0`, `shAnc z = 0` can contribute!
            have hy_cnt0 : qubitVecToNat (fun r => y (h6CntEmb q_len m a d r)) = 0 := by
              have : (fun r => y (h6CntEmb q_len m a d r)) = 0 := funext hyc
              rw [this]; exact congrArg Fin.val (qubitVecEquivFin_zero _)
            have hsh_emb_split : ∀ (v : QubitVec (h6Total q_len m a d)),
                (fun r => v (h6ShDataEmb q_len m a d r)) =
                splitAddEquiv a d (fun r => v (h6ShAncEmb q_len m a d r), fun r => v (h6DataEmb q_len m a d r)) := by
              intro v; funext r; simp only [splitAddEquiv, Equiv.coe_fn_mk]
              by_cases hr : r.val < a
              · simp only [hr, ↓reduceDIte]; congr 1
              · simp only [hr, ↓reduceDIte]; congr 1; apply Fin.ext
                rw [offsetEmb_apply, offsetEmb_apply]; dsimp only; omega
            let zOf (dv : QubitVec d) : QubitVec (h6Total q_len m a d) := fun u =>
              if h : ∃ r : Fin d, h6DataEmb q_len m a d r = u then dv h.choose else x u
            have hzOf_data : ∀ dv r, zOf dv (h6DataEmb q_len m a d r) = dv r := fun dv r => by
              have h : ∃ s : Fin d, h6DataEmb q_len m a d s = h6DataEmb q_len m a d r := ⟨r, rfl⟩
              have hch : h.choose = r := (h6DataEmb q_len m a d).injective h.choose_spec
              simp only [zOf, h, ↓reduceDIte, hch]
            have hzOf_out : ∀ dv u, u ∉ Set.range (h6DataEmb q_len m a d) → zOf dv u = x u := fun dv u hu => by
              have h : ¬ ∃ r : Fin d, h6DataEmb q_len m a d r = u := fun ⟨r, hr⟩ => hu ⟨r, hr⟩
              simp [zOf, h]
            have hzOf_clean : ∀ dv, h6ScratchClean (zOf dv) ∧
                (∀ r, zOf dv (h6LenEmb q_len m a d r) = x (h6LenEmb q_len m a d r)) ∧
                (∀ r, zOf dv (h6CntEmb q_len m a d r) = 0) ∧
                (∀ r, zOf dv (h6ShAncEmb q_len m a d r) = 0) := fun dv =>
              ⟨⟨fun r => by rw [hzOf_out dv _ (fun ⟨s, hs⟩ => offsetEmb_disj _ _ (Or.inl (by omega)) s r hs)]; exact hx.1 r,
                fun r => by rw [hzOf_out dv _ (fun ⟨s, hs⟩ => offsetEmb_disj _ _ (Or.inl (by omega)) s r hs)]; exact hx.2.1 r,
                fun r => by rw [hzOf_out dv _ (fun ⟨s, hs⟩ => offsetEmb_disj _ _ (Or.inl (by omega)) s r hs)]; exact hx.2.2.1 r,
                fun r => by rw [hzOf_out dv _ (fun ⟨s, hs⟩ => offsetEmb_disj _ _ (Or.inl (by omega)) s r hs)]; exact hx.2.2.2.1 r,
                by rw [hzOf_out dv _ (fun ⟨s, hs⟩ => offsetEmb_ne_wire _ _ (Or.inr (by omega)) s hs.symm)]; exact hx.2.2.2.2.1,
                by rw [hzOf_out dv _ (fun ⟨s, hs⟩ => offsetEmb_ne_wire _ _ (Or.inr (by omega)) s hs.symm)]; exact hx.2.2.2.2.2.1,
                by rw [hzOf_out dv _ (fun ⟨s, hs⟩ => offsetEmb_ne_wire _ _ (Or.inr (by omega)) s hs.symm)]; exact hx.2.2.2.2.2.2.1,
                by rw [hzOf_out dv _ (fun ⟨s, hs⟩ => offsetEmb_ne_wire _ _ (Or.inr (by omega)) s hs.symm)]; exact hx.2.2.2.2.2.2.2⟩,
                fun r => hzOf_out dv _ (fun ⟨s, hs⟩ => offsetEmb_disj _ _ (Or.inr (by omega)) s r hs),
                fun r => by rw [hzOf_out dv _ (fun ⟨s, hs⟩ => offsetEmb_disj _ _ (Or.inr (by omega)) s r hs)]; exact hxc r,
                fun r => by rw [hzOf_out dv _ (fun ⟨s, hs⟩ => offsetEmb_disj _ _ (Or.inr (by omega)) s r hs)]; exact hxa r⟩
            have honly_clean : ∀ z : QubitVec (h6Total q_len m a d),
                z ∉ Finset.univ.image zOf →
                h6StepTarget hq U ⟨t, ht⟩ y z *
                  matFinProd t (fun i => h6StepTarget hq U ⟨i.val, lt_of_lt_of_le i.isLt ht_le⟩) z x = 0 := by
              intro z hz_not
              by_cases hz_ok : h6ScratchClean z ∧ (∀ r, z (h6LenEmb q_len m a d r) = x (h6LenEmb q_len m a d r)) ∧
                  qubitVecToNat (fun r => z (h6CntEmb q_len m a d r)) ≤ t ∧
                  (qubitVecToNat (fun r => z (h6CntEmb q_len m a d r)) = 0 →
                    ∀ r, z (h6ShAncEmb q_len m a d r) = 0)
              · rw [h6StepTarget_entry_clean hq U ⟨t, ht⟩ z y hz_ok.1]
                by_cases hzc0 : qubitVecToNat (fun r => z (h6CntEmb q_len m a d r)) = 0
                · have hzc_all : ∀ r, z (h6CntEmb q_len m a d r) = 0 := fun r => by
                    have h1 := natToQubitVec_qubitVecToNat (fun s => z (h6CntEmb q_len m a d s))
                    have h2 := natToQubitVec_qubitVecToNat (0 : QubitVec (counterBits m))
                    have h0 : qubitVecToNat (0 : QubitVec (counterBits m)) = 0 :=
                      congrArg Fin.val (qubitVecEquivFin_zero _)
                    rw [hzc0, ← h0] at h1; exact congrFun (h1.symm.trans h2) r
                  have hza_all : ∀ r, z (h6ShAncEmb q_len m a d r) = 0 := hz_ok.2.2.2 hzc0
                  exfalso; apply hz_not; rw [Finset.mem_image]
                  let dvZ : QubitVec d := fun r => z (h6DataEmb q_len m a d r)
                  refine ⟨dvZ, Finset.mem_univ _, ?_⟩
                  funext u
                  rcases h6_wire_cases u with ⟨r, rfl⟩ | ⟨r, rfl⟩ | ⟨r, rfl⟩ | ⟨r, rfl⟩ | ⟨r, rfl⟩ | ⟨r, rfl⟩ |
                    ⟨r, rfl⟩ | ⟨r, rfl⟩ | rfl | rfl | rfl | rfl
                  · have hnd : h6LenEmb q_len m a d r ∉ Set.range (h6DataEmb q_len m a d) :=
                      fun ⟨s, hs⟩ => offsetEmb_disj _ _ (Or.inr (by omega)) s r hs
                    rw [hzOf_out dvZ _ hnd]; exact (hz_ok.2.1 r).symm
                  · have hnd : h6CntEmb q_len m a d r ∉ Set.range (h6DataEmb q_len m a d) :=
                      fun ⟨s, hs⟩ => offsetEmb_disj _ _ (Or.inr (by omega)) s r hs
                    rw [hzOf_out dvZ _ hnd, hxc, hzc_all]
                  · have hnd : h6ShAncEmb q_len m a d r ∉ Set.range (h6DataEmb q_len m a d) :=
                      fun ⟨s, hs⟩ => offsetEmb_disj _ _ (Or.inr (by omega)) s r hs
                    rw [hzOf_out dvZ _ hnd, hxa, hza_all]
                  · exact hzOf_data dvZ r
                  · have hnd : h6AnyAncEmb q_len m a d r ∉ Set.range (h6DataEmb q_len m a d) :=
                      fun ⟨s, hs⟩ => offsetEmb_disj _ _ (Or.inl (by omega)) s r hs
                    rw [hzOf_out dvZ _ hnd, hx.1, hz_ok.1.1]
                  · have hnd : h6CarryEmb q_len m a d r ∉ Set.range (h6DataEmb q_len m a d) :=
                      fun ⟨s, hs⟩ => offsetEmb_disj _ _ (Or.inl (by omega)) s r hs
                    rw [hzOf_out dvZ _ hnd, hx.2.1, hz_ok.1.2.1]
                  · have hnd : h6KRegEmb q_len m a d r ∉ Set.range (h6DataEmb q_len m a d) :=
                      fun ⟨s, hs⟩ => offsetEmb_disj _ _ (Or.inl (by omega)) s r hs
                    rw [hzOf_out dvZ _ hnd, hx.2.2.1, hz_ok.1.2.2.1]
                  · have hnd : h6BorEmb q_len m a d r ∉ Set.range (h6DataEmb q_len m a d) :=
                      fun ⟨s, hs⟩ => offsetEmb_disj _ _ (Or.inl (by omega)) s r hs
                    rw [hzOf_out dvZ _ hnd, hx.2.2.2.1, hz_ok.1.2.2.2.1]
                  · have hnd : h6S1 q_len m a d ∉ Set.range (h6DataEmb q_len m a d) :=
                      fun ⟨s, hs⟩ => offsetEmb_ne_wire _ _ (Or.inr (by omega)) s hs.symm
                    rw [hzOf_out dvZ _ hnd, hx.2.2.2.2.1, hz_ok.1.2.2.2.2.1]
                  · have hnd : h6S2 q_len m a d ∉ Set.range (h6DataEmb q_len m a d) :=
                      fun ⟨s, hs⟩ => offsetEmb_ne_wire _ _ (Or.inr (by omega)) s hs.symm
                    rw [hzOf_out dvZ _ hnd, hx.2.2.2.2.2.1, hz_ok.1.2.2.2.2.2.1]
                  · have hnd : h6En q_len m a d ∉ Set.range (h6DataEmb q_len m a d) :=
                      fun ⟨s, hs⟩ => offsetEmb_ne_wire _ _ (Or.inr (by omega)) s hs.symm
                    rw [hzOf_out dvZ _ hnd, hx.2.2.2.2.2.2.1, hz_ok.1.2.2.2.2.2.2.1]
                  · have hnd : h6Nz q_len m a d ∉ Set.range (h6DataEmb q_len m a d) :=
                      fun ⟨s, hs⟩ => offsetEmb_ne_wire _ _ (Or.inr (by omega)) s hs.symm
                    rw [hzOf_out dvZ _ hnd, hx.2.2.2.2.2.2.2, hz_ok.1.2.2.2.2.2.2.2]
                · -- `cnt z ≠ 0`, `cnt z ≤ t < 2^counterBits m`, so `(cnt z + 0) % 2^w_cnt = cnt z ≠ 0 = cnt y`!
                  have hno : ¬ (h6ScratchClean y ∧ (∀ r, y (h6LenEmb q_len m a d r) = z (h6LenEmb q_len m a d r)) ∧
                      qubitVecToNat (fun r => y (h6CntEmb q_len m a d r)) =
                        (qubitVecToNat (fun r => z (h6CntEmb q_len m a d r)) +
                          if ∀ r, y (h6ShAncEmb q_len m a d r) = 0 then 0 else 1) % 2 ^ counterBits m) := by
                    rintro ⟨_, _, hcnt_eq⟩
                    rw [hy_cnt0, ite_pos' hya, add_zero, Nat.mod_eq_of_lt (by have := hz_ok.2.2.1; omega)] at hcnt_eq
                    exact hzc0 hcnt_eq.symm
                  rw [ite_neg' hno, zero_mul]
              · rw [(ih ht_le x z hx hxc hxa hlen_le).1 hz_ok, mul_zero]
            -- Now rewrite sum over `z` as sum over `dv : QubitVec d` via `zOf`!
            rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image zOf)) (fun z _ hz => honly_clean z hz)]
            have hzOf_inj : Function.Injective zOf := fun dv₁ dv₂ h => funext fun r => by
              have := congrFun h (h6DataEmb q_len m a d r)
              simpa [hzOf_data] using this
            rw [Finset.sum_image (fun _ _ _ _ h => hzOf_inj h)]
            -- Now split on `t < ℓ` vs `ℓ ≤ t`!
            set ℓ := qubitVecToNat (fun r => x (h6LenEmb q_len m a d r))
            have hstep_zOf : ∀ dv : QubitVec d,
                h6StepTarget hq U ⟨t, ht⟩ y (zOf dv) =
                  if t < ℓ then
                    zeroBlock (fun p q : QubitVec a × QubitVec d =>
                      U ⟨t, ht⟩ (splitAddEquiv a d p) (splitAddEquiv a d q))
                      (fun r => y (h6DataEmb q_len m a d r)) dv
                  else if (fun r => y (h6DataEmb q_len m a d r)) = dv then 1 else 0 := by
              intro dv
              have hcl := hzOf_clean dv
              rw [h6StepTarget_entry_clean hq U ⟨t, ht⟩ (zOf dv) y hcl.1]
              have hcnt_z0 : qubitVecToNat (fun r => zOf dv (h6CntEmb q_len m a d r)) = 0 := by
                have : (fun r => zOf dv (h6CntEmb q_len m a d r)) = 0 := funext hcl.2.2.1
                rw [this]; exact congrArg Fin.val (qubitVecEquivFin_zero _)
              have hcond_ok : h6ScratchClean y ∧ (∀ r, y (h6LenEmb q_len m a d r) = zOf dv (h6LenEmb q_len m a d r)) ∧
                  qubitVecToNat (fun r => y (h6CntEmb q_len m a d r)) =
                    (qubitVecToNat (fun r => zOf dv (h6CntEmb q_len m a d r)) +
                      if ∀ r, y (h6ShAncEmb q_len m a d r) = 0 then 0 else 1) % 2 ^ counterBits m := by
                refine ⟨hy, fun r => (hyl r).trans (hcl.2.1 r).symm, ?_⟩
                rw [hy_cnt0, hcnt_z0, ite_pos' hya]; simp
              rw [ite_pos' hcond_ok]
              have hlen_eq : qubitVecToNat (fun r => zOf dv (h6LenEmb q_len m a d r)) = ℓ := by
                dsimp only [ℓ]; congr 1; exact funext hcl.2.1
              rw [hlen_eq]
              have hy_sh : (fun r => y (h6ShAncEmb q_len m a d r)) = 0 := funext hya
              have hz_sh : (fun r => zOf dv (h6ShAncEmb q_len m a d r)) = 0 := funext hcl.2.2.2
              have hz_d : (fun r => zOf dv (h6DataEmb q_len m a d r)) = dv := funext (hzOf_data dv)
              by_cases htl : t < ℓ
              · rw [ite_pos' htl, ite_pos' htl, hsh_emb_split y, hsh_emb_split (zOf dv), hy_sh, hz_sh, hz_d]
                rfl
              · rw [ite_neg' htl, ite_neg' htl, hsh_emb_split y, hsh_emb_split (zOf dv), hy_sh, hz_sh, hz_d]
                have hiff : splitAddEquiv a d (0, fun r => y (h6DataEmb q_len m a d r)) =
                    splitAddEquiv a d (0, dv) ↔ (fun r => y (h6DataEmb q_len m a d r)) = dv := by
                  rw [(splitAddEquiv a d).injective.eq_iff, Prod.mk.injEq]; simp
                by_cases hdeq : (fun r => y (h6DataEmb q_len m a d r)) = dv
                · rw [ite_pos' hdeq, ite_pos' (hiff.mpr hdeq)]
                · rw [ite_neg' hdeq, ite_neg' (mt hiff.mp hdeq)]
            have hih_zOf : ∀ dv : QubitVec d,
                matFinProd t (fun i => h6StepTarget hq U ⟨i.val, lt_of_lt_of_le i.isLt ht_le⟩) (zOf dv) x =
                  matFinProd (min t ℓ)
                    (fun i => zeroBlock (fun p q : QubitVec a × QubitVec d =>
                      U ⟨i.val, lt_of_lt_of_le i.isLt (min_le_of_left_le ht_le)⟩
                        (splitAddEquiv a d p) (splitAddEquiv a d q)))
                    dv (fun r => x (h6DataEmb q_len m a d r)) := fun dv => by
              have hcl := hzOf_clean dv
              have h1 := (ih ht_le x (zOf dv) hx hxc hxa hlen_le).2 hcl.1 hcl.2.1 hcl.2.2.1 hcl.2.2.2
              simpa [hzOf_data] using h1
            simp_rw [hstep_zOf, hih_zOf]
            have hcongr : ∀ (k₁ k₂ : ℕ) (heq : k₁ = k₂) (h1 : k₁ ≤ m) (h2 : k₂ ≤ m),
                matFinProd k₁ (fun i => zeroBlock (fun p q : QubitVec a × QubitVec d =>
                  U ⟨i.val, lt_of_lt_of_le i.isLt h1⟩ (splitAddEquiv a d p) (splitAddEquiv a d q))) =
                matFinProd k₂ (fun i => zeroBlock (fun p q : QubitVec a × QubitVec d =>
                  U ⟨i.val, lt_of_lt_of_le i.isLt h2⟩ (splitAddEquiv a d p) (splitAddEquiv a d q))) := by
              rintro k₁ _ rfl _ _; rfl
            by_cases htl : t < ℓ
            · have hmin1 : min (t + 1) ℓ = t + 1 := Nat.min_eq_left (by omega)
              have hmin0 : min t ℓ = t := Nat.min_eq_left (by omega)
              simp only [htl, ↓reduceIte]
              have hprod_eq : ∀ (k : ℕ) (hk : k = t + 1) (hk_le : k ≤ m),
                  matFinProd k (fun i => zeroBlock (fun p q : QubitVec a × QubitVec d =>
                    U ⟨i.val, lt_of_lt_of_le i.isLt hk_le⟩ (splitAddEquiv a d p) (splitAddEquiv a d q)))
                    (fun r => y (h6DataEmb q_len m a d r)) (fun r => x (h6DataEmb q_len m a d r)) =
                  ∑ dv : QubitVec d,
                    zeroBlock (fun p q : QubitVec a × QubitVec d =>
                      U ⟨t, ht⟩ (splitAddEquiv a d p) (splitAddEquiv a d q))
                      (fun r => y (h6DataEmb q_len m a d r)) dv *
                    matFinProd t (fun i => zeroBlock (fun p q : QubitVec a × QubitVec d =>
                      U ⟨i.val, lt_of_lt_of_le i.isLt ht_le⟩ (splitAddEquiv a d p) (splitAddEquiv a d q)))
                      dv (fun r => x (h6DataEmb q_len m a d r)) := by
                rintro _ rfl _; rfl
              rw [hprod_eq (min (t + 1) ℓ) hmin1 (min_le_of_left_le ht)]
              refine Finset.sum_congr rfl fun dv _ => ?_
              rw [hcongr (min t ℓ) t hmin0 (min_le_of_left_le ht_le) ht_le]
            · have hmin1 : min (t + 1) ℓ = ℓ := Nat.min_eq_right (by omega)
              have hmin0 : min t ℓ = ℓ := Nat.min_eq_right (by omega)
              simp only [htl, ↓reduceIte]
              rw [Finset.sum_eq_single (fun r => y (h6DataEmb q_len m a d r))]
              · simp only [↓reduceIte, one_mul]
                exact congrFun (congrFun (hcongr (min t ℓ) (min (t + 1) ℓ) (hmin0.trans hmin1.symm)
                  (min_le_of_left_le ht_le) (min_le_of_left_le ht)) _) _
              · intro dv _ hdv; simp [Ne.symm hdv]
              · intro hm; exact False.elim (hm (Finset.mem_univ _))
    -- Finally connect `compiledCtrlReusableProdTarget` to `matFinProd m`!
    have hprod_rev : ∀ (k : ℕ) (hk : k ≤ m),
        (((List.finRange k).reverse.map fun i =>
          h6StepTarget hq U ⟨i.val, lt_of_lt_of_le i.isLt hk⟩).prod) =
        matFinProd k (fun i => h6StepTarget hq U ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) := by
      intro k; induction k with
      | zero => intro _; simp [matFinProd]
      | succ k ih =>
          intro hk
          rw [List.finRange_succ_last, List.reverse_append, List.reverse_singleton,
            List.singleton_append, List.map_cons, List.prod_cons, ← List.map_reverse, List.map_map]
          have hih := ih (Nat.le_of_succ_le hk)
          have hmap : ((List.finRange k).reverse.map
              ((fun i : Fin (k + 1) => h6StepTarget hq U ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) ∘ Fin.castSucc)) =
              ((List.finRange k).reverse.map fun i : Fin k =>
                h6StepTarget hq U ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hk)⟩) := by
            refine List.map_congr_left fun i _ => rfl
          rw [hmap, hih]; rfl
    intro x y hx hy hxc hxa hyc hya hlen_le
    have htarg_m : compiledCtrlReusableProdTarget hq U =
        matFinProd m (fun i => h6StepTarget hq U i) := by
      simpa [compiledCtrlReusableProdTarget] using hprod_rev m le_rfl
    rw [htarg_m]
    by_cases hyl : ∀ r, y (h6LenEmb q_len m a d r) = x (h6LenEmb q_len m a d r)
    · rw [ite_pos' hyl]
      have h2 := (hprefix m le_rfl x y hx hxc hxa hlen_le).2 hy hyl hyc hya
      have hmin : min m (qubitVecToNat (fun r => x (h6LenEmb q_len m a d r))) =
          qubitVecToNat (fun r => x (h6LenEmb q_len m a d r)) := Nat.min_eq_right hlen_le
      have hcongr : ∀ (k₁ k₂ : ℕ) (heq : k₁ = k₂) (h1 : k₁ ≤ m) (h2 : k₂ ≤ m),
          matFinProd k₁ (fun i => zeroBlock (fun p q : QubitVec a × QubitVec d =>
            U ⟨i.val, lt_of_lt_of_le i.isLt h1⟩ (splitAddEquiv a d p) (splitAddEquiv a d q))) =
          matFinProd k₂ (fun i => zeroBlock (fun p q : QubitVec a × QubitVec d =>
            U ⟨i.val, lt_of_lt_of_le i.isLt h2⟩ (splitAddEquiv a d p) (splitAddEquiv a d q))) := by
        rintro k₁ _ rfl _ _; rfl
      rw [h2]
      exact congrFun (congrFun (hcongr _ _ hmin (min_le_of_left_le le_rfl) hlen_le) _) _
    · rw [ite_neg' hyl]
      exact (hprefix m le_rfl x y hx hxc hxa hlen_le).1 (fun h => hyl h.2.1)

lemma h6Total_eq_len_work_data (q_len m a d : ℕ) :
    h6Total q_len m a d = q_len + h6WorkQubits q_len m a + d := by
  unfold h6Total h6WorkQubits; omega

/-- Compiled coherent-length reusable product of `m` local-gate block-encoding circuits
    `C : Fin m → LocalGateCircuitDesc a d S`. -/
def compiledReusableProdCircuitsWord {q_len m a d S : ℕ} (fsk : FiniteSynthSpec) (p_g : ℕ)
    (C : Fin m → LocalGateCircuitDesc a d S) :
    List (CliffordTGate (h6Total q_len m a d)) :=
  compiledCtrlReusableProdWord fun k =>
    compiledCtrlCircuitWord fsk p_g (h6En q_len m a d) (h6ShDataEmb q_len m a d)
      (offsetEmb_ne_wire _ _ (Or.inr (by omega))) (C k)

/-- Classical bit-operation count of compiling `compiledReusableProdCircuitsWord`. -/
def compiledReusableProdCircuitsSteps {m a d S : ℕ} (fsk : FiniteSynthSpec) (p_g : ℕ)
    (C : Fin m → LocalGateCircuitDesc a d S) : ℕ :=
  ∑ k : Fin m, compiledCtrlCircuitSteps fsk p_g (C k)

/-- **Compiled Lemma H.6 (`lem_compiled_reusable_product`):**
    Compiles the counter-guarded coherent-length product of `m` local-gate block-encoding circuits
    `C : Fin m → LocalGateCircuitDesc a d S` sharing `a` auxiliaries into a single Clifford+T word
    with proved gate count `O(m (S · G_ctrl + a + log(2m)))`, classical synthesis bit-ops
    `≤ m · S · ctrlLocalBitOps`, clean auxiliary width `3 q_len + 2 counterBits m + 2 a + 5 = O(a + log(2m))`,
    L2 operator-norm error `≤ m · S · 2^{-p_g}`, and exact zero-block product `matFinProd ℓ (zeroBlock (C i))`. -/
theorem lem_compiled_reusable_product {q_len m a d S : ℕ} (fsk : FiniteSynthSpec) (p_g : ℕ)
    (hp_g : 1 ≤ p_g) (hq : m < 2 ^ q_len)
    (C : Fin m → LocalGateCircuitDesc a d S) :
    let w := compiledReusableProdCircuitsWord (q_len := q_len) fsk p_g C
    w.length ≤ m * (S * ctrlLocalGateCount fsk p_g + 120 * q_len + 108 * a + 31 * counterBits m + 26) ∧
    compiledReusableProdCircuitsSteps fsk p_g C ≤ m * (S * ctrlLocalBitOps fsk p_g) ∧
    h6Total q_len m a d = q_len + h6WorkQubits q_len m a + d ∧
    ∃ W_target : Matrix (QubitVec (h6Total q_len m a d)) (QubitVec (h6Total q_len m a d)) ℂ,
      W_target ∈ Matrix.unitaryGroup (QubitVec (h6Total q_len m a d)) ℂ ∧
      (∃ φ : ℝ,
        ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w - W_target‖ ≤
          (m : ℝ) * ((S : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ)))) ∧
      (∀ x y : QubitVec (h6Total q_len m a d),
        h6ScratchClean x → h6ScratchClean y →
        (∀ r, x (h6CntEmb q_len m a d r) = 0) →
        (∀ r, x (h6ShAncEmb q_len m a d r) = 0) →
        (∀ r, y (h6CntEmb q_len m a d r) = 0) →
        (∀ r, y (h6ShAncEmb q_len m a d r) = 0) →
        (hlen : qubitVecToNat (fun r => x (h6LenEmb q_len m a d r)) ≤ m) →
        W_target y x =
          if ∀ r, y (h6LenEmb q_len m a d r) = x (h6LenEmb q_len m a d r) then
            matFinProd (qubitVecToNat (fun r => x (h6LenEmb q_len m a d r)))
              (fun i => zeroBlock (evalLocalCircuit (C ⟨i.val, lt_of_lt_of_le i.isLt hlen⟩)))
              (fun r => y (h6DataEmb q_len m a d r))
              (fun r => x (h6DataEmb q_len m a d r))
          else 0) := by
  have hc := fun k : Fin m =>
    evalCliffordTWord_compiledCtrlCircuit fsk p_g hp_g (h6En q_len m a d) (h6ShDataEmb q_len m a d)
      (offsetEmb_ne_wire _ _ (Or.inr (by omega))) (C k)
  have hU_mem : ∀ k : Fin m, evalLocalCircuitFlat (C k) ∈ Matrix.unitaryGroup (QubitVec (a + d)) ℂ :=
    fun k => evalLocalCircuitFlat_mem_unitary (C k)
  have hprod := evalCliffordTWord_compiledCtrlReusableProd hq
    (fun k => compiledCtrlCircuitWord fsk p_g (h6En q_len m a d) (h6ShDataEmb q_len m a d)
      (offsetEmb_ne_wire _ _ (Or.inr (by omega))) (C k))
    (fun k => evalLocalCircuitFlat (C k)) hU_mem
    (S * ctrlLocalGateCount fsk p_g) (fun k => (hc k).1)
    ((S : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ))) (by positivity) (fun k => (hc k).2.2)
  refine ⟨hprod.1, ?_, h6Total_eq_len_work_data q_len m a d,
    compiledCtrlReusableProdTarget hq (fun k => evalLocalCircuitFlat (C k)),
    hprod.2.1, hprod.2.2.1, hprod.2.2.2⟩
  calc compiledReusableProdCircuitsSteps fsk p_g C
      ≤ ∑ _k : Fin m, S * ctrlLocalBitOps fsk p_g :=
        Finset.sum_le_sum fun k _ => (hc k).2.1
    _ = m * (S * ctrlLocalBitOps fsk p_g) := by simp

end CompiledReusableProduct

/-!
## Section 3 — Compiled Lemma H.7 (`compiledCleanSimWord`, `lem_compiled_clean_sim`)

Given ANY controlled block-encoding Clifford+T word `w_ctrl` approximating `ctrl(en, U_A)` on
`a + d` qubits (where `zeroBlock U_A = A.mat` is Hermitian), we construct:
1. `taylorLCUCoreWord`: `PREP† · H6(sgnPhase ++ w_ctrl) · MCX(len = m + 1 → junk) · PREP`
   whose exact target unitary has zero block `(1/2) ∑_{k=0}^m ((-i x)^k / k!) A^k`.
2. `h7StepWord`: 1-step oblivious amplitude amplification `W · R_mcz · W† · R_mcz · W` using
   `mczAllZeroWord` on the `h7CoreAncCount m a` core ancillas, matching `-W · cleanReflect · W† · cleanReflect · W`
   up to a global `-1 = e^{iπ}` phase while keeping `h7MczAnc, h7MczFlag = 0` strictly invariant.
3. `compiledCleanSimWord`: `r` consecutive repetitions of `h7StepWord` at step `x = t / r`,
   proving `evalCliffordTWord_compiledCleanSim` (generic, reused by common-clock Lemma H.1)
   and `lem_compiled_clean_sim` (specialized to `LocalGateCircuitDesc a d S`).
-/

section CompiledCleanSim

/-- Length-register width for Taylor truncation degree `m`: `Nat.clog 2 (m + 2)` bits,
    ensuring `m + 1 < 2 ^ h7QLen m` and `2 ^ h7QLen m ≤ 2 * (m + 2)`. -/
abbrev h7QLen (m : ℕ) : ℕ := Nat.clog 2 (m + 2)

lemma h7QLen_gt (m : ℕ) : m + 1 < 2 ^ h7QLen m :=
  lt_of_lt_of_le (Nat.lt_succ_self (m + 1)) (Nat.le_pow_clog (by norm_num) (m + 2))

lemma h7QLen_gt_m (m : ℕ) : m < 2 ^ h7QLen m :=
  lt_trans (Nat.lt_succ_self m) (h7QLen_gt m)

lemma h7QLen_pow_le (m : ℕ) : 2 ^ h7QLen m ≤ 2 * (m + 2) := by
  have h1 : 1 ≤ h7QLen m := by
    have hgt := h7QLen_gt m
    by_contra h0
    have hz : h7QLen m = 0 := by omega
    rw [hz, pow_zero] at hgt; omega
  have hlt : 2 ^ (h7QLen m - 1) < m + 2 :=
    (Nat.lt_clog_iff_pow_lt (b := 2) (by norm_num)).mp (Nat.sub_lt h1 Nat.zero_lt_one)
  have hpow : 2 ^ h7QLen m = 2 * 2 ^ (h7QLen m - 1) := by
    conv_lhs => rw [show h7QLen m = (h7QLen m - 1) + 1 by omega, pow_succ, mul_comm]
  omega

/-- Core register width of Taylor LCU (`h6Total` + `q_len` prep ancillas + `prepFlag` + `junk`). -/
abbrev h7CoreTotal (m a d : ℕ) : ℕ :=
  h6Total (h7QLen m) m a d + h7QLen m + 2

/-- Core non-data ancilla count (`h7CoreAncCount m a + d = h7CoreTotal m a d`). -/
abbrev h7CoreAncCount (m a : ℕ) : ℕ :=
  h7QLen m + h6WorkQubits (h7QLen m) m a + h7QLen m + 2

lemma h7CoreTotal_eq (m a d : ℕ) : h7CoreTotal m a d = h7CoreAncCount m a + d := by
  unfold h7CoreTotal h7CoreAncCount
  have h := h6Total_eq_len_work_data (h7QLen m) m a d
  omega

/-- Wire embeddings inside `h7CoreTotal m a d`. -/
abbrev h7CoreH6Emb (m a d : ℕ) : Fin (h6Total (h7QLen m) m a d) ↪ Fin (h7CoreTotal m a d) :=
  offsetEmb _ 0 (h6Total (h7QLen m) m a d) (by unfold h7CoreTotal; omega)

abbrev h7CoreLenEmb (m a d : ℕ) : Fin (h7QLen m) ↪ Fin (h7CoreTotal m a d) :=
  offsetEmb _ 0 (h7QLen m) (by unfold h7CoreTotal h6Total; omega)

abbrev h7CoreCntEmb (m a d : ℕ) : Fin (counterBits m) ↪ Fin (h7CoreTotal m a d) :=
  offsetEmb _ (h7QLen m) (counterBits m) (by unfold h7CoreTotal h6Total; omega)

abbrev h7CoreShAncEmb (m a d : ℕ) : Fin a ↪ Fin (h7CoreTotal m a d) :=
  offsetEmb _ (h7QLen m + counterBits m) a (by unfold h7CoreTotal h6Total; omega)

abbrev h7CoreDataEmb (m a d : ℕ) : Fin d ↪ Fin (h7CoreTotal m a d) :=
  offsetEmb _ (h7QLen m + counterBits m + a) d (by unfold h7CoreTotal h6Total; omega)

abbrev h7PrepAncEmb (m a d : ℕ) : Fin (h7QLen m) ↪ Fin (h7CoreTotal m a d) :=
  offsetEmb _ (h6Total (h7QLen m) m a d) (h7QLen m) (by unfold h7CoreTotal; omega)

abbrev h7PrepFlag (m a d : ℕ) : Fin (h7CoreTotal m a d) :=
  ⟨h6Total (h7QLen m) m a d + h7QLen m, by unfold h7CoreTotal; omega⟩

abbrev h7Junk (m a d : ℕ) : Fin (h7CoreTotal m a d) :=
  ⟨h6Total (h7QLen m) m a d + h7QLen m + 1, by unfold h7CoreTotal; omega⟩

/-- Explicit bijection splitting `Fin (h7CoreTotal m a d)` into `Fin (h7CoreAncCount m a)` (all non-data wires)
    and `Fin d` (exactly `h7CoreDataEmb m a d`). -/
def h7CoreWireEquiv (m a d : ℕ) :
    Fin (h7CoreAncCount m a) ⊕ Fin d ≃ Fin (h7CoreTotal m a d) where
  toFun
    | .inl r =>
        let pre := h7QLen m + counterBits m + a
        if h : r.val < pre then ⟨r.val, by unfold h7CoreTotal h6Total; omega⟩
        else ⟨r.val + d, by
          have hr := r.isLt; have heq := h7CoreTotal_eq m a d; omega⟩
    | .inr s => h7CoreDataEmb m a d s
  invFun u :=
    let pre := h7QLen m + counterBits m + a
    if h1 : u.val < pre then
      .inl ⟨u.val, by unfold h7CoreAncCount h6WorkQubits; omega⟩
    else if h2 : u.val < pre + d then
      .inr ⟨u.val - pre, by omega⟩
    else
      .inl ⟨u.val - d, by have hu := u.isLt; have heq := h7CoreTotal_eq m a d; omega⟩
  left_inv x := by
    cases x with
    | inl r =>
        dsimp only
        by_cases h1 : r.val < h7QLen m + counterBits m + a
        · simp only [h1, ↓reduceDIte]
        · simp only [h1, ↓reduceDIte]
          have h2 : ¬ (r.val + d < h7QLen m + counterBits m + a) := by omega
          have h3 : ¬ (r.val + d < h7QLen m + counterBits m + a + d) := by omega
          simp only [h2, h3, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp only; omega
    | inr s =>
        dsimp only
        have hs := s.isLt
        have hval : (h7CoreDataEmb m a d s).val = h7QLen m + counterBits m + a + s.val :=
          offsetEmb_apply _ _ _ _ s
        have h1 : ¬ ((h7CoreDataEmb m a d s).val < h7QLen m + counterBits m + a) := by omega
        have h2 : (h7CoreDataEmb m a d s).val < h7QLen m + counterBits m + a + d := by omega
        simp only [h1, h2, ↓reduceDIte]
        congr 1; apply Fin.ext; dsimp only; omega
  right_inv u := by
    dsimp only
    by_cases h1 : u.val < h7QLen m + counterBits m + a
    · simp only [h1, ↓reduceDIte]
    · by_cases h2 : u.val < h7QLen m + counterBits m + a + d
      · simp only [h1, h2, ↓reduceDIte]
        apply Fin.ext; rw [offsetEmb_apply]; dsimp only; omega
      · simp only [h1, h2, ↓reduceDIte]
        have h3 : ¬ (u.val - d < h7QLen m + counterBits m + a) := by omega
        simp only [h3, ↓reduceDIte]
        apply Fin.ext; dsimp only; omega

/-- Qubit-vector split equivalence `QubitVec (h7CoreAncCount m a) × QubitVec d ≃ QubitVec (h7CoreTotal m a d)`. -/
def h7CoreVecEquiv (m a d : ℕ) :
    QubitVec (h7CoreAncCount m a) × QubitVec d ≃ QubitVec (h7CoreTotal m a d) where
  toFun p u := match (h7CoreWireEquiv m a d).symm u with
    | .inl r => p.1 r
    | .inr s => p.2 s
  invFun v :=
    (fun r => v (h7CoreWireEquiv m a d (.inl r)),
     fun s => v (h7CoreWireEquiv m a d (.inr s)))
  left_inv p := by
    ext r
    · dsimp only; rw [Equiv.symm_apply_apply]
    · dsimp only; rw [Equiv.symm_apply_apply]
  right_inv v := by
    funext u
    dsimp only
    cases h : (h7CoreWireEquiv m a d).symm u with
    | inl r =>
        have hu : u = h7CoreWireEquiv m a d (.inl r) := ((Equiv.symm_apply_eq _).mp h)
        rw [hu]
    | inr s =>
        have hu : u = h7CoreWireEquiv m a d (.inr s) := ((Equiv.symm_apply_eq _).mp h)
        rw [hu]

lemma h7CoreVecEquiv_data (m a d : ℕ) (av : QubitVec (h7CoreAncCount m a)) (dv : QubitVec d)
    (s : Fin d) : h7CoreVecEquiv m a d (av, dv) (h7CoreDataEmb m a d s) = dv s := by
  change h7CoreVecEquiv m a d (av, dv) (h7CoreWireEquiv m a d (.inr s)) = dv s
  simp [h7CoreVecEquiv]

lemma h7CoreVecEquiv_zero_anc (m a d : ℕ) (dv : QubitVec d) (u : Fin (h7CoreTotal m a d))
    (hu : u ∉ Set.range (h7CoreDataEmb m a d)) :
    h7CoreVecEquiv m a d (0, dv) u = 0 := by
  simp only [h7CoreVecEquiv, Equiv.coe_fn_mk]
  cases h : (h7CoreWireEquiv m a d).symm u with
  | inl r => rfl
  | inr s =>
      exfalso; apply hu; refine ⟨s, ?_⟩
      exact ((Equiv.symm_apply_eq _).mp h).symm

/-- Total qubit count for compiled clean Hamiltonian simulation (`lem:clean-sim`):
    `h7CoreTotal m a d` + `h7CoreAncCount m a` MCZ scratch ancillas + `1` MCZ flag. -/
abbrev h7Total (m a d : ℕ) : ℕ :=
  h7CoreTotal m a d + h7CoreAncCount m a + 1

/-- Total clean ancilla count for compiled Lemma H.7 (`8 q_len + 4 counterBits m + 4 a + 15 = O(a + log m)`). -/
abbrev h7AncCount (m a : ℕ) : ℕ :=
  h7CoreAncCount m a + h7CoreAncCount m a + 1

lemma h7Total_eq (m a d : ℕ) : h7Total m a d = h7AncCount m a + d := by
  unfold h7Total h7AncCount
  have h := h7CoreTotal_eq m a d
  omega

lemma h7AncCount_formula (m a : ℕ) :
    h7AncCount m a = 8 * h7QLen m + 4 * counterBits m + 4 * a + 15 := by
  unfold h7AncCount h7CoreAncCount h6WorkQubits; omega

abbrev h7CoreEmb (m a d : ℕ) : Fin (h7CoreTotal m a d) ↪ Fin (h7Total m a d) :=
  offsetEmb _ 0 (h7CoreTotal m a d) (by unfold h7Total; omega)

abbrev h7MczAncEmb (m a d : ℕ) : Fin (h7CoreAncCount m a) ↪ Fin (h7Total m a d) :=
  offsetEmb _ (h7CoreTotal m a d) (h7CoreAncCount m a) (by unfold h7Total; omega)

abbrev h7MczFlag (m a d : ℕ) : Fin (h7Total m a d) :=
  ⟨h7CoreTotal m a d + h7CoreAncCount m a, by unfold h7Total; omega⟩

/-- Embedding of the `h7CoreAncCount m a` core ancillas inside `Fin (h7Total m a d)`. -/
def h7CoreAncEmb (m a d : ℕ) : Fin (h7CoreAncCount m a) ↪ Fin (h7Total m a d) where
  toFun r := h7CoreEmb m a d (h7CoreWireEquiv m a d (.inl r))
  inj' r₁ r₂ h := by
    have h1 := (h7CoreEmb m a d).injective h
    have h2 := (h7CoreWireEquiv m a d).injective h1
    exact Sum.inl.inj h2

/-- Explicit bijection splitting `Fin (h7Total m a d)` into `Fin (h7AncCount m a)` and `Fin d`. -/
def h7FullWireEquiv (m a d : ℕ) :
    Fin (h7AncCount m a) ⊕ Fin d ≃ Fin (h7Total m a d) where
  toFun
    | .inl r =>
        if h : r.val < h7CoreAncCount m a then
          h7CoreEmb m a d (h7CoreWireEquiv m a d (.inl ⟨r.val, h⟩))
        else
          ⟨h7CoreTotal m a d + (r.val - h7CoreAncCount m a), by
            have hr := r.isLt; unfold h7Total h7AncCount at *; omega⟩
    | .inr s => h7CoreEmb m a d (h7CoreWireEquiv m a d (.inr s))
  invFun u :=
    if h : u.val < h7CoreTotal m a d then
      match (h7CoreWireEquiv m a d).symm ⟨u.val, h⟩ with
      | .inl r => .inl ⟨r.val, by have := r.isLt; unfold h7AncCount; omega⟩
      | .inr s => .inr s
    else
      .inl ⟨h7CoreAncCount m a + (u.val - h7CoreTotal m a d), by
        have hu := u.isLt; unfold h7Total h7AncCount at *; omega⟩
  left_inv x := by
    cases x with
    | inl r =>
        dsimp only
        by_cases h : r.val < h7CoreAncCount m a
        · simp only [h, ↓reduceDIte]
          have hlt : (h7CoreEmb m a d (h7CoreWireEquiv m a d (.inl ⟨r.val, h⟩))).val < h7CoreTotal m a d := by
            rw [offsetEmb_apply]; simp
          simp only [hlt, ↓reduceDIte]
          have hfin : (⟨(h7CoreEmb m a d (h7CoreWireEquiv m a d (.inl ⟨r.val, h⟩))).val, hlt⟩ :
              Fin (h7CoreTotal m a d)) = h7CoreWireEquiv m a d (.inl ⟨r.val, h⟩) := by
            apply Fin.ext; rw [offsetEmb_apply]; simp
          rw [hfin, Equiv.symm_apply_apply]
        · simp only [h, ↓reduceDIte]
          have hnot : ¬ (h7CoreTotal m a d + (r.val - h7CoreAncCount m a) < h7CoreTotal m a d) := by omega
          simp only [hnot, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp only; omega
    | inr s =>
        dsimp only
        have hlt : (h7CoreEmb m a d (h7CoreWireEquiv m a d (.inr s))).val < h7CoreTotal m a d := by
          rw [offsetEmb_apply]; simp
        simp only [hlt, ↓reduceDIte]
        have hfin : (⟨(h7CoreEmb m a d (h7CoreWireEquiv m a d (.inr s))).val, hlt⟩ :
            Fin (h7CoreTotal m a d)) = h7CoreWireEquiv m a d (.inr s) := by
          apply Fin.ext; rw [offsetEmb_apply]; simp
        rw [hfin, Equiv.symm_apply_apply]
  right_inv u := by
    dsimp only
    by_cases h : u.val < h7CoreTotal m a d
    · simp only [h, ↓reduceDIte]
      cases hmatch : (h7CoreWireEquiv m a d).symm ⟨u.val, h⟩ with
      | inl r =>
          dsimp only
          have hr : r.val < h7CoreAncCount m a := r.isLt
          simp only [hr, ↓reduceDIte]
          have heq : h7CoreWireEquiv m a d (.inl r) = ⟨u.val, h⟩ :=
            ((Equiv.symm_apply_eq _).mp hmatch).symm
          rw [heq]; apply Fin.ext; rw [offsetEmb_apply]; simp
      | inr s =>
          dsimp only
          have heq : h7CoreWireEquiv m a d (.inr s) = ⟨u.val, h⟩ :=
            ((Equiv.symm_apply_eq _).mp hmatch).symm
          rw [heq]; apply Fin.ext; rw [offsetEmb_apply]; simp
    · simp only [h, ↓reduceDIte]
      have hnot : ¬ (h7CoreAncCount m a + (u.val - h7CoreTotal m a d) < h7CoreAncCount m a) := by omega
      simp only [hnot, ↓reduceDIte]
      apply Fin.ext; dsimp only; omega

/-- Full qubit-vector split `QubitVec (h7AncCount m a) × QubitVec d ≃ QubitVec (h7Total m a d)`. -/
def h7FullVecEquiv (m a d : ℕ) :
    QubitVec (h7AncCount m a) × QubitVec d ≃ QubitVec (h7Total m a d) where
  toFun p u := match (h7FullWireEquiv m a d).symm u with
    | .inl r => p.1 r
    | .inr s => p.2 s
  invFun v :=
    (fun r => v (h7FullWireEquiv m a d (.inl r)),
     fun s => v (h7FullWireEquiv m a d (.inr s)))
  left_inv p := by
    ext r
    · dsimp only; rw [Equiv.symm_apply_apply]
    · dsimp only; rw [Equiv.symm_apply_apply]
  right_inv v := by
    funext u
    dsimp only
    cases h : (h7FullWireEquiv m a d).symm u with
    | inl r =>
        have hu : u = h7FullWireEquiv m a d (.inl r) := ((Equiv.symm_apply_eq _).mp h)
        rw [hu]
    | inr s =>
        have hu : u = h7FullWireEquiv m a d (.inr s) := ((Equiv.symm_apply_eq _).mp h)
        rw [hu]

/-- Taylor LCU amplitude vector padded with `0`s on `QubitVec (h7QLen m)`. -/
def taylorAmpVec (x : ℝ) (m : ℕ) : QubitVec (h7QLen m) → ℝ := fun v =>
  if h : qubitVecToNat v < m + 2 then taylorAmp x m ⟨qubitVecToNat v, h⟩ else 0

lemma taylorAmpVec_nonneg (x : ℝ) (m : ℕ) (v : QubitVec (h7QLen m)) :
    0 ≤ taylorAmpVec x m v := by
  unfold taylorAmpVec
  split_ifs with h
  · unfold taylorAmp; split_ifs <;> exact Real.sqrt_nonneg _
  · exact le_rfl

lemma taylorAmpVec_sq_sum {x : ℝ} (hx : |x| ≤ 1 / 2) (m : ℕ) :
    ∑ v : QubitVec (h7QLen m), (taylorAmpVec x m v) ^ 2 = 1 := by
  rw [← Equiv.sum_comp (qubitVecEquivFin (h7QLen m)).symm]
  have hterm : ∀ j : Fin (2 ^ h7QLen m),
      (taylorAmpVec x m ((qubitVecEquivFin (h7QLen m)).symm j)) ^ 2 =
      if h : j.val < m + 2 then (taylorAmp x m ⟨j.val, h⟩) ^ 2 else 0 := by
    intro j
    have hv : qubitVecToNat ((qubitVecEquivFin (h7QLen m)).symm j) = j.val :=
      congrArg Fin.val ((qubitVecEquivFin (h7QLen m)).apply_symm_apply j)
    simp only [taylorAmpVec, hv]
    split_ifs <;> simp
  simp_rw [hterm]
  have hle : m + 2 ≤ 2 ^ h7QLen m := Nat.le_pow_clog (by norm_num) (m + 2)
  rw [Fin.sum_univ_eq_sum_range (fun k => if h : k < m + 2 then (taylorAmp x m ⟨k, h⟩) ^ 2 else 0)]
  rw [← Finset.sum_subset (Finset.range_mono hle) (fun k _ hk => by
    have hnot : ¬ k < m + 2 := by simpa [Finset.mem_range] using hk
    simp [hnot])]
  rw [← Fin.sum_univ_eq_sum_range (fun k => if h : k < m + 2 then (taylorAmp x m ⟨k, h⟩) ^ 2 else 0)]
  calc ∑ k : Fin (m + 2), (if h : k.val < m + 2 then (taylorAmp x m ⟨k.val, h⟩) ^ 2 else 0)
      = ∑ k : Fin (m + 2), (taylorAmp x m k) ^ 2 :=
        Finset.sum_congr rfl fun k _ => by simp [k.isLt]
    _ = 1 := taylorAmp_norm_sq hx m

/-- Binary-tree state preparation word for `taylorAmpVec x m` on `h7CoreLenEmb`. -/
def h7PrepWord (fsk : FiniteSynthSpec) (p_g m a d : ℕ) (x : ℝ) :
    List (CliffordTGate (h7CoreTotal m a d)) :=
  binaryTreePrepWord fsk p_g
    (h7CoreLenEmb m a d) (h7PrepAncEmb m a d) (h7PrepFlag m a d)
    (h7CoreLenEmb m a d).injective (h7PrepAncEmb m a d).injective
    (offsetEmb_disj _ _ (Or.inl (by unfold h6Total; omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by unfold h6Total; omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (taylorAmpVec x m)

/-- Exact target unitary of `h7PrepWord`. -/
def h7PrepTarget (fsk : FiniteSynthSpec) (p_g m a d : ℕ) (x : ℝ) :
    Matrix (QubitVec (h7CoreTotal m a d)) (QubitVec (h7CoreTotal m a d)) ℂ :=
  binaryTreePrepTarget fsk p_g
    (h7CoreLenEmb m a d) (h7PrepAncEmb m a d) (h7PrepFlag m a d)
    (h7CoreLenEmb m a d).injective (h7PrepAncEmb m a d).injective
    (offsetEmb_disj _ _ (Or.inl (by unfold h6Total; omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by unfold h6Total; omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (taylorAmpVec x m)

/-- Exact zero-padding branch detector: flips `h7Junk` iff `h7CoreLenEmb = m + 1`,
    reusing `h7PrepAncEmb` as clean scratch. -/
def h7JunkWord (m a d : ℕ) : List (CliffordTGate (h7CoreTotal m a d)) :=
  mcxPatternWord (h7QLen m)
    (h7CoreLenEmb m a d) (h7PrepAncEmb m a d) (h7Junk m a d)
    (offsetEmb_disj _ _ (Or.inl (by unfold h6Total; omega)))
    (h7PrepAncEmb m a d).injective
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (natToQubitVec (h7QLen m) (m + 1))

/-- Embedded H.6 reusable product word inside `h7CoreTotal m a d`, with each controlled step
    combining `sgnPhaseWord x (h6En ...)` and `w_ctrl`. -/
def h7H6Word {m a d : ℕ} (x : ℝ)
    (w_ctrl : List (CliffordTGate (h6Total (h7QLen m) m a d))) :
    List (CliffordTGate (h7CoreTotal m a d)) :=
  embedCliffordTWord (h7CoreH6Emb m a d)
    (compiledCtrlReusableProdWord fun _ : Fin m =>
      sgnPhaseWord x (h6En (h7QLen m) m a d) ++ w_ctrl)

/-- Full Taylor LCU core word on `h7CoreTotal m a d`. -/
def taylorLCUCoreWord {m a d : ℕ} (fsk : FiniteSynthSpec) (p_g : ℕ) (x : ℝ)
    (w_ctrl : List (CliffordTGate (h6Total (h7QLen m) m a d))) :
    List (CliffordTGate (h7CoreTotal m a d)) :=
  adjointCliffordTWord (h7PrepWord fsk p_g m a d x) ++
    h7H6Word x w_ctrl ++ h7JunkWord m a d ++ h7PrepWord fsk p_g m a d x

lemma taylorLCUCoreWord_length_le {m a d : ℕ} (fsk : FiniteSynthSpec) (p_g : ℕ) (hp_g : 1 ≤ p_g)
    (x : ℝ) (w_ctrl : List (CliffordTGate (h6Total (h7QLen m) m a d))) (G_ctrl : ℕ)
    (hG : w_ctrl.length ≤ G_ctrl) :
    (taylorLCUCoreWord fsk p_g x w_ctrl).length ≤
      m * (G_ctrl + 120 * h7QLen m + 108 * a + 31 * counterBits m + 28) +
      2 * (2 ^ h7QLen m * (fsk.gateCount 2 p_g + 108 * h7QLen m + 12)) +
      54 * h7QLen m + 8 := by
  have hprep : (h7PrepWord fsk p_g m a d x).length ≤
      2 ^ h7QLen m * (fsk.gateCount 2 p_g + 108 * h7QLen m + 12) := by
    rw [h7PrepWord]; exact binaryTreePrepWord_length_le fsk p_g hp_g _ _ _ _ _ _ _ _ _
  have hjunk : (h7JunkWord m a d).length ≤ 54 * h7QLen m + 8 := by
    rw [h7JunkWord]; exact (mcxPatternWord_length_le _ _ _ _ _ _ _ _).trans (by omega)
  have hh6 : (h7H6Word x w_ctrl).length ≤
      m * ((G_ctrl + 2) + 120 * h7QLen m + 108 * a + 31 * counterBits m + 26) := by
    rw [h7H6Word, embedCliffordTWord_length]
    exact compiledCtrlReusableProdWord_length_le _ (G_ctrl + 2) fun _ => by
      simp only [List.length_append, sgnPhaseWord_length]; omega
  simp only [taylorLCUCoreWord, List.length_append, adjointCliffordTWord_length]
  have hmul : m * ((G_ctrl + 2) + 120 * h7QLen m + 108 * a + 31 * counterBits m + 26) =
      m * (G_ctrl + 120 * h7QLen m + 108 * a + 31 * counterBits m + 28) := by ring
  omega

/-- Exact unitary target of `taylorLCUCoreWord`. -/
def taylorLCUCoreTarget {m a d : ℕ} (fsk : FiniteSynthSpec) (p_g : ℕ) (x : ℝ)
    (U_A : Matrix (QubitVec (a + d)) (QubitVec (a + d)) ℂ) :
    Matrix (QubitVec (h7CoreTotal m a d)) (QubitVec (h7CoreTotal m a d)) ℂ :=
  let c : ℂ := if 0 ≤ x then -Complex.I else Complex.I
  (h7PrepTarget fsk p_g m a d x)ᴴ *
    liftSubsetMat (h7CoreH6Emb m a d)
      (compiledCtrlReusableProdTarget (h7QLen_gt_m m) (fun _ : Fin m => c • U_A)) *
    evalCliffordTWord (h7JunkWord m a d) *
    h7PrepTarget fsk p_g m a d x

/-- Helper: `sgnPhaseWord x ctrl ++ w_ctrl` approximates `ctrlEmbeddedMat ctrl emb (c • U_A)`. -/
private lemma evalCliffordTWord_sgnPhase_append {N d : ℕ} (x : ℝ) (ctrl : Fin N)
    (emb : Fin d ↪ Fin N)
    (w_ctrl : List (CliffordTGate N)) (U : Matrix (QubitVec d) (QubitVec d) ℂ)
    (δ_u : ℝ) (φ : ℝ)
    (herr : ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w_ctrl -
      ctrlEmbeddedMat ctrl emb U‖ ≤ δ_u) :
    let c : ℂ := if 0 ≤ x then -Complex.I else Complex.I
    ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord (sgnPhaseWord x ctrl ++ w_ctrl) -
      ctrlEmbeddedMat ctrl emb (c • U)‖ ≤ δ_u := by
  intro c
  have hdiag_u : evalCliffordTWord (sgnPhaseWord x ctrl) ∈ Matrix.unitaryGroup (QubitVec N) ℂ :=
    evalCliffordTWord_mem_unitary _
  have hmul_eq : evalCliffordTWord (sgnPhaseWord x ctrl) * ctrlEmbeddedMat ctrl emb U =
      ctrlEmbeddedMat ctrl emb (c • U) := by
    rw [evalCliffordTWord_sgnPhase]
    ext y z
    rw [Matrix.diagonal_mul]
    by_cases hyz : y ctrl = 1 ∧ z ctrl = 1
    · simp only [ctrlEmbeddedMat, hyz, and_self, ↓reduceIte, c, ← liftSubsetMat_smul,
        Matrix.smul_apply, smul_eq_mul]
    · simp only [ctrlEmbeddedMat, hyz, ↓reduceIte]
      by_cases hy : y = z
      · subst hy
        have hnot1 : y ctrl ≠ 1 := fun h => hyz ⟨h, h⟩
        simp [hnot1]
      · simp [hy]
  rw [evalCliffordTWord_append, ← mul_smul_comm, ← hmul_eq, ← mul_sub]
  calc ‖evalCliffordTWord (sgnPhaseWord x ctrl) *
          (Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w_ctrl -
            ctrlEmbeddedMat ctrl emb U)‖
      ≤ ‖evalCliffordTWord (sgnPhaseWord x ctrl)‖ *
          ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w_ctrl -
            ctrlEmbeddedMat ctrl emb U‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ 1 * δ_u := mul_le_mul (unitary_l2_opNorm_le_one hdiag_u) herr (norm_nonneg _) zero_le_one
    _ = δ_u := one_mul _

/-- Helper: `matFinProd k (fun _ => M) = M ^ k`. -/
private lemma matFinProd_const {α : Type} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℂ) : ∀ k : ℕ, matFinProd k (fun _ => M) = M ^ k
  | 0 => rfl
  | k + 1 => by simp only [matFinProd, matFinProd_const M k, pow_succ']

/-- Exact evaluation and zero-block theorem for `taylorLCUCoreWord`. -/
theorem evalCliffordTWord_taylorLCUCore {m a d : ℕ} (fsk : FiniteSynthSpec) (p_g : ℕ) (hp_g : 1 ≤ p_g)
    {x : ℝ} (hx : |x| ≤ 1 / 2)
    (w_ctrl : List (CliffordTGate (h6Total (h7QLen m) m a d)))
    (U_A : Matrix (QubitVec (a + d)) (QubitVec (a + d)) ℂ)
    (hU : U_A ∈ Matrix.unitaryGroup (QubitVec (a + d)) ℂ)
    (A : HermitianMat (QubitVec d) ℂ)
    (hA : zeroBlock (fun p q : QubitVec a × QubitVec d =>
      U_A (splitAddEquiv a d p) (splitAddEquiv a d q)) = A.mat)
    (δ_u : ℝ) (hδ : 0 ≤ δ_u)
    (herr_u : ∃ φ : ℝ,
      ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w_ctrl -
        ctrlEmbeddedMat (h6En (h7QLen m) m a d) (h6ShDataEmb (h7QLen m) m a d) U_A‖ ≤ δ_u) :
    taylorLCUCoreTarget fsk p_g x U_A ∈ Matrix.unitaryGroup (QubitVec (h7CoreTotal m a d)) ℂ ∧
    (∃ φ : ℝ,
      ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord (taylorLCUCoreWord fsk p_g x w_ctrl) -
        taylorLCUCoreTarget fsk p_g x U_A‖ ≤
        (m : ℝ) * δ_u + 2 * ((2 : ℝ) ^ h7QLen m * (2 : ℝ) ^ (-(p_g : ℝ)))) ∧
    zeroBlock (reindexMat (h7CoreVecEquiv m a d) (taylorLCUCoreTarget fsk p_g x U_A)) =
      (1 / 2 : ℂ) • ∑ j ∈ Finset.range (m + 1),
        (((j.factorial : ℂ))⁻¹ * (-Complex.I * (x : ℂ)) ^ j) • A.mat ^ j := by
  classical
  set c : ℂ := if 0 ≤ x then -Complex.I else Complex.I
  have hc_star : star c * c = 1 := by
    dsimp only [c]; split_ifs <;> simp
  have hcU_mem : c • U_A ∈ Matrix.unitaryGroup (QubitVec (a + d)) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hU ⊢
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc_star, one_smul, hU]
  have hprep_eval := evalCliffordTWord_binaryTreePrep fsk p_g hp_g
    (h7CoreLenEmb m a d) (h7PrepAncEmb m a d) (h7PrepFlag m a d)
    (h7CoreLenEmb m a d).injective (h7PrepAncEmb m a d).injective
    (offsetEmb_disj _ _ (Or.inl (by unfold h6Total; omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by unfold h6Total; omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (taylorAmpVec x m) (taylorAmpVec_nonneg x m) (taylorAmpVec_sq_sum hx m)
  obtain ⟨φ_u, hφ_u⟩ := herr_u
  have hh6_raw := evalCliffordTWord_compiledCtrlReusableProd (h7QLen_gt_m m)
    (fun _ : Fin m => sgnPhaseWord x (h6En (h7QLen m) m a d) ++ w_ctrl)
    (fun _ : Fin m => c • U_A) (fun _ => hcU_mem)
    (2 + w_ctrl.length) (fun _ => by simp [sgnPhaseWord_length])
    δ_u hδ (fun _ => ⟨φ_u, evalCliffordTWord_sgnPhase_append x _ _ w_ctrl U_A δ_u φ_u hφ_u⟩)
  -- Lift H.6 target & error onto `h7CoreTotal m a d` via `h7CoreH6Emb`
  set U_h6_sub := compiledCtrlReusableProdTarget (h7QLen_gt_m m) (fun _ : Fin m => c • U_A)
  have hU_h6_emb_u : liftSubsetMat (h7CoreH6Emb m a d) U_h6_sub ∈
      Matrix.unitaryGroup (QubitVec (h7CoreTotal m a d)) ℂ :=
    liftSubsetMat_mem_unitary (h7CoreH6Emb m a d) hh6_raw.2.1
  have hU_h6_emb_err : ∃ φ : ℝ,
      ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord (h7H6Word x w_ctrl) -
        liftSubsetMat (h7CoreH6Emb m a d) U_h6_sub‖ ≤ (m : ℝ) * δ_u := by
    obtain ⟨φ, hφ⟩ := hh6_raw.2.2.1
    refine ⟨φ, ?_⟩
    rw [h7H6Word, evalCliffordTWord_embed, liftSubsetMat_smul, liftSubsetMat_sub]
    exact (liftSubsetMat_l2_opNorm_le _ _).trans hφ
  have hjunk_u : evalCliffordTWord (h7JunkWord m a d) ∈
      Matrix.unitaryGroup (QubitVec (h7CoreTotal m a d)) ℂ :=
    evalCliffordTWord_mem_unitary _
  have hprep_adj_u : (h7PrepTarget fsk p_g m a d x)ᴴ ∈
      Matrix.unitaryGroup (QubitVec (h7CoreTotal m a d)) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
    exact (Matrix.mem_unitaryGroup_iff').mp hprep_eval.1
  have hprep_adj_err : ∃ φ : ℝ,
      ‖Complex.exp (Complex.I * (φ : ℂ)) •
          evalCliffordTWord (adjointCliffordTWord (h7PrepWord fsk p_g m a d x)) -
        (h7PrepTarget fsk p_g m a d x)ᴴ‖ ≤ (2 : ℝ) ^ h7QLen m * (2 : ℝ) ^ (-(p_g : ℝ)) := by
    obtain ⟨φ, hφ⟩ := hprep_eval.2.1
    exact ⟨-φ, (phase_word_adjoint_sub_le _ _ _).le.trans hφ⟩
  -- Telescope the 4 factors of `taylorLCUCoreWord`!
  set ε_p : ℝ := (2 : ℝ) ^ h7QLen m * (2 : ℝ) ^ (-(p_g : ℝ))
  let steps : List (List (CliffordTGate (h7CoreTotal m a d)) ×
      Matrix (QubitVec (h7CoreTotal m a d)) (QubitVec (h7CoreTotal m a d)) ℂ × ℝ) :=
    [(adjointCliffordTWord (h7PrepWord fsk p_g m a d x), (h7PrepTarget fsk p_g m a d x)ᴴ, ε_p),
     (h7H6Word x w_ctrl, liftSubsetMat (h7CoreH6Emb m a d) U_h6_sub, (m : ℝ) * δ_u),
     (h7JunkWord m a d, evalCliffordTWord (h7JunkWord m a d), 0),
     (h7PrepWord fsk p_g m a d x, h7PrepTarget fsk p_g m a d x, ε_p)]
  have htel := list_word_compile_telescope steps fun s hs => by
    simp only [steps, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact ⟨hprep_adj_u, hprep_adj_err⟩
    · exact ⟨hU_h6_emb_u, hU_h6_emb_err⟩
    · exact ⟨hjunk_u, ⟨0, by simp⟩⟩
    · exact ⟨hprep_eval.1, hprep_eval.2.1⟩
  have hprod_eq : (steps.map (fun s => s.2.1)).prod = taylorLCUCoreTarget fsk p_g x U_A := by
    simp [steps, taylorLCUCoreTarget, U_h6_sub, c, Matrix.mul_assoc]
  have hword_eq : steps.flatMap Prod.fst = taylorLCUCoreWord fsk p_g x w_ctrl := by
    simp [steps, taylorLCUCoreWord, List.append_assoc]
  have hsum_eq : (steps.map (fun s => s.2.2)).sum = (m : ℝ) * δ_u + 2 * ε_p := by
    simp [steps]; ring
  rw [hprod_eq, hword_eq, hsum_eq] at htel
  refine ⟨htel.1, htel.2, ?_⟩
  -- Part 3: Exact zero-block computation!
  obtain ⟨π_j, hj_eval, hj_clean⟩ := evalCliffordTWord_mcxPattern (h7QLen m)
    (h7CoreLenEmb m a d) (h7PrepAncEmb m a d) (h7Junk m a d)
    (offsetEmb_disj _ _ (Or.inl (by unfold h6Total; omega)))
    (h7PrepAncEmb m a d).injective
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by unfold h6Total; omega)))
    (natToQubitVec (h7QLen m) (m + 1))
  ext dv_out dv_in
  simp only [zeroBlock_apply, reindexMat, Matrix.smul_apply, Matrix.sum_apply,
    smul_eq_mul]
  set x_in := h7CoreVecEquiv m a d (0, dv_in)
  set x_out := h7CoreVecEquiv m a d (0, dv_out)
  have hx_non_data : ∀ (dv : QubitVec d) (u : Fin (h7CoreTotal m a d)),
      u ∉ Set.range (h7CoreDataEmb m a d) → h7CoreVecEquiv m a d (0, dv) u = 0 :=
    h7CoreVecEquiv_zero_anc m a d
  have hprep_x : ∀ (dv : QubitVec d) (z : QubitVec (h7CoreTotal m a d)),
      h7PrepTarget fsk p_g m a d x z (h7CoreVecEquiv m a d (0, dv)) =
        if ∀ u, u ∉ Set.range (h7CoreLenEmb m a d) → z u = h7CoreVecEquiv m a d (0, dv) u then
          (taylorAmpVec x m (fun i => z (h7CoreLenEmb m a d i)) : ℂ)
        else 0 := fun dv z =>
    hprep_eval.2.2 (h7CoreVecEquiv m a d (0, dv)) z
      (fun i => hx_non_data dv _ (fun ⟨s, hs⟩ => offsetEmb_disj _ _ (Or.inr (by omega)) s i hs))
      (fun r => hx_non_data dv _ (fun ⟨s, hs⟩ => offsetEmb_disj _ _ (Or.inl (by unfold h6Total; omega)) s r hs))
      (hx_non_data dv _ (fun ⟨s, hs⟩ => offsetEmb_ne_wire _ _ (Or.inr (by unfold h6Total; omega)) s hs.symm))
  have hprep_out : ∀ z : QubitVec (h7CoreTotal m a d),
      h7PrepTarget fsk p_g m a d x z x_out =
        if ∀ u, u ∉ Set.range (h7CoreLenEmb m a d) → z u = x_out u then
          (taylorAmpVec x m (fun i => z (h7CoreLenEmb m a d i)) : ℂ)
        else 0 := hprep_x dv_out
  have hprep_in : ∀ z : QubitVec (h7CoreTotal m a d),
      h7PrepTarget fsk p_g m a d x z x_in =
        if ∀ u, u ∉ Set.range (h7CoreLenEmb m a d) → z u = x_in u then
          (taylorAmpVec x m (fun i => z (h7CoreLenEmb m a d i)) : ℂ)
        else 0 := hprep_x dv_in
  -- Expand `(Pᴴ * (H6 * (J * P))) x_out x_in`
  change ((h7PrepTarget fsk p_g m a d x)ᴴ *
      liftSubsetMat (h7CoreH6Emb m a d) U_h6_sub *
      evalCliffordTWord (h7JunkWord m a d) *
      h7PrepTarget fsk p_g m a d x) x_out x_in = _
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_apply]
  -- Parameterize basis states differing from `x_out` only on `h7CoreLenEmb`
  let zOut (lv : QubitVec (h7QLen m)) : QubitVec (h7CoreTotal m a d) := fun u =>
    if h : ∃ i : Fin (h7QLen m), h7CoreLenEmb m a d i = u then lv h.choose else x_out u
  let zIn (lv : QubitVec (h7QLen m)) : QubitVec (h7CoreTotal m a d) := fun u =>
    if h : ∃ i : Fin (h7QLen m), h7CoreLenEmb m a d i = u then lv h.choose else x_in u
  have hzOut_len : ∀ lv i, zOut lv (h7CoreLenEmb m a d i) = lv i := fun lv i => by
    have h : ∃ j, h7CoreLenEmb m a d j = h7CoreLenEmb m a d i := ⟨i, rfl⟩
    have hch : h.choose = i := (h7CoreLenEmb m a d).injective h.choose_spec
    simp only [zOut, h, ↓reduceDIte, hch]
  have hzOut_out : ∀ lv u, u ∉ Set.range (h7CoreLenEmb m a d) → zOut lv u = x_out u := fun lv u hu => by
    have h : ¬ ∃ i, h7CoreLenEmb m a d i = u := fun ⟨i, hi⟩ => hu ⟨i, hi⟩
    simp [zOut, h]
  have hzIn_len : ∀ lv i, zIn lv (h7CoreLenEmb m a d i) = lv i := fun lv i => by
    have h : ∃ j, h7CoreLenEmb m a d j = h7CoreLenEmb m a d i := ⟨i, rfl⟩
    have hch : h.choose = i := (h7CoreLenEmb m a d).injective h.choose_spec
    simp only [zIn, h, ↓reduceDIte, hch]
  have hzIn_out : ∀ lv u, u ∉ Set.range (h7CoreLenEmb m a d) → zIn lv u = x_in u := fun lv u hu => by
    have h : ¬ ∃ i, h7CoreLenEmb m a d i = u := fun ⟨i, hi⟩ => hu ⟨i, hi⟩
    simp [zIn, h]
  have hzOut_zero : ∀ lv (u : Fin (h7CoreTotal m a d)), h7QLen m ≤ u.val →
      (u.val < h7QLen m + counterBits m + a ∨ h7QLen m + counterBits m + a + d ≤ u.val) →
      zOut lv u = 0 := fun lv u h1 h2 => by
    rw [hzOut_out lv u (fun ⟨i, hi⟩ => by
      have := congrArg Fin.val hi; rw [offsetEmb_apply] at this; have := i.isLt; omega)]
    exact hx_non_data dv_out u (fun ⟨s, hs⟩ => by
      have := congrArg Fin.val hs; rw [offsetEmb_apply] at this; have := s.isLt; omega)
  have hzIn_zero : ∀ lv (u : Fin (h7CoreTotal m a d)), h7QLen m ≤ u.val →
      (u.val < h7QLen m + counterBits m + a ∨ h7QLen m + counterBits m + a + d ≤ u.val) →
      zIn lv u = 0 := fun lv u h1 h2 => by
    rw [hzIn_out lv u (fun ⟨i, hi⟩ => by
      have := congrArg Fin.val hi; rw [offsetEmb_apply] at this; have := i.isLt; omega)]
    exact hx_non_data dv_in u (fun ⟨s, hs⟩ => by
      have := congrArg Fin.val hs; rw [offsetEmb_apply] at this; have := s.isLt; omega)
  have hzIn_clean_all : ∀ lv, h6ScratchClean (fun r => zIn lv (h7CoreH6Emb m a d r)) ∧
      (∀ r, zIn lv (h7CoreH6Emb m a d (h6CntEmb (h7QLen m) m a d r)) = 0) ∧
      (∀ r, zIn lv (h7CoreH6Emb m a d (h6ShAncEmb (h7QLen m) m a d r)) = 0) := fun lv =>
    ⟨⟨fun r => hzIn_zero lv _ (by simp [offsetEmb_apply]; omega) (Or.inr (by simp [offsetEmb_apply])),
      fun r => hzIn_zero lv _ (by simp [offsetEmb_apply]; omega) (Or.inr (by simp [offsetEmb_apply]; omega)),
      fun r => hzIn_zero lv _ (by simp [offsetEmb_apply]; omega) (Or.inr (by simp [offsetEmb_apply]; omega)),
      fun r => hzIn_zero lv _ (by simp [offsetEmb_apply]; omega) (Or.inr (by simp [offsetEmb_apply]; omega)),
      hzIn_zero lv _ (by simp [offsetEmb_apply]; omega) (Or.inr (by simp [offsetEmb_apply]; omega)),
      hzIn_zero lv _ (by simp [offsetEmb_apply]; omega) (Or.inr (by simp [offsetEmb_apply]; omega)),
      hzIn_zero lv _ (by simp [offsetEmb_apply]; omega) (Or.inr (by simp [offsetEmb_apply]; omega)),
      hzIn_zero lv _ (by simp [offsetEmb_apply]; omega) (Or.inr (by simp [offsetEmb_apply]; omega))⟩,
     fun r => hzIn_zero lv _ (by simp [offsetEmb_apply]) (Or.inl (by simp [offsetEmb_apply]; have := r.isLt; omega)),
     fun r => hzIn_zero lv _ (by simp [offsetEmb_apply]; omega) (Or.inl (by simp [offsetEmb_apply]))⟩
  have hzOut_clean_all : ∀ lv, h6ScratchClean (fun r => zOut lv (h7CoreH6Emb m a d r)) ∧
      (∀ r, zOut lv (h7CoreH6Emb m a d (h6CntEmb (h7QLen m) m a d r)) = 0) ∧
      (∀ r, zOut lv (h7CoreH6Emb m a d (h6ShAncEmb (h7QLen m) m a d r)) = 0) := fun lv =>
    ⟨⟨fun r => hzOut_zero lv _ (by simp [offsetEmb_apply]; omega) (Or.inr (by simp [offsetEmb_apply])),
      fun r => hzOut_zero lv _ (by simp [offsetEmb_apply]; omega) (Or.inr (by simp [offsetEmb_apply]; omega)),
      fun r => hzOut_zero lv _ (by simp [offsetEmb_apply]; omega) (Or.inr (by simp [offsetEmb_apply]; omega)),
      fun r => hzOut_zero lv _ (by simp [offsetEmb_apply]; omega) (Or.inr (by simp [offsetEmb_apply]; omega)),
      hzOut_zero lv _ (by simp [offsetEmb_apply]; omega) (Or.inr (by simp [offsetEmb_apply]; omega)),
      hzOut_zero lv _ (by simp [offsetEmb_apply]; omega) (Or.inr (by simp [offsetEmb_apply]; omega)),
      hzOut_zero lv _ (by simp [offsetEmb_apply]; omega) (Or.inr (by simp [offsetEmb_apply]; omega)),
      hzOut_zero lv _ (by simp [offsetEmb_apply]; omega) (Or.inr (by simp [offsetEmb_apply]; omega))⟩,
     fun r => hzOut_zero lv _ (by simp [offsetEmb_apply]) (Or.inl (by simp [offsetEmb_apply]; have := r.isLt; omega)),
     fun r => hzOut_zero lv _ (by simp [offsetEmb_apply]; omega) (Or.inl (by simp [offsetEmb_apply]))⟩
  have hzOut_inj : Function.Injective zOut := fun l₁ l₂ h => funext fun i => by
    have := congrFun h (h7CoreLenEmb m a d i); simpa [hzOut_len] using this
  have hzIn_inj : Function.Injective zIn := fun l₁ l₂ h => funext fun i => by
    have := congrFun h (h7CoreLenEmb m a d i); simpa [hzIn_len] using this
  -- Restrict outer sum to `Finset.univ.image zOut`
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image zOut)) (fun z _ hz => by
    rw [Matrix.conjTranspose_apply, hprep_out z]
    have hnot : ¬ (∀ u, u ∉ Set.range (h7CoreLenEmb m a d) → z u = x_out u) := by
      intro hok; apply hz; rw [Finset.mem_image]
      let lv : QubitVec (h7QLen m) := fun i => z (h7CoreLenEmb m a d i)
      refine ⟨lv, Finset.mem_univ _, funext fun u => ?_⟩
      by_cases hu : u ∈ Set.range (h7CoreLenEmb m a d)
      · obtain ⟨i, rfl⟩ := hu; exact hzOut_len lv i
      · rw [hzOut_out lv u hu, hok u hu]
    rw [ite_neg' hnot, star_zero, zero_mul])]
  rw [Finset.sum_image (fun _ _ _ _ h => hzOut_inj h)]
  -- For each `lv_out`, simplify inner sum `(H6 * (J * P)) (zOut lv_out) x_in`
  have hinner : ∀ lv_out : QubitVec (h7QLen m),
      (h7PrepTarget fsk p_g m a d x)ᴴ x_out (zOut lv_out) *
        (liftSubsetMat (h7CoreH6Emb m a d) U_h6_sub *
          (evalCliffordTWord (h7JunkWord m a d) * h7PrepTarget fsk p_g m a d x)) (zOut lv_out) x_in =
      if hlt : qubitVecToNat lv_out ≤ m then
        ((taylorAmp x m ⟨qubitVecToNat lv_out, by omega⟩ : ℝ) : ℂ) ^ 2 *
          ((c ^ qubitVecToNat lv_out) * (A.mat ^ qubitVecToNat lv_out) dv_out dv_in)
      else 0 := by
    intro lv_out
    have hbra : (h7PrepTarget fsk p_g m a d x)ᴴ x_out (zOut lv_out) =
        (taylorAmpVec x m lv_out : ℂ) := by
      rw [Matrix.conjTranspose_apply, hprep_out (zOut lv_out)]
      rw [ite_pos' (hzOut_out lv_out)]
      have hl : (fun i => zOut lv_out (h7CoreLenEmb m a d i)) = lv_out := funext (hzOut_len lv_out)
      rw [hl, Complex.star_def, Complex.conj_ofReal]
    rw [hbra]
    -- Expand `(H6 * (J * P)) (zOut lv_out) x_in = ∑ z, H6 (zOut lv_out) (π_j z) * P z x_in`
    have hjp : (liftSubsetMat (h7CoreH6Emb m a d) U_h6_sub *
        (evalCliffordTWord (h7JunkWord m a d) * h7PrepTarget fsk p_g m a d x)) (zOut lv_out) x_in =
        ∑ lv_in : QubitVec (h7QLen m),
          liftSubsetMat (h7CoreH6Emb m a d) U_h6_sub (zOut lv_out) (π_j (zIn lv_in)) *
            (taylorAmpVec x m lv_in : ℂ) := by
      rw [Matrix.mul_apply, h7JunkWord, hj_eval]
      have hmul_p : ∀ w : QubitVec (h7CoreTotal m a d),
          (permMat π_j * h7PrepTarget fsk p_g m a d x) w x_in =
            h7PrepTarget fsk p_g m a d x (π_j.symm w) x_in := fun w => by
        rw [Matrix.mul_apply, Finset.sum_eq_single (π_j.symm w)]
        · simp [permMat]
        · intro u _ hu
          rw [permMat, ite_neg' (fun h => hu ((Equiv.symm_apply_eq π_j).mpr h).symm), zero_mul]
        · simp
      simp_rw [hmul_p]
      rw [← Equiv.sum_comp π_j]
      simp_rw [Equiv.symm_apply_apply]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image zIn)) (fun z _ hz => by
        rw [hprep_in z]
        have hnot : ¬ (∀ u, u ∉ Set.range (h7CoreLenEmb m a d) → z u = x_in u) := by
          intro hok; apply hz; rw [Finset.mem_image]
          let lv : QubitVec (h7QLen m) := fun i => z (h7CoreLenEmb m a d i)
          refine ⟨lv, Finset.mem_univ _, funext fun u => ?_⟩
          by_cases hu : u ∈ Set.range (h7CoreLenEmb m a d)
          · obtain ⟨i, rfl⟩ := hu; exact hzIn_len lv i
          · rw [hzIn_out lv u hu, hok u hu]
        rw [ite_neg' hnot, mul_zero])]
      rw [Finset.sum_image (fun _ _ _ _ h => hzIn_inj h)]
      refine Finset.sum_congr rfl fun lv_in _ => ?_
      rw [hprep_in (zIn lv_in), ite_pos' (hzIn_out lv_in)]
      have hl : (fun i => zIn lv_in (h7CoreLenEmb m a d i)) = lv_in := funext (hzIn_len lv_in)
      rw [hl]
    rw [hjp]
    -- Compute `π_j (zIn lv_in)` explicitly!
    have hπj_zIn : ∀ lv_in : QubitVec (h7QLen m),
        π_j (zIn lv_in) = Function.update (zIn lv_in) (h7Junk m a d)
          (if lv_in = natToQubitVec (h7QLen m) (m + 1) then 1 else 0) := fun lv_in => by
      have hpa : ∀ r, zIn lv_in (h7PrepAncEmb m a d r) = 0 := fun r =>
        hzIn_zero lv_in _ (by rw [offsetEmb_apply]; unfold h6Total; omega)
          (Or.inr (by rw [offsetEmb_apply]; unfold h6Total; omega))
      have hj0 : zIn lv_in (h7Junk m a d) = 0 :=
        hzIn_zero lv_in _ (by dsimp only; unfold h6Total; omega) (Or.inr (by dsimp only; unfold h6Total; omega))
      rw [hj_clean (zIn lv_in) hpa, hj0]
      simp_rw [hzIn_len]
      congr 1
      by_cases heq : lv_in = natToQubitVec (h7QLen m) (m + 1)
      · rw [ite_pos' (fun r => congrFun heq r), ite_pos' heq]; rfl
      · rw [ite_neg' (fun h => heq (funext h)), ite_neg' heq]
    have hlen_in_eq : ∀ lv, (fun r => zIn lv (h7CoreH6Emb m a d (h6LenEmb (h7QLen m) m a d r))) = lv :=
      fun lv => funext fun r => by
        have heq : h7CoreH6Emb m a d (h6LenEmb (h7QLen m) m a d r) = h7CoreLenEmb m a d r :=
          Fin.ext (by simp [offsetEmb_apply])
        rw [heq, hzIn_len]
    have hlen_out_eq : ∀ lv, (fun r => zOut lv (h7CoreH6Emb m a d (h6LenEmb (h7QLen m) m a d r))) = lv :=
      fun lv => funext fun r => by
        have heq : h7CoreH6Emb m a d (h6LenEmb (h7QLen m) m a d r) = h7CoreLenEmb m a d r :=
          Fin.ext (by simp [offsetEmb_apply])
        rw [heq, hzOut_len]
    have hjunk_not_h6 : h7Junk m a d ∉ Set.range (h7CoreH6Emb m a d) :=
      fun ⟨s, hs⟩ => offsetEmb_ne_wire _ _ (Or.inr (by omega)) s hs.symm
    -- Case split on `qubitVecToNat lv_out ≤ m`
    by_cases hlt : qubitVecToNat lv_out ≤ m
    · simp only [hlt, ↓reduceDIte]
      have hamp_out : taylorAmpVec x m lv_out = taylorAmp x m ⟨qubitVecToNat lv_out, by omega⟩ := by
        unfold taylorAmpVec; simp only [show qubitVecToNat lv_out < m + 2 by omega, ↓reduceDIte]
      -- Only `lv_in = lv_out` survives in the sum!
      have honly : ∀ lv_in : QubitVec (h7QLen m), lv_in ≠ lv_out →
          liftSubsetMat (h7CoreH6Emb m a d) U_h6_sub (zOut lv_out) (π_j (zIn lv_in)) *
            (taylorAmpVec x m lv_in : ℂ) = 0 := by
        intro lv_in hne
        by_cases hle_in : qubitVecToNat lv_in ≤ m
        · have hnot_m1 : lv_in ≠ natToQubitVec (h7QLen m) (m + 1) := by
            intro heq; have h1 := congrArg qubitVecToNat heq
            rw [qubitVecToNat_natToQubitVec, Nat.mod_eq_of_lt (h7QLen_gt m)] at h1; omega
          have hπ_eq : π_j (zIn lv_in) = zIn lv_in := by
            rw [hπj_zIn lv_in, ite_neg' hnot_m1]
            have hj0 : zIn lv_in (h7Junk m a d) = 0 :=
              hzIn_zero lv_in _ (by dsimp only; unfold h6Total; omega) (Or.inr (by dsimp only; unfold h6Total; omega))
            rw [← hj0, Function.update_eq_self]
          rw [hπ_eq]
          simp only [liftSubsetMat]
          split_ifs with hrest
          · have hci := hzIn_clean_all lv_in; have hco := hzOut_clean_all lv_out
            have h6val := hh6_raw.2.2.2 (fun r => zIn lv_in (h7CoreH6Emb m a d r))
              (fun r => zOut lv_out (h7CoreH6Emb m a d r))
              hci.1 hco.1 hci.2.1 hci.2.2 hco.2.1 hco.2.2
              (by rw [hlen_in_eq]; exact hle_in)
            rw [h6val]
            have hnot_eq : ¬ ∀ r, zOut lv_out (h7CoreH6Emb m a d (h6LenEmb (h7QLen m) m a d r)) =
                zIn lv_in (h7CoreH6Emb m a d (h6LenEmb (h7QLen m) m a d r)) := by
              intro h; apply hne
              have h' := funext h; rw [hlen_out_eq, hlen_in_eq] at h'; exact h'.symm
            rw [ite_neg' hnot_eq, zero_mul]
          · rw [zero_mul]
        · by_cases hm1 : qubitVecToNat lv_in = m + 1
          · have heq_m1 : lv_in = natToQubitVec (h7QLen m) (m + 1) := by
              rw [← hm1, natToQubitVec_qubitVecToNat]
            have hj1 : π_j (zIn lv_in) (h7Junk m a d) = 1 := by
              rw [hπj_zIn lv_in, ite_pos' heq_m1, Function.update_self]
            have hj0 : zOut lv_out (h7Junk m a d) = 0 :=
              hzOut_zero lv_out _ (by dsimp only; unfold h6Total; omega) (Or.inr (by dsimp only; unfold h6Total; omega))
            simp only [liftSubsetMat]
            rw [ite_neg' (fun h => by have := h (h7Junk m a d) hjunk_not_h6; rw [hj0, hj1] at this; exact absurd this (by decide)),
              zero_mul]
          · have hge2 : ¬ qubitVecToNat lv_in < m + 2 := by omega
            simp [taylorAmpVec, hge2]
      rw [Finset.sum_eq_single lv_out (fun lv _ hne => honly lv hne) (fun h => False.elim (h (Finset.mem_univ _)))]
      -- Evaluate the single surviving term `lv_in = lv_out`!
      have hnot_m1 : lv_out ≠ natToQubitVec (h7QLen m) (m + 1) := by
        intro heq; have h1 := congrArg qubitVecToNat heq
        rw [qubitVecToNat_natToQubitVec, Nat.mod_eq_of_lt (h7QLen_gt m)] at h1; omega
      have hπ_eq : π_j (zIn lv_out) = zIn lv_out := by
        rw [hπj_zIn lv_out, ite_neg' hnot_m1]
        have hj0 : zIn lv_out (h7Junk m a d) = 0 :=
          hzIn_zero lv_out _ (by dsimp only; unfold h6Total; omega) (Or.inr (by dsimp only; unfold h6Total; omega))
        rw [← hj0, Function.update_eq_self]
      rw [hπ_eq, hamp_out]
      have hrest : ∀ u, u ∉ Set.range (h7CoreH6Emb m a d) → zOut lv_out u = zIn lv_out u := by
        intro u hu
        have hge : h6Total (h7QLen m) m a d ≤ u.val := by
          by_contra hlt'; apply hu
          exact ⟨⟨u.val, by omega⟩, Fin.ext (by rw [offsetEmb_apply]; simp)⟩
        rw [hzOut_zero lv_out u (by unfold h6Total at hge; omega) (Or.inr (by unfold h6Total at hge; omega)),
          hzIn_zero lv_out u (by unfold h6Total at hge; omega) (Or.inr (by unfold h6Total at hge; omega))]
      rw [liftSubsetMat, ite_pos' hrest]
      have hci := hzIn_clean_all lv_out; have hco := hzOut_clean_all lv_out
      have hdata_in : (fun r => zIn lv_out (h7CoreH6Emb m a d (h6DataEmb (h7QLen m) m a d r))) = dv_in :=
        funext fun r => by
          have heq : h7CoreH6Emb m a d (h6DataEmb (h7QLen m) m a d r) = h7CoreDataEmb m a d r :=
            Fin.ext (by simp [offsetEmb_apply])
          rw [heq, hzIn_out lv_out _ (fun ⟨s, hs⟩ => offsetEmb_disj _ _ (Or.inl (by omega)) s r hs)]
          exact h7CoreVecEquiv_data m a d 0 dv_in r
      have hdata_out : (fun r => zOut lv_out (h7CoreH6Emb m a d (h6DataEmb (h7QLen m) m a d r))) = dv_out :=
        funext fun r => by
          have heq : h7CoreH6Emb m a d (h6DataEmb (h7QLen m) m a d r) = h7CoreDataEmb m a d r :=
            Fin.ext (by simp [offsetEmb_apply])
          rw [heq, hzOut_out lv_out _ (fun ⟨s, hs⟩ => offsetEmb_disj _ _ (Or.inl (by omega)) s r hs)]
          exact h7CoreVecEquiv_data m a d 0 dv_out r
      have h6val := hh6_raw.2.2.2 (fun r => zIn lv_out (h7CoreH6Emb m a d r))
        (fun r => zOut lv_out (h7CoreH6Emb m a d r))
        hci.1 hco.1 hci.2.1 hci.2.2 hco.2.1 hco.2.2
        (by rw [hlen_in_eq]; exact hlt)
      rw [h6val, ite_pos' (fun r => by rw [congrFun (hlen_out_eq lv_out) r, congrFun (hlen_in_eq lv_out) r])]
      rw [hlen_in_eq, hdata_in, hdata_out]
      have hzb_smul : (fun i : Fin (qubitVecToNat lv_out) =>
          zeroBlock (fun p q : QubitVec a × QubitVec d =>
            (c • U_A) (splitAddEquiv a d p) (splitAddEquiv a d q))) =
          fun _ => c • A.mat := funext fun _ => by
        rw [← hA]; ext p q; rfl
      rw [hzb_smul, matFinProd_const, smul_pow, Matrix.smul_apply, smul_eq_mul]
      ring
    · -- `m < qubitVecToNat lv_out`: either `= m + 1` or `≥ m + 2`!
      simp only [hlt, ↓reduceDIte]
      by_cases hm1 : qubitVecToNat lv_out = m + 1
      · have hsum0 : ∑ lv_in : QubitVec (h7QLen m),
            liftSubsetMat (h7CoreH6Emb m a d) U_h6_sub (zOut lv_out) (π_j (zIn lv_in)) *
              (taylorAmpVec x m lv_in : ℂ) = 0 := by
          refine Finset.sum_eq_zero fun lv_in _ => ?_
          by_cases hle_in : qubitVecToNat lv_in ≤ m
          · have hnot_m1 : lv_in ≠ natToQubitVec (h7QLen m) (m + 1) := by
              intro heq; have h1 := congrArg qubitVecToNat heq
              rw [qubitVecToNat_natToQubitVec, Nat.mod_eq_of_lt (h7QLen_gt m)] at h1; omega
            have hπ_eq : π_j (zIn lv_in) = zIn lv_in := by
              rw [hπj_zIn lv_in, ite_neg' hnot_m1]
              have hj0 : zIn lv_in (h7Junk m a d) = 0 :=
                hzIn_zero lv_in _ (by dsimp only; unfold h6Total; omega) (Or.inr (by dsimp only; unfold h6Total; omega))
              rw [← hj0, Function.update_eq_self]
            rw [hπ_eq]
            simp only [liftSubsetMat]
            split_ifs with hrest
            · have hci := hzIn_clean_all lv_in; have hco := hzOut_clean_all lv_out
              have h6val := hh6_raw.2.2.2 (fun r => zIn lv_in (h7CoreH6Emb m a d r))
                (fun r => zOut lv_out (h7CoreH6Emb m a d r))
                hci.1 hco.1 hci.2.1 hci.2.2 hco.2.1 hco.2.2
                (by rw [hlen_in_eq]; exact hle_in)
              rw [h6val]
              have hnot_eq : ¬ ∀ r, zOut lv_out (h7CoreH6Emb m a d (h6LenEmb (h7QLen m) m a d r)) =
                  zIn lv_in (h7CoreH6Emb m a d (h6LenEmb (h7QLen m) m a d r)) := by
                intro h
                have h' := funext h; rw [hlen_out_eq, hlen_in_eq] at h'
                have := congrArg qubitVecToNat h'; omega
              rw [ite_neg' hnot_eq, zero_mul]
            · rw [zero_mul]
          · by_cases hm1_in : qubitVecToNat lv_in = m + 1
            · have heq_m1 : lv_in = natToQubitVec (h7QLen m) (m + 1) := by
                rw [← hm1_in, natToQubitVec_qubitVecToNat]
              have hj1 : π_j (zIn lv_in) (h7Junk m a d) = 1 := by
                rw [hπj_zIn lv_in, ite_pos' heq_m1, Function.update_self]
              have hj0 : zOut lv_out (h7Junk m a d) = 0 :=
                hzOut_zero lv_out _ (by dsimp only; unfold h6Total; omega) (Or.inr (by dsimp only; unfold h6Total; omega))
              simp only [liftSubsetMat]
              rw [ite_neg' (fun h => by have := h (h7Junk m a d) hjunk_not_h6; rw [hj0, hj1] at this; exact absurd this (by decide)),
                zero_mul]
            · have hge2 : ¬ qubitVecToNat lv_in < m + 2 := by omega
              simp [taylorAmpVec, hge2]
        rw [hsum0, mul_zero]
      · have hge2 : ¬ qubitVecToNat lv_out < m + 2 := by omega
        simp [taylorAmpVec, hge2]
  simp_rw [hinner]
  -- Sum over `lv_out : QubitVec (h7QLen m)` collapses to `Finset.range (m + 1)`!
  rw [← Equiv.sum_comp (qubitVecEquivFin (h7QLen m)).symm]
  have hterm2 : ∀ j : Fin (2 ^ h7QLen m),
      (if hlt : qubitVecToNat ((qubitVecEquivFin (h7QLen m)).symm j) ≤ m then
        ((taylorAmp x m ⟨qubitVecToNat ((qubitVecEquivFin (h7QLen m)).symm j), by omega⟩ : ℝ) : ℂ) ^ 2 *
          (c ^ qubitVecToNat ((qubitVecEquivFin (h7QLen m)).symm j) *
            (A.mat ^ qubitVecToNat ((qubitVecEquivFin (h7QLen m)).symm j)) dv_out dv_in)
      else 0) =
      if hlt : j.val ≤ m then
        ((taylorAmp x m ⟨j.val, by omega⟩ : ℝ) : ℂ) ^ 2 *
          (c ^ j.val * (A.mat ^ j.val) dv_out dv_in)
      else 0 := by
    intro j
    have hv : qubitVecToNat ((qubitVecEquivFin (h7QLen m)).symm j) = j.val :=
      congrArg Fin.val ((qubitVecEquivFin (h7QLen m)).apply_symm_apply j)
    simp only [hv]
  simp_rw [hterm2]
  have hle1 : m + 1 ≤ 2 ^ h7QLen m := le_of_lt (h7QLen_gt m)
  rw [Fin.sum_univ_eq_sum_range (fun k =>
    if hlt : k ≤ m then
      ((taylorAmp x m ⟨k, by omega⟩ : ℝ) : ℂ) ^ 2 * (c ^ k * (A.mat ^ k) dv_out dv_in)
    else 0)]
  rw [← Finset.sum_subset (Finset.range_mono hle1) (fun k _ hk => by
    have hnot : ¬ k ≤ m := by simp only [Finset.mem_range] at hk; omega
    simp [hnot])]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [hkm, ↓reduceDIte]
  have hamp_sq : ((taylorAmp x m ⟨k, by omega⟩ : ℝ) : ℂ) ^ 2 =
      ((|x| ^ k / (2 * (k.factorial : ℝ)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow]
    congr 1
    simp only [taylorAmp, hkm, ↓reduceDIte]
    exact Real.sq_sqrt (by positivity)
  have hc_abs : c * ((|x| : ℝ) : ℂ) = -Complex.I * (x : ℂ) := by
    dsimp only [c]
    by_cases hx0 : 0 ≤ x
    · rw [ite_pos' hx0, abs_of_nonneg hx0]
    · rw [ite_neg' hx0, abs_of_neg (not_le.mp hx0)]; push_cast; ring
  rw [hamp_sq]
  push_cast
  have hpow : (-Complex.I * (x : ℂ)) ^ k = c ^ k * ((|x| : ℝ) : ℂ) ^ k := by
    rw [← mul_pow, hc_abs]
  rw [hpow]
  have hfac_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hfac_ne]

/-- Exact Clifford+T reflection `mczAllZeroWord` on the `h7CoreAncCount m a` core ancillas
    inside `h7Total m a d`. -/
def h7ReflectWord (m a d : ℕ) : List (CliffordTGate (h7Total m a d)) :=
  mczAllZeroWord (h7CoreAncCount m a)
    (h7CoreAncEmb m a d) (h7MczAncEmb m a d) (h7MczFlag m a d)
    (fun r s => by
      intro h; have := congrArg Fin.val h
      change (h7CoreEmb m a d (h7CoreWireEquiv m a d (.inl r))).val = (h7MczAncEmb m a d s).val at this
      rw [offsetEmb_apply, offsetEmb_apply] at this
      have hr := (h7CoreWireEquiv m a d (.inl r)).isLt; omega)
    (h7MczAncEmb m a d).injective
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))

lemma h7ReflectWord_length_le (m a d : ℕ) :
    (h7ReflectWord m a d).length ≤ 108 * h7CoreAncCount m a + 16 := by
  rw [h7ReflectWord]; exact mczAllZeroWord_length_le _ _ _ _ _ _ _

/-- Single OAA-boosted Taylor simulation step word `W · R_mcz · W† · R_mcz · W` on `h7Total m a d`. -/
def h7StepWord {m a d : ℕ} (fsk : FiniteSynthSpec) (p_g : ℕ) (x : ℝ)
    (w_ctrl : List (CliffordTGate (h6Total (h7QLen m) m a d))) :
    List (CliffordTGate (h7Total m a d)) :=
  let w_W := embedCliffordTWord (h7CoreEmb m a d) (taylorLCUCoreWord fsk p_g x w_ctrl)
  let w_R := h7ReflectWord m a d
  w_W ++ w_R ++ adjointCliffordTWord w_W ++ w_R ++ w_W

/-- **Compiled Lemma H.7 (`compiledCleanSimWord`):**
    `r` repeated OAA-boosted Taylor simulation steps at step size `x = t / r`. -/
def compiledCleanSimWord {m a d : ℕ} (fsk : FiniteSynthSpec) (p_g : ℕ) (t : ℝ) (r : ℕ)
    (w_ctrl : List (CliffordTGate (h6Total (h7QLen m) m a d))) :
    List (CliffordTGate (h7Total m a d)) :=
  (List.replicate r (h7StepWord fsk p_g (t / (r : ℝ)) w_ctrl)).flatten

lemma compiledCleanSimWord_length_le {m a d : ℕ} (fsk : FiniteSynthSpec) (p_g : ℕ) (hp_g : 1 ≤ p_g)
    (t : ℝ) (r : ℕ) (w_ctrl : List (CliffordTGate (h6Total (h7QLen m) m a d))) (G_ctrl : ℕ)
    (hG : w_ctrl.length ≤ G_ctrl) :
    (compiledCleanSimWord fsk p_g t r w_ctrl).length ≤
      r * (3 * (m * (G_ctrl + 120 * h7QLen m + 108 * a + 31 * counterBits m + 28) +
        2 * (2 ^ h7QLen m * (fsk.gateCount 2 p_g + 108 * h7QLen m + 12)) +
        54 * h7QLen m + 8) + 2 * (108 * h7CoreAncCount m a + 16)) := by
  have hW : (embedCliffordTWord (h7CoreEmb m a d)
      (taylorLCUCoreWord fsk p_g (t / (r : ℝ)) w_ctrl)).length ≤
      m * (G_ctrl + 120 * h7QLen m + 108 * a + 31 * counterBits m + 28) +
      2 * (2 ^ h7QLen m * (fsk.gateCount 2 p_g + 108 * h7QLen m + 12)) +
      54 * h7QLen m + 8 := by
    rw [embedCliffordTWord_length]
    exact taylorLCUCoreWord_length_le fsk p_g hp_g _ w_ctrl G_ctrl hG
  have hR := h7ReflectWord_length_le m a d
  have hstep : (h7StepWord fsk p_g (t / (r : ℝ)) w_ctrl).length ≤
      3 * (m * (G_ctrl + 120 * h7QLen m + 108 * a + 31 * counterBits m + 28) +
        2 * (2 ^ h7QLen m * (fsk.gateCount 2 p_g + 108 * h7QLen m + 12)) +
        54 * h7QLen m + 8) + 2 * (108 * h7CoreAncCount m a + 16) := by
    simp only [h7StepWord, List.length_append, adjointCliffordTWord_length]
    omega
  rw [compiledCleanSimWord]
  have hflat : ∀ (k : ℕ) (L : List (CliffordTGate (h7Total m a d))),
      (List.replicate k L).flatten.length = k * L.length := by
    intro k L; induction k with
    | zero => simp
    | succ k ih => simp [List.replicate_succ, ih]; ring
  rw [hflat]
  exact Nat.mul_le_mul_left r hstep

/-- Operator-norm bound for `liftWorkRef`: `‖V ⊗ I_ref‖ ≤ ‖V‖`. -/
lemma liftWorkRef_opNorm_le {w d ref : Type} [Fintype w] [DecidableEq w]
    [Fintype d] [DecidableEq d] [Fintype ref] [DecidableEq ref]
    (E : Matrix (w × d) (w × d) ℂ) :
    ‖liftWorkRef (ref := ref) E‖ ≤ ‖E‖ := by
  have heq : liftWorkRef (ref := ref) E =
      reindexMat (Equiv.prodAssoc w d ref).symm (liftRef (ref := ref) E) := by
    ext ⟨_, _, _⟩ ⟨_, _, _⟩; rfl
  rw [heq]
  exact (reindexMat_l2_opNorm_le _ _).trans (liftRef_opNorm_le E)

/-- Generic OAA 1-step and `r`-repetition compilation error bound (polymorphic in `N`, avoiding
    term unfolding during telescoping). -/
private lemma phase_word_oaa_rep_le {N : ℕ} (w_W w_R : List (CliffordTGate N))
    (W : Matrix (QubitVec N) (QubitVec N) ℂ) (hW : W ∈ Matrix.unitaryGroup (QubitVec N) ℂ)
    (δ_W : ℝ) (φ_W : ℝ)
    (hW_err : ‖Complex.exp (Complex.I * (φ_W : ℂ)) • evalCliffordTWord w_W - W‖ ≤ δ_W) (r : ℕ) :
    let R : Matrix (QubitVec N) (QubitVec N) ℂ := evalCliffordTWord w_R
    let w_step := w_W ++ w_R ++ adjointCliffordTWord w_W ++ w_R ++ w_W
    let V_step := (-W) * R * Wᴴ * R * W
    ∃ φ : ℝ,
      ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord (List.replicate r w_step).flatten -
        V_step ^ r‖ ≤ 3 * (r : ℝ) * δ_W := by
  intro R w_step V_step
  have hR_u : R ∈ Matrix.unitaryGroup (QubitVec N) ℂ := evalCliffordTWord_mem_unitary w_R
  have hW_adj_u : Wᴴ ∈ Matrix.unitaryGroup (QubitVec N) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
    exact (Matrix.mem_unitaryGroup_iff').mp hW
  have hR0 : ‖Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) • evalCliffordTWord w_R - R‖ = 0 := by
    simp [R]
  have hW_adj_err : ‖Complex.exp (Complex.I * ((-φ_W : ℝ) : ℂ)) •
      evalCliffordTWord (adjointCliffordTWord w_W) - Wᴴ‖ ≤ δ_W :=
    (phase_word_adjoint_sub_le w_W φ_W W).le.trans hW_err
  have h1 := phase_word_mul_sub_le (U₁ := W) (U₂ := R) w_W w_R φ_W 0 hR_u
  have h2 := phase_word_mul_sub_le (U₁ := W * R) (U₂ := Wᴴ) (w_W ++ w_R) (adjointCliffordTWord w_W) (φ_W + 0) (-φ_W) hW_adj_u
  have h3 := phase_word_mul_sub_le (U₁ := W * R * Wᴴ) (U₂ := R) (w_W ++ w_R ++ adjointCliffordTWord w_W) w_R (φ_W + 0 + -φ_W) 0 hR_u
  have h4 := phase_word_mul_sub_le (U₁ := W * R * Wᴴ * R) (U₂ := W) (w_W ++ w_R ++ adjointCliffordTWord w_W ++ w_R) w_W
    (φ_W + 0 + -φ_W + 0) φ_W hW
  have hstep_pos : ‖Complex.exp (Complex.I * (((φ_W + 0 + -φ_W + 0 + φ_W : ℝ)) : ℂ)) •
      evalCliffordTWord w_step - W * R * Wᴴ * R * W‖ ≤ 3 * δ_W := by
    dsimp only [w_step]; linarith
  set φ_s : ℝ := (φ_W + 0 + -φ_W + 0 + φ_W) + Real.pi
  have hstep_neg : ‖Complex.exp (Complex.I * (φ_s : ℂ)) • evalCliffordTWord w_step - V_step‖ ≤ 3 * δ_W := by
    have hexp : Complex.exp (Complex.I * (φ_s : ℂ)) =
        (-1 : ℂ) * Complex.exp (Complex.I * (((φ_W + 0 + -φ_W + 0 + φ_W : ℝ)) : ℂ)) := by
      dsimp only [φ_s]; push_cast
      rw [mul_add, Complex.exp_add, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]; ring
    have hv : V_step = (-1 : ℂ) • (W * R * Wᴴ * R * W) := by simp [V_step]
    rw [hexp, hv, mul_smul, ← smul_sub, norm_smul, norm_neg, norm_one, one_mul]
    exact hstep_pos
  have hV_u : V_step ∈ Matrix.unitaryGroup (QubitVec N) ℂ := by
    have hprod_u : W * R * Wᴴ * R * W ∈ Matrix.unitaryGroup (QubitVec N) ℂ :=
      Submonoid.mul_mem _ (Submonoid.mul_mem _ (Submonoid.mul_mem _
        (Submonoid.mul_mem _ hW hR_u) hW_adj_u) hR_u) hW
    have hv : V_step = (-1 : ℂ) • (W * R * Wᴴ * R * W) := by simp [V_step]
    rw [hv, Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have h1 : (star (-1 : ℂ) * (-1 : ℂ)) = 1 := by simp
    rw [h1, one_smul]
    exact (Matrix.mem_unitaryGroup_iff').mp hprod_u
  have hind : ∀ k : ℕ, ∃ φ : ℝ,
      ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord (List.replicate k w_step).flatten -
        V_step ^ k‖ ≤ 3 * (k : ℝ) * δ_W := by
    intro k; induction k with
    | zero => exact ⟨0, by simp [evalCliffordTWord]⟩
    | succ k ih =>
        obtain ⟨φ_k, hφ_k⟩ := ih
        refine ⟨φ_s + φ_k, ?_⟩
        rw [List.replicate_succ, List.flatten_cons, pow_succ']
        have hm := phase_word_mul_sub_le (U₁ := V_step) (U₂ := V_step ^ k)
          w_step (List.replicate k w_step).flatten φ_s φ_k
          (Submonoid.pow_mem _ hV_u k)
        have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
        rw [hcast]; linarith
  exact hind r

/-- **Generic Compiled Lemma H.7 (`evalCliffordTWord_compiledCleanSim`):**
    Works for ANY controlled block-encoding word `w_ctrl` (including BOTH single-observable
    `compiledCtrlCircuitWord` AND common-clock multi-copy `commonClockGroupEncWord` in Lemma H.1!).
    Returns a single circuit-wide global phase `φ` (independent of `ref` and `ψ`), proving clean-workspace
    entangled-reference simulation error bounded by synthesis error + OAA/Taylor truncation error. -/
theorem evalCliffordTWord_compiledCleanSim {m a d : ℕ} (fsk : FiniteSynthSpec) (p_g : ℕ) (hp_g : 1 ≤ p_g)
    (t : ℝ) (r : ℕ) (hr : 1 ≤ r) (hx : |t / (r : ℝ)| ≤ 1 / 2)
    (w_ctrl : List (CliffordTGate (h6Total (h7QLen m) m a d)))
    (U_A : Matrix (QubitVec (a + d)) (QubitVec (a + d)) ℂ)
    (hU : U_A ∈ Matrix.unitaryGroup (QubitVec (a + d)) ℂ)
    (A : HermitianMat (QubitVec d) ℂ)
    (hA : zeroBlock (fun p q : QubitVec a × QubitVec d =>
      U_A (splitAddEquiv a d p) (splitAddEquiv a d q)) = A.mat)
    (G_ctrl : ℕ) (hG : w_ctrl.length ≤ G_ctrl)
    (δ_u : ℝ) (hδ : 0 ≤ δ_u)
    (herr_u : ∃ φ : ℝ,
      ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w_ctrl -
        ctrlEmbeddedMat (h6En (h7QLen m) m a d) (h6ShDataEmb (h7QLen m) m a d) U_A‖ ≤ δ_u) :
    let w_sim := compiledCleanSimWord fsk p_g t r w_ctrl
    w_sim.length ≤
      r * (3 * (m * (G_ctrl + 120 * h7QLen m + 108 * a + 31 * counterBits m + 28) +
        2 * (2 ^ h7QLen m * (fsk.gateCount 2 p_g + 108 * h7QLen m + 12)) +
        54 * h7QLen m + 8) + 2 * (108 * h7CoreAncCount m a + 16)) ∧
    h7Total m a d = h7AncCount m a + d ∧
    ∃ φ : ℝ,
      ∀ (ref : Type) [Fintype ref] [DecidableEq ref]
        (ψ : EuclideanSpace ℂ (QubitVec d × ref)), ‖ψ‖ = 1 →
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
            (liftWorkRef (ref := ref) (reindexMat (h7FullVecEquiv m a d)
              (Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w_sim)))
            (embedClean ψ) -
          embedClean (Matrix.toEuclideanCLM (𝕜 := ℂ)
            (liftRef (ref := ref) (unitaryEvol A t)) ψ)‖ ≤
          3 * (r : ℝ) * ((m : ℝ) * δ_u + 2 * ((2 : ℝ) ^ h7QLen m * (2 : ℝ) ^ (-(p_g : ℝ)))) +
          (r : ℝ) * Real.sqrt (16 * (2 : ℝ) ^ (-(m : ℤ))) := by
  classical
  refine ⟨compiledCleanSimWord_length_le fsk p_g hp_g t r w_ctrl G_ctrl hG, h7Total_eq m a d, ?_⟩
  set x : ℝ := t / (r : ℝ)
  set δ_W : ℝ := (m : ℝ) * δ_u + 2 * ((2 : ℝ) ^ h7QLen m * (2 : ℝ) ^ (-(p_g : ℝ)))
  have hcore := evalCliffordTWord_taylorLCUCore fsk p_g hp_g hx w_ctrl U_A hU A hA δ_u hδ herr_u
  set W_core := taylorLCUCoreTarget fsk p_g x U_A
  set W_full : Matrix (QubitVec (h7Total m a d)) (QubitVec (h7Total m a d)) ℂ :=
    liftSubsetMat (h7CoreEmb m a d) W_core
  set R_full : Matrix (QubitVec (h7Total m a d)) (QubitVec (h7Total m a d)) ℂ :=
    evalCliffordTWord (h7ReflectWord m a d)
  set V_step_full : Matrix (QubitVec (h7Total m a d)) (QubitVec (h7Total m a d)) ℂ :=
    (-W_full) * R_full * W_fullᴴ * R_full * W_full
  have hW_full_u : W_full ∈ Matrix.unitaryGroup (QubitVec (h7Total m a d)) ℂ :=
    liftSubsetMat_mem_unitary _ hcore.1
  have hW_full_err : ∃ φ : ℝ,
      ‖Complex.exp (Complex.I * (φ : ℂ)) •
          evalCliffordTWord (embedCliffordTWord (h7CoreEmb m a d) (taylorLCUCoreWord fsk p_g x w_ctrl)) -
        W_full‖ ≤ δ_W := by
    obtain ⟨φ, hφ⟩ := hcore.2.1
    refine ⟨φ, ?_⟩
    rw [evalCliffordTWord_embed, liftSubsetMat_smul, liftSubsetMat_sub]
    exact (liftSubsetMat_l2_opNorm_le _ _).trans hφ
  obtain ⟨φ_W, hφ_W⟩ := hW_full_err
  obtain ⟨φ_tot, hφ_tot⟩ := phase_word_oaa_rep_le
    (embedCliffordTWord (h7CoreEmb m a d) (taylorLCUCoreWord fsk p_g x w_ctrl))
    (h7ReflectWord m a d) W_full hW_full_u δ_W φ_W hφ_W r
  refine ⟨φ_tot, ?_⟩
  -- Core OAA analysis via `oblivious_aa_cubic_block` + `clean_step_vec_error` + `clean_iter_vec_error`!
  set W_core_mat : Matrix (QubitVec (h7CoreAncCount m a) × QubitVec d)
      (QubitVec (h7CoreAncCount m a) × QubitVec d) ℂ :=
    reindexMat (h7CoreVecEquiv m a d) W_core
  have hW_core_u : W_core_mat ∈
      Matrix.unitaryGroup (QubitVec (h7CoreAncCount m a) × QubitVec d) ℂ :=
    reindexMat_mem_unitary _ hcore.1
  have hAnorm : ‖A.mat‖ ≤ 1 := by
    rw [← hA]
    have hU_split : (Matrix.of fun p q : QubitVec a × QubitVec d =>
        U_A (splitAddEquiv a d p) (splitAddEquiv a d q)) ∈
        Matrix.unitaryGroup (QubitVec a × QubitVec d) ℂ :=
      reindexMat_mem_unitary (splitAddEquiv a d) hU
    exact zeroBlock_norm_le_one hU_split
  have hUx_u : unitaryEvol A x ∈ Matrix.unitaryGroup (QubitVec d) ℂ := unitaryEvol_unitary A x
  have htrunc : ‖zeroBlock W_core_mat - (1 / 2 : ℂ) • unitaryEvol A x‖ ≤ (2 : ℝ) ^ (-(m : ℤ) - 1) := by
    rw [hcore.2.2]
    exact taylor_truncation_error A hAnorm hx m
  have hoaa := oblivious_aa_cubic_block hW_core_u hUx_u
  set V_step_core : Matrix (QubitVec (h7CoreAncCount m a) × QubitVec d)
      (QubitVec (h7CoreAncCount m a) × QubitVec d) ℂ :=
    (-W_core_mat) * cleanReflect * W_core_matᴴ * cleanReflect * W_core_mat
  have hV_core_u : V_step_core ∈
      Matrix.unitaryGroup (QubitVec (h7CoreAncCount m a) × QubitVec d) ℂ := hoaa.1
  have hblock : ‖zeroBlock V_step_core - unitaryEvol A x‖ ≤ 8 * (2 : ℝ) ^ (-(m : ℤ)) :=
    (hoaa.2.2.2 m htrunc).1.trans (hoaa.2.2.2 m htrunc).2
  -- Show `V_step_full` preserves `h7MczClean` and acts identically to `V_step_core` on it!
  let mczClean (v : QubitVec (h7Total m a d)) : Prop :=
    (∀ s, v (h7MczAncEmb m a d s) = 0) ∧ v (h7MczFlag m a d) = 0
  have hcore_compl : ∀ u : Fin (h7Total m a d),
      u ∉ Set.range (h7CoreEmb m a d) ↔
        (∃ s, u = h7MczAncEmb m a d s) ∨ u = h7MczFlag m a d := by
    intro u; constructor
    · intro hu
      have hge : h7CoreTotal m a d ≤ u.val := by
        by_contra hlt; apply hu
        exact ⟨⟨u.val, by omega⟩, Fin.ext (by rw [offsetEmb_apply]; simp)⟩
      have hlt := u.isLt; unfold h7Total at hlt
      by_cases hs : u.val < h7CoreTotal m a d + h7CoreAncCount m a
      · left; exact ⟨⟨u.val - h7CoreTotal m a d, by omega⟩, Fin.ext (by rw [offsetEmb_apply]; dsimp only; omega)⟩
      · right; exact Fin.ext (by dsimp only; omega)
    · rintro (⟨s, rfl⟩ | rfl) ⟨c, hc⟩
      · exact offsetEmb_disj _ _ (Or.inl (by omega)) c s hc
      · exact (offsetEmb_ne_wire _ _ (Or.inr (by omega)) c) hc.symm
  -- Restrict any `v` to `h7CoreTotal` and back with zero MCZ wires
  let toCore (v : QubitVec (h7Total m a d)) : QubitVec (h7CoreTotal m a d) :=
    fun r => v (h7CoreEmb m a d r)
  let ofCore (vc : QubitVec (h7CoreTotal m a d)) : QubitVec (h7Total m a d) := fun u =>
    if h : u.val < h7CoreTotal m a d then vc ⟨u.val, h⟩ else 0
  have htoCore_ofCore : ∀ vc, toCore (ofCore vc) = vc := fun vc => funext fun r => by
    have hlt : (h7CoreEmb m a d r).val < h7CoreTotal m a d := by rw [offsetEmb_apply]; simp
    simp only [toCore, ofCore, hlt, ↓reduceDIte]
    congr 1; apply Fin.ext; rw [offsetEmb_apply]; simp
  have hofCore_clean : ∀ vc, mczClean (ofCore vc) := fun vc =>
    ⟨fun s => by
      have hnot : ¬ (h7MczAncEmb m a d s).val < h7CoreTotal m a d := by rw [offsetEmb_apply]; omega
      simp [ofCore, hnot],
     by have hnot : ¬ (h7MczFlag m a d).val < h7CoreTotal m a d := by dsimp only; omega
        simp [ofCore, hnot]⟩
  have hclean_eq_ofCore : ∀ v, mczClean v → v = ofCore (toCore v) := fun v hv => funext fun u => by
    by_cases hlt : u.val < h7CoreTotal m a d
    · simp only [ofCore, hlt, ↓reduceDIte, toCore]
      congr 1; apply Fin.ext; rw [offsetEmb_apply]; simp
    · simp only [ofCore, hlt, ↓reduceDIte]
      have hnot : u ∉ Set.range (h7CoreEmb m a d) := fun ⟨c, hc⟩ => by
        have := congrArg Fin.val hc; rw [offsetEmb_apply] at this; have := c.isLt; omega
      rcases (hcore_compl u).mp hnot with ⟨s, rfl⟩ | rfl
      · exact hv.1 s
      · exact hv.2
  have hofCore_inj : Function.Injective ofCore := fun v₁ v₂ h => by
    rw [← htoCore_ofCore v₁, ← htoCore_ofCore v₂, h]
  -- Action of `W_full`, `W_fullᴴ`, `R_full` on `mczClean` inputs!
  have hW_act : ∀ (M : Matrix (QubitVec (h7CoreTotal m a d)) (QubitVec (h7CoreTotal m a d)) ℂ)
      (y x : QubitVec (h7Total m a d)), mczClean x →
      liftSubsetMat (h7CoreEmb m a d) M y x =
        if mczClean y then M (toCore y) (toCore x) else 0 := fun M y x hx_cl => by
    simp only [liftSubsetMat]
    have hiff : (∀ u, u ∉ Set.range (h7CoreEmb m a d) → y u = x u) ↔ mczClean y := by
      constructor
      · intro h
        refine ⟨fun s => ?_, ?_⟩
        · rw [h _ ((hcore_compl _).mpr (Or.inl ⟨s, rfl⟩))]; exact hx_cl.1 s
        · rw [h _ ((hcore_compl _).mpr (Or.inr rfl))]; exact hx_cl.2
      · intro hy u hu
        rcases (hcore_compl u).mp hu with ⟨s, rfl⟩ | rfl
        · rw [hy.1 s, hx_cl.1 s]
        · rw [hy.2, hx_cl.2]
    by_cases hy : mczClean y
    · rw [ite_pos' (hiff.mpr hy), ite_pos' hy]
    · rw [ite_neg' (mt hiff.mp hy), ite_neg' hy]
  have hR_act : ∀ y x : QubitVec (h7Total m a d), mczClean x →
      R_full y x =
        if mczClean y then
          cleanReflect ((h7CoreVecEquiv m a d).symm (toCore y))
            ((h7CoreVecEquiv m a d).symm (toCore x))
        else 0 := fun y x hx_cl => by
    rw [show R_full = evalCliffordTWord (h7ReflectWord m a d) from rfl, h7ReflectWord,
      evalCliffordTWord_mczAllZero (h7CoreAncCount m a) (h7CoreAncEmb m a d) (h7MczAncEmb m a d)
        (h7MczFlag m a d) _ _ _ (fun r => by
          intro h; have := congrArg Fin.val h
          change (h7MczFlag m a d).val = (h7CoreEmb m a d (h7CoreWireEquiv m a d (.inl r))).val at this
          rw [offsetEmb_apply] at this; dsimp only at this
          have hr := (h7CoreWireEquiv m a d (.inl r)).isLt; omega) x y hx_cl.1 hx_cl.2]
    by_cases hyx : y = x
    · subst hyx
      rw [ite_pos' rfl, ite_pos' hx_cl]
      simp only [cleanReflect, Matrix.of_apply, ↓reduceIte]
      have hall_iff : (∀ r : Fin (h7CoreAncCount m a), y (h7CoreAncEmb m a d r) = 0) ↔
          ((h7CoreVecEquiv m a d).symm (toCore y)).1 = 0 := by
        constructor
        · intro h; funext r; exact h r
        · intro h r; exact congrFun h r
      by_cases h0 : ((h7CoreVecEquiv m a d).symm (toCore y)).1 = 0
      · rw [ite_pos' (hall_iff.mpr h0), ite_pos' h0]
      · rw [ite_neg' (mt hall_iff.mp h0), ite_neg' h0]
    · rw [ite_neg' hyx]
      by_cases hy_cl : mczClean y
      · rw [ite_pos' hy_cl]
        have hne_c : (h7CoreVecEquiv m a d).symm (toCore y) ≠ (h7CoreVecEquiv m a d).symm (toCore x) := by
          intro h; apply hyx
          have h1 := (h7CoreVecEquiv m a d).symm.injective h
          rw [hclean_eq_ofCore y hy_cl, hclean_eq_ofCore x hx_cl, h1]
        simp [cleanReflect, hne_c]
      · rw [ite_neg' hy_cl]
  -- Helper: matrix product of two `mczClean`-preserving operators matches their `core` product!
  have hmul_clean : ∀ (A₁ A₂ : Matrix (QubitVec (h7Total m a d)) (QubitVec (h7Total m a d)) ℂ)
      (B₁ B₂ : Matrix (QubitVec (h7CoreAncCount m a) × QubitVec d)
        (QubitVec (h7CoreAncCount m a) × QubitVec d) ℂ),
      (∀ y x, mczClean x → A₁ y x = if mczClean y then
        B₁ ((h7CoreVecEquiv m a d).symm (toCore y)) ((h7CoreVecEquiv m a d).symm (toCore x)) else 0) →
      (∀ y x, mczClean x → A₂ y x = if mczClean y then
        B₂ ((h7CoreVecEquiv m a d).symm (toCore y)) ((h7CoreVecEquiv m a d).symm (toCore x)) else 0) →
      ∀ y x, mczClean x → (A₁ * A₂) y x = if mczClean y then
        (B₁ * B₂) ((h7CoreVecEquiv m a d).symm (toCore y)) ((h7CoreVecEquiv m a d).symm (toCore x)) else 0 := by
    intro A₁ A₂ B₁ B₂ hA₁ hA₂ y x hx_cl
    rw [Matrix.mul_apply]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image ofCore)) (fun z _ hz => by
      have hnot : ¬ mczClean z := fun hcl => hz (Finset.mem_image.mpr ⟨toCore z, Finset.mem_univ _,
        (hclean_eq_ofCore z hcl).symm⟩)
      rw [hA₂ z x hx_cl, ite_neg' hnot, mul_zero])]
    rw [Finset.sum_image (fun _ _ _ _ h => hofCore_inj h)]
    by_cases hy_cl : mczClean y
    · rw [ite_pos' hy_cl, Matrix.mul_apply]
      conv_rhs => rw [← Equiv.sum_comp (h7CoreVecEquiv m a d).symm]
      refine Finset.sum_congr rfl fun vc _ => ?_
      rw [hA₁ y (ofCore vc) (hofCore_clean vc), hA₂ (ofCore vc) x hx_cl,
        ite_pos' hy_cl, ite_pos' (hofCore_clean vc), htoCore_ofCore]
    · rw [ite_neg' hy_cl]
      refine Finset.sum_eq_zero fun vc _ => ?_
      rw [hA₁ y (ofCore vc) (hofCore_clean vc), ite_neg' hy_cl, zero_mul]
  have hW_clean : ∀ y x, mczClean x →
      W_full y x = if mczClean y then
        W_core_mat ((h7CoreVecEquiv m a d).symm (toCore y)) ((h7CoreVecEquiv m a d).symm (toCore x)) else 0 :=
    fun y x hx_cl => by
      change liftSubsetMat (h7CoreEmb m a d) W_core y x = _
      rw [hW_act W_core y x hx_cl]
      simp [W_core_mat, reindexMat]
  have hW_neg_clean : ∀ y x, mczClean x →
      (-W_full) y x = if mczClean y then
        (-W_core_mat) ((h7CoreVecEquiv m a d).symm (toCore y)) ((h7CoreVecEquiv m a d).symm (toCore x)) else 0 :=
    fun y x hx_cl => by
      simp only [Matrix.neg_apply, hW_clean y x hx_cl]; split_ifs <;> simp
  have hW_adj_clean : ∀ y x, mczClean x →
      W_fullᴴ y x = if mczClean y then
        W_core_matᴴ ((h7CoreVecEquiv m a d).symm (toCore y)) ((h7CoreVecEquiv m a d).symm (toCore x)) else 0 :=
    fun y x hx_cl => by
      have hadj : W_fullᴴ = liftSubsetMat (h7CoreEmb m a d) W_coreᴴ :=
        liftSubsetMat_conjTranspose (h7CoreEmb m a d) W_core
      rw [hadj, hW_act W_coreᴴ y x hx_cl]
      simp [W_core_mat, reindexMat]
  have hstep_clean : ∀ y x, mczClean x →
      V_step_full y x = if mczClean y then
        V_step_core ((h7CoreVecEquiv m a d).symm (toCore y)) ((h7CoreVecEquiv m a d).symm (toCore x)) else 0 := by
    have h1 := hmul_clean (-W_full) R_full (-W_core_mat) cleanReflect hW_neg_clean hR_act
    have h2 := hmul_clean ((-W_full) * R_full) W_fullᴴ ((-W_core_mat) * cleanReflect) W_core_matᴴ h1 hW_adj_clean
    have h3 := hmul_clean (((-W_full) * R_full) * W_fullᴴ) R_full
      (((-W_core_mat) * cleanReflect) * W_core_matᴴ) cleanReflect h2 hR_act
    exact hmul_clean ((((-W_full) * R_full) * W_fullᴴ) * R_full) W_full
      (((((-W_core_mat) * cleanReflect) * W_core_matᴴ) * cleanReflect)) W_core_mat h3 hW_clean
  -- Induction on `k` for `(V_step_full ^ k)`!
  have hpow_clean : ∀ (k : ℕ) (y x : QubitVec (h7Total m a d)), mczClean x →
      (V_step_full ^ k) y x = if mczClean y then
        (V_step_core ^ k) ((h7CoreVecEquiv m a d).symm (toCore y))
          ((h7CoreVecEquiv m a d).symm (toCore x))
      else 0 := by
    intro k; induction k with
    | zero =>
        intro y x hx_cl
        simp only [pow_zero, Matrix.one_apply]
        by_cases hyx : y = x
        · subst hyx; rw [ite_pos' rfl, ite_pos' hx_cl, ite_pos' rfl]
        · rw [ite_neg' hyx]
          by_cases hy_cl : mczClean y
          · rw [ite_pos' hy_cl]
            have hne : (h7CoreVecEquiv m a d).symm (toCore y) ≠ (h7CoreVecEquiv m a d).symm (toCore x) := by
              intro h; apply hyx
              have h1 := (h7CoreVecEquiv m a d).symm.injective h
              rw [hclean_eq_ofCore y hy_cl, hclean_eq_ofCore x hx_cl, h1]
            rw [ite_neg' hne]
          · rw [ite_neg' hy_cl]
    | succ k ih =>
        intro y x hx_cl
        rw [pow_succ', pow_succ']
        exact hmul_clean V_step_full (V_step_full ^ k) V_step_core (V_step_core ^ k)
          hstep_clean ih y x hx_cl
  -- Connect `(unitaryEvol A x) ^ r = unitaryEvol A t`!
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hUx_pow : (unitaryEvol A x) ^ r = unitaryEvol A t := by
    have hpow_gen : ∀ k : ℕ, (unitaryEvol A x) ^ k = unitaryEvol A ((k : ℝ) * x) := by
      intro k; induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ih, ← unitaryEvol_add]; congr 1; push_cast; ring
    rw [hpow_gen r]; congr 1; dsimp only [x]; exact mul_div_cancel₀ t hr_pos.ne'
  -- Now prove the vector error bound for any `ref` and unit vector `ψ`!
  intro ref _ _ ψ hψ
  set V_comp_split := reindexMat (h7FullVecEquiv m a d)
    (Complex.exp (Complex.I * (φ_tot : ℂ)) • evalCliffordTWord (compiledCleanSimWord fsk p_g t r w_ctrl))
  set V_targ_split := reindexMat (h7FullVecEquiv m a d) (V_step_full ^ r)
  set v_comp := Matrix.toEuclideanCLM (𝕜 := ℂ) (liftWorkRef (ref := ref) V_comp_split) (embedClean ψ)
  set v_targ := Matrix.toEuclideanCLM (𝕜 := ℂ) (liftWorkRef (ref := ref) V_targ_split) (embedClean ψ)
  set v_id := embedClean (w := QubitVec (h7AncCount m a))
    (Matrix.toEuclideanCLM (𝕜 := ℂ) (liftRef (ref := ref) (unitaryEvol A t)) ψ)
  -- Part A: Synthesis error `‖v_comp - v_targ‖ ≤ 3 * r * δ_W`
  have hpartA : ‖v_comp - v_targ‖ ≤ 3 * (r : ℝ) * δ_W := by
    have hdiff : v_comp - v_targ =
        Matrix.toEuclideanCLM (𝕜 := ℂ) (liftWorkRef (ref := ref) (V_comp_split - V_targ_split))
          (embedClean ψ) := by
      ext ⟨a₁, d₁, r₁⟩
      simp only [v_comp, v_targ, PiLp.sub_apply, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
        liftWorkRef, Matrix.of_apply, Matrix.sub_apply, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => by split_ifs <;> ring
    rw [hdiff]
    calc ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (liftWorkRef (ref := ref) (V_comp_split - V_targ_split))
            (embedClean ψ)‖
        ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (liftWorkRef (ref := ref) (V_comp_split - V_targ_split))‖ *
            ‖embedClean (w := QubitVec (h7AncCount m a)) ψ‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖liftWorkRef (ref := ref) (V_comp_split - V_targ_split)‖ * 1 := by
          rw [Matrix.l2_opNorm_toEuclideanCLM, embedClean_norm, hψ]
      _ ≤ ‖V_comp_split - V_targ_split‖ := by rw [mul_one]; exact liftWorkRef_opNorm_le _
      _ ≤ ‖Complex.exp (Complex.I * (φ_tot : ℂ)) • evalCliffordTWord (compiledCleanSimWord fsk p_g t r w_ctrl) -
            V_step_full ^ r‖ := by
          rw [← reindexMat_sub]; exact reindexMat_l2_opNorm_le _ _
      _ ≤ 3 * (r : ℝ) * δ_W := hφ_tot
  -- Part B: Clean-sim OAA/Taylor error `‖v_targ - v_id‖ = ‖core_targ - core_id‖ ≤ r * √(16 * 2^(-m))`
  have hpartB : ‖v_targ - v_id‖ ≤ (r : ℝ) * Real.sqrt (16 * (2 : ℝ) ^ (-(m : ℤ))) := by
    -- Relate `v_targ - v_id` norm to `V_step_core ^ r` norm!
    set v_core := Matrix.toEuclideanCLM (𝕜 := ℂ) (liftWorkRef (ref := ref) (V_step_core ^ r)) (embedClean ψ)
    set v_core_id := embedClean (w := QubitVec (h7CoreAncCount m a))
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (liftRef (ref := ref) (unitaryEvol A t)) ψ)
    have hnorm_eq : ‖v_targ - v_id‖ = ‖v_core - v_core_id‖ := by
      have hsq : ‖v_targ - v_id‖ ^ 2 = ‖v_core - v_core_id‖ ^ 2 := by
        simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
        -- Map `ac : QubitVec (h7CoreAncCount m a)` into `af : QubitVec (h7AncCount m a)` padded with 0s
        let padAnc (ac : QubitVec (h7CoreAncCount m a)) : QubitVec (h7AncCount m a) := fun s =>
          if h : s.val < h7CoreAncCount m a then ac ⟨s.val, h⟩ else 0
        have hpad_inj : Function.Injective padAnc := fun a₁ a₂ h => funext fun s => by
          have := congrFun h ⟨s.val, by have := s.isLt; unfold h7AncCount; omega⟩
          simpa [padAnc, s.isLt] using this
        have hpad_0 : padAnc 0 = 0 := funext fun s => by simp [padAnc]
        -- Check `h7FullVecEquiv (af, dv)` has `mczClean ↔ af ∈ range padAnc`!
        have hmcz_iff : ∀ (af : QubitVec (h7AncCount m a)) (dv : QubitVec d),
            mczClean (h7FullVecEquiv m a d (af, dv)) ↔
              ∀ s : Fin (h7AncCount m a), h7CoreAncCount m a ≤ s.val → af s = 0 := by
          intro af dv
          constructor
          · intro hcl s hs
            have hu_eq : h7FullWireEquiv m a d (.inl s) =
                ⟨h7CoreTotal m a d + (s.val - h7CoreAncCount m a), by
                  have := s.isLt; unfold h7Total h7AncCount at *; omega⟩ := by
              simp [h7FullWireEquiv, show ¬ s.val < h7CoreAncCount m a by omega]
            have hval : h7FullVecEquiv m a d (af, dv) (h7FullWireEquiv m a d (.inl s)) = af s := by
              simp [h7FullVecEquiv]
            rw [← hval, hu_eq]
            by_cases hlt : s.val - h7CoreAncCount m a < h7CoreAncCount m a
            · have h1 := hcl.1 ⟨s.val - h7CoreAncCount m a, hlt⟩
              convert h1 using 2; apply Fin.ext; rw [offsetEmb_apply]
            · have h2 := hcl.2
              convert h2 using 2; apply Fin.ext; dsimp only; have := s.isLt; unfold h7AncCount at *; omega
          · intro h0
            refine ⟨fun s => ?_, ?_⟩
            · let sf : Fin (h7AncCount m a) := ⟨h7CoreAncCount m a + s.val, by
                have := s.isLt; unfold h7AncCount; omega⟩
              have hu : h7MczAncEmb m a d s = h7FullWireEquiv m a d (.inl sf) := by
                apply Fin.ext; simp [h7FullWireEquiv, sf, offsetEmb_apply]
              rw [hu]; simp only [h7FullVecEquiv, Equiv.coe_fn_mk, Equiv.symm_apply_apply]
              exact h0 sf (by dsimp only [sf]; omega)
            · let sf : Fin (h7AncCount m a) := ⟨h7CoreAncCount m a + h7CoreAncCount m a, by
                unfold h7AncCount; omega⟩
              have hu : h7MczFlag m a d = h7FullWireEquiv m a d (.inl sf) := by
                apply Fin.ext; simp [h7FullWireEquiv, sf]
              rw [hu]; simp only [h7FullVecEquiv, Equiv.coe_fn_mk, Equiv.symm_apply_apply]
              exact h0 sf (by dsimp only [sf]; omega)
        have htoCore_pad : ∀ (ac : QubitVec (h7CoreAncCount m a)) (dv : QubitVec d),
            (h7CoreVecEquiv m a d).symm (toCore (h7FullVecEquiv m a d (padAnc ac, dv))) = (ac, dv) := by
          intro ac dv
          ext r
          · simp only [h7CoreVecEquiv, Equiv.coe_fn_symm_mk, toCore]
            have h1 : h7CoreEmb m a d (h7CoreWireEquiv m a d (.inl r)) =
                h7FullWireEquiv m a d (.inl ⟨r.val, by have := r.isLt; unfold h7AncCount; omega⟩) := by
              simp [h7FullWireEquiv, r.isLt]
            rw [h1]; simp [h7FullVecEquiv, padAnc, r.isLt]
          · simp only [h7CoreVecEquiv, Equiv.coe_fn_symm_mk, toCore]
            have h1 : h7CoreEmb m a d (h7CoreWireEquiv m a d (.inr r)) =
                h7FullWireEquiv m a d (.inr r) := rfl
            rw [h1]; simp [h7FullVecEquiv]
        -- Entry equality for `v_targ` and `v_id`
        have hentry : ∀ (af : QubitVec (h7AncCount m a)) (dv : QubitVec d) (rf : ref),
            (v_targ - v_id).ofLp (af, (dv, rf)) =
            if h : ∀ s : Fin (h7AncCount m a), h7CoreAncCount m a ≤ s.val → af s = 0 then
              (v_core - v_core_id).ofLp
                ((fun r : Fin (h7CoreAncCount m a) => af ⟨r.val, by have := r.isLt; unfold h7AncCount; omega⟩),
                 (dv, rf))
            else 0 := by
          intro af dv rf
          have hvtarg : v_targ.ofLp (af, (dv, rf)) =
              ∑ dv' : QubitVec d,
                (V_step_full ^ r) (h7FullVecEquiv m a d (af, dv)) (h7FullVecEquiv m a d (0, dv')) *
                  ψ.ofLp (dv', rf) := by
            simp only [v_targ, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
              liftWorkRef, Matrix.of_apply, embedClean, Fintype.sum_prod_type]
            rw [Finset.sum_eq_single (0 : QubitVec (h7AncCount m a))]
            · refine Finset.sum_congr rfl fun dv' _ => ?_
              rw [Finset.sum_eq_single rf]
              · simp [V_targ_split, reindexMat]
              · intro rf' _ hrf'; simp [Ne.symm hrf']
              · simp
            · intro b _ hb; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hb]
            · simp
          have hvcore : ∀ ac : QubitVec (h7CoreAncCount m a),
              v_core.ofLp (ac, (dv, rf)) =
              ∑ dv' : QubitVec d,
                (V_step_core ^ r) (ac, dv) (0, dv') * ψ.ofLp (dv', rf) := fun ac => by
            simp only [v_core, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
              liftWorkRef, Matrix.of_apply, embedClean, Fintype.sum_prod_type]
            rw [Finset.sum_eq_single (0 : QubitVec (h7CoreAncCount m a))]
            · refine Finset.sum_congr rfl fun dv' _ => ?_
              rw [Finset.sum_eq_single rf]
              · simp
              · intro rf' _ hrf'; simp [Ne.symm hrf']
              · simp
            · intro b _ hb; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hb]
            · simp
          simp only [PiLp.sub_apply, hvtarg]
          by_cases hcl : ∀ s : Fin (h7AncCount m a), h7CoreAncCount m a ≤ s.val → af s = 0
          · rw [dite_eq_left_of_eq_true (eq_true hcl)]
            let ac : QubitVec (h7CoreAncCount m a) := fun r => af ⟨r.val, by have := r.isLt; unfold h7AncCount; omega⟩
            have haf_eq : af = padAnc ac := funext fun s => by
              simp only [padAnc, ac]
              split_ifs with hs
              · rfl
              · exact hcl s (by omega)
            rw [hvcore ac]
            have hsum_eq : (∑ dv' : QubitVec d,
                (V_step_full ^ r) (h7FullVecEquiv m a d (af, dv)) (h7FullVecEquiv m a d (0, dv')) * ψ.ofLp (dv', rf)) =
                ∑ dv' : QubitVec d, (V_step_core ^ r) (ac, dv) (0, dv') * ψ.ofLp (dv', rf) := by
              refine Finset.sum_congr rfl fun dv' _ => ?_
              have hx_cl : mczClean (h7FullVecEquiv m a d (0, dv')) := (hmcz_iff 0 dv').mpr (fun _ _ => rfl)
              have hy_cl : mczClean (h7FullVecEquiv m a d (af, dv)) := (hmcz_iff af dv).mpr hcl
              rw [hpow_clean r _ _ hx_cl, ite_pos' hy_cl, haf_eq, htoCore_pad ac dv, ← hpad_0, htoCore_pad 0 dv']
            rw [hsum_eq]
            have hid_eq : v_id.ofLp (af, (dv, rf)) = v_core_id.ofLp (ac, (dv, rf)) := by
              simp only [v_id, v_core_id, embedClean]
              have h0_iff : af = 0 ↔ ac = 0 := by
                rw [haf_eq, ← hpad_0]; exact hpad_inj.eq_iff
              by_cases h0 : ac = 0
              · rw [ite_pos' (h0_iff.mpr h0), ite_pos' h0]
              · rw [ite_neg' (mt h0_iff.mp h0), ite_neg' h0]
            rw [hid_eq]
          · rw [dite_eq_right_of_eq_false (eq_false hcl)]
            have hsum0 : ∑ dv' : QubitVec d,
                (V_step_full ^ r) (h7FullVecEquiv m a d (af, dv)) (h7FullVecEquiv m a d (0, dv')) * ψ.ofLp (dv', rf) = 0 :=
              Finset.sum_eq_zero fun dv' _ => by
                have hx_cl : mczClean (h7FullVecEquiv m a d (0, dv')) := (hmcz_iff 0 dv').mpr (fun _ _ => rfl)
                have hy_ncl : ¬ mczClean (h7FullVecEquiv m a d (af, dv)) := mt (hmcz_iff af dv).mp hcl
                rw [hpow_clean r _ _ hx_cl, ite_neg' hy_ncl, zero_mul]
            have haf_ne0 : af ≠ 0 := fun h => hcl fun s _ => congrFun h s
            rw [hsum0]; simp [v_id, embedClean, haf_ne0]
        -- Collapse outer sum over `af` to `Finset.univ.image padAnc`!
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image padAnc)) (fun af _ haf => by
          have hnot : ¬ (∀ s : Fin (h7AncCount m a), h7CoreAncCount m a ≤ s.val → af s = 0) := by
            intro hok; apply haf; rw [Finset.mem_image]
            refine ⟨fun r => af ⟨r.val, by have := r.isLt; unfold h7AncCount; omega⟩, Finset.mem_univ _,
              funext fun s => by simp only [padAnc]; split_ifs with hs; rfl; exact (hok s (by omega)).symm⟩
          refine Finset.sum_eq_zero fun dv _ => Finset.sum_eq_zero fun rf _ => ?_
          rw [hentry af dv rf, dite_eq_right_of_eq_false (eq_false hnot)]; simp)]
        rw [Finset.sum_image (fun _ _ _ _ h => hpad_inj h)]
        refine Finset.sum_congr rfl fun ac _ => Finset.sum_congr rfl fun dv _ =>
          Finset.sum_congr rfl fun rf _ => ?_
        have hok : ∀ s : Fin (h7AncCount m a), h7CoreAncCount m a ≤ s.val → padAnc ac s = 0 := fun s hs => by
          simp [padAnc, show ¬ s.val < h7CoreAncCount m a by omega]
        rw [hentry (padAnc ac) dv rf, dite_eq_left_of_eq_true (eq_true hok)]
        have hac : (fun r : Fin (h7CoreAncCount m a) =>
            padAnc ac ⟨r.val, by have := r.isLt; unfold h7AncCount; omega⟩) = ac :=
          funext fun r => by simp [padAnc, r.isLt]
        rw [hac]
      nlinarith [norm_nonneg (v_targ - v_id), norm_nonneg (v_core - v_core_id)]
    rw [hnorm_eq]
    have hstep_err : ∀ φ : EuclideanSpace ℂ (QubitVec d × ref), ‖φ‖ = 1 →
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (liftWorkRef (ref := ref) V_step_core) (embedClean φ) -
          embedClean (Matrix.toEuclideanCLM (𝕜 := ℂ) (liftRef (ref := ref) (unitaryEvol A x)) φ)‖ ≤
        Real.sqrt (16 * (2 : ℝ) ^ (-(m : ℤ))) := by
      intro φ hφ
      have hsq := clean_step_vec_error (ref := ref) hV_core_u hUx_u hblock φ hφ
      have hsq' : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (liftWorkRef (ref := ref) V_step_core) (embedClean φ) -
          embedClean (Matrix.toEuclideanCLM (𝕜 := ℂ) (liftRef (ref := ref) (unitaryEvol A x)) φ)‖ ^ 2 ≤
          16 * (2 : ℝ) ^ (-(m : ℤ)) := by linarith
      exact Real.le_sqrt_of_sq_le hsq'
    have htot := clean_iter_vec_error hV_core_u hUx_u hstep_err r ψ hψ
    rw [hUx_pow] at htot
    exact htot
  -- Triangle inequality: `‖v_comp - v_id‖ ≤ ‖v_comp - v_targ‖ + ‖v_targ - v_id‖`
  calc ‖v_comp - v_id‖ ≤ ‖v_comp - v_targ‖ + ‖v_targ - v_id‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 3 * (r : ℝ) * δ_W + (r : ℝ) * Real.sqrt (16 * (2 : ℝ) ^ (-(m : ℤ))) := add_le_add hpartA hpartB

/-- **Compiled Lemma H.7 for Local-Gate Block Encodings (`lem_compiled_clean_sim`):**
    Given a `LocalGateCircuitDesc a d S` whose zero block is Hermitian `A`, simulation time `t : ℝ`,
    and accuracy `0 < ξ < 1`, compiles a single Clifford+T circuit word realizing `e^{-i t A}` on clean
    workspace (including arbitrary entangled reference systems!) to vector error `≤ ξ`, with
    explicit gate count, classical synthesis bit-ops, and `O(a + log m)` clean ancillas. -/
theorem lem_compiled_clean_sim {a d S : ℕ} (fsk : FiniteSynthSpec)
    (C : LocalGateCircuitDesc a d S)
    (A : HermitianMat (QubitVec d) ℂ)
    (hA : zeroBlock (evalLocalCircuit C) = A.mat)
    (t ξ : ℝ) (hξ0 : 0 < ξ) (hξ1 : ξ < 1) :
    let r : ℕ := max 1 ⌈2 * |t|⌉₊
    let m : ℕ := ⌈2 * Real.logb 2 (8 * (r : ℝ) / ξ)⌉₊
    let p_g : ℕ := max 1 ⌈Real.logb 2 (12 * (r : ℝ) * ((m : ℝ) * (S : ℝ) + 4 * ((m : ℝ) + 2)) / ξ)⌉₊
    let w_ctrl := compiledCtrlCircuitWord fsk p_g
      (h6En (h7QLen m) m a d) (h6ShDataEmb (h7QLen m) m a d)
      (offsetEmb_ne_wire _ _ (Or.inr (by omega))) C
    let w_sim := compiledCleanSimWord fsk p_g t r w_ctrl
    let bitOps := compiledCtrlCircuitSteps fsk p_g C + binaryTreePrepSteps fsk p_g (taylorAmpVec (t / (r : ℝ)) m)
    w_sim.length ≤
      r * (3 * (m * (S * ctrlLocalGateCount fsk p_g + 120 * h7QLen m + 108 * a + 31 * counterBits m + 28) +
        2 * (2 ^ h7QLen m * (fsk.gateCount 2 p_g + 108 * h7QLen m + 12)) +
        54 * h7QLen m + 8) + 2 * (108 * h7CoreAncCount m a + 16)) ∧
    bitOps ≤ S * ctrlLocalBitOps fsk p_g + 2 * (m + 2) * fsk.bitOps 2 p_g ∧
    h7AncCount m a = 8 * Nat.clog 2 (m + 2) + 4 * counterBits m + 4 * a + 15 ∧
    ∃ φ : ℝ,
      ∀ (ref : Type) [Fintype ref] [DecidableEq ref]
        (ψ : EuclideanSpace ℂ (QubitVec d × ref)), ‖ψ‖ = 1 →
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
            (liftWorkRef (ref := ref) (reindexMat (h7FullVecEquiv m a d)
              (Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w_sim)))
            (embedClean ψ) -
          embedClean (Matrix.toEuclideanCLM (𝕜 := ℂ)
            (liftRef (ref := ref) (unitaryEvol A t)) ψ)‖ ≤ ξ := by
  intro r m p_g w_ctrl w_sim bitOps
  have hr1 : 1 ≤ r := le_max_left 1 _
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hp_g : 1 ≤ p_g := le_max_left 1 _
  have hx : |t / (r : ℝ)| ≤ 1 / 2 := by
    have hceil : 2 * |t| ≤ (⌈2 * |t|⌉₊ : ℝ) := Nat.le_ceil _
    have hrmax : (⌈2 * |t|⌉₊ : ℝ) ≤ (r : ℝ) := by exact_mod_cast le_max_right 1 ⌈2 * |t|⌉₊
    rw [abs_div, abs_of_pos hr_pos, div_le_iff₀ hr_pos]; linarith
  have hc := evalCliffordTWord_compiledCtrlCircuit fsk p_g hp_g
    (h6En (h7QLen m) m a d) (h6ShDataEmb (h7QLen m) m a d)
    (offsetEmb_ne_wire _ _ (Or.inr (by omega))) C
  have hgen := evalCliffordTWord_compiledCleanSim fsk p_g hp_g t r hr1 hx
    w_ctrl (evalLocalCircuitFlat C) (evalLocalCircuitFlat_mem_unitary C) A hA
    (S * ctrlLocalGateCount fsk p_g) hc.1
    ((S : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ))) (by positivity) hc.2.2
  have hbit : bitOps ≤ S * ctrlLocalBitOps fsk p_g + 2 * (m + 2) * fsk.bitOps 2 p_g := by
    have h1 := hc.2.1
    have h2 : binaryTreePrepSteps fsk p_g (taylorAmpVec (t / (r : ℝ)) m) ≤
        2 ^ h7QLen m * fsk.bitOps 2 p_g := binaryTreePrepSteps_le fsk p_g hp_g _
    have h3 : 2 ^ h7QLen m * fsk.bitOps 2 p_g ≤ 2 * (m + 2) * fsk.bitOps 2 p_g :=
      Nat.mul_le_mul_right _ (h7QLen_pow_le m)
    dsimp only [bitOps]; omega
  -- Bound OAA/Taylor truncation error `≤ ξ / 2`
  have htrunc_half : (r : ℝ) * Real.sqrt (16 * (2 : ℝ) ^ (-(m : ℤ))) ≤ ξ / 2 := by
    have h16_le : 16 * (2 : ℝ) ^ (-(m : ℤ)) ≤ (ξ / (2 * (r : ℝ))) ^ 2 := by
      have hm_ge : 2 * Real.logb 2 (8 * (r : ℝ) / ξ) ≤ (m : ℝ) := Nat.le_ceil _
      have hpos : 0 < 8 * (r : ℝ) / ξ := by positivity
      have hpow_le : (8 * (r : ℝ) / ξ) ^ 2 ≤ (2 : ℝ) ^ (m : ℝ) := by
        have hbase : (8 * (r : ℝ) / ξ) ^ 2 = (2 : ℝ) ^ (2 * Real.logb 2 (8 * (r : ℝ) / ξ)) := by
          rw [mul_comm (2 : ℝ), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            Real.rpow_logb (by norm_num) (by norm_num) hpos, Real.rpow_two]
        rw [hbase]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hm_ge
      rw [Real.rpow_natCast] at hpow_le
      rw [_root_.zpow_neg, zpow_natCast]
      have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      rw [mul_inv_le_iff₀ h2m_pos]
      have hsq : (ξ / (2 * (r : ℝ))) ^ 2 * (8 * (r : ℝ) / ξ) ^ 2 = 16 := by
        field_simp [hξ0.ne', hr_pos.ne']; ring
      calc (16 : ℝ) = (ξ / (2 * (r : ℝ))) ^ 2 * (8 * (r : ℝ) / ξ) ^ 2 := hsq.symm
        _ ≤ (ξ / (2 * (r : ℝ))) ^ 2 * (2 : ℝ) ^ m := mul_le_mul_of_nonneg_left hpow_le (sq_nonneg _)
    have hsqrt_le : Real.sqrt (16 * (2 : ℝ) ^ (-(m : ℤ))) ≤ ξ / (2 * (r : ℝ)) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ ξ / (2 * (r : ℝ)))]
      exact Real.sqrt_le_sqrt h16_le
    calc (r : ℝ) * Real.sqrt (16 * (2 : ℝ) ^ (-(m : ℤ)))
        ≤ (r : ℝ) * (ξ / (2 * (r : ℝ))) := mul_le_mul_of_nonneg_left hsqrt_le hr_pos.le
      _ = ξ / 2 := by field_simp [hr_pos.ne']
  -- Bound synthesis error `≤ ξ / 2`
  have hsynth_half :
      3 * (r : ℝ) * ((m : ℝ) * ((S : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ))) +
        2 * ((2 : ℝ) ^ h7QLen m * (2 : ℝ) ^ (-(p_g : ℝ)))) ≤ ξ / 2 := by
    have h2q : ((2 ^ h7QLen m : ℕ) : ℝ) ≤ 2 * ((m : ℝ) + 2) := by
      exact_mod_cast h7QLen_pow_le m
    have h2q' : (2 : ℝ) ^ h7QLen m ≤ 2 * ((m : ℝ) + 2) := by simpa using h2q
    have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ (-(p_g : ℝ)) := by positivity
    set K : ℝ := 12 * (r : ℝ) * ((m : ℝ) * (S : ℝ) + 4 * ((m : ℝ) + 2))
    have hK_pos : 0 < K := by positivity
    have hpg_ge : Real.logb 2 (K / ξ) ≤ (p_g : ℝ) := by
      have h1 : Real.logb 2 (K / ξ) ≤ (⌈Real.logb 2 (K / ξ)⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈Real.logb 2 (K / ξ)⌉₊ : ℝ) ≤ (p_g : ℝ) := by exact_mod_cast le_max_right 1 _
      exact h1.trans h2
    have hpow_pg : K / ξ ≤ (2 : ℝ) ^ (p_g : ℝ) := by
      calc K / ξ = (2 : ℝ) ^ (Real.logb 2 (K / ξ)) :=
            (Real.rpow_logb (by norm_num) (by norm_num) (by positivity)).symm
        _ ≤ (2 : ℝ) ^ (p_g : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hpg_ge
    have h2neg : (2 : ℝ) ^ (-(p_g : ℝ)) ≤ ξ / K := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      have h1 : (K / ξ) * (ξ / K) = 1 := by field_simp [hK_pos.ne', hξ0.ne']
      calc (1 : ℝ) = (K / ξ) * (ξ / K) := h1.symm
        _ ≤ (2 : ℝ) ^ (p_g : ℝ) * (ξ / K) := mul_le_mul_of_nonneg_right hpow_pg (by positivity)
        _ = (ξ / K) * (2 : ℝ) ^ (p_g : ℝ) := mul_comm _ _
    have hfac : 3 * (r : ℝ) * ((m : ℝ) * ((S : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ))) +
        2 * ((2 : ℝ) ^ h7QLen m * (2 : ℝ) ^ (-(p_g : ℝ)))) ≤
        (K / 4) * (2 : ℝ) ^ (-(p_g : ℝ)) := by
      have hmid : (m : ℝ) * ((S : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ))) +
          2 * ((2 : ℝ) ^ h7QLen m * (2 : ℝ) ^ (-(p_g : ℝ))) ≤
          ((m : ℝ) * (S : ℝ) + 4 * ((m : ℝ) + 2)) * (2 : ℝ) ^ (-(p_g : ℝ)) := by
        nlinarith [h2q', h2p_pos]
      have h3 : 3 * (r : ℝ) * (((m : ℝ) * (S : ℝ) + 4 * ((m : ℝ) + 2)) * (2 : ℝ) ^ (-(p_g : ℝ))) =
          (K / 4) * (2 : ℝ) ^ (-(p_g : ℝ)) := by dsimp only [K]; ring
      calc 3 * (r : ℝ) * ((m : ℝ) * ((S : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ))) +
            2 * ((2 : ℝ) ^ h7QLen m * (2 : ℝ) ^ (-(p_g : ℝ))))
          ≤ 3 * (r : ℝ) * (((m : ℝ) * (S : ℝ) + 4 * ((m : ℝ) + 2)) * (2 : ℝ) ^ (-(p_g : ℝ))) :=
            mul_le_mul_of_nonneg_left hmid (by positivity)
        _ = (K / 4) * (2 : ℝ) ^ (-(p_g : ℝ)) := h3
    calc 3 * (r : ℝ) * ((m : ℝ) * ((S : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ))) +
          2 * ((2 : ℝ) ^ h7QLen m * (2 : ℝ) ^ (-(p_g : ℝ))))
        ≤ (K / 4) * (2 : ℝ) ^ (-(p_g : ℝ)) := hfac
      _ ≤ (K / 4) * (ξ / K) := mul_le_mul_of_nonneg_left h2neg (by positivity)
      _ = ξ / 4 := by field_simp [hK_pos.ne']
      _ ≤ ξ / 2 := by linarith
  obtain ⟨φ, hφ⟩ := hgen.2.2
  refine ⟨hgen.1, hbit, h7AncCount_formula m a, φ, fun ref _ _ ψ hψ => ?_⟩
  exact (hφ ref ψ hψ).trans (by linarith)

end CompiledCleanSim

end WUP.GeneralTomography

end
