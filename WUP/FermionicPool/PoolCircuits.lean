import WUP.Foundations
import WUP.LowerBounds.GeneralWeylCore
import WUP.FermionicPool.UpperCore
import WUP.FermionicPool.Lower

/-!
# Elementary Reversible Arithmetic, Shift/Phase, Real-Rotation & Clifford Circuits (`WUP.FermionicPool.PoolCircuits`)

Shared elementary gate-circuit library supporting the exact hardware realizations in
`WUP.FermionicPool.PoolAndWeylTight` (Items 13, 18, 20, 24):

1. **Section 1 — Reversible Binary Arithmetic on `WUP.LowerBounds.RealGate` (`{X, CNOT, Toffoli}`):**
   - `readReg` (contiguous `w`-bit little-endian unsigned register decoding),
   - Master clean-ancilla lemma `evalClassicalList_compute_act_uncompute`,
   - `andLadderToggle` (`≤ 2 w + 1` gates), `eqConstToggle` (`≤ 4 w + 1` gates),
   - `ltConstToggle` (`≤ 8 w + 1` gates, exact `readReg < c`),
   - `addConstOut` (`≤ 15 w + 1` gates, exact `(w + 1)`-bit addition with clean carry restoration),
   - `ctrlModAddOut` & `ctrlModAddInPlace` (`≤ 260 w + 160` gates, Bennett compute-uncompute-swap):
     cleanly implements `|r, 0^a⟩ ↦ |(r + b) % p, 0^a⟩` for `r < p` and exact **identity** on every
     unused binary encoding `p ≤ r < 2^w`, with optional control qubit and 100% clean ancilla reset.
2. **Section 2 — Elementary Shift/Phase (`ElemShiftPhaseGate`, Item 20) & Real-Rotation (`ElemRealRyGate`, Item 24):**
   - `ElemShiftPhaseGate` (`{H, X, Z, CNOT, Toffoli, P(θ), CP(θ)}`): `weylPhaseCircuit` and
     `weylShiftPhaseCircuit` compiling `embedWeylUnitary p (weylW p a b)` in `O(log p)` gates on
     `q = Nat.clog 2 p` data + `O(log p)` clean ancillas.
   - `ElemRealRyGate` (`{H, X, Z, CNOT, Toffoli, Ry(θ)}`): `ctrlRy1Gates` (`4` gates: `CNOT`,
     `Ry(-θ/2)`, `CNOT`, `Ry(θ/2)`), compiling every `DickeGate n` (`initCounter`, `ctrlRy`,
     `decCounterIfOne`) into elementary gates with clean ancillas and exact identity on unused
     binary encodings `r ≥ n + 1`.
3. **Section 3 — Exact Clifford `{H, S, S†, CNOT}` Circuits on `n` and `2 n` Qubits (Item 13):**
   (Added after Section 1–2 Bouchet check.)
-/

noncomputable section

namespace WUP.FermionicPool

open BigOperators Matrix WUP.Foundations WUP.LowerBounds

/-! ## Section 1: Reversible Binary Arithmetic on `WUP.LowerBounds.RealGate` -/

section ReversibleArithmetic

/-- Decode a contiguous `w`-bit little-endian unsigned register starting at `off` in `Fin Q → Bool`. -/
def readReg {Q : ℕ} (off w : ℕ) (h : off + w ≤ Q) (s : Fin Q → Bool) : ℕ :=
  ∑ r : Fin w, (s ⟨off + r.val, by omega⟩).toNat * 2 ^ r.val

lemma readReg_zero {Q : ℕ} (off : ℕ) (h : off + 0 ≤ Q) (s : Fin Q → Bool) :
    readReg off 0 h s = 0 := by
  simp [readReg]

lemma readReg_succ {Q : ℕ} (off w : ℕ) (h : off + (w + 1) ≤ Q) (s : Fin Q → Bool) :
    readReg off (w + 1) h s =
      readReg off w (by omega) s + (s ⟨off + w, by omega⟩).toNat * 2 ^ w := by
  unfold readReg
  rw [Fin.sum_univ_castSucc]
  rfl

lemma readReg_lt {Q : ℕ} (off : ℕ) :
    ∀ (w : ℕ) (h : off + w ≤ Q) (s : Fin Q → Bool), readReg off w h s < 2 ^ w
  | 0, h, s => by simp [readReg]
  | w + 1, h, s => by
      rw [readReg_succ]
      have ih := readReg_lt off w (by omega) s
      have hb : (s ⟨off + w, by omega⟩).toNat ≤ 1 := by cases s ⟨off + w, by omega⟩ <;> decide
      rw [pow_succ']
      nlinarith

lemma readReg_congr {Q : ℕ} (off w : ℕ) (h : off + w ≤ Q) {s₁ s₂ : Fin Q → Bool}
    (heq : ∀ r : Fin w, s₁ ⟨off + r.val, by omega⟩ = s₂ ⟨off + r.val, by omega⟩) :
    readReg off w h s₁ = readReg off w h s₂ := by
  unfold readReg
  refine Finset.sum_congr rfl fun r _ => by rw [heq r]

lemma readReg_eq_of_eq_on {Q : ℕ} (off w : ℕ) (h : off + w ≤ Q) {s₁ s₂ : Fin Q → Bool}
    (heq : ∀ i : Fin Q, off ≤ i.val → i.val < off + w → s₁ i = s₂ i) :
    readReg off w h s₁ = readReg off w h s₂ :=
  readReg_congr off w h fun r => heq ⟨off + r.val, by omega⟩ (by dsimp; omega) (by dsimp; omega)

lemma readReg_testBit {Q : ℕ} (off : ℕ) :
    ∀ (w : ℕ) (h : off + w ≤ Q) (s : Fin Q → Bool) (r : Fin w),
      (readReg off w h s).testBit r.val = s ⟨off + r.val, by omega⟩
  | 0, _, _, r => Fin.elim0 r
  | w + 1, h, s, r => by
      rw [readReg_succ]
      have hlt := readReg_lt off w (by omega) s
      by_cases hr : r.val < w
      · have h1' : (readReg off w (by omega) s + (s ⟨off + w, by omega⟩).toNat * 2 ^ w).testBit r.val =
            (readReg off w (by omega) s).testBit r.val := by
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hpow : 2 ^ w = 2 ^ (w - r.val) * 2 ^ r.val := by
            rw [← pow_add, Nat.sub_add_cancel (by omega)]
          have hdiv : (readReg off w (by omega) s + (s ⟨off + w, by omega⟩).toNat * 2 ^ w) / 2 ^ r.val =
              readReg off w (by omega) s / 2 ^ r.val + (s ⟨off + w, by omega⟩).toNat * 2 ^ (w - r.val) := by
            rw [hpow, ← mul_assoc, Nat.add_mul_div_right _ _ (by positivity)]
          have heven : 2 ^ (w - r.val) = 2 * 2 ^ (w - r.val - 1) := by
            conv_lhs => rw [show w - r.val = (w - r.val - 1) + 1 by omega, pow_succ']
          rw [hdiv, heven, show (s ⟨off + w, by omega⟩).toNat * (2 * 2 ^ (w - r.val - 1)) =
              2 * ((s ⟨off + w, by omega⟩).toNat * 2 ^ (w - r.val - 1)) by ring, Nat.add_mul_mod_self_left]
        rw [h1']
        exact readReg_testBit off w (by omega) s ⟨r.val, hr⟩
      · have hrw : r.val = w := by omega
        have hfin : (⟨off + r.val, by omega⟩ : Fin Q) = ⟨off + w, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hfin, hrw]
        have hdiv : (readReg off w (by omega) s + (s ⟨off + w, by omega⟩).toNat * 2 ^ w) / 2 ^ w =
            (s ⟨off + w, by omega⟩).toNat := by
          rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlt, zero_add]
        rw [Nat.testBit_eq_decide_div_mod_eq, hdiv]
        cases s ⟨off + w, by omega⟩ <;> decide

lemma nat_mod_two_pow_succ (c k : ℕ) :
    c % 2 ^ (k + 1) = c % 2 ^ k + (c.testBit k).toNat * 2 ^ k := by
  have h1 : c % 2 ^ (k + 1) = c % 2 ^ k + ((c / 2 ^ k) % 2) * 2 ^ k := by
    have hdiv := Nat.div_add_mod c (2 ^ k)
    have h2 := Nat.div_add_mod (c / 2 ^ k) 2
    have hlt1 : c % 2 ^ k < 2 ^ k := Nat.mod_lt c (by positivity)
    have hlt2 : (c / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by omega)
    have hsub : 2 ^ k * (c / 2 ^ k) = 2 ^ k * (2 * (c / 2 ^ k / 2) + c / 2 ^ k % 2) := by
      rw [h2]
    have hdecomp : c = c % 2 ^ k + (c / 2 ^ k % 2) * 2 ^ k + (c / 2 ^ k / 2) * 2 ^ (k + 1) := by
      rw [pow_succ]; linarith [hdiv, hsub]
    conv_lhs => rw [hdecomp]
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt]
    have hle1 : c / 2 ^ k % 2 ≤ 1 := by omega
    have hmul : c / 2 ^ k % 2 * 2 ^ k ≤ 1 * 2 ^ k := Nat.mul_le_mul_right (2 ^ k) hle1
    rw [pow_succ]; linarith
  rw [h1]
  congr 2
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hlt : (c / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by omega)
  interval_cases ((c / 2 ^ k) % 2) <;> decide

lemma readReg_eq_iff_bits {Q : ℕ} (off w : ℕ) (h : off + w ≤ Q) (s : Fin Q → Bool)
    {c : ℕ} (hc : c < 2 ^ w) :
    readReg off w h s = c ↔ ∀ r : Fin w, s ⟨off + r.val, by omega⟩ = c.testBit r.val := by
  constructor
  · intro heq r; rw [← readReg_testBit off w h s r, heq]
  · intro hbits
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k < w
    · rw [readReg_testBit off w h s ⟨k, hk⟩, hbits ⟨k, hk⟩]
    · have h1 : (readReg off w h s).testBit k = false :=
        Nat.testBit_lt_two_pow ((readReg_lt off w h s).trans_le (Nat.pow_le_pow_right (by omega) (by omega)))
      have h2 : c.testBit k = false :=
        Nat.testBit_lt_two_pow (hc.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))
      rw [h1, h2]

/-- Target qubit written by a `RealGate`. -/
def _root_.WUP.LowerBounds.RealGate.targetQubit {Q : ℕ} : RealGate Q → Fin Q
  | .gateH t => t
  | .gateX t => t
  | .gateZ t => t
  | .gateCNOT _ t _ => t
  | .gateToffoli _ _ t _ _ => t

/-- Whether a `RealGate` reads OR writes qubit `i`. -/
def _root_.WUP.LowerBounds.RealGate.touches {Q : ℕ} : RealGate Q → Fin Q → Prop
  | .gateH t, i => i = t
  | .gateX t, i => i = t
  | .gateZ t, i => i = t
  | .gateCNOT c t _, i => i = c ∨ i = t
  | .gateToffoli c₁ c₂ t _ _, i => i = c₁ ∨ i = c₂ ∨ i = t

lemma _root_.WUP.LowerBounds.RealGate.touches_target {Q : ℕ} (g : RealGate Q) :
    g.touches g.targetQubit := by
  cases g <;> simp [RealGate.touches, RealGate.targetQubit]

lemma _root_.WUP.LowerBounds.RealGate.classicalAct_ne_target {Q : ℕ} (g : RealGate Q)
    (s : Fin Q → Bool) {i : Fin Q} (hi : i ≠ g.targetQubit) : g.classicalAct s i = s i := by
  cases g <;> simp [RealGate.classicalAct, RealGate.targetQubit] at hi ⊢
  all_goals simp [hi]

lemma evalClassicalList_outside_targets {Q : ℕ} (L : List (RealGate Q)) (s : Fin Q → Bool)
    {i : Fin Q} (hi : ∀ g ∈ L, i ≠ g.targetQubit) :
    evalClassicalList L s i = s i := by
  induction L generalizing s with
  | nil => rfl
  | cons g gs ih =>
      simp only [evalClassicalList]
      rw [ih (g.classicalAct s) (fun g' hg' => hi g' (List.mem_cons_of_mem _ hg'))]
      exact g.classicalAct_ne_target s (hi g (List.mem_cons_self ..))

lemma _root_.WUP.LowerBounds.RealGate.classicalAct_congr_outside {Q : ℕ} (g : RealGate Q)
    (OutSet : Set (Fin Q)) (hnt : ∀ i ∈ OutSet, ¬ g.touches i) {s₁ s₂ : Fin Q → Bool}
    (heq : ∀ i, i ∉ OutSet → s₁ i = s₂ i) :
    ∀ i, i ∉ OutSet → g.classicalAct s₁ i = g.classicalAct s₂ i := by
  intro i hi
  cases g with
  | gateH _ => exact heq i hi
  | gateZ _ => exact heq i hi
  | gateX t =>
      dsimp only [RealGate.classicalAct]
      by_cases hit : i = t
      · subst hit; simp [heq i hi]
      · simp [hit, heq i hi]
  | gateCNOT c t hct =>
      dsimp only [RealGate.classicalAct]
      have hc : c ∉ OutSet := fun h => hnt c h (Or.inl rfl)
      by_cases hit : i = t
      · subst hit; simp [heq i hi, heq c hc]
      · simp [hit, heq i hi]
  | gateToffoli c₁ c₂ t h1t h2t =>
      dsimp only [RealGate.classicalAct]
      have hc1 : c₁ ∉ OutSet := fun h => hnt c₁ h (Or.inl rfl)
      have hc2 : c₂ ∉ OutSet := fun h => hnt c₂ h (Or.inr (Or.inl rfl))
      by_cases hit : i = t
      · subst hit; simp [heq i hi, heq c₁ hc1, heq c₂ hc2]
      · simp [hit, heq i hi]

lemma evalClassicalList_congr_outside {Q : ℕ} (L : List (RealGate Q)) (OutSet : Set (Fin Q))
    (hnt : ∀ g ∈ L, ∀ i ∈ OutSet, ¬ g.touches i) {s₁ s₂ : Fin Q → Bool}
    (heq : ∀ i, i ∉ OutSet → s₁ i = s₂ i) :
    ∀ i, i ∉ OutSet → evalClassicalList L s₁ i = evalClassicalList L s₂ i := by
  induction L generalizing s₁ s₂ with
  | nil => exact heq
  | cons g gs ih =>
      intro i hi
      simp only [evalClassicalList]
      exact ih (fun g' hg' => hnt g' (List.mem_cons_of_mem _ hg'))
        (g.classicalAct_congr_outside OutSet (hnt g (List.mem_cons_self ..)) heq) i hi

/-- **Master clean-ancilla compute-act-uncompute lemma:**
    If `L` neither reads nor writes any qubit in `OutSet`, and `M` only writes qubits in `OutSet`,
    then `L ++ M ++ L.reverse` leaves EVERY qubit outside `OutSet` unchanged (`= s i`) AND sets
    every qubit `i ∈ OutSet` to `(evalClassicalList M (evalClassicalList L s)) i`! -/
lemma evalClassicalList_compute_act_uncompute {Q : ℕ} (OutSet : Set (Fin Q))
    (L M : List (RealGate Q))
    (hL_nt : ∀ g ∈ L, ∀ i ∈ OutSet, ¬ g.touches i)
    (hM_tgt : ∀ g ∈ M, g.targetQubit ∈ OutSet)
    (s : Fin Q → Bool) :
    (∀ i, i ∉ OutSet → evalClassicalList (L ++ M ++ L.reverse) s i = s i) ∧
    (∀ i, i ∈ OutSet →
      evalClassicalList (L ++ M ++ L.reverse) s i = evalClassicalList M (evalClassicalList L s) i) := by
  let s₁ := evalClassicalList L s
  let s₂ := evalClassicalList M s₁
  have hrev_nt : ∀ g ∈ L.reverse, ∀ i ∈ OutSet, ¬ g.touches i :=
    fun g hg => hL_nt g (List.mem_reverse.mp hg)
  have hs2_out : ∀ i, i ∉ OutSet → s₂ i = s₁ i := fun i hi =>
    evalClassicalList_outside_targets M s₁ fun g hg heq => hi (heq ▸ hM_tgt g hg)
  have hrev_s1 : evalClassicalList L.reverse s₁ = s := evalClassicalList_reverse L s
  constructor
  · intro i hi
    rw [evalClassicalList_append, evalClassicalList_append]
    change evalClassicalList L.reverse s₂ i = s i
    rw [evalClassicalList_congr_outside L.reverse OutSet hrev_nt hs2_out i hi, hrev_s1]
  · intro i hi
    rw [evalClassicalList_append, evalClassicalList_append]
    change evalClassicalList L.reverse s₂ i = s₂ i
    exact evalClassicalList_outside_targets L.reverse s₂ fun g hg heq =>
      hrev_nt g hg i hi (heq ▸ g.touches_target)

/-- Flip a list of qubits `off .. off + w - 1` according to a predicate `mask : Fin w → Bool`. -/
def maskXGates {Q : ℕ} (off : ℕ) : (w : ℕ) → (off + w ≤ Q) → (Fin w → Bool) → List (RealGate Q)
  | 0, _, _ => []
  | w + 1, h, mask =>
      maskXGates off w (by omega) (fun r => mask r.castSucc) ++
        if mask ⟨w, by omega⟩ then [RealGate.gateX ⟨off + w, by omega⟩] else []

lemma maskXGates_classical {Q : ℕ} (off : ℕ) :
    ∀ (w : ℕ) (h : off + w ≤ Q) (mask : Fin w → Bool),
      ∀ g ∈ maskXGates off w h mask, g.isClassical
  | 0, _, _, _, hg => by simp [maskXGates] at hg
  | w + 1, h, mask, g, hg => by
      simp only [maskXGates, List.mem_append] at hg
      rcases hg with hg | hg
      · exact maskXGates_classical off w (by omega) _ g hg
      · split_ifs at hg <;> simp at hg
        subst hg; trivial

lemma maskXGates_length_le {Q : ℕ} (off : ℕ) :
    ∀ (w : ℕ) (h : off + w ≤ Q) (mask : Fin w → Bool), (maskXGates off w h mask).length ≤ w
  | 0, _, _ => by simp [maskXGates]
  | w + 1, h, mask => by
      have ih := maskXGates_length_le (Q := Q) off w (by omega) (fun r => mask r.castSucc)
      simp only [maskXGates, List.length_append]
      split_ifs <;> simp <;> omega

lemma maskXGates_touches {Q : ℕ} (off : ℕ) :
    ∀ (w : ℕ) (h : off + w ≤ Q) (mask : Fin w → Bool) (g : RealGate Q),
      g ∈ maskXGates off w h mask → ∀ i : Fin Q, g.touches i → off ≤ i.val ∧ i.val < off + w
  | 0, _, _, _, hg => by simp [maskXGates] at hg
  | w + 1, h, mask, g, hg => by
      simp only [maskXGates, List.mem_append] at hg
      rcases hg with hg | hg
      · intro i hi
        have := maskXGates_touches off w (by omega) _ g hg i hi; omega
      · intro i hi
        split_ifs at hg <;> simp at hg
        subst hg; simp [RealGate.touches] at hi; subst hi; dsimp; omega

lemma evalClassicalList_maskXGates {Q : ℕ} (off : ℕ) :
    ∀ (w : ℕ) (h : off + w ≤ Q) (mask : Fin w → Bool) (s : Fin Q → Bool) (i : Fin Q),
      evalClassicalList (maskXGates off w h mask) s i =
        if hi : off ≤ i.val ∧ i.val < off + w then
          xor (s i) (mask ⟨i.val - off, by omega⟩)
        else s i
  | 0, h, mask, s, i => by
      simp only [maskXGates, evalClassicalList]
      have hn : ¬ (off ≤ i.val ∧ i.val < off + 0) := by omega
      rw [dite_eq_right hn]
  | w + 1, h, mask, s, i => by
      simp only [maskXGates, evalClassicalList_append]
      set s₁ := evalClassicalList (maskXGates off w (by omega) fun r => mask r.castSucc) s
      have ih := evalClassicalList_maskXGates off w (by omega) (fun r => mask r.castSucc) s i
      by_cases hiw : i.val = off + w
      · have hi_eq : i = ⟨off + w, by omega⟩ := Fin.ext hiw
        have hnot : ¬ (off ≤ i.val ∧ i.val < off + w) := by omega
        have hs1 : s₁ i = s i := by dsimp only [s₁]; rw [ih, dite_eq_right hnot]
        have hin : off ≤ i.val ∧ i.val < off + (w + 1) := by omega
        rw [dite_eq_left hin]
        have hidx : (⟨i.val - off, by omega⟩ : Fin (w + 1)) = ⟨w, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx]
        cases hm : mask ⟨w, by omega⟩
        · simp [evalClassicalList, hs1]
        · simp only [↓reduceIte, evalClassicalList, RealGate.classicalAct, hi_eq, Function.update_self]
          rw [← hi_eq, hs1]; cases s i <;> decide
      · have hne : i ≠ ⟨off + w, by omega⟩ := fun he => hiw (congrArg Fin.val he)
        have hstep : evalClassicalList
            (if mask ⟨w, by omega⟩ then [RealGate.gateX ⟨off + w, by omega⟩] else []) s₁ i = s₁ i := by
          split_ifs <;> simp [evalClassicalList, RealGate.classicalAct, hne]
        rw [hstep]; dsimp only [s₁]; rw [ih]
        by_cases hin : off ≤ i.val ∧ i.val < off + w
        · have hin' : off ≤ i.val ∧ i.val < off + (w + 1) := by omega
          rw [dite_eq_left hin, dite_eq_left hin']
          rfl
        · have hin' : ¬ (off ≤ i.val ∧ i.val < off + (w + 1)) := by omega
          rw [dite_eq_right hin, dite_eq_right hin']

/-- Forward Toffoli AND-ladder computing `∀ r < k, s (inp + r)` into `anc + k` (`k = 0..w`,
    with `anc + 0` set to `true` by `gateX`). Uses `≤ w + 1` classical gates touching only
    `[inp, inp + w)` and `[anc, anc + w + 1)`. -/
def andLadderFwd {Q : ℕ} (inp anc : ℕ) :
    (w : ℕ) → (inp + w ≤ Q) → (anc + w + 1 ≤ Q) → (inp + w ≤ anc ∨ anc + w + 1 ≤ inp) →
    List (RealGate Q)
  | 0, _, ha, _ => [RealGate.gateX ⟨anc, by omega⟩]
  | w + 1, hi, ha, hdisj =>
      andLadderFwd inp anc w (by omega) (by omega) (by omega) ++
        [RealGate.gateToffoli ⟨inp + w, by omega⟩ ⟨anc + w, by omega⟩ ⟨anc + w + 1, by omega⟩
          (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
          (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]

lemma andLadderFwd_classical {Q : ℕ} (inp anc : ℕ) :
    ∀ (w : ℕ) (hi : inp + w ≤ Q) (ha : anc + w + 1 ≤ Q) (hd : inp + w ≤ anc ∨ anc + w + 1 ≤ inp),
      ∀ g ∈ andLadderFwd inp anc w hi ha hd, g.isClassical
  | 0, _, _, _, g, hg => by simp [andLadderFwd] at hg; subst hg; trivial
  | w + 1, hi, ha, hd, g, hg => by
      simp only [andLadderFwd, List.mem_append, List.mem_singleton] at hg
      rcases hg with hg | rfl
      · exact andLadderFwd_classical inp anc w (by omega) (by omega) (by omega) g hg
      · trivial

lemma andLadderFwd_length {Q : ℕ} (inp anc : ℕ) :
    ∀ (w : ℕ) (hi : inp + w ≤ Q) (ha : anc + w + 1 ≤ Q) (hd : inp + w ≤ anc ∨ anc + w + 1 ≤ inp),
      (andLadderFwd inp anc w hi ha hd).length = w + 1
  | 0, _, _, _ => rfl
  | w + 1, hi, ha, hd => by
      simp [andLadderFwd, andLadderFwd_length (Q := Q) inp anc w (by omega) (by omega) (by omega)]

lemma andLadderFwd_touches {Q : ℕ} (inp anc : ℕ) :
    ∀ (w : ℕ) (hi : inp + w ≤ Q) (ha : anc + w + 1 ≤ Q) (hd : inp + w ≤ anc ∨ anc + w + 1 ≤ inp)
      (g : RealGate Q), g ∈ andLadderFwd inp anc w hi ha hd →
      ∀ i : Fin Q, g.touches i → (inp ≤ i.val ∧ i.val < inp + w) ∨ (anc ≤ i.val ∧ i.val < anc + w + 1)
  | 0, _, _, _, g, hg, i, hti => by
      simp [andLadderFwd] at hg; subst hg; simp [RealGate.touches] at hti; subst hti; right; dsimp; omega
  | w + 1, hi, ha, hd, g, hg, i, hti => by
      simp only [andLadderFwd, List.mem_append, List.mem_singleton] at hg
      rcases hg with hg | rfl
      · rcases andLadderFwd_touches inp anc w (by omega) (by omega) (by omega) g hg i hti with h | h
        · left; omega
        · right; omega
      · simp only [RealGate.touches] at hti
        rcases hti with rfl | rfl | rfl <;> [left; right; right] <;> dsimp <;> omega

lemma andLadderFwd_target_in_anc {Q : ℕ} (inp anc : ℕ) :
    ∀ (w : ℕ) (hi : inp + w ≤ Q) (ha : anc + w + 1 ≤ Q) (hd : inp + w ≤ anc ∨ anc + w + 1 ≤ inp)
      (g : RealGate Q), g ∈ andLadderFwd inp anc w hi ha hd →
      anc ≤ g.targetQubit.val ∧ g.targetQubit.val < anc + w + 1
  | 0, _, _, _, g, hg => by simp [andLadderFwd] at hg; subst hg; simp [RealGate.targetQubit]
  | w + 1, hi, ha, hd, g, hg => by
      simp only [andLadderFwd, List.mem_append, List.mem_singleton] at hg
      rcases hg with hg | rfl
      · have := andLadderFwd_target_in_anc inp anc w (by omega) (by omega) (by omega) g hg; omega
      · simp [RealGate.targetQubit]; omega

lemma evalClassicalList_andLadderFwd {Q : ℕ} (inp anc : ℕ) :
    ∀ (w : ℕ) (hi : inp + w ≤ Q) (ha : anc + w + 1 ≤ Q) (hd : inp + w ≤ anc ∨ anc + w + 1 ≤ inp)
      (s : Fin Q → Bool),
      (∀ k : Fin (w + 1), s ⟨anc + k.val, by omega⟩ = false) →
      evalClassicalList (andLadderFwd inp anc w hi ha hd) s ⟨anc + w, by omega⟩ =
        decide (∀ r : Fin w, s ⟨inp + r.val, by omega⟩ = true)
  | 0, _, _, _, s, hclean => by
      have h0 : s ⟨anc, by omega⟩ = false := by simpa using hclean ⟨0, by omega⟩
      simp [andLadderFwd, evalClassicalList, RealGate.classicalAct, h0]
  | w + 1, hi, ha, hd, s, hclean => by
      simp only [andLadderFwd, evalClassicalList_append]
      set s₁ := evalClassicalList (andLadderFwd inp anc w (by omega) (by omega) (by omega)) s
      have hs1_inp : s₁ ⟨inp + w, by omega⟩ = s ⟨inp + w, by omega⟩ :=
        evalClassicalList_outside_targets (andLadderFwd inp anc w (by omega) (by omega) (by omega)) s fun g hg heq => by
          have := andLadderFwd_target_in_anc inp anc w (by omega) (by omega) (by omega) g hg
          have := congrArg Fin.val heq; dsimp at this; omega
      have hs1_new : s₁ ⟨anc + w + 1, by omega⟩ = false := by
        dsimp only [s₁]
        rw [evalClassicalList_outside_targets (andLadderFwd inp anc w (by omega) (by omega) (by omega)) s fun g hg heq => by
          have := andLadderFwd_target_in_anc inp anc w (by omega) (by omega) (by omega) g hg
          have := congrArg Fin.val heq; dsimp at this; omega]
        exact hclean ⟨w + 1, by omega⟩
      have hs1_prev : s₁ ⟨anc + w, by omega⟩ = decide (∀ r : Fin w, s ⟨inp + r.val, by omega⟩ = true) :=
        evalClassicalList_andLadderFwd inp anc w (by omega) (by omega) (by omega) s
          fun k => hclean ⟨k.val, by omega⟩
      have hfin_aw : (⟨anc + (w + 1), by omega⟩ : Fin Q) = ⟨anc + w + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hfin_aw]
      simp only [evalClassicalList, RealGate.classicalAct, Function.update_self, hs1_new,
        Bool.false_xor, hs1_inp, hs1_prev]
      by_cases hall : ∀ r : Fin (w + 1), s ⟨inp + r.val, by omega⟩ = true
      · have hw_t : s ⟨inp + w, by omega⟩ = true := by simpa using hall ⟨w, by omega⟩
        have hprev_t : ∀ r : Fin w, s ⟨inp + r.val, by omega⟩ = true := fun r => hall r.castSucc
        simp [hall, hw_t, hprev_t]
      · rw [decide_eq_false hall]
        cases hw : s ⟨inp + w, by omega⟩
        · simp
        · have hnprev : ¬ ∀ r : Fin w, s ⟨inp + r.val, by omega⟩ = true := by
            intro hp; apply hall; intro r
            by_cases hr : r.val < w
            · exact hp ⟨r.val, hr⟩
            · have : r = ⟨w, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [this]; exact hw
          simp [decide_eq_false hnprev]

/-- Clean `eqConstToggle`: toggles `tgt` iff `readReg inp w hi s = c`, using `w + 1` clean ancillas
    at `[anc, anc + w + 1)` and restoring ALL other qubits identically (`≤ 4 w + 3` gates). -/
def eqConstToggle {Q : ℕ} (inp anc w c : ℕ) (tgt : Fin Q)
    (hi : inp + w ≤ Q) (ha : anc + w + 1 ≤ Q)
    (hd : inp + w ≤ anc ∨ anc + w + 1 ≤ inp)
    (_ht_inp : tgt.val < inp ∨ inp + w ≤ tgt.val)
    (ht_anc : tgt.val < anc ∨ anc + w + 1 ≤ tgt.val) : List (RealGate Q) :=
  let mask : Fin w → Bool := fun r => !(c.testBit r.val)
  let L := maskXGates inp w hi mask ++ andLadderFwd inp anc w hi ha hd
  L ++ [RealGate.gateCNOT ⟨anc + w, by omega⟩ tgt (by intro h; have := congrArg Fin.val h; dsimp at this; omega)] ++ L.reverse

lemma eqConstToggle_classical {Q : ℕ} (inp anc w c : ℕ) (tgt : Fin Q)
    (hi : inp + w ≤ Q) (ha : anc + w + 1 ≤ Q)
    (hd : inp + w ≤ anc ∨ anc + w + 1 ≤ inp)
    (ht_inp : tgt.val < inp ∨ inp + w ≤ tgt.val)
    (ht_anc : tgt.val < anc ∨ anc + w + 1 ≤ tgt.val) :
    ∀ g ∈ eqConstToggle inp anc w c tgt hi ha hd ht_inp ht_anc, g.isClassical := by
  intro g hg
  unfold eqConstToggle at hg
  simp only [List.mem_append, List.mem_singleton, List.mem_reverse] at hg
  rcases hg with ((h | h) | rfl) | (h | h)
  · exact maskXGates_classical inp w hi _ g h
  · exact andLadderFwd_classical inp anc w hi ha hd g h
  · trivial
  · exact maskXGates_classical inp w hi _ g h
  · exact andLadderFwd_classical inp anc w hi ha hd g h

lemma eqConstToggle_length_le {Q : ℕ} (inp anc w c : ℕ) (tgt : Fin Q)
    (hi : inp + w ≤ Q) (ha : anc + w + 1 ≤ Q)
    (hd : inp + w ≤ anc ∨ anc + w + 1 ≤ inp)
    (ht_inp : tgt.val < inp ∨ inp + w ≤ tgt.val)
    (ht_anc : tgt.val < anc ∨ anc + w + 1 ≤ tgt.val) :
    (eqConstToggle inp anc w c tgt hi ha hd ht_inp ht_anc).length ≤ 4 * w + 3 := by
  unfold eqConstToggle
  simp only [List.length_append, List.length_reverse, List.length_singleton,
    andLadderFwd_length]
  have hm := maskXGates_length_le inp w hi (fun r => !(c.testBit r.val))
  omega

lemma eqConstToggle_correct {Q : ℕ} (inp anc w c : ℕ) (tgt : Fin Q)
    (hi : inp + w ≤ Q) (ha : anc + w + 1 ≤ Q)
    (hd : inp + w ≤ anc ∨ anc + w + 1 ≤ inp)
    (ht_inp : tgt.val < inp ∨ inp + w ≤ tgt.val)
    (ht_anc : tgt.val < anc ∨ anc + w + 1 ≤ tgt.val)
    (hc : c < 2 ^ w) (s : Fin Q → Bool)
    (hclean : ∀ k : Fin (w + 1), s ⟨anc + k.val, by omega⟩ = false) :
    evalClassicalList (eqConstToggle inp anc w c tgt hi ha hd ht_inp ht_anc) s =
      Function.update s tgt (xor (s tgt) (decide (readReg inp w hi s = c))) := by
  unfold eqConstToggle
  let mask : Fin w → Bool := fun r => !(c.testBit r.val)
  let L := maskXGates inp w hi mask ++ andLadderFwd inp anc w hi ha hd
  let M : List (RealGate Q) :=
    [RealGate.gateCNOT ⟨anc + w, by omega⟩ tgt (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
  have hnt : ∀ g ∈ L, ∀ i ∈ ({tgt} : Set (Fin Q)), ¬ g.touches i := by
    intro g hg i hi_mem ht
    rw [Set.mem_singleton_iff] at hi_mem; subst i
    rcases List.mem_append.mp hg with h | h
    · have := maskXGates_touches inp w hi mask g h tgt ht; omega
    · rcases andLadderFwd_touches inp anc w hi ha hd g h tgt ht with h1 | h1 <;> omega
  have hMt : ∀ g ∈ M, g.targetQubit ∈ ({tgt} : Set (Fin Q)) := by
    intro g hg; simp [M] at hg; subst hg; simp [RealGate.targetQubit]
  have hmain := evalClassicalList_compute_act_uncompute ({tgt} : Set (Fin Q)) L M hnt hMt s
  funext i
  by_cases hit : i = tgt
  · subst i
    rw [Function.update_self, hmain.2 tgt (Set.mem_singleton tgt)]
    simp only [M, evalClassicalList, RealGate.classicalAct, Function.update_self]
    have hs1_tgt : evalClassicalList L s tgt = s tgt :=
      evalClassicalList_outside_targets L s fun g hg heq => hnt g hg tgt rfl (heq ▸ g.touches_target)
    rw [hs1_tgt]
    congr 1
    dsimp only [L]
    rw [evalClassicalList_append]
    set sM := evalClassicalList (maskXGates inp w hi mask) s
    have hsM_clean : ∀ k : Fin (w + 1), sM ⟨anc + k.val, by omega⟩ = false := by
      intro k
      dsimp only [sM]; rw [evalClassicalList_maskXGates]
      have hnot : ¬ (inp ≤ (⟨anc + k.val, by omega⟩ : Fin Q).val ∧
          (⟨anc + k.val, by omega⟩ : Fin Q).val < inp + w) := by dsimp; omega
      rw [dite_eq_right hnot]; exact hclean k
    rw [evalClassicalList_andLadderFwd inp anc w hi ha hd sM hsM_clean]
    have hiff : (∀ r : Fin w, sM ⟨inp + r.val, by omega⟩ = true) ↔ readReg inp w hi s = c := by
      rw [readReg_eq_iff_bits inp w hi s hc]
      refine forall_congr' fun r => ?_
      dsimp only [sM]; rw [evalClassicalList_maskXGates]
      have hin : inp ≤ (⟨inp + r.val, by omega⟩ : Fin Q).val ∧
          (⟨inp + r.val, by omega⟩ : Fin Q).val < inp + w := by dsimp; omega
      rw [dite_eq_left hin]
      have hidx : (⟨(⟨inp + r.val, by omega⟩ : Fin Q).val - inp, by omega⟩ : Fin w) = r :=
        Fin.ext (by dsimp; omega)
      rw [hidx]
      dsimp only [mask]
      cases s ⟨inp + r.val, by omega⟩ <;> cases c.testBit r.val <;> decide
    exact decide_eq_decide.mpr hiff
  · rw [Function.update_of_ne hit]
    exact hmain.1 i (by simpa using hit)

/-- Forward MSB-accumulating `< c` comparator: `anc + k` holds `decide (readReg inp k < c % 2^k)`
    (`anc + 0` stays `false`, `≤ 4 * w` classical gates). -/
def ltConstFwd {Q : ℕ} (inp anc : ℕ) (c : ℕ) :
    (w : ℕ) → (inp + w ≤ Q) → (anc + w + 1 ≤ Q) → (inp + w ≤ anc ∨ anc + w + 1 ≤ inp) →
    List (RealGate Q)
  | 0, _, _, _ => []
  | w + 1, hi, ha, hd =>
      let prev := ltConstFwd inp anc c w (by omega) (by omega) (by omega)
      let xq : Fin Q := ⟨inp + w, by omega⟩
      let a0 : Fin Q := ⟨anc + w, by omega⟩
      let a1 : Fin Q := ⟨anc + w + 1, by omega⟩
      have hx1 : xq ≠ a1 := by intro h; have := congrArg Fin.val h; dsimp [xq, a1] at this; omega
      have ha01 : a0 ≠ a1 := by intro h; have := congrArg Fin.val h; dsimp [a0, a1] at this; omega
      let step : List (RealGate Q) :=
        if c.testBit w then
          [RealGate.gateX a0, RealGate.gateToffoli xq a0 a1 hx1 ha01,
           RealGate.gateX a0, RealGate.gateX a1]
        else
          [RealGate.gateX xq, RealGate.gateToffoli xq a0 a1 hx1 ha01, RealGate.gateX xq]
      prev ++ step

lemma ltConstFwd_classical {Q : ℕ} (inp anc c : ℕ) :
    ∀ (w : ℕ) (hi : inp + w ≤ Q) (ha : anc + w + 1 ≤ Q) (hd : inp + w ≤ anc ∨ anc + w + 1 ≤ inp),
      ∀ g ∈ ltConstFwd inp anc c w hi ha hd, g.isClassical
  | 0, _, _, _, g, hg => by simp [ltConstFwd] at hg
  | w + 1, hi, ha, hd, g, hg => by
      simp only [ltConstFwd, List.mem_append] at hg
      rcases hg with hg | hg
      · exact ltConstFwd_classical inp anc c w (by omega) (by omega) (by omega) g hg
      · split_ifs at hg <;> simp at hg <;>
          rcases hg with rfl | rfl | rfl | rfl <;> trivial

lemma ltConstFwd_length_le {Q : ℕ} (inp anc c : ℕ) :
    ∀ (w : ℕ) (hi : inp + w ≤ Q) (ha : anc + w + 1 ≤ Q) (hd : inp + w ≤ anc ∨ anc + w + 1 ≤ inp),
      (ltConstFwd inp anc c w hi ha hd).length ≤ 4 * w
  | 0, _, _, _ => by simp [ltConstFwd]
  | w + 1, hi, ha, hd => by
      have ih := ltConstFwd_length_le (Q := Q) inp anc c w (by omega) (by omega) (by omega)
      simp only [ltConstFwd, List.length_append]
      split_ifs <;> simp <;> omega

lemma ltConstFwd_touches {Q : ℕ} (inp anc c : ℕ) :
    ∀ (w : ℕ) (hi : inp + w ≤ Q) (ha : anc + w + 1 ≤ Q) (hd : inp + w ≤ anc ∨ anc + w + 1 ≤ inp)
      (g : RealGate Q), g ∈ ltConstFwd inp anc c w hi ha hd →
      ∀ i : Fin Q, g.touches i → (inp ≤ i.val ∧ i.val < inp + w) ∨ (anc ≤ i.val ∧ i.val < anc + w + 1)
  | 0, _, _, _, _, hg, _, _ => by simp [ltConstFwd] at hg
  | w + 1, hi, ha, hd, g, hg, i, hti => by
      simp only [ltConstFwd, List.mem_append] at hg
      rcases hg with hg | hg
      · rcases ltConstFwd_touches inp anc c w (by omega) (by omega) (by omega) g hg i hti with h | h
        · left; omega
        · right; omega
      · split_ifs at hg <;> simp at hg <;>
          rcases hg with rfl | rfl | rfl | rfl <;>
          simp only [RealGate.touches] at hti <;>
          (try rcases hti with rfl | rfl | rfl) <;>
          first | (left; dsimp; omega) | (right; dsimp; omega)

lemma ltConstFwd_correct {Q : ℕ} (inp anc c : ℕ) :
    ∀ (w : ℕ) (hi : inp + w ≤ Q) (ha : anc + w + 1 ≤ Q) (hd : inp + w ≤ anc ∨ anc + w + 1 ≤ inp)
      (s : Fin Q → Bool),
      (∀ k : Fin (w + 1), s ⟨anc + k.val, by omega⟩ = false) →
      (∀ i : Fin Q, (i.val < anc ∨ anc + w + 1 ≤ i.val) →
        evalClassicalList (ltConstFwd inp anc c w hi ha hd) s i = s i) ∧
      evalClassicalList (ltConstFwd inp anc c w hi ha hd) s ⟨anc + w, by omega⟩ =
        decide (readReg inp w hi s < c % 2 ^ w)
  | 0, hi, ha, _, s, hclean => by
      refine ⟨fun _ _ => rfl, ?_⟩
      have h0 : s ⟨anc, by omega⟩ = false := by simpa using hclean ⟨0, by omega⟩
      simp [ltConstFwd, evalClassicalList, h0, readReg_zero, Nat.mod_one]
  | w + 1, hi, ha, hd, s, hclean => by
      have ih := ltConstFwd_correct inp anc c w (by omega) (by omega) (by omega) s
        fun k => hclean ⟨k.val, by omega⟩
      set s₁ := evalClassicalList (ltConstFwd inp anc c w (by omega) (by omega) (by omega)) s
      have hs1_xq : s₁ ⟨inp + w, by omega⟩ = s ⟨inp + w, by omega⟩ :=
        ih.1 ⟨inp + w, by omega⟩ (by dsimp; omega)
      have hs1_a1 : s₁ ⟨anc + w + 1, by omega⟩ = false := by
        have h1 := ih.1 ⟨anc + w + 1, by omega⟩ (by dsimp; omega)
        have h2 : s ⟨anc + w + 1, by omega⟩ = false := by simpa [Nat.add_assoc] using hclean ⟨w + 1, by omega⟩
        exact h1.trans h2
      have hne_xa0 : (⟨inp + w, by omega⟩ : Fin Q) ≠ ⟨anc + w, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      have hne_xa1 : (⟨inp + w, by omega⟩ : Fin Q) ≠ ⟨anc + w + 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      have hne_a0a1 : (⟨anc + w, by omega⟩ : Fin Q) ≠ ⟨anc + w + 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      constructor
      · intro i hout
        simp only [ltConstFwd, evalClassicalList_append]
        have hi_a0 : i ≠ ⟨anc + w, by omega⟩ := by intro h; subst h; dsimp at hout; omega
        have hi_a1 : i ≠ ⟨anc + w + 1, by omega⟩ := by intro h; subst h; dsimp at hout; omega
        by_cases hcb : c.testBit w
        · simp only [hcb, ↓reduceIte, evalClassicalList, RealGate.classicalAct,
            Function.update_of_ne hi_a0, Function.update_of_ne hi_a1]
          exact ih.1 i (by omega)
        · simp only [hcb, Bool.false_eq_true, ↓reduceIte, evalClassicalList, RealGate.classicalAct]
          by_cases hi_x : i = ⟨inp + w, by omega⟩
          · subst hi_x
            simp only [Function.update_self, Function.update_of_ne hne_xa1, Bool.not_not]
            exact ih.1 _ (by dsimp; omega)
          · simp only [Function.update_of_ne hi_x, Function.update_of_ne hi_a1]
            exact ih.1 i (by omega)
      · simp only [ltConstFwd, evalClassicalList_append]
        have hlt_prev := readReg_lt inp w (by omega) s
        have hc_prev : c % 2 ^ w < 2 ^ w := Nat.mod_lt c (by positivity)
        have hstep_val :
            (if c.testBit w then !(s ⟨inp + w, by omega⟩ && !decide (readReg inp w (by omega) s < c % 2 ^ w))
             else (!s ⟨inp + w, by omega⟩) && decide (readReg inp w (by omega) s < c % 2 ^ w)) =
            decide (readReg inp (w + 1) hi s < c % 2 ^ (w + 1)) := by
          rw [readReg_succ, nat_mod_two_pow_succ]
          cases hcb : c.testBit w <;> cases hx : s ⟨inp + w, by omega⟩ <;>
            by_cases hlt : readReg inp w (by omega) s < c % 2 ^ w <;>
            simp [hlt] <;> omega
        rw [← hstep_val]
        change evalClassicalList _ s₁ ⟨anc + w + 1, by omega⟩ = _
        have hs1_a0 : s₁ ⟨anc + w, by omega⟩ = decide (readReg inp w (by omega) s < c % 2 ^ w) := ih.2
        by_cases hcb : c.testBit w
        · simp only [hcb, ↓reduceIte, evalClassicalList, RealGate.classicalAct,
            Function.update_self, Function.update_of_ne hne_a0a1.symm,
            Function.update_of_ne hne_xa0,
            hs1_a1, Bool.false_xor, hs1_xq, hs1_a0]
        · simp only [hcb, Bool.false_eq_true, ↓reduceIte, evalClassicalList, RealGate.classicalAct,
            Function.update_self, Function.update_of_ne hne_xa1.symm,
            Function.update_of_ne hne_xa0.symm, hs1_a1, Bool.false_xor, hs1_xq, hs1_a0]

/-- Clean `ltConstToggle`: toggles `tgt` iff `readReg inp w hi s < c` (`c ≤ 2^w`), using `w + 1`
    clean ancillas at `[anc, anc + w + 1)` and restoring ALL other qubits (`≤ 8 w + 1` gates). -/
def ltConstToggle {Q : ℕ} (inp anc w c : ℕ) (tgt : Fin Q)
    (hi : inp + w ≤ Q) (ha : anc + w + 1 ≤ Q)
    (hd : inp + w ≤ anc ∨ anc + w + 1 ≤ inp)
    (_ht_inp : tgt.val < inp ∨ inp + w ≤ tgt.val)
    (ht_anc : tgt.val < anc ∨ anc + w + 1 ≤ tgt.val) : List (RealGate Q) :=
  if c = 2 ^ w then [RealGate.gateX tgt]
  else
    let L := ltConstFwd inp anc c w hi ha hd
    L ++ [RealGate.gateCNOT ⟨anc + w, by omega⟩ tgt (by intro h; have := congrArg Fin.val h; dsimp at this; omega)] ++ L.reverse

lemma ltConstToggle_classical {Q : ℕ} (inp anc w c : ℕ) (tgt : Fin Q)
    (hi : inp + w ≤ Q) (ha : anc + w + 1 ≤ Q)
    (hd : inp + w ≤ anc ∨ anc + w + 1 ≤ inp)
    (ht_inp : tgt.val < inp ∨ inp + w ≤ tgt.val)
    (ht_anc : tgt.val < anc ∨ anc + w + 1 ≤ tgt.val) :
    ∀ g ∈ ltConstToggle inp anc w c tgt hi ha hd ht_inp ht_anc, g.isClassical := by
  intro g hg; unfold ltConstToggle at hg
  split_ifs at hg
  · simp at hg; subst hg; trivial
  · simp only [List.mem_append, List.mem_singleton] at hg
    rcases hg with (h | rfl) | h
    · exact ltConstFwd_classical inp anc c w hi ha hd g h
    · trivial
    · exact ltConstFwd_classical inp anc c w hi ha hd g (List.mem_reverse.mp h)

lemma ltConstToggle_length_le {Q : ℕ} (inp anc w c : ℕ) (tgt : Fin Q)
    (hi : inp + w ≤ Q) (ha : anc + w + 1 ≤ Q)
    (hd : inp + w ≤ anc ∨ anc + w + 1 ≤ inp)
    (ht_inp : tgt.val < inp ∨ inp + w ≤ tgt.val)
    (ht_anc : tgt.val < anc ∨ anc + w + 1 ≤ tgt.val) :
    (ltConstToggle inp anc w c tgt hi ha hd ht_inp ht_anc).length ≤ 8 * w + 1 := by
  unfold ltConstToggle
  split_ifs
  · simp
  · simp only [List.length_append, List.length_reverse, List.length_singleton]
    have h := ltConstFwd_length_le inp anc c w hi ha hd
    omega

lemma ltConstToggle_touches {Q : ℕ} (inp anc w c : ℕ) (tgt : Fin Q)
    (hi : inp + w ≤ Q) (ha : anc + w + 1 ≤ Q)
    (hd : inp + w ≤ anc ∨ anc + w + 1 ≤ inp)
    (ht_inp : tgt.val < inp ∨ inp + w ≤ tgt.val)
    (ht_anc : tgt.val < anc ∨ anc + w + 1 ≤ tgt.val)
    (g : RealGate Q) (hg : g ∈ ltConstToggle inp anc w c tgt hi ha hd ht_inp ht_anc)
    (i : Fin Q) (hti : g.touches i) :
    (inp ≤ i.val ∧ i.val < inp + w) ∨ (anc ≤ i.val ∧ i.val < anc + w + 1) ∨ i = tgt := by
  unfold ltConstToggle at hg
  split_ifs at hg
  · simp at hg; subst hg; simp [RealGate.touches] at hti; exact Or.inr (Or.inr hti)
  · simp only [List.mem_append, List.mem_singleton] at hg
    rcases hg with (h | rfl) | h
    · rcases ltConstFwd_touches inp anc c w hi ha hd g h i hti with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
    · simp only [RealGate.touches] at hti
      rcases hti with rfl | rfl
      · right; left; dsimp; omega
      · right; right; rfl
    · rcases ltConstFwd_touches inp anc c w hi ha hd g (List.mem_reverse.mp h) i hti with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)

lemma ltConstToggle_correct {Q : ℕ} (inp anc w c : ℕ) (tgt : Fin Q)
    (hi : inp + w ≤ Q) (ha : anc + w + 1 ≤ Q)
    (hd : inp + w ≤ anc ∨ anc + w + 1 ≤ inp)
    (ht_inp : tgt.val < inp ∨ inp + w ≤ tgt.val)
    (ht_anc : tgt.val < anc ∨ anc + w + 1 ≤ tgt.val)
    (hc : c ≤ 2 ^ w) (s : Fin Q → Bool)
    (hclean : ∀ k : Fin (w + 1), s ⟨anc + k.val, by omega⟩ = false) :
    evalClassicalList (ltConstToggle inp anc w c tgt hi ha hd ht_inp ht_anc) s =
      Function.update s tgt (xor (s tgt) (decide (readReg inp w hi s < c))) := by
  unfold ltConstToggle
  by_cases hceq : c = 2 ^ w
  · rw [ite_eq_left hceq]
    have hlt : readReg inp w hi s < c := hceq ▸ readReg_lt inp w hi s
    simp [evalClassicalList, RealGate.classicalAct, decide_eq_true hlt]
  · rw [ite_eq_right hceq]
    have hclt : c < 2 ^ w := lt_of_le_of_ne hc hceq
    let L := ltConstFwd inp anc c w hi ha hd
    let M : List (RealGate Q) :=
      [RealGate.gateCNOT ⟨anc + w, by omega⟩ tgt (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
    have hnt : ∀ g ∈ L, ∀ i ∈ ({tgt} : Set (Fin Q)), ¬ g.touches i := by
      intro g hg i him ht
      rw [Set.mem_singleton_iff] at him; subst i
      rcases ltConstFwd_touches inp anc c w hi ha hd g hg tgt ht with h1 | h1 <;> omega
    have hMt : ∀ g ∈ M, g.targetQubit ∈ ({tgt} : Set (Fin Q)) := by
      intro g hg; simp [M] at hg; subst hg; simp [RealGate.targetQubit]
    have hmain := evalClassicalList_compute_act_uncompute ({tgt} : Set (Fin Q)) L M hnt hMt s
    have hcorr := ltConstFwd_correct inp anc c w hi ha hd s hclean
    funext i
    by_cases hit : i = tgt
    · subst i
      rw [Function.update_self, hmain.2 tgt (Set.mem_singleton tgt)]
      dsimp only [M, L]
      simp only [evalClassicalList, RealGate.classicalAct, Function.update_self,
        hcorr.1 tgt ht_anc, hcorr.2, Nat.mod_eq_of_lt hclt]
    · rw [Function.update_of_ne hit]
      exact hmain.1 i (by simpa using hit)

/-- Forward ripple-carry chain computing `car + k := (readReg inp k + b % 2^k) / 2^k`
    (`car + 0` stays `false`, `≤ 6 * w` gates). -/
def carryConstFwd {Q : ℕ} (inp car b : ℕ) :
    (w : ℕ) → (inp + w ≤ Q) → (car + w + 1 ≤ Q) → (inp + w ≤ car ∨ car + w + 1 ≤ inp) →
    List (RealGate Q)
  | 0, _, _, _ => []
  | w + 1, hi, hc, hd =>
      let prev := carryConstFwd inp car b w (by omega) (by omega) (by omega)
      let xq : Fin Q := ⟨inp + w, by omega⟩
      let c0 : Fin Q := ⟨car + w, by omega⟩
      let c1 : Fin Q := ⟨car + w + 1, by omega⟩
      have hx1 : xq ≠ c1 := by intro h; have := congrArg Fin.val h; dsimp [xq, c1] at this; omega
      have hc01 : c0 ≠ c1 := by intro h; have := congrArg Fin.val h; dsimp [c0, c1] at this; omega
      let step : List (RealGate Q) :=
        if b.testBit w then
          [RealGate.gateX xq, RealGate.gateX c0, RealGate.gateToffoli xq c0 c1 hx1 hc01,
           RealGate.gateX xq, RealGate.gateX c0, RealGate.gateX c1]
        else
          [RealGate.gateToffoli xq c0 c1 hx1 hc01]
      prev ++ step

lemma carryConstFwd_classical {Q : ℕ} (inp car b : ℕ) :
    ∀ (w : ℕ) (hi : inp + w ≤ Q) (hc : car + w + 1 ≤ Q) (hd : inp + w ≤ car ∨ car + w + 1 ≤ inp),
      ∀ g ∈ carryConstFwd inp car b w hi hc hd, g.isClassical
  | 0, _, _, _, _, hg => by simp [carryConstFwd] at hg
  | w + 1, hi, hc, hd, g, hg => by
      simp only [carryConstFwd, List.mem_append] at hg
      rcases hg with hg | hg
      · exact carryConstFwd_classical inp car b w (by omega) (by omega) (by omega) g hg
      · split_ifs at hg <;> simp at hg <;>
          rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> trivial

lemma carryConstFwd_length_le {Q : ℕ} (inp car b : ℕ) :
    ∀ (w : ℕ) (hi : inp + w ≤ Q) (hc : car + w + 1 ≤ Q) (hd : inp + w ≤ car ∨ car + w + 1 ≤ inp),
      (carryConstFwd inp car b w hi hc hd).length ≤ 6 * w
  | 0, _, _, _ => by simp [carryConstFwd]
  | w + 1, hi, hc, hd => by
      have ih := carryConstFwd_length_le (Q := Q) inp car b w (by omega) (by omega) (by omega)
      simp only [carryConstFwd, List.length_append]
      split_ifs <;> simp <;> omega

lemma carryConstFwd_touches {Q : ℕ} (inp car b : ℕ) :
    ∀ (w : ℕ) (hi : inp + w ≤ Q) (hc : car + w + 1 ≤ Q) (hd : inp + w ≤ car ∨ car + w + 1 ≤ inp)
      (g : RealGate Q), g ∈ carryConstFwd inp car b w hi hc hd →
      ∀ i : Fin Q, g.touches i → (inp ≤ i.val ∧ i.val < inp + w) ∨ (car ≤ i.val ∧ i.val < car + w + 1)
  | 0, _, _, _, _, hg, _, _ => by simp [carryConstFwd] at hg
  | w + 1, hi, hc, hd, g, hg, i, hti => by
      simp only [carryConstFwd, List.mem_append] at hg
      rcases hg with hg | hg
      · rcases carryConstFwd_touches inp car b w (by omega) (by omega) (by omega) g hg i hti with h | h
        · left; omega
        · right; omega
      · split_ifs at hg <;> simp at hg <;>
          rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [RealGate.touches] at hti <;>
          (try rcases hti with rfl | rfl | rfl) <;>
          first | (left; dsimp; omega) | (right; dsimp; omega)

lemma carryConstFwd_correct {Q : ℕ} (inp car b : ℕ) :
    ∀ (w : ℕ) (hi : inp + w ≤ Q) (hc : car + w + 1 ≤ Q) (hd : inp + w ≤ car ∨ car + w + 1 ≤ inp)
      (s : Fin Q → Bool),
      (∀ k : Fin (w + 1), s ⟨car + k.val, by omega⟩ = false) →
      (∀ i : Fin Q, (i.val < car ∨ car + w + 1 ≤ i.val) →
        evalClassicalList (carryConstFwd inp car b w hi hc hd) s i = s i) ∧
      (∀ k : Fin (w + 1),
        evalClassicalList (carryConstFwd inp car b w hi hc hd) s ⟨car + k.val, by omega⟩ =
          decide (2 ^ k.val ≤ readReg inp k.val (by omega) s + b % 2 ^ k.val))
  | 0, _, _, _, s, hclean => by
      refine ⟨fun _ _ => rfl, fun k => ?_⟩
      have hk0 : k = ⟨0, by omega⟩ := Fin.ext (by omega)
      subst hk0
      simpa [carryConstFwd, evalClassicalList, readReg_zero, Nat.mod_one] using hclean ⟨0, by omega⟩
  | w + 1, hi, hc, hd, s, hclean => by
      have ih := carryConstFwd_correct inp car b w (by omega) (by omega) (by omega) s
        fun k => hclean ⟨k.val, by omega⟩
      set s₁ := evalClassicalList (carryConstFwd inp car b w (by omega) (by omega) (by omega)) s
      have hs1_xq : s₁ ⟨inp + w, by omega⟩ = s ⟨inp + w, by omega⟩ :=
        ih.1 ⟨inp + w, by omega⟩ (by dsimp; omega)
      have hs1_c1 : s₁ ⟨car + w + 1, by omega⟩ = false := by
        have h1 := ih.1 ⟨car + w + 1, by omega⟩ (by dsimp; omega)
        have h2 : s ⟨car + w + 1, by omega⟩ = false := by simpa [Nat.add_assoc] using hclean ⟨w + 1, by omega⟩
        exact h1.trans h2
      have hne_xc0 : (⟨inp + w, by omega⟩ : Fin Q) ≠ ⟨car + w, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      have hne_xc1 : (⟨inp + w, by omega⟩ : Fin Q) ≠ ⟨car + w + 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      have hne_c0c1 : (⟨car + w, by omega⟩ : Fin Q) ≠ ⟨car + w + 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      have hstep_pres : ∀ i : Fin Q, i ≠ ⟨car + w + 1, by omega⟩ →
          evalClassicalList (carryConstFwd inp car b (w + 1) hi hc hd) s i = s₁ i := by
        intro i hi1
        simp only [carryConstFwd, evalClassicalList_append]
        change evalClassicalList _ s₁ i = s₁ i
        by_cases hbb : b.testBit w
        · simp only [hbb, ↓reduceIte, evalClassicalList, RealGate.classicalAct]
          by_cases hix : i = ⟨inp + w, by omega⟩
          · subst hix
            simp only [Function.update_self, Function.update_of_ne hne_xc0,
              Function.update_of_ne hne_xc1, Bool.not_not]
          · by_cases hic0 : i = ⟨car + w, by omega⟩
            · subst hic0
              simp only [Function.update_self, Function.update_of_ne hne_xc0.symm,
                Function.update_of_ne hne_c0c1, Bool.not_not]
            · simp only [Function.update_of_ne hix, Function.update_of_ne hic0,
                Function.update_of_ne hi1]
        · simp only [hbb, Bool.false_eq_true, ↓reduceIte, evalClassicalList, RealGate.classicalAct,
            Function.update_of_ne hi1]
      constructor
      · intro i hout
        rw [hstep_pres i (by intro h; subst h; dsimp at hout; omega)]
        exact ih.1 i (by omega)
      · rintro ⟨kv, hkv⟩
        dsimp only
        by_cases hkw : kv ≤ w
        · rw [hstep_pres ⟨car + kv, by omega⟩ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
          exact ih.2 ⟨kv, by omega⟩
        · have hk_eq : kv = w + 1 := by omega
          subst hk_eq
          have hfin : (⟨car + (w + 1), by omega⟩ : Fin Q) = ⟨car + w + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hfin]
          simp only [carryConstFwd, evalClassicalList_append]
          have hlt_x := readReg_lt inp w (by omega) s
          have hlt_b : b % 2 ^ w < 2 ^ w := Nat.mod_lt b (by positivity)
          have hgoal_eq :
              (if b.testBit w then
                !((!s ⟨inp + w, by omega⟩) && !decide (2 ^ w ≤ readReg inp w (by omega) s + b % 2 ^ w))
               else
                s ⟨inp + w, by omega⟩ && decide (2 ^ w ≤ readReg inp w (by omega) s + b % 2 ^ w)) =
              decide (2 ^ (w + 1) ≤ readReg inp (w + 1) hi s + b % 2 ^ (w + 1)) := by
            rw [readReg_succ, nat_mod_two_pow_succ, pow_succ']
            cases hbb : b.testBit w <;> cases hx : s ⟨inp + w, by omega⟩ <;>
              by_cases hcar : 2 ^ w ≤ readReg inp w (by omega) s + b % 2 ^ w <;>
              simp [hcar] <;> omega
          rw [← hgoal_eq]
          change evalClassicalList _ s₁ ⟨car + w + 1, by omega⟩ = _
          have hc0_eq : s₁ ⟨car + w, by omega⟩ = decide (2 ^ w ≤ readReg inp w (by omega) s + b % 2 ^ w) :=
            ih.2 ⟨w, by omega⟩
          by_cases hbb : b.testBit w
          · simp only [hbb, ↓reduceIte, evalClassicalList, RealGate.classicalAct,
              Function.update_self, Function.update_of_ne hne_c0c1.symm,
              Function.update_of_ne hne_xc0, Function.update_of_ne hne_xc0.symm,
              Function.update_of_ne hne_xc1, Function.update_of_ne hne_xc1.symm,
              hs1_c1, Bool.false_xor, hs1_xq, hc0_eq]
          · simp only [hbb, Bool.false_eq_true, ↓reduceIte, evalClassicalList, RealGate.classicalAct,
              Function.update_self, hs1_c1, Bool.false_xor, hs1_xq, hc0_eq]

/-- XOR low `k` sum bits `inp r ⊕ car r ⊕ b.testBit r` into `out r` (`r < k`, `≤ 3 * k` gates). -/
def sumCopyLow {Q : ℕ} (inp car out b : ℕ) :
    (k : ℕ) → (inp + k ≤ Q) → (car + k ≤ Q) → (out + k ≤ Q) →
    (inp + k ≤ out ∨ out + k ≤ inp) → (car + k ≤ out ∨ out + k ≤ car) →
    List (RealGate Q)
  | 0, _, _, _, _, _ => []
  | k + 1, hi, hc, ho, hio, hco =>
      sumCopyLow inp car out b k (by omega) (by omega) (by omega) (by omega) (by omega) ++
        [RealGate.gateCNOT ⟨inp + k, by omega⟩ ⟨out + k, by omega⟩
          (by intro h; have := congrArg Fin.val h; dsimp at this; omega),
         RealGate.gateCNOT ⟨car + k, by omega⟩ ⟨out + k, by omega⟩
          (by intro h; have := congrArg Fin.val h; dsimp at this; omega)] ++
        if b.testBit k then [RealGate.gateX ⟨out + k, by omega⟩] else []

lemma sumCopyLow_classical {Q : ℕ} (inp car out b : ℕ) :
    ∀ (k : ℕ) (hi : inp + k ≤ Q) (hc : car + k ≤ Q) (ho : out + k ≤ Q)
      (hio : inp + k ≤ out ∨ out + k ≤ inp) (hco : car + k ≤ out ∨ out + k ≤ car),
      ∀ g ∈ sumCopyLow inp car out b k hi hc ho hio hco, g.isClassical
  | 0, _, _, _, _, _, _, hg => by simp [sumCopyLow] at hg
  | k + 1, hi, hc, ho, hio, hco, g, hg => by
      simp only [sumCopyLow, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with (hg | rfl | rfl) | hg
      · exact sumCopyLow_classical inp car out b k (by omega) (by omega) (by omega) (by omega) (by omega) g hg
      · trivial
      · trivial
      · split_ifs at hg <;> simp at hg; subst hg; trivial

lemma sumCopyLow_length_le {Q : ℕ} (inp car out b : ℕ) :
    ∀ (k : ℕ) (hi : inp + k ≤ Q) (hc : car + k ≤ Q) (ho : out + k ≤ Q)
      (hio : inp + k ≤ out ∨ out + k ≤ inp) (hco : car + k ≤ out ∨ out + k ≤ car),
      (sumCopyLow inp car out b k hi hc ho hio hco).length ≤ 3 * k
  | 0, _, _, _, _, _ => by simp [sumCopyLow]
  | k + 1, hi, hc, ho, hio, hco => by
      have ih := sumCopyLow_length_le (Q := Q) inp car out b k (by omega) (by omega) (by omega) (by omega) (by omega)
      simp only [sumCopyLow, List.length_append]
      split_ifs <;> simp <;> omega

lemma sumCopyLow_target_in_out {Q : ℕ} (inp car out b : ℕ) :
    ∀ (k : ℕ) (hi : inp + k ≤ Q) (hc : car + k ≤ Q) (ho : out + k ≤ Q)
      (hio : inp + k ≤ out ∨ out + k ≤ inp) (hco : car + k ≤ out ∨ out + k ≤ car)
      (g : RealGate Q), g ∈ sumCopyLow inp car out b k hi hc ho hio hco →
      out ≤ g.targetQubit.val ∧ g.targetQubit.val < out + k
  | 0, _, _, _, _, _, _, hg => by simp [sumCopyLow] at hg
  | k + 1, hi, hc, ho, hio, hco, g, hg => by
      simp only [sumCopyLow, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with (hg | rfl | rfl) | hg
      · have := sumCopyLow_target_in_out (Q := Q) inp car out b k (by omega) (by omega) (by omega) (by omega) (by omega) g hg
        omega
      · simp [RealGate.targetQubit]
      · simp [RealGate.targetQubit]
      · split_ifs at hg <;> simp at hg; subst hg; simp [RealGate.targetQubit]

lemma sumCopyLow_touches {Q : ℕ} (inp car out b : ℕ) :
    ∀ (k : ℕ) (hi : inp + k ≤ Q) (hc : car + k ≤ Q) (ho : out + k ≤ Q)
      (hio : inp + k ≤ out ∨ out + k ≤ inp) (hco : car + k ≤ out ∨ out + k ≤ car)
      (g : RealGate Q), g ∈ sumCopyLow inp car out b k hi hc ho hio hco →
      ∀ i : Fin Q, g.touches i →
        (inp ≤ i.val ∧ i.val < inp + k) ∨ (car ≤ i.val ∧ i.val < car + k) ∨
        (out ≤ i.val ∧ i.val < out + k)
  | 0, _, _, _, _, _, _, hg, _, _ => by simp [sumCopyLow] at hg
  | k + 1, hi, hc, ho, hio, hco, g, hg, i, hti => by
      simp only [sumCopyLow, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with (hg | rfl | rfl) | hg
      · rcases sumCopyLow_touches (Q := Q) inp car out b k (by omega) (by omega) (by omega) (by omega) (by omega) g hg i hti with h | h | h
        · exact Or.inl (by omega)
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inr (Or.inr (by omega))
      · simp only [RealGate.touches] at hti
        rcases hti with rfl | rfl
        · left; dsimp; omega
        · right; right; dsimp; omega
      · simp only [RealGate.touches] at hti
        rcases hti with rfl | rfl
        · right; left; dsimp; omega
        · right; right; dsimp; omega
      · split_ifs at hg <;> simp at hg; subst hg; simp [RealGate.touches] at hti; subst hti
        right; right; dsimp; omega

lemma evalClassicalList_sumCopyLow {Q : ℕ} (inp car out b : ℕ) :
    ∀ (k : ℕ) (hi : inp + k ≤ Q) (hc : car + k ≤ Q) (ho : out + k ≤ Q)
      (hio : inp + k ≤ out ∨ out + k ≤ inp) (hco : car + k ≤ out ∨ out + k ≤ car)
      (s : Fin Q → Bool) (r : Fin k),
      evalClassicalList (sumCopyLow inp car out b k hi hc ho hio hco) s ⟨out + r.val, by omega⟩ =
        xor (xor (xor (s ⟨out + r.val, by omega⟩) (s ⟨inp + r.val, by omega⟩))
            (s ⟨car + r.val, by omega⟩)) (b.testBit r.val)
  | 0, _, _, _, _, _, _, r => Fin.elim0 r
  | k + 1, hi, hc, ho, hio, hco, s, r => by
      simp only [sumCopyLow, evalClassicalList_append]
      set s₁ := evalClassicalList (sumCopyLow inp car out b k (by omega) (by omega) (by omega) (by omega) (by omega)) s
      have hs1_inp : s₁ ⟨inp + k, by omega⟩ = s ⟨inp + k, by omega⟩ :=
        evalClassicalList_outside_targets
          (sumCopyLow inp car out b k (by omega) (by omega) (by omega) (by omega) (by omega)) s fun g hg heq => by
          have := sumCopyLow_target_in_out (Q := Q) inp car out b k (by omega) (by omega) (by omega) (by omega) (by omega) g hg
          have := congrArg Fin.val heq; dsimp at this; omega
      have hs1_car : s₁ ⟨car + k, by omega⟩ = s ⟨car + k, by omega⟩ :=
        evalClassicalList_outside_targets
          (sumCopyLow inp car out b k (by omega) (by omega) (by omega) (by omega) (by omega)) s fun g hg heq => by
          have := sumCopyLow_target_in_out (Q := Q) inp car out b k (by omega) (by omega) (by omega) (by omega) (by omega) g hg
          have := congrArg Fin.val heq; dsimp at this; omega
      by_cases hr : r.val < k
      · have hne : (⟨out + r.val, by omega⟩ : Fin Q) ≠ ⟨out + k, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        have hstep : ∀ st : Fin Q → Bool,
            evalClassicalList (if b.testBit k then [RealGate.gateX ⟨out + k, by omega⟩] else [])
              (evalClassicalList
                [RealGate.gateCNOT ⟨inp + k, by omega⟩ ⟨out + k, by omega⟩ (by intro h; have := congrArg Fin.val h; dsimp at this; omega),
                 RealGate.gateCNOT ⟨car + k, by omega⟩ ⟨out + k, by omega⟩ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)] st)
              ⟨out + r.val, by omega⟩ = st ⟨out + r.val, by omega⟩ := by
          intro st
          split_ifs <;> simp [evalClassicalList, RealGate.classicalAct, hne]
        rw [hstep]
        exact evalClassicalList_sumCopyLow inp car out b k (by omega) (by omega) (by omega) (by omega) (by omega) s ⟨r.val, hr⟩
      · have hrk : r.val = k := by omega
        have hfin : (⟨out + r.val, by omega⟩ : Fin Q) = ⟨out + k, by omega⟩ := Fin.ext (by dsimp; omega)
        have hs1_out : s₁ ⟨out + k, by omega⟩ = s ⟨out + k, by omega⟩ :=
          evalClassicalList_outside_targets
            (sumCopyLow inp car out b k (by omega) (by omega) (by omega) (by omega) (by omega)) s fun g hg heq => by
            have := sumCopyLow_target_in_out (Q := Q) inp car out b k (by omega) (by omega) (by omega) (by omega) (by omega) g hg
            have := congrArg Fin.val heq; dsimp at this; omega
        have hne_co : (⟨car + k, by omega⟩ : Fin Q) ≠ ⟨out + k, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        rw [hfin]
        have hfin_i : (⟨inp + r.val, by omega⟩ : Fin Q) = ⟨inp + k, by omega⟩ := Fin.ext (by dsimp; omega)
        have hfin_c : (⟨car + r.val, by omega⟩ : Fin Q) = ⟨car + k, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hfin_i, hfin_c, hrk]
        change evalClassicalList _ (evalClassicalList _ s₁) ⟨out + k, by omega⟩ = _
        cases hbb : b.testBit k
        · simp [evalClassicalList, RealGate.classicalAct, hne_co, hs1_out, hs1_inp, hs1_car]
        · simp [evalClassicalList, RealGate.classicalAct, hne_co, hs1_out, hs1_inp, hs1_car]

/-- Clean `(w + 1)`-bit constant adder: XORs the exact `(w + 1)`-bit sum `readReg inp w + b`
    (`b < 2^w`) into `out .. out + w`, using `w + 1` clean carry ancillas at `car .. car + w`
    and restoring ALL non-`out` qubits identically (`≤ 15 w + 1` classical gates). -/
def addConstOut {Q : ℕ} (inp car out w b : ℕ)
    (hi : inp + w ≤ Q) (hc : car + w + 1 ≤ Q) (ho : out + w + 1 ≤ Q)
    (hic : inp + w ≤ car ∨ car + w + 1 ≤ inp)
    (hio : inp + w ≤ out ∨ out + w + 1 ≤ inp)
    (hco : car + w + 1 ≤ out ∨ out + w + 1 ≤ car) : List (RealGate Q) :=
  let L := carryConstFwd inp car b w hi hc hic
  let M := sumCopyLow inp car out b w hi (by omega) (by omega) (by omega) (by omega) ++
    [RealGate.gateCNOT ⟨car + w, by omega⟩ ⟨out + w, by omega⟩
      (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
  L ++ M ++ L.reverse

lemma addConstOut_classical {Q : ℕ} (inp car out w b : ℕ)
    (hi : inp + w ≤ Q) (hc : car + w + 1 ≤ Q) (ho : out + w + 1 ≤ Q)
    (hic : inp + w ≤ car ∨ car + w + 1 ≤ inp)
    (hio : inp + w ≤ out ∨ out + w + 1 ≤ inp)
    (hco : car + w + 1 ≤ out ∨ out + w + 1 ≤ car) :
    ∀ g ∈ addConstOut inp car out w b hi hc ho hic hio hco, g.isClassical := by
  intro g hg; unfold addConstOut at hg
  simp only [List.mem_append, List.mem_singleton] at hg
  rcases hg with (h | h | rfl) | h
  · exact carryConstFwd_classical inp car b w hi hc hic g h
  · exact sumCopyLow_classical inp car out b w hi (by omega) (by omega) (by omega) (by omega) g h
  · trivial
  · exact carryConstFwd_classical inp car b w hi hc hic g (List.mem_reverse.mp h)

lemma addConstOut_length_le {Q : ℕ} (inp car out w b : ℕ)
    (hi : inp + w ≤ Q) (hc : car + w + 1 ≤ Q) (ho : out + w + 1 ≤ Q)
    (hic : inp + w ≤ car ∨ car + w + 1 ≤ inp)
    (hio : inp + w ≤ out ∨ out + w + 1 ≤ inp)
    (hco : car + w + 1 ≤ out ∨ out + w + 1 ≤ car) :
    (addConstOut inp car out w b hi hc ho hic hio hco).length ≤ 15 * w + 1 := by
  unfold addConstOut
  simp only [List.length_append, List.length_reverse, List.length_singleton]
  have h1 := carryConstFwd_length_le inp car b w hi hc hic
  have h2 := sumCopyLow_length_le inp car out b w hi (by omega) (by omega) (by omega) (by omega)
  omega

lemma addConstOut_touches {Q : ℕ} (inp car out w b : ℕ)
    (hi : inp + w ≤ Q) (hc : car + w + 1 ≤ Q) (ho : out + w + 1 ≤ Q)
    (hic : inp + w ≤ car ∨ car + w + 1 ≤ inp)
    (hio : inp + w ≤ out ∨ out + w + 1 ≤ inp)
    (hco : car + w + 1 ≤ out ∨ out + w + 1 ≤ car)
    (g : RealGate Q) (hg : g ∈ addConstOut inp car out w b hi hc ho hic hio hco)
    (i : Fin Q) (hti : g.touches i) :
    (inp ≤ i.val ∧ i.val < inp + w) ∨ (car ≤ i.val ∧ i.val < car + w + 1) ∨
    (out ≤ i.val ∧ i.val < out + w + 1) := by
  unfold addConstOut at hg
  simp only [List.mem_append, List.mem_singleton] at hg
  rcases hg with (h | h | rfl) | h
  · rcases carryConstFwd_touches inp car b w hi hc hic g h i hti with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
  · rcases sumCopyLow_touches inp car out b w hi (by omega) (by omega) (by omega) (by omega) g h i hti with h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (by omega))
  · simp only [RealGate.touches] at hti
    rcases hti with rfl | rfl
    · right; left; dsimp; omega
    · right; right; dsimp; omega
  · rcases carryConstFwd_touches inp car b w hi hc hic g (List.mem_reverse.mp h) i hti with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)

lemma addConstOut_correct {Q : ℕ} (inp car out w b : ℕ)
    (hi : inp + w ≤ Q) (hc : car + w + 1 ≤ Q) (ho : out + w + 1 ≤ Q)
    (hic : inp + w ≤ car ∨ car + w + 1 ≤ inp)
    (hio : inp + w ≤ out ∨ out + w + 1 ≤ inp)
    (hco : car + w + 1 ≤ out ∨ out + w + 1 ≤ car)
    (hb : b < 2 ^ w) (s : Fin Q → Bool)
    (hcar_clean : ∀ k : Fin (w + 1), s ⟨car + k.val, by omega⟩ = false)
    (hout_clean : ∀ k : Fin (w + 1), s ⟨out + k.val, by omega⟩ = false) :
    (∀ i : Fin Q, (i.val < out ∨ out + w + 1 ≤ i.val) →
      evalClassicalList (addConstOut inp car out w b hi hc ho hic hio hco) s i = s i) ∧
    readReg out (w + 1) ho (evalClassicalList (addConstOut inp car out w b hi hc ho hic hio hco) s) =
      readReg inp w hi s + b := by
  let OutSet : Set (Fin Q) := {i | out ≤ i.val ∧ i.val < out + w + 1}
  let L := carryConstFwd inp car b w hi hc hic
  let M := sumCopyLow inp car out b w hi (by omega) (by omega) (by omega) (by omega) ++
    [RealGate.gateCNOT ⟨car + w, by omega⟩ ⟨out + w, by omega⟩
      (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
  have hnt : ∀ g ∈ L, ∀ i ∈ OutSet, ¬ g.touches i := by
    intro g hg i hi_mem ht
    rcases carryConstFwd_touches inp car b w hi hc hic g hg i ht with h1 | h1 <;>
      dsimp [OutSet] at hi_mem <;> omega
  have hMt : ∀ g ∈ M, g.targetQubit ∈ OutSet := by
    intro g hg
    simp only [M, List.mem_append, List.mem_singleton] at hg
    rcases hg with h | rfl
    · have := sumCopyLow_target_in_out inp car out b w hi (by omega) (by omega) (by omega) (by omega) g h
      dsimp [OutSet]; omega
    · simp [OutSet, RealGate.targetQubit]
  have hmain := evalClassicalList_compute_act_uncompute OutSet L M hnt hMt s
  have hL := carryConstFwd_correct inp car b w hi hc hic s hcar_clean
  constructor
  · intro i hout
    exact hmain.1 i (by simp [OutSet]; omega)
  · -- Verify bit-by-bit equality of `readReg out (w + 1)` with `readReg inp w s + b`!
    set s' := evalClassicalList (addConstOut inp car out w b hi hc ho hic hio hco) s
    set s₁ := evalClassicalList L s
    have hsum_lt : readReg inp w hi s + b < 2 ^ (w + 1) := by
      have h1 := readReg_lt inp w hi s; rw [pow_succ']; omega
    rw [readReg_eq_iff_bits out (w + 1) ho s' hsum_lt]
    intro r
    have hsr : s' ⟨out + r.val, by omega⟩ = evalClassicalList M s₁ ⟨out + r.val, by omega⟩ :=
      hmain.2 ⟨out + r.val, by omega⟩ (by dsimp [OutSet]; omega)
    rw [hsr]
    dsimp only [M]
    rw [evalClassicalList_append]
    by_cases hr : r.val < w
    · have hne : (⟨out + r.val, by omega⟩ : Fin Q) ≠ ⟨out + w, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      simp only [evalClassicalList, RealGate.classicalAct, Function.update_of_ne hne]
      rw [evalClassicalList_sumCopyLow inp car out b w hi (by omega) (by omega) (by omega) (by omega) s₁ ⟨r.val, hr⟩]
      have hs1_out : s₁ ⟨out + r.val, by omega⟩ = false := by
        rw [hL.1 ⟨out + r.val, by omega⟩ (by dsimp; omega)]; exact hout_clean r
      have hs1_inp : s₁ ⟨inp + r.val, by omega⟩ = s ⟨inp + r.val, by omega⟩ :=
        hL.1 ⟨inp + r.val, by omega⟩ (by dsimp; omega)
      have hs1_car : s₁ ⟨car + r.val, by omega⟩ =
          decide (2 ^ r.val ≤ readReg inp r.val (by omega) s + b % 2 ^ r.val) :=
        hL.2 ⟨r.val, by omega⟩
      rw [hs1_out, hs1_inp, hs1_car, Bool.false_xor]
      -- Bit `r` of `(x + b)` is `x_r ⊕ b_r ⊕ carry_r`!
      have hdiv_split : (readReg inp w hi s + b) / 2 ^ r.val =
          (readReg inp w hi s / 2 ^ r.val) + (b / 2 ^ r.val) +
            (readReg inp w hi s % 2 ^ r.val + b % 2 ^ r.val) / 2 ^ r.val := by
        have h2p : 0 < 2 ^ r.val := by positivity
        have hx := Nat.div_add_mod (readReg inp w hi s) (2 ^ r.val)
        have hb' := Nat.div_add_mod b (2 ^ r.val)
        have hrew : readReg inp w hi s + b =
            (readReg inp w hi s % 2 ^ r.val + b % 2 ^ r.val) +
              (readReg inp w hi s / 2 ^ r.val + b / 2 ^ r.val) * 2 ^ r.val := by
          linarith [hx, hb']
        rw [hrew, Nat.add_mul_div_right _ _ h2p]
        ring
      have hmod_x : readReg inp w hi s % 2 ^ r.val = readReg inp r.val (by omega) s := by
        apply Nat.eq_of_testBit_eq; intro k
        rw [Nat.testBit_mod_two_pow]
        by_cases hk : k < r.val
        · rw [decide_eq_true hk, Bool.true_and,
            readReg_testBit inp w hi s ⟨k, by omega⟩,
            readReg_testBit inp r.val (by omega) s ⟨k, hk⟩]
        · rw [decide_eq_false hk, Bool.false_and]
          symm
          exact Nat.testBit_lt_two_pow ((readReg_lt inp r.val (by omega) s).trans_le
            (Nat.pow_le_pow_right (by omega) (by omega)))
      have hxb : (readReg inp w hi s / 2 ^ r.val) % 2 = (s ⟨inp + r.val, by omega⟩).toNat := by
        have htb := readReg_testBit inp w hi s ⟨r.val, hr⟩
        rw [Nat.testBit_eq_decide_div_mod_eq] at htb
        have hlt2 : (readReg inp w hi s / 2 ^ r.val) % 2 < 2 := Nat.mod_lt _ (by omega)
        interval_cases ((readReg inp w hi s / 2 ^ r.val) % 2) <;> simp_all
      have hbb : (b / 2 ^ r.val) % 2 = (b.testBit r.val).toNat := by
        have htb : b.testBit r.val = decide ((b / 2 ^ r.val) % 2 = 1) :=
          Nat.testBit_eq_decide_div_mod_eq
        have hlt2 : (b / 2 ^ r.val) % 2 < 2 := Nat.mod_lt _ (by omega)
        interval_cases ((b / 2 ^ r.val) % 2) <;> simp_all
      have hcb : (readReg inp r.val (by omega) s + b % 2 ^ r.val) / 2 ^ r.val =
          (decide (2 ^ r.val ≤ readReg inp r.val (by omega) s + b % 2 ^ r.val)).toNat := by
        have h1 := readReg_lt inp r.val (by omega) s
        have h2 : b % 2 ^ r.val < 2 ^ r.val := Nat.mod_lt b (by positivity)
        by_cases hge : 2 ^ r.val ≤ readReg inp r.val (by omega) s + b % 2 ^ r.val
        · rw [decide_eq_true hge, Bool.toNat_true]
          have hq1 : 1 ≤ (readReg inp r.val (by omega) s + b % 2 ^ r.val) / 2 ^ r.val :=
            (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
          have hq2 : (readReg inp r.val (by omega) s + b % 2 ^ r.val) / 2 ^ r.val < 2 :=
            (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by omega)
          omega
        · rw [decide_eq_false hge, Bool.toNat_false]
          exact Nat.div_eq_of_lt (by omega)
      conv_rhs => rw [Nat.testBit_eq_decide_div_mod_eq, hdiv_split, hmod_x]
      have hmod2 : ((readReg inp w hi s / 2 ^ r.val) + (b / 2 ^ r.val) +
          (readReg inp r.val (by omega) s + b % 2 ^ r.val) / 2 ^ r.val) % 2 =
          ((s ⟨inp + r.val, by omega⟩).toNat + (b.testBit r.val).toNat +
            (decide (2 ^ r.val ≤ readReg inp r.val (by omega) s + b % 2 ^ r.val)).toNat) % 2 := by
        rw [← hcb, ← hxb, ← hbb]
        omega
      rw [hmod2]
      cases s ⟨inp + r.val, by omega⟩ <;> cases b.testBit r.val <;>
        cases decide (2 ^ r.val ≤ readReg inp r.val (by omega) s + b % 2 ^ r.val) <;> decide
    · have hrw : r.val = w := by omega
      have hfin : (⟨out + r.val, by omega⟩ : Fin Q) = ⟨out + w, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hfin, hrw]
      have hs_low_out : evalClassicalList
          (sumCopyLow inp car out b w hi (by omega) (by omega) (by omega) (by omega)) s₁
          ⟨out + w, by omega⟩ = false := by
        rw [evalClassicalList_outside_targets
          (sumCopyLow inp car out b w hi (by omega) (by omega) (by omega) (by omega)) s₁ fun g hg heq => by
          have := sumCopyLow_target_in_out inp car out b w hi (by omega) (by omega) (by omega) (by omega) g hg
          have := congrArg Fin.val heq; dsimp at this; omega]
        rw [hL.1 ⟨out + w, by omega⟩ (by dsimp; omega)]
        exact hout_clean ⟨w, by omega⟩
      have hs_low_car : evalClassicalList
          (sumCopyLow inp car out b w hi (by omega) (by omega) (by omega) (by omega)) s₁
          ⟨car + w, by omega⟩ = decide (2 ^ w ≤ readReg inp w hi s + b % 2 ^ w) := by
        rw [evalClassicalList_outside_targets
          (sumCopyLow inp car out b w hi (by omega) (by omega) (by omega) (by omega)) s₁ fun g hg heq => by
          have := sumCopyLow_target_in_out inp car out b w hi (by omega) (by omega) (by omega) (by omega) g hg
          have := congrArg Fin.val heq; dsimp at this; omega]
        exact hL.2 ⟨w, by omega⟩
      simp only [evalClassicalList, RealGate.classicalAct, Function.update_self,
        hs_low_out, Bool.false_xor, hs_low_car, Nat.mod_eq_of_lt hb]
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have h1 := readReg_lt inp w hi s
      by_cases hge : 2 ^ w ≤ readReg inp w hi s + b
      · rw [decide_eq_true hge]
        have hq1 : 1 ≤ (readReg inp w hi s + b) / 2 ^ w :=
          (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
        have hq2 : (readReg inp w hi s + b) / 2 ^ w < 2 :=
          (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by omega)
        have hqeq : (readReg inp w hi s + b) / 2 ^ w = 1 := by omega
        rw [hqeq]; decide
      · rw [decide_eq_false hge, Nat.div_eq_of_lt (by omega)]; decide

/-- Swap two disjoint `w`-bit registers `[a, a + w)` and `[b, b + w)` using `3 * w` CNOT gates. -/
def swapRegGates {Q : ℕ} (a b : ℕ) :
    (w : ℕ) → (a + w ≤ Q) → (b + w ≤ Q) → (a + w ≤ b ∨ b + w ≤ a) → List (RealGate Q)
  | 0, _, _, _ => []
  | w + 1, ha, hb, hd =>
      let qa : Fin Q := ⟨a + w, by omega⟩
      let qb : Fin Q := ⟨b + w, by omega⟩
      have hne : qa ≠ qb := by intro h; have := congrArg Fin.val h; dsimp [qa, qb] at this; omega
      swapRegGates a b w (by omega) (by omega) (by omega) ++
        [RealGate.gateCNOT qa qb hne, RealGate.gateCNOT qb qa hne.symm, RealGate.gateCNOT qa qb hne]

lemma swapRegGates_classical {Q : ℕ} (a b : ℕ) :
    ∀ (w : ℕ) (ha : a + w ≤ Q) (hb : b + w ≤ Q) (hd : a + w ≤ b ∨ b + w ≤ a),
      ∀ g ∈ swapRegGates a b w ha hb hd, g.isClassical
  | 0, _, _, _, _, hg => by simp [swapRegGates] at hg
  | w + 1, ha, hb, hd, g, hg => by
      simp only [swapRegGates, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with hg | (rfl | rfl | rfl)
      · exact swapRegGates_classical a b w (by omega) (by omega) (by omega) g hg
      · trivial
      · trivial
      · trivial

lemma swapRegGates_length {Q : ℕ} (a b : ℕ) :
    ∀ (w : ℕ) (ha : a + w ≤ Q) (hb : b + w ≤ Q) (hd : a + w ≤ b ∨ b + w ≤ a),
      (swapRegGates a b w ha hb hd).length = 3 * w
  | 0, _, _, _ => rfl
  | w + 1, ha, hb, hd => by
      simp [swapRegGates, swapRegGates_length (Q := Q) a b w (by omega) (by omega) (by omega)]; omega

lemma evalClassicalList_swapRegGates {Q : ℕ} (a b : ℕ) :
    ∀ (w : ℕ) (ha : a + w ≤ Q) (hb : b + w ≤ Q) (hd : a + w ≤ b ∨ b + w ≤ a)
      (s : Fin Q → Bool) (i : Fin Q),
      evalClassicalList (swapRegGates a b w ha hb hd) s i =
        if h1 : a ≤ i.val ∧ i.val < a + w then s ⟨b + (i.val - a), by omega⟩
        else if h2 : b ≤ i.val ∧ i.val < b + w then s ⟨a + (i.val - b), by omega⟩
        else s i
  | 0, _, _, _, s, i => by
      simp only [swapRegGates, evalClassicalList]
      have h1 : ¬ (a ≤ i.val ∧ i.val < a + 0) := by omega
      have h2 : ¬ (b ≤ i.val ∧ i.val < b + 0) := by omega
      rw [dite_eq_right h1, dite_eq_right h2]
  | w + 1, ha, hb, hd, s, i => by
      simp only [swapRegGates, evalClassicalList_append]
      set s₁ := evalClassicalList (swapRegGates a b w (by omega) (by omega) (by omega)) s
      have ih := evalClassicalList_swapRegGates a b w (by omega) (by omega) (by omega) s
      have hne : (⟨a + w, by omega⟩ : Fin Q) ≠ ⟨b + w, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      have hs1_aw : s₁ ⟨a + w, by omega⟩ = s ⟨a + w, by omega⟩ := by
        dsimp only [s₁]; rw [ih ⟨a + w, by omega⟩]
        rw [dite_eq_right (by dsimp; omega), dite_eq_right (by dsimp; omega)]
      have hs1_bw : s₁ ⟨b + w, by omega⟩ = s ⟨b + w, by omega⟩ := by
        dsimp only [s₁]; rw [ih ⟨b + w, by omega⟩]
        rw [dite_eq_right (by dsimp; omega), dite_eq_right (by dsimp; omega)]
      by_cases hia : i = ⟨a + w, by omega⟩
      · subst hia
        change evalClassicalList _ s₁ ⟨a + w, by omega⟩ = _
        simp only [evalClassicalList, RealGate.classicalAct, Function.update_self,
          Function.update_of_ne hne, Function.update_of_ne hne.symm, hs1_aw, hs1_bw]
        rw [dite_eq_left (show a ≤ a + w ∧ a + w < a + (w + 1) by omega)]
        have hsub : b + (a + w - a) = b + w := by omega
        have hfin : (⟨b + (a + w - a), by omega⟩ : Fin Q) = ⟨b + w, by omega⟩ := Fin.ext hsub
        rw [hfin]
        cases s ⟨a + w, by omega⟩ <;> cases s ⟨b + w, by omega⟩ <;> decide
      · by_cases hib : i = ⟨b + w, by omega⟩
        · subst hib
          change evalClassicalList _ s₁ ⟨b + w, by omega⟩ = _
          simp only [evalClassicalList, RealGate.classicalAct, Function.update_self,
            Function.update_of_ne hne, Function.update_of_ne hne.symm, hs1_aw, hs1_bw]
          rw [dite_eq_right (show ¬ (a ≤ b + w ∧ b + w < a + (w + 1)) by omega),
            dite_eq_left (show b ≤ b + w ∧ b + w < b + (w + 1) by omega)]
          have hsub : a + (b + w - b) = a + w := by omega
          have hfin : (⟨a + (b + w - b), by omega⟩ : Fin Q) = ⟨a + w, by omega⟩ := Fin.ext hsub
          rw [hfin]
          cases s ⟨a + w, by omega⟩ <;> cases s ⟨b + w, by omega⟩ <;> decide
        · change evalClassicalList _ s₁ i = _
          simp only [evalClassicalList, RealGate.classicalAct, Function.update_of_ne hia,
            Function.update_of_ne hib]
          dsimp only [s₁]; rw [ih i]
          have hia' : i.val ≠ a + w := fun h => hia (Fin.ext h)
          have hib' : i.val ≠ b + w := fun h => hib (Fin.ext h)
          split_ifs <;> first | rfl | omega

/-- Controlled copy of `src` (`w` bits) XORed into `dst` (`w` bits) controlled on `ctrl`
    (`w` Toffoli gates). -/
def ctrlXorReg {Q : ℕ} (ctrl : Fin Q) (src dst : ℕ) :
    (w : ℕ) → (src + w ≤ Q) → (dst + w ≤ Q) →
    (ctrl.val < dst ∨ dst + w ≤ ctrl.val) → (src + w ≤ dst ∨ dst + w ≤ src) →
    List (RealGate Q)
  | 0, _, _, _, _ => []
  | w + 1, hs, hd, hc, hsd =>
      ctrlXorReg ctrl src dst w (by omega) (by omega) (by omega) (by omega) ++
        [RealGate.gateToffoli ctrl ⟨src + w, by omega⟩ ⟨dst + w, by omega⟩
          (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
          (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]

lemma ctrlXorReg_classical {Q : ℕ} (ctrl : Fin Q) (src dst : ℕ) :
    ∀ (w : ℕ) (hs : src + w ≤ Q) (hd : dst + w ≤ Q)
      (hc : ctrl.val < dst ∨ dst + w ≤ ctrl.val) (hsd : src + w ≤ dst ∨ dst + w ≤ src),
      ∀ g ∈ ctrlXorReg ctrl src dst w hs hd hc hsd, g.isClassical
  | 0, _, _, _, _, _, hg => by simp [ctrlXorReg] at hg
  | w + 1, hs, hd, hc, hsd, g, hg => by
      simp only [ctrlXorReg, List.mem_append, List.mem_singleton] at hg
      rcases hg with hg | rfl
      · exact ctrlXorReg_classical ctrl src dst w (by omega) (by omega) (by omega) (by omega) g hg
      · trivial

lemma ctrlXorReg_length {Q : ℕ} (ctrl : Fin Q) (src dst : ℕ) :
    ∀ (w : ℕ) (hs : src + w ≤ Q) (hd : dst + w ≤ Q)
      (hc : ctrl.val < dst ∨ dst + w ≤ ctrl.val) (hsd : src + w ≤ dst ∨ dst + w ≤ src),
      (ctrlXorReg ctrl src dst w hs hd hc hsd).length = w
  | 0, _, _, _, _ => rfl
  | w + 1, hs, hd, hc, hsd => by
      simp [ctrlXorReg, ctrlXorReg_length (Q := Q) ctrl src dst w (by omega) (by omega) (by omega) (by omega)]

lemma ctrlXorReg_target_in_dst {Q : ℕ} (ctrl : Fin Q) (src dst : ℕ) :
    ∀ (w : ℕ) (hs : src + w ≤ Q) (hd : dst + w ≤ Q)
      (hc : ctrl.val < dst ∨ dst + w ≤ ctrl.val) (hsd : src + w ≤ dst ∨ dst + w ≤ src)
      (g : RealGate Q), g ∈ ctrlXorReg ctrl src dst w hs hd hc hsd →
      dst ≤ g.targetQubit.val ∧ g.targetQubit.val < dst + w
  | 0, _, _, _, _, _, hg => by simp [ctrlXorReg] at hg
  | w + 1, hs, hd, hc, hsd, g, hg => by
      simp only [ctrlXorReg, List.mem_append, List.mem_singleton] at hg
      rcases hg with hg | rfl
      · have := ctrlXorReg_target_in_dst (Q := Q) ctrl src dst w (by omega) (by omega) (by omega) (by omega) g hg
        omega
      · simp [RealGate.targetQubit]

lemma evalClassicalList_ctrlXorReg {Q : ℕ} (ctrl : Fin Q) (src dst : ℕ) :
    ∀ (w : ℕ) (hs : src + w ≤ Q) (hd : dst + w ≤ Q)
      (hc : ctrl.val < dst ∨ dst + w ≤ ctrl.val) (hsd : src + w ≤ dst ∨ dst + w ≤ src)
      (s : Fin Q → Bool) (i : Fin Q),
      evalClassicalList (ctrlXorReg ctrl src dst w hs hd hc hsd) s i =
        if h : dst ≤ i.val ∧ i.val < dst + w then
          xor (s i) (s ctrl && s ⟨src + (i.val - dst), by omega⟩)
        else s i
  | 0, _, _, _, _, s, i => by
      simp only [ctrlXorReg, evalClassicalList]
      have h : ¬ (dst ≤ i.val ∧ i.val < dst + 0) := by omega
      rw [dite_eq_right h]
  | w + 1, hs, hd, hc, hsd, s, i => by
      simp only [ctrlXorReg, evalClassicalList_append]
      set s₁ := evalClassicalList (ctrlXorReg ctrl src dst w (by omega) (by omega) (by omega) (by omega)) s
      have ih := evalClassicalList_ctrlXorReg ctrl src dst w (by omega) (by omega) (by omega) (by omega) s
      have hs1_ctrl : s₁ ctrl = s ctrl := by
        dsimp only [s₁]; rw [ih ctrl, dite_eq_right (by omega)]
      have hs1_src : s₁ ⟨src + w, by omega⟩ = s ⟨src + w, by omega⟩ := by
        dsimp only [s₁]; rw [ih ⟨src + w, by omega⟩, dite_eq_right (by dsimp; omega)]
      by_cases hiw : i = ⟨dst + w, by omega⟩
      · subst hiw
        have hs1_dst : s₁ ⟨dst + w, by omega⟩ = s ⟨dst + w, by omega⟩ := by
          dsimp only [s₁]; rw [ih ⟨dst + w, by omega⟩, dite_eq_right (by dsimp; omega)]
        change evalClassicalList _ s₁ ⟨dst + w, by omega⟩ = _
        simp only [evalClassicalList, RealGate.classicalAct, Function.update_self,
          hs1_dst, hs1_ctrl, hs1_src]
        rw [dite_eq_left (show dst ≤ dst + w ∧ dst + w < dst + (w + 1) by omega)]
        have hsub : src + (dst + w - dst) = src + w := by omega
        have hfin : (⟨src + (dst + w - dst), by omega⟩ : Fin Q) = ⟨src + w, by omega⟩ := Fin.ext hsub
        rw [hfin]
      · change evalClassicalList _ s₁ i = _
        simp only [evalClassicalList, RealGate.classicalAct, Function.update_of_ne hiw]
        dsimp only [s₁]; rw [ih i]
        have hiw' : i.val ≠ dst + w := fun h => hiw (Fin.ext h)
        by_cases h : dst ≤ i.val ∧ i.val < dst + w
        · rw [dite_eq_left h, dite_eq_left (by omega)]
        · rw [dite_eq_right h, dite_eq_right (by omega)]

/-- Modular shift bijection on `Fin (2^w)`: maps `r ↦ (r + b) % p` for `r < p` and `r ↦ r`
    for every unused encoding `p ≤ r < 2^w`. -/
def modAddFn (p b r : ℕ) : ℕ :=
  if r < p then (r + b) % p else r

lemma modAddFn_lt {w p b r : ℕ} (hp : p ≤ 2 ^ w) (hr : r < 2 ^ w) :
    modAddFn p b r < 2 ^ w := by
  unfold modAddFn
  split_ifs with h
  · exact (Nat.mod_lt _ (by omega)).trans_le hp
  · exact hr

lemma modAddFn_inv {p b r : ℕ} (hb : b < p) :
    modAddFn p ((p - b) % p) (modAddFn p b r) = r := by
  unfold modAddFn
  by_cases hr : r < p
  · have hlt : (r + b) % p < p := Nat.mod_lt _ (by omega)
    rw [ite_eq_left hr, ite_eq_left hlt]
    by_cases hb0 : b = 0
    · subst hb0; simp [Nat.mod_eq_of_lt hr]
    · have hpb : (p - b) % p = p - b := Nat.mod_eq_of_lt (by omega)
      rw [hpb]
      have hmod : ((r + b) % p + (p - b)) % p = ((r + b) + (p - b)) % p := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [hmod, show r + b + (p - b) = r + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
  · rw [ite_eq_right hr, ite_eq_right hr]

/-- Clean out-of-place (optionally controlled) modular adder XORing `if act then modAddFn p b inp else inp`
    into `out` (`w` bits), using contiguous clean scratch block `[scr, scr + 3 * w + 8)`!
    Layout of `[scr, scr + 3 * w + 8)`:
    - `flagLt  = scr` (`1` bit: `inp < p`, ANDed with `ctrlOpt` if controlled)
    - `sumReg  = scr + 1` (`w + 1` bits: `inp + b`)
    - `flagWrp = scr + w + 2` (`1` bit: `sumReg < p`)
    - `subReg  = scr + w + 3` (`w + 2` bits: `sumReg + (2^(w+1) - p)`, low `w` bits = `sumReg - p`)
    - `gFlag   = scr + 2 * w + 5` (`1` bit: temporary 2-way selector flag)
    - `work    = scr + 2 * w + 6` (`w + 2` bits: clean carry/comparator workspace)
    Total gates: `≤ 110 * w + 70` elementary `{X, CNOT, Toffoli}` gates; restores ALL scratch
    qubits identically to `false`! -/
def ctrlModAddOut {Q : ℕ} (ctrlOpt : Option (Fin Q)) (inp out scr w p b : ℕ)
    (hi : inp + w ≤ Q) (ho : out + w ≤ Q) (hs : scr + 3 * w + 8 ≤ Q)
    (hio : inp + w ≤ out ∨ out + w ≤ inp)
    (his : inp + w ≤ scr ∨ scr + 3 * w + 8 ≤ inp)
    (hos : out + w ≤ scr ∨ scr + 3 * w + 8 ≤ out)
    (hctrl : ∀ c, ctrlOpt = some c →
      (c.val < out ∨ out + w ≤ c.val) ∧ (c.val < scr ∨ scr + 3 * w + 8 ≤ c.val)) :
    List (RealGate Q) :=
  let flagLt : Fin Q := ⟨scr, by omega⟩
  let sumOff : ℕ := scr + 1
  let flagWrp : Fin Q := ⟨scr + w + 2, by omega⟩
  let subOff : ℕ := scr + w + 3
  let gFlag : Fin Q := ⟨scr + 2 * w + 5, by omega⟩
  let workOff : ℕ := scr + 2 * w + 6
  -- Forward scratch computation `L` (touches ONLY `inp`, `ctrlOpt`, and `[scr, scr + 3*w + 8)`):
  let L_lt : List (RealGate Q) :=
    match ctrlOpt with
    | none =>
        ltConstToggle inp workOff w p flagLt hi (by omega) (by omega) (by dsimp [flagLt]; omega)
          (by dsimp [flagLt, workOff]; omega)
    | some c =>
        ltConstToggle inp workOff w p gFlag hi (by omega) (by omega) (by dsimp [gFlag]; omega)
          (by dsimp [gFlag, workOff]; omega) ++
        [RealGate.gateToffoli c gFlag flagLt
          (by intro h; have := hctrl c rfl; have := congrArg Fin.val h; dsimp [flagLt] at this; omega)
          (by intro h; have := congrArg Fin.val h; dsimp [gFlag, flagLt] at this; omega)] ++
        (ltConstToggle inp workOff w p gFlag hi (by omega) (by omega) (by dsimp [gFlag]; omega)
          (by dsimp [gFlag, workOff]; omega)).reverse
  let L_sum := addConstOut inp workOff sumOff w b hi (by omega) (by omega)
    (by omega) (by omega) (by omega)
  let L_wrp := ltConstToggle sumOff workOff (w + 1) p flagWrp (by omega) (by omega)
    (by omega) (by dsimp [flagWrp, sumOff]; omega) (by dsimp [flagWrp, workOff]; omega)
  let L_sub := addConstOut sumOff workOff subOff (w + 1) (2 ^ (w + 1) - p) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
  let L := L_lt ++ L_sum ++ L_wrp ++ L_sub
  -- 3-way exclusive copy into `out`:
  -- Case 1: `!flagLt` → XOR `inp` into `out`
  let M1 := [RealGate.gateX flagLt] ++
    ctrlXorReg flagLt inp out w hi ho (by dsimp [flagLt]; omega) hio ++
    [RealGate.gateX flagLt]
  -- Case 2: `flagLt && flagWrp` → XOR low `w` bits of `sumOff` into `out`
  have hf1 : flagLt ≠ gFlag := by intro h; have := congrArg Fin.val h; dsimp [flagLt, gFlag] at this; omega
  have hf2 : flagWrp ≠ gFlag := by intro h; have := congrArg Fin.val h; dsimp [flagWrp, gFlag] at this; omega
  let M2 := [RealGate.gateToffoli flagLt flagWrp gFlag hf1 hf2] ++
    ctrlXorReg gFlag sumOff out w (by omega) ho (by dsimp [gFlag]; omega) (by omega) ++
    [RealGate.gateToffoli flagLt flagWrp gFlag hf1 hf2]
  -- Case 3: `flagLt && !flagWrp` → XOR low `w` bits of `subOff` into `out`
  let M3 := [RealGate.gateX flagWrp, RealGate.gateToffoli flagLt flagWrp gFlag hf1 hf2] ++
    ctrlXorReg gFlag subOff out w (by omega) ho (by dsimp [gFlag]; omega) (by omega) ++
    [RealGate.gateToffoli flagLt flagWrp gFlag hf1 hf2, RealGate.gateX flagWrp]
  L ++ M1 ++ M2 ++ M3 ++ L.reverse

lemma ctrlModAddOut_classical {Q : ℕ} (ctrlOpt : Option (Fin Q)) (inp out scr w p b : ℕ)
    (hi : inp + w ≤ Q) (ho : out + w ≤ Q) (hs : scr + 3 * w + 8 ≤ Q)
    (hio : inp + w ≤ out ∨ out + w ≤ inp)
    (his : inp + w ≤ scr ∨ scr + 3 * w + 8 ≤ inp)
    (hos : out + w ≤ scr ∨ scr + 3 * w + 8 ≤ out)
    (hctrl : ∀ c, ctrlOpt = some c →
      (c.val < out ∨ out + w ≤ c.val) ∧ (c.val < scr ∨ scr + 3 * w + 8 ≤ c.val)) :
    ∀ g ∈ ctrlModAddOut ctrlOpt inp out scr w p b hi ho hs hio his hos hctrl, g.isClassical := by
  intro g hg
  unfold ctrlModAddOut at hg
  rcases Option.eq_none_or_eq_some ctrlOpt with hco | ⟨c, hco⟩
  · subst hco
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_reverse] at hg
    iterate 20 (all_goals try (rcases (hg : _ ∨ _) with hg | hg))
    all_goals first
      | (subst hg; trivial)
      | exact addConstOut_classical _ _ _ _ _ _ _ _ _ _ _ g hg
      | exact ltConstToggle_classical _ _ _ _ _ _ _ _ _ _ g hg
      | exact ctrlXorReg_classical _ _ _ _ _ _ _ _ g hg
  · subst hco
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_reverse] at hg
    iterate 25 (all_goals try (rcases (hg : _ ∨ _) with hg | hg))
    all_goals first
      | (subst hg; trivial)
      | exact addConstOut_classical _ _ _ _ _ _ _ _ _ _ _ g hg
      | exact ltConstToggle_classical _ _ _ _ _ _ _ _ _ _ g hg
      | exact ctrlXorReg_classical _ _ _ _ _ _ _ _ g hg

lemma ctrlModAddOut_length_le {Q : ℕ} (ctrlOpt : Option (Fin Q)) (inp out scr w p b : ℕ)
    (hi : inp + w ≤ Q) (ho : out + w ≤ Q) (hs : scr + 3 * w + 8 ≤ Q)
    (hio : inp + w ≤ out ∨ out + w ≤ inp)
    (his : inp + w ≤ scr ∨ scr + 3 * w + 8 ≤ inp)
    (hos : out + w ≤ scr ∨ scr + 3 * w + 8 ≤ out)
    (hctrl : ∀ c, ctrlOpt = some c →
      (c.val < out ∨ out + w ≤ c.val) ∧ (c.val < scr ∨ scr + 3 * w + 8 ≤ c.val)) :
    (ctrlModAddOut ctrlOpt inp out scr w p b hi ho hs hio his hos hctrl).length ≤ 115 * w + 70 := by
  unfold ctrlModAddOut
  rcases Option.eq_none_or_eq_some ctrlOpt with hco | ⟨c, hco⟩
  · subst hco
    simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil,
      ctrlXorReg_length]
    have hlt1 := ltConstToggle_length_le (Q := Q) inp (scr + 2 * w + 6) w p ⟨scr, by omega⟩ hi (by omega)
      (by omega) (by dsimp; omega) (by dsimp; omega)
    have hsum := addConstOut_length_le (Q := Q) inp (scr + 2 * w + 6) (scr + 1) w b hi (by omega) (by omega)
      (by omega) (by omega) (by omega)
    have hwrp := ltConstToggle_length_le (Q := Q) (scr + 1) (scr + 2 * w + 6) (w + 1) p ⟨scr + w + 2, by omega⟩
      (by omega) (by omega) (by omega) (by dsimp; omega) (by dsimp; omega)
    have hsub := addConstOut_length_le (Q := Q) (scr + 1) (scr + 2 * w + 6) (scr + w + 3) (w + 1)
      (2 ^ (w + 1) - p) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    omega
  · subst hco
    simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil,
      ctrlXorReg_length]
    have hlt2 := ltConstToggle_length_le (Q := Q) inp (scr + 2 * w + 6) w p ⟨scr + 2 * w + 5, by omega⟩ hi (by omega)
      (by omega) (by dsimp; omega) (by dsimp; omega)
    have hsum := addConstOut_length_le (Q := Q) inp (scr + 2 * w + 6) (scr + 1) w b hi (by omega) (by omega)
      (by omega) (by omega) (by omega)
    have hwrp := ltConstToggle_length_le (Q := Q) (scr + 1) (scr + 2 * w + 6) (w + 1) p ⟨scr + w + 2, by omega⟩
      (by omega) (by omega) (by omega) (by dsimp; omega) (by dsimp; omega)
    have hsub := addConstOut_length_le (Q := Q) (scr + 1) (scr + 2 * w + 6) (scr + w + 3) (w + 1)
      (2 ^ (w + 1) - p) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    omega

lemma ctrlModAddOut_correct {Q : ℕ} (ctrlOpt : Option (Fin Q)) (inp out scr w p b : ℕ)
    (hi : inp + w ≤ Q) (ho : out + w ≤ Q) (hs : scr + 3 * w + 8 ≤ Q)
    (hio : inp + w ≤ out ∨ out + w ≤ inp)
    (his : inp + w ≤ scr ∨ scr + 3 * w + 8 ≤ inp)
    (hos : out + w ≤ scr ∨ scr + 3 * w + 8 ≤ out)
    (hctrl : ∀ c, ctrlOpt = some c →
      (c.val < out ∨ out + w ≤ c.val) ∧ (c.val < scr ∨ scr + 3 * w + 8 ≤ c.val))
    (hp1 : 1 ≤ p) (hpw : p ≤ 2 ^ w) (hbp : b < p)
    (s : Fin Q → Bool)
    (hscr_clean : ∀ k : Fin (3 * w + 8), s ⟨scr + k.val, by omega⟩ = false) :
    let act : Bool := match ctrlOpt with | none => true | some c => s c
    let res : ℕ := if act then modAddFn p b (readReg inp w hi s) else readReg inp w hi s
    (∀ i : Fin Q, (i.val < out ∨ out + w ≤ i.val) →
      evalClassicalList (ctrlModAddOut ctrlOpt inp out scr w p b hi ho hs hio his hos hctrl) s i = s i) ∧
    (∀ r : Fin w,
      evalClassicalList (ctrlModAddOut ctrlOpt inp out scr w p b hi ho hs hio his hos hctrl) s
        ⟨out + r.val, by omega⟩ =
        xor (s ⟨out + r.val, by omega⟩) (res.testBit r.val)) := by
  intro act res
  let flagLt : Fin Q := ⟨scr, by omega⟩
  let sumOff : ℕ := scr + 1
  let flagWrp : Fin Q := ⟨scr + w + 2, by omega⟩
  let subOff : ℕ := scr + w + 3
  let gFlag : Fin Q := ⟨scr + 2 * w + 5, by omega⟩
  let workOff : ℕ := scr + 2 * w + 6
  let L_lt : List (RealGate Q) :=
    match ctrlOpt with
    | none => ltConstToggle (Q := Q) inp workOff w p flagLt hi (by omega) (by omega)
        (by dsimp [flagLt]; omega) (by dsimp [flagLt, workOff]; omega)
    | some c =>
        ltConstToggle (Q := Q) inp workOff w p gFlag hi (by omega) (by omega)
          (by dsimp [gFlag]; omega) (by dsimp [gFlag, workOff]; omega) ++
        [RealGate.gateToffoli c gFlag flagLt
          (by intro h; have := hctrl c rfl; have := congrArg Fin.val h; dsimp [flagLt] at this; omega)
          (by intro h; have := congrArg Fin.val h; dsimp [gFlag, flagLt] at this; omega)] ++
        (ltConstToggle (Q := Q) inp workOff w p gFlag hi (by omega) (by omega)
          (by dsimp [gFlag]; omega) (by dsimp [gFlag, workOff]; omega)).reverse
  let L_sum := addConstOut (Q := Q) inp workOff sumOff w b hi (by omega) (by omega)
    (by omega) (by omega) (by omega)
  let L_wrp := ltConstToggle (Q := Q) sumOff workOff (w + 1) p flagWrp (by omega) (by omega)
    (by omega) (by dsimp [flagWrp, sumOff]; omega) (by dsimp [flagWrp, workOff]; omega)
  let L_sub := addConstOut (Q := Q) sumOff workOff subOff (w + 1) (2 ^ (w + 1) - p) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
  let L := L_lt ++ L_sum ++ L_wrp ++ L_sub
  have hf1 : flagLt ≠ gFlag := by intro h; have := congrArg Fin.val h; dsimp [flagLt, gFlag] at this; omega
  have hf2 : flagWrp ≠ gFlag := by intro h; have := congrArg Fin.val h; dsimp [flagWrp, gFlag] at this; omega
  let M1 := [RealGate.gateX flagLt] ++
    ctrlXorReg flagLt inp out w hi ho (by dsimp [flagLt]; omega) hio ++
    [RealGate.gateX flagLt]
  let M2 := [RealGate.gateToffoli flagLt flagWrp gFlag hf1 hf2] ++
    ctrlXorReg gFlag sumOff out w (by omega) ho (by dsimp [gFlag]; omega) (by omega) ++
    [RealGate.gateToffoli flagLt flagWrp gFlag hf1 hf2]
  let M3 := [RealGate.gateX flagWrp, RealGate.gateToffoli flagLt flagWrp gFlag hf1 hf2] ++
    ctrlXorReg gFlag subOff out w (by omega) ho (by dsimp [gFlag]; omega) (by omega) ++
    [RealGate.gateToffoli flagLt flagWrp gFlag hf1 hf2, RealGate.gateX flagWrp]
  -- Evaluate `sL := evalClassicalList L s` step-by-step!
  set s1 := evalClassicalList L_lt s
  have hs1_eq : s1 = Function.update s flagLt (act && decide (readReg inp w hi s < p)) := by
    dsimp only [s1, L_lt, act]
    cases ctrlOpt with
    | none =>
        rw [ltConstToggle_correct inp workOff w p flagLt hi (by omega) (by omega)
          (by dsimp [flagLt]; omega) (by dsimp [flagLt, workOff]; omega) hpw s
          (fun k => by simpa [workOff, Nat.add_assoc] using hscr_clean ⟨2 * w + 6 + k.val, by omega⟩)]
        have hfl0 : s flagLt = false := by simpa [flagLt] using hscr_clean ⟨0, by omega⟩
        simp [hfl0]
    | some c =>
        have hfl0 : s flagLt = false := by simpa [flagLt] using hscr_clean ⟨0, by omega⟩
        have hg0 : s gFlag = false := by simpa [gFlag, Nat.add_assoc] using hscr_clean ⟨2 * w + 5, by omega⟩
        have hc_spec := hctrl c rfl
        have hnt : ∀ g ∈ ltConstToggle inp workOff w p gFlag hi (by omega) (by omega)
            (by dsimp [gFlag]; omega) (by dsimp [gFlag, workOff]; omega),
            ∀ i ∈ ({flagLt} : Set (Fin Q)), ¬ g.touches i := by
          intro g hg i him ht
          rw [Set.mem_singleton_iff] at him; subst i
          rcases ltConstToggle_touches _ _ _ _ _ _ _ _ _ _ g hg flagLt ht with h1 | h1 | h1
          · dsimp [flagLt] at h1; omega
          · dsimp [flagLt, workOff] at h1; omega
          · exact hf1 h1
        have hMt : ∀ g ∈ [RealGate.gateToffoli c gFlag flagLt
            (by intro h; have := congrArg Fin.val h; dsimp [flagLt] at this; omega)
            (by intro h; have := congrArg Fin.val h; dsimp [gFlag, flagLt] at this; omega)],
            g.targetQubit ∈ ({flagLt} : Set (Fin Q)) := by
          intro g hg; simp at hg; subst hg; simp [RealGate.targetQubit]
        have hca := evalClassicalList_compute_act_uncompute ({flagLt} : Set (Fin Q)) _ _ hnt hMt s
        have hlt_c := ltConstToggle_correct inp workOff w p gFlag hi (by omega) (by omega)
          (by dsimp [gFlag]; omega) (by dsimp [gFlag, workOff]; omega) hpw s
          (fun k => by simpa [workOff, Nat.add_assoc] using hscr_clean ⟨2 * w + 6 + k.val, by omega⟩)
        funext i
        by_cases hif : i = flagLt
        · subst i
          rw [Function.update_self, hca.2 flagLt (Set.mem_singleton _)]
          simp only [evalClassicalList, RealGate.classicalAct, Function.update_self, hlt_c]
          have hne_cg : c ≠ gFlag := by intro h; have := congrArg Fin.val h; dsimp [gFlag] at this; omega
          simp [Function.update_of_ne hf1, Function.update_of_ne hne_cg, hfl0, hg0]
        · rw [Function.update_of_ne hif]
          exact hca.1 i (by simpa using hif)
  set s2 := evalClassicalList L_sum s1
  have hb_lt2w : b < 2 ^ w := lt_of_lt_of_le hbp hpw
  have hL_sum := addConstOut_correct inp workOff sumOff w b hi (by omega) (by omega)
    (by omega) (by omega) (by omega) hb_lt2w s1
    (fun k => by
      rw [hs1_eq, Function.update_of_ne (by intro h; have := congrArg Fin.val h; dsimp [flagLt, workOff] at this; omega)]
      simpa [workOff, Nat.add_assoc] using hscr_clean ⟨2 * w + 6 + k.val, by omega⟩)
    (fun k => by
      rw [hs1_eq, Function.update_of_ne (by intro h; have := congrArg Fin.val h; dsimp [flagLt, sumOff] at this; omega)]
      simpa [sumOff, Nat.add_assoc] using hscr_clean ⟨1 + k.val, by omega⟩)
  have hs1_inp_eq : readReg inp w hi s1 = readReg inp w hi s :=
    readReg_eq_of_eq_on inp w hi fun i h1 h2 => by
      rw [hs1_eq, Function.update_of_ne (by intro h; subst h; dsimp [flagLt] at h1 h2; omega)]
  set s3 := evalClassicalList L_wrp s2
  have hp_lt2w1 : p ≤ 2 ^ (w + 1) := hpw.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hL_wrp := ltConstToggle_correct sumOff workOff (w + 1) p flagWrp (by omega) (by omega)
    (by omega) (by dsimp [flagWrp, sumOff]; omega) (by dsimp [flagWrp, workOff]; omega) hp_lt2w1 s2
    (fun k => by
      dsimp only [s2, L_sum]
      rw [hL_sum.1 _ (by dsimp [workOff, sumOff]; omega), hs1_eq,
        Function.update_of_ne (by intro h; have := congrArg Fin.val h; dsimp [flagLt, workOff] at this; omega)]
      simpa [workOff, Nat.add_assoc] using hscr_clean ⟨2 * w + 6 + k.val, by omega⟩)
  have hs2_flagWrp : s2 flagWrp = false := by
    dsimp only [s2, L_sum]
    rw [hL_sum.1 flagWrp (by dsimp [flagWrp, sumOff]; omega), hs1_eq,
      Function.update_of_ne (by intro h; have := congrArg Fin.val h; dsimp [flagLt, flagWrp] at this; omega)]
    simpa [flagWrp, Nat.add_assoc] using hscr_clean ⟨w + 2, by omega⟩
  set s4 := evalClassicalList L_sub s3
  have hsub_lt : 2 ^ (w + 1) - p < 2 ^ (w + 1) := by omega
  have hL_sub := addConstOut_correct sumOff workOff subOff (w + 1) (2 ^ (w + 1) - p)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hsub_lt s3
    (fun k => by
      dsimp only [s3, L_wrp]
      rw [hL_wrp, Function.update_of_ne (by intro h; have := congrArg Fin.val h; dsimp [flagWrp, workOff] at this; omega)]
      dsimp only [s2, L_sum]
      rw [hL_sum.1 _ (by dsimp [workOff, sumOff]; omega), hs1_eq,
        Function.update_of_ne (by intro h; have := congrArg Fin.val h; dsimp [flagLt, workOff] at this; omega)]
      simpa [workOff, Nat.add_assoc] using hscr_clean ⟨2 * w + 6 + k.val, by omega⟩)
    (fun k => by
      dsimp only [s3, L_wrp]
      rw [hL_wrp, Function.update_of_ne (by intro h; have := congrArg Fin.val h; dsimp [flagWrp, subOff] at this; omega)]
      dsimp only [s2, L_sum]
      rw [hL_sum.1 _ (by dsimp [subOff, sumOff]; omega), hs1_eq,
        Function.update_of_ne (by intro h; have := congrArg Fin.val h; dsimp [flagLt, subOff] at this; omega)]
      simpa [subOff, Nat.add_assoc] using hscr_clean ⟨w + 3 + k.val, by omega⟩)
  -- Summary of `s4 = evalClassicalList L s`:
  have hsL_eq : evalClassicalList L s = s4 := by
    simp only [L, evalClassicalList_append]; rfl
  have hs4_flagLt : s4 flagLt = (act && decide (readReg inp w hi s < p)) := by
    dsimp only [s4, L_sub]
    rw [hL_sub.1 flagLt (by dsimp [flagLt, subOff]; omega)]
    dsimp only [s3, L_wrp]
    rw [hL_wrp, Function.update_of_ne (by intro h; have := congrArg Fin.val h; dsimp [flagLt, flagWrp] at this; omega)]
    dsimp only [s2, L_sum]
    rw [hL_sum.1 flagLt (by dsimp [flagLt, sumOff]; omega), hs1_eq, Function.update_self]
  have hs4_flagWrp : s4 flagWrp = decide (readReg inp w hi s + b < p) := by
    dsimp only [s4, L_sub]
    rw [hL_sub.1 flagWrp (by dsimp [flagWrp, subOff]; omega)]
    dsimp only [s3, L_wrp]
    rw [hL_wrp, Function.update_self, hs2_flagWrp, Bool.false_xor]
    dsimp only [s2, L_sum]; rw [hL_sum.2, hs1_inp_eq]
  have hs4_gFlag : s4 gFlag = false := by
    dsimp only [s4, L_sub]
    rw [hL_sub.1 gFlag (by dsimp [gFlag, subOff]; omega)]
    dsimp only [s3, L_wrp]
    rw [hL_wrp, Function.update_of_ne hf2.symm]
    dsimp only [s2, L_sum]
    rw [hL_sum.1 gFlag (by dsimp [gFlag, sumOff]; omega), hs1_eq, Function.update_of_ne hf1.symm]
    simpa [gFlag, Nat.add_assoc] using hscr_clean ⟨2 * w + 5, by omega⟩
  have hs4_out : ∀ r : Fin w, s4 ⟨out + r.val, by omega⟩ = s ⟨out + r.val, by omega⟩ := fun r => by
    dsimp only [s4, L_sub]
    rw [hL_sub.1 _ (by dsimp [subOff]; omega)]
    dsimp only [s3, L_wrp]
    rw [hL_wrp, Function.update_of_ne (by intro h; have := congrArg Fin.val h; dsimp [flagWrp] at this; omega)]
    dsimp only [s2, L_sum]
    rw [hL_sum.1 _ (by dsimp [sumOff]; omega), hs1_eq,
      Function.update_of_ne (by intro h; have := congrArg Fin.val h; dsimp [flagLt] at this; omega)]
  have hs4_inp : ∀ r : Fin w, s4 ⟨inp + r.val, by omega⟩ = s ⟨inp + r.val, by omega⟩ := fun r => by
    dsimp only [s4, L_sub]
    rw [hL_sub.1 _ (by dsimp [subOff]; omega)]
    dsimp only [s3, L_wrp]
    rw [hL_wrp, Function.update_of_ne (by intro h; have := congrArg Fin.val h; dsimp [flagWrp] at this; omega)]
    dsimp only [s2, L_sum]
    rw [hL_sum.1 _ (by dsimp [sumOff]; omega), hs1_eq,
      Function.update_of_ne (by intro h; have := congrArg Fin.val h; dsimp [flagLt] at this; omega)]
  have hs4_sum : readReg sumOff (w + 1) (by omega) s4 = readReg inp w hi s + b := by
    rw [readReg_eq_of_eq_on sumOff (w + 1) (by omega) (s₂ := s2) fun i h1 h2 => by
      dsimp only [s4, L_sub]
      rw [hL_sub.1 i (by dsimp [sumOff, subOff] at h1 h2 ⊢; omega)]
      dsimp only [s3, L_wrp]
      rw [hL_wrp, Function.update_of_ne (by intro h; subst h; dsimp [flagWrp, sumOff] at h1 h2; omega)]]
    dsimp only [s2, L_sum]; rw [hL_sum.2, hs1_inp_eq]
  have hs4_sub : readReg subOff (w + 2) (by omega) s4 =
      readReg inp w hi s + b + (2 ^ (w + 1) - p) := by
    dsimp only [s4, L_sub]
    rw [hL_sub.2, readReg_eq_of_eq_on sumOff (w + 1) (by omega) (s₂ := s2) fun i h1 h2 => by
      dsimp only [s3, L_wrp]
      rw [hL_wrp, Function.update_of_ne (by intro h; subst h; dsimp [flagWrp, sumOff] at h1 h2; omega)]]
    dsimp only [s2, L_sum]; rw [hL_sum.2, hs1_inp_eq]
  -- Evaluate `M := M1 ++ M2 ++ M3` on `s4`: it leaves EVERY wire outside `[out, out + w)` equal to `s4`!
  let OutSet : Set (Fin Q) := {i | out ≤ i.val ∧ i.val < out + w}
  have hM_eval : ∀ (st : Fin Q → Bool), st gFlag = false →
      (∀ i : Fin Q, i ∉ OutSet → evalClassicalList (M1 ++ M2 ++ M3) st i = st i) ∧
      (∀ r : Fin w, evalClassicalList (M1 ++ M2 ++ M3) st ⟨out + r.val, by omega⟩ =
        xor (st ⟨out + r.val, by omega⟩)
          (if !(st flagLt) then st ⟨inp + r.val, by omega⟩
           else if st flagWrp then st ⟨sumOff + r.val, by omega⟩
           else st ⟨subOff + r.val, by omega⟩)) := by
    intro st hsg
    -- Check `M1`, `M2`, `M3` one by one!
    have hM1 : ∀ i : Fin Q, evalClassicalList M1 st i =
        if h : out ≤ i.val ∧ i.val < out + w then
          xor (st i) ((!st flagLt) && st ⟨inp + (i.val - out), by omega⟩)
        else st i := by
      intro i
      dsimp only [M1]
      rw [evalClassicalList_append, evalClassicalList_append]
      set st1 := evalClassicalList [RealGate.gateX flagLt] st
      set st2 := evalClassicalList (ctrlXorReg flagLt inp out w hi ho (by dsimp [flagLt]; omega) hio) st1
      have hst1_fl : st1 flagLt = !st flagLt := by simp [st1, evalClassicalList, RealGate.classicalAct]
      have hst1_ne : ∀ j, j ≠ flagLt → st1 j = st j := fun j hj => by
        simp [st1, evalClassicalList, RealGate.classicalAct, hj]
      by_cases hif : i = flagLt
      · subst i
        have hnot : ¬ (out ≤ flagLt.val ∧ flagLt.val < out + w) := by dsimp [flagLt]; omega
        rw [dite_eq_right hnot]
        simp only [evalClassicalList, RealGate.classicalAct, Function.update_self, st2,
          evalClassicalList_ctrlXorReg, dite_eq_right hnot, hst1_fl, Bool.not_not]
      · simp only [evalClassicalList, RealGate.classicalAct, Function.update_of_ne hif, st2,
          evalClassicalList_ctrlXorReg]
        by_cases h : out ≤ i.val ∧ i.val < out + w
        · rw [dite_eq_left h, dite_eq_left h]
          rw [hst1_ne i hif, hst1_fl,
            hst1_ne _ (by intro he; have := congrArg Fin.val he; dsimp only [flagLt] at this; omega)]
        · rw [dite_eq_right h, dite_eq_right h, hst1_ne i hif]
    have hM2 : ∀ (stA : Fin Q → Bool), stA gFlag = false → ∀ i : Fin Q,
        evalClassicalList M2 stA i =
          if h : out ≤ i.val ∧ i.val < out + w then
            xor (stA i) ((stA flagLt && stA flagWrp) && stA ⟨sumOff + (i.val - out), by omega⟩)
          else stA i := by
      intro stA hAg i
      dsimp only [M2]
      rw [evalClassicalList_append, evalClassicalList_append]
      set st1 := evalClassicalList [RealGate.gateToffoli flagLt flagWrp gFlag hf1 hf2] stA
      have hst1_g : st1 gFlag = (stA flagLt && stA flagWrp) := by
        simp [st1, evalClassicalList, RealGate.classicalAct, hAg]
      have hst1_ne : ∀ j, j ≠ gFlag → st1 j = stA j := fun j hj => by
        simp [st1, evalClassicalList, RealGate.classicalAct, hj]
      have hnot_g : ¬ (out ≤ gFlag.val ∧ gFlag.val < out + w) := by dsimp [gFlag]; omega
      have hnot_fl : ¬ (out ≤ flagLt.val ∧ flagLt.val < out + w) := by dsimp [flagLt]; omega
      have hnot_fw : ¬ (out ≤ flagWrp.val ∧ flagWrp.val < out + w) := by dsimp [flagWrp]; omega
      by_cases hig : i = gFlag
      · subst i
        rw [dite_eq_right hnot_g]
        simp only [evalClassicalList, RealGate.classicalAct, Function.update_self,
          evalClassicalList_ctrlXorReg, dite_eq_right hnot_g, dite_eq_right hnot_fl, dite_eq_right hnot_fw,
          hst1_g, hst1_ne flagLt hf1, hst1_ne flagWrp hf2, Bool.xor_self, hAg]
      · simp only [evalClassicalList, RealGate.classicalAct, Function.update_of_ne hig,
          evalClassicalList_ctrlXorReg]
        by_cases h : out ≤ i.val ∧ i.val < out + w
        · rw [dite_eq_left h, dite_eq_left h]
          rw [hst1_ne i hig, hst1_g,
            hst1_ne _ (by intro he; have := congrArg Fin.val he; dsimp only [gFlag, sumOff] at this; omega)]
        · rw [dite_eq_right h, dite_eq_right h, hst1_ne i hig]
    have hM3 : ∀ (stB : Fin Q → Bool), stB gFlag = false → ∀ i : Fin Q,
        evalClassicalList M3 stB i =
          if h : out ≤ i.val ∧ i.val < out + w then
            xor (stB i) ((stB flagLt && !stB flagWrp) && stB ⟨subOff + (i.val - out), by omega⟩)
          else stB i := by
      intro stB hBg i
      dsimp only [M3]
      rw [evalClassicalList_append, evalClassicalList_append]
      set st1 := evalClassicalList [RealGate.gateX flagWrp, RealGate.gateToffoli flagLt flagWrp gFlag hf1 hf2] stB
      have hne_lw : flagLt ≠ flagWrp := by intro h; have := congrArg Fin.val h; dsimp [flagLt, flagWrp] at this; omega
      have hst1_fw : st1 flagWrp = !stB flagWrp := by
        simp [st1, evalClassicalList, RealGate.classicalAct, hf2]
      have hst1_g : st1 gFlag = (stB flagLt && !stB flagWrp) := by
        simp [st1, evalClassicalList, RealGate.classicalAct, hBg, hne_lw, hf2.symm]
      have hst1_ne : ∀ j, j ≠ flagWrp → j ≠ gFlag → st1 j = stB j := fun j h1 h2 => by
        simp [st1, evalClassicalList, RealGate.classicalAct, h1, h2]
      have hnot_g : ¬ (out ≤ gFlag.val ∧ gFlag.val < out + w) := by dsimp [gFlag]; omega
      have hnot_fl : ¬ (out ≤ flagLt.val ∧ flagLt.val < out + w) := by dsimp [flagLt]; omega
      have hnot_fw : ¬ (out ≤ flagWrp.val ∧ flagWrp.val < out + w) := by dsimp [flagWrp]; omega
      by_cases hig : i = gFlag
      · subst i
        rw [dite_eq_right hnot_g]
        simp only [evalClassicalList, RealGate.classicalAct, Function.update_of_ne hf2.symm,
          Function.update_self, evalClassicalList_ctrlXorReg, dite_eq_right hnot_g, dite_eq_right hnot_fl,
          dite_eq_right hnot_fw, hst1_g, hst1_fw, hst1_ne flagLt hne_lw hf1, Bool.xor_self, hBg]
      · by_cases hifw : i = flagWrp
        · subst i
          rw [dite_eq_right hnot_fw]
          simp only [evalClassicalList, RealGate.classicalAct, Function.update_self,
            Function.update_of_ne hf2, evalClassicalList_ctrlXorReg, dite_eq_right hnot_fw,
            hst1_fw, Bool.not_not]
        · simp only [evalClassicalList, RealGate.classicalAct, Function.update_of_ne hifw,
            Function.update_of_ne hig, evalClassicalList_ctrlXorReg]
          by_cases h : out ≤ i.val ∧ i.val < out + w
          · rw [dite_eq_left h, dite_eq_left h]
            rw [hst1_ne i hifw hig, hst1_g,
              hst1_ne _ (by intro he; have := congrArg Fin.val he; dsimp only [flagWrp, subOff] at this; omega)
                (by intro he; have := congrArg Fin.val he; dsimp only [gFlag, subOff] at this; omega)]
          · rw [dite_eq_right h, dite_eq_right h, hst1_ne i hifw hig]
    let stA := evalClassicalList M1 st
    have hAg : stA gFlag = false := by
      dsimp only [stA]; rw [hM1 gFlag, dite_eq_right (by dsimp [gFlag]; omega), hsg]
    let stB := evalClassicalList M2 stA
    have hBg : stB gFlag = false := by
      dsimp only [stB]; rw [hM2 stA hAg gFlag, dite_eq_right (by dsimp [gFlag]; omega)]; exact hAg
    have hpresA : ∀ j, (j.val < out ∨ out + w ≤ j.val) → stA j = st j := fun j hj => by
      dsimp only [stA]; rw [hM1 j, dite_eq_right (by omega)]
    have hpresB : ∀ j, (j.val < out ∨ out + w ≤ j.val) → stB j = st j := fun j hj => by
      dsimp only [stB]; rw [hM2 stA hAg j, dite_eq_right (by omega)]; exact hpresA j hj
    constructor
    · intro i hi
      rw [evalClassicalList_append (M1 ++ M2) M3, evalClassicalList_append M1 M2]
      have hout : i.val < out ∨ out + w ≤ i.val := by dsimp [OutSet] at hi; omega
      have h3 := hM3 stB hBg i
      rw [dite_eq_right (by omega)] at h3
      exact h3.trans (hpresB i hout)
    · intro r
      rw [evalClassicalList_append (M1 ++ M2) M3, evalClassicalList_append M1 M2]
      have hin : out ≤ (⟨out + r.val, by omega⟩ : Fin Q).val ∧
          (⟨out + r.val, by omega⟩ : Fin Q).val < out + w := by dsimp; omega
      have h3 := hM3 stB hBg ⟨out + r.val, by omega⟩
      rw [dite_eq_left hin] at h3
      have hstB_r : stB ⟨out + r.val, by omega⟩ =
          xor (stA ⟨out + r.val, by omega⟩) ((stA flagLt && stA flagWrp) &&
            stA ⟨sumOff + ((⟨out + r.val, by omega⟩ : Fin Q).val - out), by omega⟩) := by
        have h2 := hM2 stA hAg ⟨out + r.val, by omega⟩
        rwa [dite_eq_left hin] at h2
      have hstA_r : stA ⟨out + r.val, by omega⟩ =
          xor (st ⟨out + r.val, by omega⟩) ((!st flagLt) &&
            st ⟨inp + ((⟨out + r.val, by omega⟩ : Fin Q).val - out), by omega⟩) := by
        have h1 := hM1 ⟨out + r.val, by omega⟩
        rwa [dite_eq_left hin] at h1
      rw [show evalClassicalList M3 (evalClassicalList M2 (evalClassicalList M1 st)) ⟨out + r.val, by omega⟩ =
          evalClassicalList M3 stB ⟨out + r.val, by omega⟩ from rfl, h3, hstB_r, hstA_r]
      have hflA : stA flagLt = st flagLt := hpresA flagLt (by dsimp [flagLt]; omega)
      have hfwA : stA flagWrp = st flagWrp := hpresA flagWrp (by dsimp [flagWrp]; omega)
      have hflB : stB flagLt = st flagLt := hpresB flagLt (by dsimp [flagLt]; omega)
      have hfwB : stB flagWrp = st flagWrp := hpresB flagWrp (by dsimp [flagWrp]; omega)
      have hsumA : stA ⟨sumOff + ((⟨out + r.val, by omega⟩ : Fin Q).val - out), by omega⟩ =
          st ⟨sumOff + r.val, by omega⟩ := by
        rw [hpresA _ (by dsimp [sumOff]; omega)]; congr 1; exact Fin.ext (by dsimp; omega)
      have hsubB : stB ⟨subOff + ((⟨out + r.val, by omega⟩ : Fin Q).val - out), by omega⟩ =
          st ⟨subOff + r.val, by omega⟩ := by
        rw [hpresB _ (by dsimp [subOff]; omega)]; congr 1; exact Fin.ext (by dsimp; omega)
      have hinp_fin : (⟨inp + ((⟨out + r.val, by omega⟩ : Fin Q).val - out), by omega⟩ : Fin Q) =
          ⟨inp + r.val, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hflA, hfwA, hflB, hfwB, hsumA, hsubB, hinp_fin]
      cases st flagLt <;> cases st flagWrp <;> simp
  -- Now compose `L`, `M1 ++ M2 ++ M3`, `L.reverse`!
  have hL_nt : ∀ g ∈ L, ∀ i ∈ OutSet, ¬ g.touches i := by
    intro g hg i him ht
    dsimp [OutSet] at him
    simp only [L, List.mem_append] at hg
    rcases hg with ((h | h) | h) | h
    · dsimp only [L_lt] at h
      rcases Option.eq_none_or_eq_some ctrlOpt with hco | ⟨c, hco⟩
      · subst hco
        rcases ltConstToggle_touches _ _ _ _ _ _ _ _ _ _ g h i ht with h1 | h1 | h1
        · omega
        · dsimp [workOff] at h1; omega
        · subst h1; dsimp [flagLt] at him; omega
      · subst hco
        have hc_spec := hctrl c rfl
        simp only [List.mem_append, List.mem_singleton, List.mem_reverse] at h
        rcases h with (h1 | rfl) | h1
        · rcases ltConstToggle_touches _ _ _ _ _ _ _ _ _ _ g h1 i ht with h2 | h2 | h2
          · omega
          · dsimp [workOff] at h2; omega
          · subst h2; dsimp [gFlag] at him; omega
        · simp only [RealGate.touches] at ht
          rcases ht with rfl | rfl | rfl
          · omega
          · dsimp [gFlag] at him; omega
          · dsimp [flagLt] at him; omega
        · rcases ltConstToggle_touches _ _ _ _ _ _ _ _ _ _ g h1 i ht with h2 | h2 | h2
          · omega
          · dsimp [workOff] at h2; omega
          · subst h2; dsimp [gFlag] at him; omega
    · rcases addConstOut_touches _ _ _ _ _ _ _ _ _ _ _ g h i ht with h1 | h1 | h1
      · omega
      · dsimp [workOff] at h1; omega
      · dsimp [sumOff] at h1; omega
    · rcases ltConstToggle_touches _ _ _ _ _ _ _ _ _ _ g h i ht with h1 | h1 | h1
      · dsimp [sumOff] at h1; omega
      · dsimp [workOff] at h1; omega
      · subst h1; dsimp [flagWrp] at him; omega
    · rcases addConstOut_touches _ _ _ _ _ _ _ _ _ _ _ g h i ht with h1 | h1 | h1
      · dsimp [sumOff] at h1; omega
      · dsimp [workOff] at h1; omega
      · dsimp [subOff] at h1; omega
  have hrev_nt : ∀ g ∈ L.reverse, ∀ i ∈ OutSet, ¬ g.touches i :=
    fun g hg => hL_nt g (List.mem_reverse.mp hg)
  have hM_out := hM_eval s4 hs4_gFlag
  set sMid := evalClassicalList (M1 ++ M2 ++ M3) s4
  have htot_eq :
      evalClassicalList (ctrlModAddOut ctrlOpt inp out scr w p b hi ho hs hio his hos hctrl) s =
        evalClassicalList L.reverse sMid := by
    change evalClassicalList (L ++ M1 ++ M2 ++ M3 ++ L.reverse) s = _
    rw [show L ++ M1 ++ M2 ++ M3 ++ L.reverse = L ++ (M1 ++ M2 ++ M3) ++ L.reverse by simp [List.append_assoc],
      evalClassicalList_append, evalClassicalList_append, hsL_eq]
  rw [htot_eq]
  constructor
  · intro i hout
    have hi : i ∉ OutSet := by dsimp [OutSet]; omega
    rw [evalClassicalList_congr_outside L.reverse OutSet hrev_nt hM_out.1 i hi, ← hsL_eq,
      evalClassicalList_reverse L s]
  · intro r
    have hin : (⟨out + r.val, by omega⟩ : Fin Q) ∈ OutSet := by dsimp [OutSet]; omega
    rw [evalClassicalList_outside_targets L.reverse sMid fun g hg heq =>
      hrev_nt g hg _ hin (by rw [heq]; exact g.touches_target)]
    rw [hM_out.2 r, hs4_out r, hs4_flagLt, hs4_flagWrp, hs4_inp r]
    congr 1
    -- Match the selected bit to `res.testBit r.val`!
    dsimp only [res, modAddFn]
    by_cases hact : act = true
    · simp only [hact, ↓reduceIte, Bool.true_and]
      by_cases hlt : readReg inp w hi s < p
      · simp only [hlt, ↓reduceIte, decide_true, Bool.not_true, Bool.false_eq_true]
        by_cases hwrp : readReg inp w hi s + b < p
        · simp only [hwrp, decide_true, ↓reduceIte]
          rw [Nat.mod_eq_of_lt hwrp, ← hs4_sum, readReg_testBit sumOff (w + 1) (by omega) s4 ⟨r.val, by omega⟩]
        · simp only [hwrp, decide_false, Bool.false_eq_true, ↓reduceIte]
          have hmod_eq : (readReg inp w hi s + b) % p = readReg inp w hi s + b - p := by
            have h1 : readReg inp w hi s + b < p + p := by omega
            have h2 : readReg inp w hi s + b = (readReg inp w hi s + b - p) + p := by omega
            conv_lhs => rw [h2]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hmod_eq]
          have hsub_val : readReg subOff (w + 2) (by omega) s4 =
              (readReg inp w hi s + b - p) + 2 ^ (w + 1) := by
            rw [hs4_sub]; omega
          have hbit := readReg_testBit subOff (w + 2) (by omega) s4 ⟨r.val, by omega⟩
          rw [← hbit, hsub_val, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hpow : 2 ^ (w + 1) = 2 ^ (w + 1 - r.val) * 2 ^ r.val := by
            rw [← pow_add, Nat.sub_add_cancel (by omega)]
          have hdiv : (readReg inp w hi s + b - p + 2 ^ (w + 1)) / 2 ^ r.val =
              (readReg inp w hi s + b - p) / 2 ^ r.val + 2 ^ (w + 1 - r.val) := by
            rw [hpow, Nat.add_mul_div_right _ _ (by positivity)]
          have heven : 2 ^ (w + 1 - r.val) = 2 * 2 ^ (w - r.val) := by
            conv_lhs => rw [show w + 1 - r.val = (w - r.val) + 1 by omega, pow_succ']
          rw [hdiv, heven, Nat.add_mul_mod_self_left]
      · simp only [hlt, ↓reduceIte, decide_false, Bool.not_false]
        exact (readReg_testBit inp w hi s r).symm
    · have hactf : act = false := Bool.eq_false_iff.mpr hact
      simp only [hactf, Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.not_false]
      exact (readReg_testBit inp w hi s r).symm

/-- **Clean in-place (optionally controlled) modular adder via Bennett compute-uncompute-swap:**
    Maps `r ↦ (if act then modAddFn p b r else r)` on `[inp, inp + w)` in-place, using
    `4 * w + 8` clean ancillas (`out = scr` of width `w`, plus `scr + w .. scr + 4 * w + 7`),
    in `≤ 233 * w + 130` elementary `{X, CNOT, Toffoli}` gates, acting as the **EXACT IDENTITY**
    on every unused binary encoding `p ≤ r < 2^w` and restoring ALL ancillas identically to `false`! -/
def ctrlModAddInPlace {Q : ℕ} (ctrlOpt : Option (Fin Q)) (inp scr w p b : ℕ)
    (hi : inp + w ≤ Q) (hs : scr + 4 * w + 8 ≤ Q)
    (his : inp + w ≤ scr ∨ scr + 4 * w + 8 ≤ inp)
    (hctrl : ∀ c, ctrlOpt = some c →
      (c.val < inp ∨ inp + w ≤ c.val) ∧ (c.val < scr ∨ scr + 4 * w + 8 ≤ c.val)) :
    List (RealGate Q) :=
  let outOff := scr
  let innerScr := scr + w
  let fwd := ctrlModAddOut ctrlOpt inp outOff innerScr w p b hi (by omega) (by omega)
    (by omega) (by omega) (by omega)
    (fun c hc => ⟨by have := hctrl c hc; omega, by have := hctrl c hc; omega⟩)
  let inv := ctrlModAddOut ctrlOpt outOff inp innerScr w p ((p - b) % p) (by omega) hi (by omega)
    (by omega) (by omega) (by omega)
    (fun c hc => ⟨(hctrl c hc).1, by have := hctrl c hc; omega⟩)
  let swp := swapRegGates inp outOff w hi (by omega) (by omega)
  fwd ++ inv ++ swp

lemma ctrlModAddInPlace_classical {Q : ℕ} (ctrlOpt : Option (Fin Q)) (inp scr w p b : ℕ)
    (hi : inp + w ≤ Q) (hs : scr + 4 * w + 8 ≤ Q)
    (his : inp + w ≤ scr ∨ scr + 4 * w + 8 ≤ inp)
    (hctrl : ∀ c, ctrlOpt = some c →
      (c.val < inp ∨ inp + w ≤ c.val) ∧ (c.val < scr ∨ scr + 4 * w + 8 ≤ c.val)) :
    ∀ g ∈ ctrlModAddInPlace ctrlOpt inp scr w p b hi hs his hctrl, g.isClassical := by
  intro g hg; unfold ctrlModAddInPlace at hg
  simp only [List.mem_append] at hg
  rcases hg with (h | h) | h
  · exact ctrlModAddOut_classical _ _ _ _ _ _ _ _ _ _ _ _ _ _ g h
  · exact ctrlModAddOut_classical _ _ _ _ _ _ _ _ _ _ _ _ _ _ g h
  · exact swapRegGates_classical _ _ _ _ _ _ g h

lemma ctrlModAddInPlace_length_le {Q : ℕ} (ctrlOpt : Option (Fin Q)) (inp scr w p b : ℕ)
    (hi : inp + w ≤ Q) (hs : scr + 4 * w + 8 ≤ Q)
    (his : inp + w ≤ scr ∨ scr + 4 * w + 8 ≤ inp)
    (hctrl : ∀ c, ctrlOpt = some c →
      (c.val < inp ∨ inp + w ≤ c.val) ∧ (c.val < scr ∨ scr + 4 * w + 8 ≤ c.val)) :
    (ctrlModAddInPlace ctrlOpt inp scr w p b hi hs his hctrl).length ≤ 233 * w + 140 := by
  unfold ctrlModAddInPlace
  simp only [List.length_append, swapRegGates_length]
  have h1 := ctrlModAddOut_length_le ctrlOpt inp scr (scr + w) w p b hi (by omega) (by omega)
    (by omega) (by omega) (by omega)
    (fun c hc => ⟨by have := hctrl c hc; omega, by have := hctrl c hc; omega⟩)
  have h2 := ctrlModAddOut_length_le ctrlOpt scr inp (scr + w) w p ((p - b) % p) (by omega) hi (by omega)
    (by omega) (by omega) (by omega)
    (fun c hc => ⟨(hctrl c hc).1, by have := hctrl c hc; omega⟩)
  omega

private lemma optMatch_congr {Q : ℕ} (ctrlOpt : Option (Fin Q)) (s₁ s : Fin Q → Bool) :
    (∀ c, ctrlOpt = some c → s₁ c = s c) →
    (match ctrlOpt with | none => true | some c => s₁ c) =
    (match ctrlOpt with | none => true | some c => s c) := by
  cases ctrlOpt with
  | none => intro _; rfl
  | some c => intro h; exact h c rfl

lemma ctrlModAddInPlace_correct {Q : ℕ} (ctrlOpt : Option (Fin Q)) (inp scr w p b : ℕ)
    (hi : inp + w ≤ Q) (hs : scr + 4 * w + 8 ≤ Q)
    (his : inp + w ≤ scr ∨ scr + 4 * w + 8 ≤ inp)
    (hctrl : ∀ c, ctrlOpt = some c →
      (c.val < inp ∨ inp + w ≤ c.val) ∧ (c.val < scr ∨ scr + 4 * w + 8 ≤ c.val))
    (hp1 : 1 ≤ p) (hpw : p ≤ 2 ^ w) (hbp : b < p)
    (s : Fin Q → Bool)
    (hscr_clean : ∀ k : Fin (4 * w + 8), s ⟨scr + k.val, by omega⟩ = false) :
    let act : Bool := match ctrlOpt with | none => true | some c => s c
    let res : ℕ := if act then modAddFn p b (readReg inp w hi s) else readReg inp w hi s
    (∀ i : Fin Q, (i.val < inp ∨ inp + w ≤ i.val) →
      evalClassicalList (ctrlModAddInPlace ctrlOpt inp scr w p b hi hs his hctrl) s i = s i) ∧
    readReg inp w hi (evalClassicalList (ctrlModAddInPlace ctrlOpt inp scr w p b hi hs his hctrl) s) = res := by
  intro act res
  unfold ctrlModAddInPlace
  rw [evalClassicalList_append, evalClassicalList_append]
  have hfwd := ctrlModAddOut_correct ctrlOpt inp scr (scr + w) w p b hi (by omega) (by omega)
    (by omega) (by omega) (by omega)
    (fun c hc => ⟨by have := hctrl c hc; omega, by have := hctrl c hc; omega⟩)
    hp1 hpw hbp s (fun k => by simpa [Nat.add_assoc] using hscr_clean ⟨w + k.val, by omega⟩)
  let s1 := evalClassicalList (ctrlModAddOut ctrlOpt inp scr (scr + w) w p b hi (by omega) (by omega)
    (by omega) (by omega) (by omega)
    (fun c hc => ⟨by have := hctrl c hc; omega, by have := hctrl c hc; omega⟩)) s
  have hact1 : (match ctrlOpt with | none => true | some c => s1 c) = act :=
    optMatch_congr ctrlOpt s1 s fun c hc => hfwd.1 c (by have := hctrl c hc; omega)
  have hres_lt : res < 2 ^ w := by
    dsimp only [res]; split_ifs
    · exact modAddFn_lt hpw (readReg_lt inp w hi s)
    · exact readReg_lt inp w hi s
  have hs1_out_bits : ∀ r : Fin w, s1 ⟨scr + r.val, by omega⟩ = res.testBit r.val := fun r => by
    have h0 : s ⟨scr + r.val, by omega⟩ = false := hscr_clean ⟨r.val, by omega⟩
    simpa [s1, h0] using hfwd.2 r
  have hs1_out_val : readReg scr w (by omega) s1 = res :=
    (readReg_eq_iff_bits scr w (by omega) s1 hres_lt).mpr hs1_out_bits
  have hinv := ctrlModAddOut_correct ctrlOpt scr inp (scr + w) w p ((p - b) % p) (by omega) hi (by omega)
    (by omega) (by omega) (by omega)
    (fun c hc => ⟨(hctrl c hc).1, by have := hctrl c hc; omega⟩)
    hp1 hpw (Nat.mod_lt _ (by omega)) s1
    (fun k => by
      dsimp only [s1]
      rw [hfwd.1 _ (by dsimp; omega)]
      simpa [Nat.add_assoc] using hscr_clean ⟨w + k.val, by omega⟩)
  let s2 := evalClassicalList (ctrlModAddOut ctrlOpt scr inp (scr + w) w p ((p - b) % p) (by omega) hi (by omega)
    (by omega) (by omega) (by omega)
    (fun c hc => ⟨(hctrl c hc).1, by have := hctrl c hc; omega⟩)) s1
  have hinv_res : (if (match ctrlOpt with | none => true | some c => s1 c) then
      modAddFn p ((p - b) % p) (readReg scr w (by omega) s1) else readReg scr w (by omega) s1) =
      readReg inp w hi s := by
    rw [hact1, hs1_out_val]
    dsimp only [res]
    cases act
    · rfl
    · exact modAddFn_inv hbp
  have hs2_inp_zero : ∀ r : Fin w, s2 ⟨inp + r.val, by omega⟩ = false := fun r => by
    have h1 := hinv.2 r
    change s2 ⟨inp + r.val, by omega⟩ = _ at h1
    rw [hinv_res] at h1
    have hs1_inp : s1 ⟨inp + r.val, by omega⟩ = s ⟨inp + r.val, by omega⟩ :=
      hfwd.1 _ (by dsimp; omega)
    rw [h1, hs1_inp, readReg_testBit inp w hi s r, Bool.xor_self]
  have hs2_out : ∀ r : Fin w, s2 ⟨scr + r.val, by omega⟩ = res.testBit r.val := fun r => by
    have h1 := hinv.1 ⟨scr + r.val, by omega⟩ (by dsimp; omega)
    change s2 ⟨scr + r.val, by omega⟩ = s1 ⟨scr + r.val, by omega⟩ at h1
    rw [h1, hs1_out_bits r]
  constructor
  · intro i hout
    rw [evalClassicalList_swapRegGates]
    rw [dite_eq_right (by omega)]
    by_cases hscr_i : scr ≤ i.val ∧ i.val < scr + w
    · rw [dite_eq_left hscr_i]
      have h0 : s2 ⟨inp + (i.val - scr), by omega⟩ = false := hs2_inp_zero ⟨i.val - scr, by omega⟩
      have hs0 : s i = false := by
        have := hscr_clean ⟨i.val - scr, by omega⟩
        have hfin : (⟨scr + (i.val - scr), by omega⟩ : Fin Q) = i := Fin.ext (by dsimp; omega)
        rwa [hfin] at this
      exact h0.trans hs0.symm
    · rw [dite_eq_right hscr_i]
      exact (hinv.1 i hout).trans (hfwd.1 i (by omega))
  · rw [readReg_eq_iff_bits inp w hi _ hres_lt]
    intro r
    rw [evalClassicalList_swapRegGates, dite_eq_left (by dsimp; omega)]
    have hfin : (⟨scr + ((⟨inp + r.val, by omega⟩ : Fin Q).val - inp), by dsimp; omega⟩ : Fin Q) =
        ⟨scr + r.val, by omega⟩ := Fin.ext (by dsimp; omega)
    change s2 _ = res.testBit r.val
    rw [hfin]; exact hs2_out r

end ReversibleArithmetic

/-! ## Section 2: Elementary Shift/Phase (`ElemShiftPhaseGate`) & Real-Rotation (`ElemRealRyGate`) Compilers -/

section ShiftPhaseAndDicke

/-- Elementary 1/2/3-qubit gate set `{H, X, Z, CNOT, Toffoli, P(θ), CP(θ)}` for `poly(log p)`
    modular Weyl shift and phase circuits (`app_batch.tex:29-32`, Item 20). -/
inductive ElemShiftPhaseGate (Q : ℕ) where
  | real (g : RealGate Q) : ElemShiftPhaseGate Q
  | phase (t : Fin Q) (θ : ℝ) : ElemShiftPhaseGate Q
  | ctrlPhase (c t : Fin Q) (hct : c ≠ t) (θ : ℝ) : ElemShiftPhaseGate Q

def evalShiftPhaseGate {Q : ℕ} :
    ElemShiftPhaseGate Q → Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ
  | .real g => evalRealGate g
  | .phase t θ => Matrix.diagonal fun s => if s t then Complex.exp (Complex.I * (θ : ℂ)) else 1
  | .ctrlPhase c t _ θ =>
      Matrix.diagonal fun s => if s c && s t then Complex.exp (Complex.I * (θ : ℂ)) else 1

private lemma evalRealGate_conjTranspose_mul_self {Q : ℕ} (rg : RealGate Q) :
    (evalRealGate rg)ᴴ * evalRealGate rg = 1 := by
  have hH : (evalRealGate rg)ᴴ = evalRealGate rg := by
    ext x y; rw [Matrix.conjTranspose_apply]
    have hr : star (evalRealGate rg y x) = evalRealGate rg y x :=
      Complex.conj_eq_iff_im.mpr (evalRealGate_real rg y x)
    rw [hr, ← Matrix.transpose_apply (evalRealGate rg) x y, evalRealGate_transpose]
  rw [hH, evalRealGate_sq_one]

lemma evalShiftPhaseGate_unitary {Q : ℕ} (g : ElemShiftPhaseGate Q) :
    evalShiftPhaseGate g ∈ Matrix.unitaryGroup (Fin Q → Bool) ℂ := by
  cases g with
  | real rg =>
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
      exact evalRealGate_conjTranspose_mul_self rg
  | phase t θ =>
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
      ext x y
      simp only [evalShiftPhaseGate, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_apply, Matrix.one_apply]
      by_cases hxy : x = y
      · subst hxy; simp only [↓reduceIte, Pi.star_apply]
        cases x t
        · simp
        · simp only [↓reduceIte, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
          rw [map_mul, Complex.conj_I, Complex.conj_ofReal]; simp
      · simp [hxy]
  | ctrlPhase c t hct θ =>
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
      ext x y
      simp only [evalShiftPhaseGate, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_apply, Matrix.one_apply]
      by_cases hxy : x = y
      · subst hxy; simp only [↓reduceIte, Pi.star_apply]
        cases x c <;> cases x t
        · simp
        · simp
        · simp
        · simp only [Bool.and_self, ↓reduceIte, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
          rw [map_mul, Complex.conj_I, Complex.conj_ofReal]; simp
      · simp [hxy]

/-- Left-to-right unitary evaluation of an `ElemShiftPhaseGate` circuit. -/
def evalShiftPhaseCircuit {Q : ℕ} :
    List (ElemShiftPhaseGate Q) → Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ
  | [] => 1
  | g :: gs => evalShiftPhaseCircuit gs * evalShiftPhaseGate g

lemma evalShiftPhaseCircuit_append {Q : ℕ} (L₁ L₂ : List (ElemShiftPhaseGate Q)) :
    evalShiftPhaseCircuit (L₁ ++ L₂) = evalShiftPhaseCircuit L₂ * evalShiftPhaseCircuit L₁ := by
  induction L₁ with
  | nil => simp [evalShiftPhaseCircuit]
  | cons g gs ih => simp [evalShiftPhaseCircuit, ih, Matrix.mul_assoc]

lemma evalShiftPhaseCircuit_unitary {Q : ℕ} (L : List (ElemShiftPhaseGate Q)) :
    evalShiftPhaseCircuit L ∈ Matrix.unitaryGroup (Fin Q → Bool) ℂ := by
  induction L with
  | nil => exact Submonoid.one_mem _
  | cons g gs ih => exact Submonoid.mul_mem _ ih (evalShiftPhaseGate_unitary g)

lemma evalShiftPhaseCircuit_map_real {Q : ℕ} (L : List (RealGate Q)) :
    evalShiftPhaseCircuit (L.map ElemShiftPhaseGate.real) = evalRealCircuit L := by
  induction L with
  | nil => rfl
  | cons g gs ih => simp [evalShiftPhaseCircuit, evalRealCircuit, evalShiftPhaseGate, ih]

/-- Controlled bit-decomposed modular phase gates on `[0, q)` controlled on `flag`,
    multiplying `|s⟩` by `exp(i * (2π * k / p) * readReg 0 q s)` when `s flag = true`
    (`q` controlled-phase gates). -/
def weylBitPhases {Q : ℕ} (flag : Fin Q) (p k : ℕ) :
    (q : ℕ) → (q ≤ Q) → (q ≤ flag.val) → List (ElemShiftPhaseGate Q)
  | 0, _, _ => []
  | q + 1, hq, hf =>
      weylBitPhases flag p k q (by omega) (by omega) ++
        [ElemShiftPhaseGate.ctrlPhase flag ⟨q, by omega⟩
          (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
          (2 * Real.pi * ((k * 2 ^ q : ℕ) : ℝ) / (p : ℝ))]

lemma weylBitPhases_length {Q : ℕ} (flag : Fin Q) (p k : ℕ) :
    ∀ (q : ℕ) (hq : q ≤ Q) (hf : q ≤ flag.val), (weylBitPhases flag p k q hq hf).length = q
  | 0, _, _ => rfl
  | q + 1, hq, hf => by simp [weylBitPhases, weylBitPhases_length flag p k q (by omega) (by omega)]

lemma evalShiftPhaseCircuit_weylBitPhases {Q : ℕ} (flag : Fin Q) (p k : ℕ) :
    ∀ (q : ℕ) (hq : q ≤ Q) (hf : q ≤ flag.val),
      evalShiftPhaseCircuit (weylBitPhases flag p k q hq hf) =
        Matrix.diagonal fun s =>
          if s flag then
            Complex.exp (Complex.I * ((2 * Real.pi * ((k * readReg 0 q (by omega) s : ℕ) : ℝ) / (p : ℝ) : ℝ) : ℂ))
          else 1
  | 0, hq, hf => by
      ext x y
      simp only [weylBitPhases, evalShiftPhaseCircuit, Matrix.one_apply, Matrix.diagonal_apply,
        readReg_zero, mul_zero, Nat.cast_zero, zero_div, Complex.ofReal_zero, Complex.exp_zero]
      by_cases hxy : x = y <;> simp [hxy]
  | q + 1, hq, hf => by
      simp only [weylBitPhases, evalShiftPhaseCircuit_append,
        evalShiftPhaseCircuit_weylBitPhases flag p k q (by omega) (by omega)]
      ext x y
      simp only [evalShiftPhaseCircuit, evalShiftPhaseGate, Matrix.one_mul,
        Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
      by_cases hxy : x = y
      · subst hxy; simp only [↓reduceIte]
        cases hfl : x flag
        · simp
        · simp only [Bool.true_and, ↓reduceIte, readReg_succ, zero_add]
          cases hxq : x ⟨q, by omega⟩
          · simp
          · simp only [Bool.toNat_true, one_mul, ↓reduceIte, ← Complex.exp_add]
            congr 1
            push_cast; ring
      · simp [hxy]

/-- Total qubits for the `poly(log p)` modular Weyl shift+phase circuit on `q = Nat.clog 2 p`
    data qubits (`4 * q + 8` clean ancillas). -/
abbrev weylCircQubits (q : ℕ) : ℕ := q + (4 * q + 8)

/-- Explicit `O(log p)`-gate circuit on `q + (4 * q + 8)` qubits implementing
    `embedWeylUnitary p (weylW p a b)` on `|y, 0^{4q+8}⟩` for ALL `y : Fin q → Bool`
    (acting as `W_{a, b}` on `y < p` and exact **identity** on unused `p ≤ y < 2^q`)! -/
def weylShiftPhaseCircuit (p : ℕ) [Fact p.Prime] (a b : ZMod p) :
    List (ElemShiftPhaseGate (weylCircQubits (Nat.clog 2 p))) :=
  let q := Nat.clog 2 p
  let Q := weylCircQubits q
  let flag : Fin Q := ⟨q, by dsimp [Q, weylCircQubits]; omega⟩
  let workOff : ℕ := q + 1
  -- Step 1: Phase `ω^{a * (b * y + b * (b - 1) * 2⁻¹)}` controlled on `y < p`
  let L_lt := ltConstToggle 0 workOff q p flag (by dsimp [Q, weylCircQubits]; omega)
    (by dsimp [Q, weylCircQubits, workOff]; omega) (by dsimp [workOff]; omega)
    (by dsimp [flag]; omega) (by dsimp [flag, workOff]; omega)
  let c0 : ZMod p := a * (b * (b - 1) * (2 : ZMod p)⁻¹)
  let c1 : ZMod p := a * b
  let phaseBlock : List (ElemShiftPhaseGate Q) :=
    L_lt.map ElemShiftPhaseGate.real ++
    [ElemShiftPhaseGate.phase flag (2 * Real.pi * (c0.val : ℝ) / (p : ℝ))] ++
    weylBitPhases flag p c1.val q (by dsimp [Q, weylCircQubits]; omega) (by dsimp [flag]; omega) ++
    L_lt.reverse.map ElemShiftPhaseGate.real
  -- Step 2: Modular shift `y ↦ (y + b.val) % p` (for `y < p`) / `y` (for `y ≥ p`)
  let shiftBlock : List (ElemShiftPhaseGate Q) :=
    (ctrlModAddInPlace none 0 q q p b.val (by dsimp [Q, weylCircQubits]; omega)
      (by dsimp [Q, weylCircQubits]; omega) (by omega) (fun _ h => by simp at h)).map
      ElemShiftPhaseGate.real
  phaseBlock ++ shiftBlock

lemma weylShiftPhaseCircuit_length_le (p : ℕ) [Fact p.Prime] (a b : ZMod p) :
    (weylShiftPhaseCircuit p a b).length ≤ 250 * Nat.clog 2 p + 150 := by
  unfold weylShiftPhaseCircuit
  simp only [List.length_append, List.length_map, List.length_reverse, List.length_singleton,
    weylBitPhases_length]
  have h1 := ltConstToggle_length_le (Q := weylCircQubits (Nat.clog 2 p))
    0 (Nat.clog 2 p + 1) (Nat.clog 2 p) p ⟨Nat.clog 2 p, by dsimp [weylCircQubits]; omega⟩
    (by dsimp [weylCircQubits]; omega) (by dsimp [weylCircQubits]; omega)
    (by omega) (by dsimp; omega) (by dsimp; omega)
  have h2 := ctrlModAddInPlace_length_le (Q := weylCircQubits (Nat.clog 2 p))
    none 0 (Nat.clog 2 p) (Nat.clog 2 p) p b.val
    (by dsimp [weylCircQubits]; omega) (by dsimp [weylCircQubits]; omega)
    (by omega) (fun _ h => by simp at h)
  omega

/-- Cleanly embed `y : Fin q → Bool` with `a` clean `false` ancillas into `Fin (q + a) → Bool`. -/
def embedBoolClean {q : ℕ} (a : ℕ) (y : Fin q → Bool) : Fin (q + a) → Bool :=
  fun i => if h : i.val < q then y ⟨i.val, h⟩ else false

/-- Exact unitary action of `weylShiftPhaseCircuit p a b` on `|y, 0^{4q+8}⟩` for ALL `y : Fin q → Bool`
    (BOTH `readReg 0 q y < p` AND unused `p ≤ readReg 0 q y < 2^q`)! -/
theorem evalShiftPhaseCircuit_weylShiftPhaseCircuit (p : ℕ) [Fact p.Prime] (_hp_odd : p ≠ 2)
    (a b : ZMod p) (y : Fin (Nat.clog 2 p) → Bool) (s' : Fin (weylCircQubits (Nat.clog 2 p)) → Bool) :
    let q := Nat.clog 2 p
    let yVal := readReg 0 q (by omega) y
    evalShiftPhaseCircuit (weylShiftPhaseCircuit p a b) s' (embedBoolClean (4 * q + 8) y) =
      if yVal < p then
        let yNext : Fin q → Bool := fun r => ((yVal + b.val) % p).testBit r.val
        if s' = embedBoolClean (4 * q + 8) yNext then
          weylPhase p (a * (b * (yVal : ZMod p) + b * (b - 1) * (2 : ZMod p)⁻¹))
        else 0
      else
        if s' = embedBoolClean (4 * q + 8) y then 1 else 0 := by
  intro q yVal
  let Q := weylCircQubits q
  let st0 := embedBoolClean (4 * q + 8) y
  have hpw : p ≤ 2 ^ q := Nat.le_pow_clog (by omega) p
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  have hbp : b.val < p := b.val_lt
  have hst0_clean : ∀ k : Fin (4 * q + 8), st0 ⟨q + k.val, by omega⟩ = false := by
    intro k; simp [st0, embedBoolClean, q]
  have hst0_reg : readReg 0 q (by omega) st0 = yVal := by
    unfold yVal readReg
    refine Finset.sum_congr rfl fun r _ => ?_
    simp [st0, embedBoolClean, q, r.isLt]
  unfold weylShiftPhaseCircuit
  rw [evalShiftPhaseCircuit_append, evalShiftPhaseCircuit_map_real]
  let shiftL := ctrlModAddInPlace (Q := Q) none 0 q q p b.val
    (by dsimp [Q, weylCircQubits]; omega) (by dsimp [Q, weylCircQubits]; omega)
    (by omega) (fun _ h => by simp at h)
  have hshift_cl := ctrlModAddInPlace_classical (Q := Q) none 0 q q p b.val
    (by dsimp [Q, weylCircQubits]; omega) (by dsimp [Q, weylCircQubits]; omega)
    (by omega) (fun _ h => by simp at h)
  rw [evalRealCircuit_of_classical shiftL hshift_cl]
  -- Evaluate the diagonal `phaseBlock` on `st0`!
  let flag : Fin Q := ⟨q, by dsimp [Q, weylCircQubits]; omega⟩
  let L_lt := ltConstToggle (Q := Q) 0 (q + 1) q p flag
    (by dsimp [Q, weylCircQubits]; omega) (by dsimp [Q, weylCircQubits]; omega)
    (by omega) (by dsimp [flag]; omega) (by dsimp [flag]; omega)
  have hL_cl := ltConstToggle_classical (Q := Q) 0 (q + 1) q p flag
    (by dsimp [Q, weylCircQubits]; omega) (by dsimp [Q, weylCircQubits]; omega)
    (by omega) (by dsimp [flag]; omega) (by dsimp [flag]; omega)
  let c0 : ZMod p := a * (b * (b - 1) * (2 : ZMod p)⁻¹)
  let c1 : ZMod p := a * b
  have hphase_mat : ∀ s : Fin Q → Bool,
      evalShiftPhaseCircuit
        (L_lt.map ElemShiftPhaseGate.real ++
          [ElemShiftPhaseGate.phase flag (2 * Real.pi * (c0.val : ℝ) / (p : ℝ))] ++
          weylBitPhases flag p c1.val q (by dsimp [Q, weylCircQubits]; omega) (by dsimp [flag]; omega) ++
          L_lt.reverse.map ElemShiftPhaseGate.real) s st0 =
      if s = st0 then
        if yVal < p then weylPhase p (a * (b * (yVal : ZMod p) + b * (b - 1) * (2 : ZMod p)⁻¹)) else 1
      else 0 := by
    intro s
    simp only [evalShiftPhaseCircuit_append, evalShiftPhaseCircuit_map_real,
      evalRealCircuit_of_classical L_lt hL_cl,
      evalRealCircuit_of_classical L_lt.reverse (fun g hg => hL_cl g (List.mem_reverse.mp hg)),
      evalShiftPhaseCircuit_weylBitPhases]
    have hph1 : evalShiftPhaseCircuit
        [ElemShiftPhaseGate.phase flag (2 * Real.pi * (c0.val : ℝ) / (p : ℝ))] =
        Matrix.diagonal fun st : Fin Q → Bool =>
          if st flag then Complex.exp (Complex.I * ((2 * Real.pi * (c0.val : ℝ) / (p : ℝ) : ℝ) : ℂ)) else 1 := by
      simp [evalShiftPhaseCircuit, evalShiftPhaseGate]
    rw [hph1, ← Matrix.mul_assoc (Matrix.diagonal _)]
    -- Product of diagonal phase matrices:
    set sL := evalClassicalList L_lt st0
    have hsL : sL = Function.update st0 flag (decide (yVal < p)) := by
      have h := ltConstToggle_correct (Q := Q) 0 (q + 1) q p flag
        (by dsimp [Q, weylCircQubits]; omega) (by dsimp [Q, weylCircQubits]; omega)
        (by omega) (by dsimp [flag]; omega) (by dsimp [flag]; omega) hpw st0
        (fun k => by simpa [Nat.add_assoc] using hst0_clean ⟨1 + k.val, by omega⟩)
      have hf0 : st0 flag = false := by simpa [flag] using hst0_clean ⟨0, by omega⟩
      simpa [sL, hf0, hst0_reg] using h
    rw [Matrix.mul_apply]
    -- Inner matrix `M_mid * eval(L_lt)`: collapse right sum over `u = sL`!
    have hmul_inner : ∀ u : Fin Q → Bool,
        ((Matrix.diagonal (fun st : Fin Q → Bool =>
            if st flag then
              Complex.exp (Complex.I * ((2 * Real.pi * ((c1.val * readReg 0 q (by dsimp [Q, weylCircQubits]; omega) st : ℕ) : ℝ) / (p : ℝ) : ℝ) : ℂ))
            else 1) *
          Matrix.diagonal (fun st : Fin Q → Bool =>
            if st flag then
              Complex.exp (Complex.I * ((2 * Real.pi * (c0.val : ℝ) / (p : ℝ) : ℝ) : ℂ))
            else 1)) *
          Matrix.of (fun s' st : Fin Q → Bool => if s' = evalClassicalList L_lt st then (1 : ℂ) else 0)) u st0 =
        if u = sL then
          if sL flag then
            Complex.exp (Complex.I * ((2 * Real.pi * ((c1.val * readReg 0 q (by dsimp [Q, weylCircQubits]; omega) sL : ℕ) : ℝ) / (p : ℝ) : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((2 * Real.pi * (c0.val : ℝ) / (p : ℝ) : ℝ) : ℂ))
          else 1
        else 0 := by
      intro u
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul]
      dsimp only [Matrix.of_apply]
      have hsL_def : evalClassicalList L_lt st0 = sL := rfl
      rw [hsL_def]
      by_cases hu : u = sL
      · subst hu; simp only [↓reduceIte, mul_one]; split_ifs <;> simp
      · simp [hu]
    simp_rw [hmul_inner]
    rw [Finset.sum_eq_single sL]
    · simp only [↓reduceIte, Matrix.of_apply, show evalClassicalList L_lt.reverse sL = st0 from evalClassicalList_reverse L_lt st0]
      by_cases hss : s = st0
      · subst hss; simp only [↓reduceIte, one_mul]
        have hsL_fl : sL flag = decide (yVal < p) := by rw [hsL, Function.update_self]
        have hsL_reg : readReg 0 q (by dsimp [Q, weylCircQubits]; omega) sL = yVal := by
          rw [← hst0_reg]
          exact readReg_eq_of_eq_on 0 q _ fun i h1 h2 => by
            rw [hsL, Function.update_of_ne (by intro h; subst h; dsimp [flag] at h2; omega)]
        rw [hsL_fl, hsL_reg]
        by_cases hlt : yVal < p
        · simp only [hlt, decide_true, ↓reduceIte, ← Complex.exp_add]
          -- Show `exp(I * 2π * (c1.val * yVal + c0.val) / p) = weylPhase p (c1 * yVal + c0)`!
          have harg : (c1 * (yVal : ZMod p) + c0) = a * (b * (yVal : ZMod p) + b * (b - 1) * (2 : ZMod p)⁻¹) := by
            dsimp only [c1, c0]; ring
          rw [← harg]
          set m : ℕ := c1.val * yVal + c0.val
          have hnat : (m : ZMod p) = c1 * (yVal : ZMod p) + c0 := by
            dsimp only [m]; simp
          have hwp : weylPhase p (c1 * (yVal : ZMod p) + c0) =
              Complex.exp (Complex.I * ((2 * Real.pi * (m : ℝ) / (p : ℝ) : ℝ) : ℂ)) := by
            rw [← hnat]
            unfold weylPhase
            have hmod : m = (m : ZMod p).val + p * (m / p) := by
              rw [ZMod.val_natCast]
              exact (Nat.mod_add_div m p).symm
            have hcastC : (m : ℂ) = (((m : ZMod p).val : ℕ) : ℂ) + (p : ℂ) * (((m / p : ℕ) : ℤ) : ℂ) := by
              exact_mod_cast hmod
            have hp_neC : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
            have hexp_eq :
                Complex.I * ((2 * Real.pi * (m : ℝ) / (p : ℝ) : ℝ) : ℂ) =
                (2 * Real.pi * Complex.I * (((m : ZMod p).val : ℕ) : ℂ) / (p : ℂ)) +
                  ((m / p : ℕ) : ℤ) * (2 * Real.pi * Complex.I) := by
              simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_natCast, hcastC]
              field_simp [hp_neC]
            rw [hexp_eq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
          rw [hwp]
          dsimp only [m]
          congr 1; push_cast; ring
        · simp [hlt]
      · simp [hss]
    · intro u _ hu; simp [hu]
    · simp
  rw [Matrix.mul_apply]
  trans (∑ u : Fin Q → Bool,
      (Matrix.of fun s' s => if s' = evalClassicalList shiftL s then (1 : ℂ) else 0) s' u *
      (if u = st0 then
        if yVal < p then weylPhase p (a * (b * (yVal : ZMod p) + b * (b - 1) * (2 : ZMod p)⁻¹)) else 1
      else 0))
  · refine Finset.sum_congr rfl fun u _ => congrArg _ (hphase_mat u)
  rw [Finset.sum_eq_single st0]
  · simp only [↓reduceIte, Matrix.of_apply]
    have hsh := ctrlModAddInPlace_correct (Q := Q) none 0 q q p b.val
      (by dsimp [Q, weylCircQubits]; omega) (by dsimp [Q, weylCircQubits]; omega)
      (by omega) (fun _ h => by simp at h) hp1 hpw hbp st0 hst0_clean
    have hsh_state : evalClassicalList shiftL st0 =
        if yVal < p then embedBoolClean (4 * q + 8) (fun r => ((yVal + b.val) % p).testBit r.val)
        else st0 := by
      funext i
      by_cases hiq : i.val < q
      · have hbit : (evalClassicalList shiftL st0) i =
            (modAddFn p b.val yVal).testBit i.val := by
          have hb1 := readReg_testBit 0 q (by dsimp [Q, weylCircQubits]; omega)
            (evalClassicalList shiftL st0) ⟨i.val, hiq⟩
          dsimp only at hb1
          have hfin : (⟨0 + i.val, by dsimp [Q, weylCircQubits]; omega⟩ : Fin Q) = i := Fin.ext (by dsimp; omega)
          rw [hfin] at hb1
          have h2 := hsh.2
          dsimp only at h2
          rw [← hb1, h2, hst0_reg]
          rfl
        by_cases hlt : yVal < p
        · simp only [hlt, ↓reduceIte, embedBoolClean, q, hiq, ↓reduceDIte]
          simpa [modAddFn, hlt] using hbit
        · simp only [hlt, ↓reduceIte]
          rw [hbit]; simp only [modAddFn, hlt, ↓reduceIte]
          have hb0 := readReg_testBit 0 q (by omega) y ⟨i.val, hiq⟩
          simpa [yVal, st0, embedBoolClean, q, hiq] using hb0
      · have hpres := hsh.1 i (Or.inr (by omega))
        split_ifs
        · rw [hpres]; simp [st0, embedBoolClean, q, hiq]
        · exact hpres
    rw [hsh_state]
    by_cases hlt : yVal < p
    · simp only [hlt, ↓reduceIte]
      by_cases hs' : s' = embedBoolClean (4 * q + 8) (fun r => ((yVal + b.val) % p).testBit r.val)
      · rw [ite_eq_left hs', ite_eq_left hs', one_mul]
      · rw [ite_eq_right hs', ite_eq_right hs', zero_mul]
    · simp only [hlt, ↓reduceIte, mul_one]
      rfl
  · intro u _ hu; simp [hu]
  · simp

/-- Elementary 1/2/3-qubit real orthogonal gate set `{H, X, Z, CNOT, Toffoli, Ry(θ)}` for
    compiling `DickeGate n` counter macros (Item 24, `app_pool_lower.tex:325-335`). -/
inductive ElemRealRyGate (Q : ℕ) where
  | real (g : RealGate Q) : ElemRealRyGate Q
  | ry (t : Fin Q) (θ : ℝ) : ElemRealRyGate Q

/-- Exact real-orthogonal matrix semantics of `ElemRealRyGate Q` on `Fin Q → Bool`:
    `ry t θ` applies `[[cos θ, -sin θ], [sin θ, cos θ]]` on qubit `t`. -/
def evalRealRyGate {Q : ℕ} :
    ElemRealRyGate Q → Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ
  | .real g => evalRealGate g
  | .ry t θ => Matrix.of fun s' s =>
      if ∀ i : Fin Q, i ≠ t → s' i = s i then
        match s' t, s t with
        | false, false => (Real.cos θ : ℂ)
        | false, true  => -(Real.sin θ : ℂ)
        | true,  false => (Real.sin θ : ℂ)
        | true,  true  => (Real.cos θ : ℂ)
      else 0

lemma evalRealRyGate_isReal {Q : ℕ} (g : ElemRealRyGate Q) (s' s : Fin Q → Bool) :
    (evalRealRyGate g s' s).im = 0 := by
  cases g with
  | real rg => exact evalRealGate_real rg s' s
  | ry t θ =>
      dsimp only [evalRealRyGate, Matrix.of_apply]
      split_ifs
      · cases s' t <;> cases s t <;> simp
      · simp

lemma evalRealRyGate_unitary {Q : ℕ} (g : ElemRealRyGate Q) :
    evalRealRyGate g ∈ Matrix.unitaryGroup (Fin Q → Bool) ℂ := by
  cases g with
  | real rg =>
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
      exact evalRealGate_conjTranspose_mul_self rg
  | ry t θ =>
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
      ext x y
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, evalRealRyGate, Matrix.of_apply,
        Matrix.one_apply]
      by_cases hother : ∀ i : Fin Q, i ≠ t → x i = y i
      · let f : Bool → (Fin Q → Bool) := fun b => Function.update x t b
        have hf_inj : Function.Injective f := fun a b h => by
          have := congrFun h t; simpa [f] using this
        have hsum : (∑ z : Fin Q → Bool,
            star (if ∀ i, i ≠ t → z i = x i then
                match z t, x t with
                | false, false => (Real.cos θ : ℂ) | false, true => -(Real.sin θ : ℂ)
                | true, false => (Real.sin θ : ℂ) | true, true => (Real.cos θ : ℂ)
              else 0) *
            (if ∀ i, i ≠ t → z i = y i then
                match z t, y t with
                | false, false => (Real.cos θ : ℂ) | false, true => -(Real.sin θ : ℂ)
                | true, false => (Real.sin θ : ℂ) | true, true => (Real.cos θ : ℂ)
              else 0)) =
            ∑ b : Bool,
              star (match b, x t with
                | false, false => (Real.cos θ : ℂ) | false, true => -(Real.sin θ : ℂ)
                | true, false => (Real.sin θ : ℂ) | true, true => (Real.cos θ : ℂ)) *
              (match b, y t with
                | false, false => (Real.cos θ : ℂ) | false, true => -(Real.sin θ : ℂ)
                | true, false => (Real.sin θ : ℂ) | true, true => (Real.cos θ : ℂ)) := by
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.image f Finset.univ))]
          · rw [Finset.sum_image (fun _ _ _ _ h => hf_inj h)]
            refine Finset.sum_congr rfl fun b _ => ?_
            have h1 : ∀ i, i ≠ t → Function.update x t b i = x i := fun i hi => by simp [hi]
            have h2 : ∀ i, i ≠ t → Function.update x t b i = y i := fun i hi => by simp [hi, hother i hi]
            simp only [f, Function.update_self]
            rw [ite_eq_left h1, ite_eq_left h2]
          · intro z _ hz
            by_cases hzx : ∀ i, i ≠ t → z i = x i
            · exfalso; apply hz; rw [Finset.mem_image]
              refine ⟨z t, Finset.mem_univ _, funext fun i => ?_⟩
              by_cases hit : i = t
              · subst hit; simp [f]
              · simp [f, hit, hzx i hit]
            · simp [hzx]
        rw [hsum]
        have hcs : ((Real.cos θ : ℂ)) ^ 2 + ((Real.sin θ : ℂ)) ^ 2 = 1 := by
          exact_mod_cast Real.cos_sq_add_sin_sq θ
        by_cases hxt : x t = y t
        · have hxy : x = y := funext fun i => if hi : i = t then hi ▸ hxt else hother i hi
          rw [ite_eq_left hxy, hxt]
          cases y t <;> simp [-Complex.ofReal_cos, -Complex.ofReal_sin] <;> linear_combination hcs
        · have hxy : x ≠ y := fun h => hxt (congrFun h t)
          rw [ite_eq_right hxy]
          cases h1 : x t <;> cases h2 : y t <;> simp_all [-Complex.ofReal_cos, -Complex.ofReal_sin] <;> ring
      · have hxy : x ≠ y := fun h => hother (fun i _ => congrFun h i)
        rw [ite_eq_right hxy]
        refine Finset.sum_eq_zero fun z _ => ?_
        by_cases hzx : ∀ i, i ≠ t → z i = x i
        · have hzy : ¬ ∀ i, i ≠ t → z i = y i := fun h => hother (fun i hi => (hzx i hi).symm.trans (h i hi))
          simp [hzy]
        · simp [hzx]

/-- Left-to-right unitary evaluation of an `ElemRealRyGate` circuit. -/
def evalRealRyCircuit {Q : ℕ} :
    List (ElemRealRyGate Q) → Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ
  | [] => 1
  | g :: gs => evalRealRyCircuit gs * evalRealRyGate g

lemma evalRealRyCircuit_append {Q : ℕ} (L₁ L₂ : List (ElemRealRyGate Q)) :
    evalRealRyCircuit (L₁ ++ L₂) = evalRealRyCircuit L₂ * evalRealRyCircuit L₁ := by
  induction L₁ with
  | nil => simp [evalRealRyCircuit]
  | cons g gs ih => simp [evalRealRyCircuit, ih, Matrix.mul_assoc]

lemma evalRealRyCircuit_unitary {Q : ℕ} (L : List (ElemRealRyGate Q)) :
    evalRealRyCircuit L ∈ Matrix.unitaryGroup (Fin Q → Bool) ℂ := by
  induction L with
  | nil => exact Submonoid.one_mem _
  | cons g gs ih => exact Submonoid.mul_mem _ ih (evalRealRyGate_unitary g)

lemma evalRealRyCircuit_map_real {Q : ℕ} (L : List (RealGate Q)) :
    evalRealRyCircuit (L.map ElemRealRyGate.real) = evalRealCircuit L := by
  induction L with
  | nil => rfl
  | cons g gs ih => simp [evalRealRyCircuit, evalRealCircuit, evalRealRyGate, ih]

/-- 4-gate elementary decomposition of 2-qubit controlled `Ry(θ)` into 1-qubit `Ry` + `CNOT`:
    `[CNOT c t, Ry t (-θ/2), CNOT c t, Ry t (θ/2)]`. -/
def ctrlRy1Gates {Q : ℕ} (c t : Fin Q) (hct : c ≠ t) (θ : ℝ) : List (ElemRealRyGate Q) :=
  [ElemRealRyGate.real (RealGate.gateCNOT c t hct),
   ElemRealRyGate.ry t (-(θ / 2)),
   ElemRealRyGate.real (RealGate.gateCNOT c t hct),
   ElemRealRyGate.ry t (θ / 2)]

lemma evalRealRyCircuit_ctrlRy1Gates {Q : ℕ} (c t : Fin Q) (hct : c ≠ t) (θ : ℝ) (s' s : Fin Q → Bool) :
    evalRealRyCircuit (ctrlRy1Gates c t hct θ) s' s =
      if ∀ i : Fin Q, i ≠ t → s' i = s i then
        if s c then
          match s' t, s t with
          | false, false => (Real.cos θ : ℂ)
          | false, true  => -(Real.sin θ : ℂ)
          | true,  false => (Real.sin θ : ℂ)
          | true,  true  => (Real.cos θ : ℂ)
        else if s' t = s t then 1 else 0
      else 0 := by
  -- Evaluate `Ry(θ/2) * CNOT * Ry(-θ/2) * CNOT` on computational basis!
  have hstep : ∀ (α : ℝ) (A : Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ) (x y : Fin Q → Bool),
      (evalRealRyGate (ElemRealRyGate.ry t α) * A) x y =
        (match x t with
         | false => (Real.cos α : ℂ) * A (Function.update x t false) y -
             (Real.sin α : ℂ) * A (Function.update x t true) y
         | true  => (Real.sin α : ℂ) * A (Function.update x t false) y +
             (Real.cos α : ℂ) * A (Function.update x t true) y) := by
    intro α A x y
    rw [Matrix.mul_apply]
    let f : Bool → (Fin Q → Bool) := fun b => Function.update x t b
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.image f Finset.univ))]
    · rw [Finset.sum_image (fun a b _ _ h => by have := congrFun h t; simpa [f] using this)]
      simp only [Fintype.sum_bool, evalRealRyGate, Matrix.of_apply, f]
      have h1 : ∀ i, i ≠ t → x i = Function.update x t false i := fun i hi => by simp [hi]
      have h2 : ∀ i, i ≠ t → x i = Function.update x t true i := fun i hi => by simp [hi]
      simp only [Function.update_self]
      rw [ite_eq_left h1, ite_eq_left h2]
      cases x t <;> ring
    · intro z _ hz
      by_cases hxz : ∀ i, i ≠ t → x i = z i
      · exfalso; apply hz; rw [Finset.mem_image]
        exact ⟨z t, Finset.mem_univ _, funext fun i => if hi : i = t then by simp [f, hi] else by simp [f, hi, hxz i hi]⟩
      · simp [evalRealRyGate, hxz]
  have hcnot_l : ∀ (A : Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ) (x y : Fin Q → Bool),
      (evalRealGate (RealGate.gateCNOT c t hct) * A) x y =
        A ((RealGate.gateCNOT c t hct).classicalAct x) y := by
    intro A x y
    rw [Matrix.mul_apply]
    simp only [evalRealGate, Matrix.of_apply]
    rw [Finset.sum_eq_single ((RealGate.gateCNOT c t hct).classicalAct x)]
    · rw [ite_eq_left ((RealGate.gateCNOT c t hct).classicalAct_invol x).symm, one_mul]
    · intro z _ hz
      have hne : x ≠ (RealGate.gateCNOT c t hct).classicalAct z := fun h => hz (by
        rw [h, (RealGate.gateCNOT c t hct).classicalAct_invol])
      simp [hne]
    · simp
  simp only [ctrlRy1Gates, evalRealRyCircuit, Matrix.one_mul, Matrix.mul_assoc]
  change (evalRealRyGate (ElemRealRyGate.ry t (θ / 2)) *
    (evalRealGate (RealGate.gateCNOT c t hct) *
      (evalRealRyGate (ElemRealRyGate.ry t (-(θ / 2))) *
        evalRealGate (RealGate.gateCNOT c t hct)))) s' s = _
  rw [hstep (θ / 2), hcnot_l, hcnot_l, hstep (-(θ / 2)), hstep (-(θ / 2))]
  have hcos_neg : Real.cos (-(θ / 2)) = Real.cos (θ / 2) := Real.cos_neg _
  have hsin_neg : Real.sin (-(θ / 2)) = -Real.sin (θ / 2) := Real.sin_neg _
  have hcos_dbl : Real.cos (θ / 2) * Real.cos (θ / 2) - Real.sin (θ / 2) * Real.sin (θ / 2) = Real.cos θ := by
    have h := Real.cos_add (θ / 2) (θ / 2); rw [add_halves] at h; exact h.symm
  have hsin_dbl : 2 * Real.sin (θ / 2) * Real.cos (θ / 2) = Real.sin θ := by
    have h := Real.sin_add (θ / 2) (θ / 2); rw [add_halves] at h; linarith
  have hcs_sq : Real.cos (θ / 2) * Real.cos (θ / 2) + Real.sin (θ / 2) * Real.sin (θ / 2) = 1 := by
    have := Real.cos_sq_add_sin_sq (θ / 2); nlinarith
  have hact_f : ∀ b : Bool,
      (RealGate.gateCNOT c t hct).classicalAct (Function.update s' t b) =
        Function.update s' t (xor b (s' c)) := fun b => by
    funext i; dsimp [RealGate.classicalAct]
    by_cases hi : i = t
    · subst hi; simp [hct]
    · simp [hi]
  simp only [hact_f, Function.update_self, Function.update_idem, hcos_neg, hsin_neg,
    evalRealGate, Matrix.of_apply]
  by_cases hother : ∀ i : Fin Q, i ≠ t → s' i = s i
  · rw [ite_eq_left hother]
    have hsc : s' c = s c := hother c hct
    have heq_iff : ∀ b : Bool,
        (Function.update s' t b = (RealGate.gateCNOT c t hct).classicalAct s) ↔ b = xor (s t) (s c) := by
      intro b; constructor
      · intro h; have := congrFun h t; simpa [RealGate.classicalAct] using this
      · intro hb; funext i
        by_cases hi : i = t
        · subst hi; simpa [RealGate.classicalAct] using hb
        · simp [RealGate.classicalAct, hi, hother i hi]
    simp only [heq_iff, hsc]
    have hcos_dblC : (Real.cos (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ) -
        (Real.sin (θ / 2) : ℂ) * (Real.sin (θ / 2) : ℂ) = (Real.cos θ : ℂ) := by exact_mod_cast hcos_dbl
    have hsin_dblC : 2 * (Real.sin (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ) = (Real.sin θ : ℂ) := by
      exact_mod_cast hsin_dbl
    have hcs_sqC : (Real.cos (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ) +
        (Real.sin (θ / 2) : ℂ) * (Real.sin (θ / 2) : ℂ) = 1 := by exact_mod_cast hcs_sq
    generalize θ / 2 = α at hcos_dblC hsin_dblC hcs_sqC ⊢
    cases s c <;> cases s' t <;> cases s t <;>
      simp only [Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true,
        Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte,
        mul_one, mul_zero, add_zero, zero_add, sub_zero, zero_sub,
        neg_neg, mul_neg, Complex.ofReal_neg] <;>
      first | ring1 | linear_combination hcos_dblC | linear_combination hsin_dblC |
        linear_combination -hsin_dblC | linear_combination hcs_sqC
  · rw [ite_eq_right hother]
    have hne : ∀ b : Bool, Function.update s' t b ≠ (RealGate.gateCNOT c t hct).classicalAct s := by
      intro b h; apply hother; intro i hi
      have := congrFun h i; simpa [RealGate.classicalAct, hi] using this
    cases s' t <;> cases s' c <;> simp [hne]

/-- Real angle `θ` with `cos θ = c` and `sin θ = s` whenever `c^2 + s^2 = 1`. -/
def angleOfCosSin (c s : ℝ) : ℝ := Complex.arg ((c : ℂ) + (s : ℂ) * Complex.I)

lemma cos_sin_angleOfCosSin {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    Real.cos (angleOfCosSin c s) = c ∧ Real.sin (angleOfCosSin c s) = s := by
  set z : ℂ := (c : ℂ) + (s : ℂ) * Complex.I
  have hnorm : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    have hre : z.re = c := by simp [z]
    have him : z.im = s := by simp [z]
    rw [hre, him, ← sq, ← sq, hcs, Real.sqrt_one]
  refine ⟨?_, ?_⟩
  · have h := Complex.cos_arg (show z ≠ 0 by intro h0; rw [h0, norm_zero] at hnorm; norm_num at hnorm)
    have hre : z.re = c := by simp [z]
    rw [angleOfCosSin, h, hre, hnorm, div_one]
  · have h := Complex.sin_arg z
    have him : z.im = s := by simp [z]
    rw [angleOfCosSin, h, him, hnorm, div_one]

/-- Qubit register width for elementary Dicke circuit compilation:
    `[0, n)` = data qubits `x`,
    `[n, n + w)` = binary counter `r` (`w = Nat.clog 2 (n + 1)`),
    `[n + w, n + 5 * w + 8)` = `4 * w + 8` clean ancillas (restored to `|0⟩`). -/
abbrev dickeElemQubits (n : ℕ) : ℕ := n + Nat.clog 2 (n + 1) + (4 * Nat.clog 2 (n + 1) + 8)

/-- Compile a single `DickeGate n` macro into elementary 1/2/3-qubit `{H, X, Z, CNOT, Toffoli, Ry}`
    gates on `dickeElemQubits n` qubits, acting identically to `DickeGate.toMatrix` on
    `QubitVec n × Fin (n + 1)` AND as the **EXACT IDENTITY** on every unused counter encoding
    `n + 1 ≤ r < 2 ^ (Nat.clog 2 (n + 1))`! -/
def compileDickeGate (n : ℕ) : DickeGate n → List (ElemRealRyGate (dickeElemQubits n))
  | .initCounter r₀ =>
      let w := Nat.clog 2 (n + 1)
      (ctrlModAddInPlace none n (n + w) w (n + 1) r₀.val
        (by dsimp [dickeElemQubits]; omega) (by dsimp [dickeElemQubits]; omega) (by omega)
        (fun _ h => by simp at h)).map ElemRealRyGate.real
  | .ctrlRy j r_ctrl c s _ =>
      let w := Nat.clog 2 (n + 1)
      let Q := dickeElemQubits n
      let qFlag : Fin Q := ⟨n + w, by dsimp [Q, dickeElemQubits]; omega⟩
      let ancOff := n + w + 1
      let eqG := eqConstToggle n ancOff w r_ctrl.val qFlag
        (by dsimp [Q, dickeElemQubits]; omega) (by dsimp [Q, dickeElemQubits, ancOff]; omega)
        (by dsimp [ancOff]; omega) (by dsimp [qFlag]; omega) (by dsimp [qFlag, ancOff]; omega)
      eqG.map ElemRealRyGate.real ++
        ctrlRy1Gates qFlag ⟨j.val, by dsimp [Q, dickeElemQubits]; omega⟩
          (by intro h; have := congrArg Fin.val h; dsimp [qFlag] at this; omega)
          (angleOfCosSin c s) ++
        eqG.reverse.map ElemRealRyGate.real
  | .decCounterIfOne j =>
      let w := Nat.clog 2 (n + 1)
      let Q := dickeElemQubits n
      let qj : Fin Q := ⟨j.val, by dsimp [Q, dickeElemQubits]; omega⟩
      (ctrlModAddInPlace (some qj) n (n + w) w (n + 1) n
        (by dsimp [Q, dickeElemQubits]; omega) (by dsimp [Q, dickeElemQubits]; omega) (by omega)
        (fun c hc => by
          have hce : c = qj := Option.some.inj hc.symm
          subst hce; dsimp [qj]; omega)).map ElemRealRyGate.real

lemma compileDickeGate_length_le (n : ℕ) (g : DickeGate n) :
    (compileDickeGate n g).length ≤ 233 * Nat.clog 2 (n + 1) + 140 := by
  cases g with
  | initCounter r₀ =>
      simp only [compileDickeGate, List.length_map]
      exact ctrlModAddInPlace_length_le ..
  | ctrlRy j r_ctrl c s hcs =>
      simp only [compileDickeGate, List.length_append, List.length_map, List.length_reverse,
        ctrlRy1Gates, List.length_cons, List.length_nil]
      have h := eqConstToggle_length_le (Q := dickeElemQubits n) n (n + Nat.clog 2 (n + 1) + 1)
        (Nat.clog 2 (n + 1)) r_ctrl.val ⟨n + Nat.clog 2 (n + 1), by dsimp [dickeElemQubits]; omega⟩
        (by dsimp [dickeElemQubits]; omega) (by dsimp [dickeElemQubits]; omega)
        (by omega) (by dsimp; omega) (by dsimp; omega)
      omega
  | decCounterIfOne j =>
      simp only [compileDickeGate, List.length_map]
      exact ctrlModAddInPlace_length_le ..

/-- Encode `(x, r)` (`x : QubitVec n`, `r : ℕ`, `r < 2^w`) into `Fin (dickeElemQubits n) → Bool`
    with all `4 * w + 8` scratch ancillas set cleanly to `false`. -/
def embedDickeState (n : ℕ) (x : QubitVec n) (r : ℕ) : Fin (dickeElemQubits n) → Bool :=
  let w := Nat.clog 2 (n + 1)
  fun i =>
    if h1 : i.val < n then qubitEquivBool (x ⟨i.val, h1⟩)
    else if i.val < n + w then r.testBit (i.val - n)
    else false

lemma embedDickeState_injective (n : ℕ) {x₁ x₂ : QubitVec n} {r₁ r₂ : ℕ}
    (hr₁ : r₁ < 2 ^ Nat.clog 2 (n + 1)) (hr₂ : r₂ < 2 ^ Nat.clog 2 (n + 1))
    (h : embedDickeState n x₁ r₁ = embedDickeState n x₂ r₂) :
    x₁ = x₂ ∧ r₁ = r₂ := by
  let w := Nat.clog 2 (n + 1)
  constructor
  · funext j
    have hj := congrFun h ⟨j.val, by dsimp [dickeElemQubits]; omega⟩
    simp only [embedDickeState, j.isLt, ↓reduceDIte] at hj
    exact qubitEquivBool.injective hj
  · apply Nat.eq_of_testBit_eq; intro k
    by_cases hk : k < w
    · have hk' := congrFun h ⟨n + k, by dsimp [dickeElemQubits]; omega⟩
      have h1 : ¬ (n + k < n) := by omega
      have h2 : n + k < n + Nat.clog 2 (n + 1) := by dsimp [w] at hk; omega
      simp only [embedDickeState, h1, ↓reduceDIte, h2, ↓reduceIte, Nat.add_sub_cancel_left] at hk'
      exact hk'
    · rw [Nat.testBit_lt_two_pow (hr₁.trans_le (Nat.pow_le_pow_right (by omega) (by omega))),
        Nat.testBit_lt_two_pow (hr₂.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))]

/-- **Exact unitary simulation of EVERY `DickeGate n` by `compileDickeGate n g`** on both:
    1. All valid states `(x, r) ∈ QubitVec n × Fin (n + 1)` (exact match with `g.toMatrix` and clean
       ancillas!), AND
    2. All unused binary counter encodings `n + 1 ≤ r < 2 ^ (Nat.clog 2 (n + 1))` (exact identity
       with clean ancillas!). -/
theorem evalRealRyCircuit_compileDickeGate (n : ℕ) (g : DickeGate n) :
    (∀ (x : QubitVec n) (r : Fin (n + 1)) (s' : Fin (dickeElemQubits n) → Bool),
      evalRealRyCircuit (compileDickeGate n g) s' (embedDickeState n x r.val) =
        ∑ y : QubitVec n, ∑ r' : Fin (n + 1),
          if s' = embedDickeState n y r'.val then g.toMatrix (y, r') (x, r) else 0) ∧
    (∀ (x : QubitVec n) (r : ℕ), n + 1 ≤ r → r < 2 ^ Nat.clog 2 (n + 1) →
      ∀ s' : Fin (dickeElemQubits n) → Bool,
        evalRealRyCircuit (compileDickeGate n g) s' (embedDickeState n x r) =
          if s' = embedDickeState n x r then 1 else 0) := by
  let w := Nat.clog 2 (n + 1)
  have hnw : n + 1 ≤ 2 ^ w := Nat.le_pow_clog (by omega) (n + 1)
  have hread : ∀ (x : QubitVec n) (r : ℕ), r < 2 ^ w →
      readReg n w (by dsimp [dickeElemQubits]; omega) (embedDickeState n x r) = r := by
    intro x r hr
    rw [readReg_eq_iff_bits n w (by dsimp [dickeElemQubits]; omega) _ hr]
    intro k
    have h1 : ¬ (n + k.val < n) := by omega
    have h2 : n + k.val < n + w := by omega
    simp [embedDickeState, w, h1, h2]
  have hclean : ∀ (x : QubitVec n) (r : ℕ) (k : Fin (4 * w + 8)),
      embedDickeState n x r ⟨n + w + k.val, by dsimp [dickeElemQubits]; omega⟩ = false := by
    intro x r k
    have h1 : ¬ (n + w + k.val < n) := by omega
    have h2 : ¬ (n + w + k.val < n + w) := by omega
    simp [embedDickeState, w, h1, h2]
  cases g with
  | initCounter r₀ =>
      have hcl := ctrlModAddInPlace_classical (Q := dickeElemQubits n) none n (n + w) w (n + 1) r₀.val
        (by dsimp [dickeElemQubits]; omega) (by dsimp [dickeElemQubits]; omega) (by omega)
        (fun _ h => by simp at h)
      have hact : ∀ (x : QubitVec n) (r : ℕ), r < 2 ^ w →
          evalClassicalList (ctrlModAddInPlace (Q := dickeElemQubits n) none n (n + w) w (n + 1) r₀.val
            (by dsimp [dickeElemQubits]; omega) (by dsimp [dickeElemQubits]; omega) (by omega)
            (fun _ h => by simp at h)) (embedDickeState n x r) =
          embedDickeState n x (modAddFn (n + 1) r₀.val r) := by
        intro x r hr
        have hc := ctrlModAddInPlace_correct (Q := dickeElemQubits n) none n (n + w) w (n + 1) r₀.val
          (by dsimp [dickeElemQubits]; omega) (by dsimp [dickeElemQubits]; omega) (by omega)
          (fun _ h => by simp at h) (by omega) hnw r₀.isLt (embedDickeState n x r) (hclean x r)
        funext i
        by_cases hi : n ≤ i.val ∧ i.val < n + w
        · have hbit := readReg_testBit n w (by dsimp [dickeElemQubits]; omega)
            (evalClassicalList (ctrlModAddInPlace (Q := dickeElemQubits n) none n (n + w) w (n + 1) r₀.val
              (by dsimp [dickeElemQubits]; omega) (by dsimp [dickeElemQubits]; omega) (by omega)
              (fun _ h => by simp at h)) (embedDickeState n x r)) ⟨i.val - n, by omega⟩
          have hfin : (⟨n + (i.val - n), by dsimp [dickeElemQubits]; omega⟩ : Fin (dickeElemQubits n)) = i :=
            Fin.ext (by dsimp; omega)
          rw [hfin] at hbit
          have h2 := hc.2; dsimp only at h2
          rw [← hbit, h2, hread x r hr]
          have h1 : ¬ (i.val < n) := by omega
          have h2' : i.val < n + w := by omega
          simp [embedDickeState, w, h1, h2']
        · rw [hc.1 i (by omega)]
          by_cases h1 : i.val < n
          · simp [embedDickeState, h1]
          · have h2 : ¬ (i.val < n + w) := by omega
            simp [embedDickeState, w, h1, h2]
      constructor
      · intro x r s'
        simp only [compileDickeGate, evalRealRyCircuit_map_real]
        rw [evalRealCircuit_of_classical _ hcl]
        simp only [Matrix.of_apply, hact x r.val (lt_of_lt_of_le r.isLt hnw)]
        have hmod : modAddFn (n + 1) r₀.val r.val = (r + r₀).val := by
          simp [modAddFn, r.isLt, Fin.val_add]
        rw [hmod]
        rw [Finset.sum_eq_single x]
        · rw [Finset.sum_eq_single (r + r₀)]
          · simp [DickeGate.toMatrix]
          · intro r' _ hr'; simp [DickeGate.toMatrix, hr']
          · simp
        · intro y _ hy
          refine Finset.sum_eq_zero fun r' _ => ?_
          simp [DickeGate.toMatrix, hy]
        · simp
      · intro x r hr_ge hr_lt s'
        simp only [compileDickeGate, evalRealRyCircuit_map_real]
        rw [evalRealCircuit_of_classical _ hcl]
        simp only [Matrix.of_apply, hact x r hr_lt]
        have hmod : modAddFn (n + 1) r₀.val r = r := by simp [modAddFn, show ¬ r < n + 1 by omega]
        rw [hmod]
  | decCounterIfOne j =>
      let qj : Fin (dickeElemQubits n) := ⟨j.val, by dsimp [dickeElemQubits]; omega⟩
      have hcl := ctrlModAddInPlace_classical (Q := dickeElemQubits n) (some qj) n (n + w) w (n + 1) n
        (by dsimp [dickeElemQubits]; omega) (by dsimp [dickeElemQubits]; omega) (by omega)
        (fun c hc => by have : c = qj := Option.some.inj hc.symm; subst this; dsimp [qj]; omega)
      have hact : ∀ (x : QubitVec n) (r : ℕ), r < 2 ^ w →
          evalClassicalList (ctrlModAddInPlace (Q := dickeElemQubits n) (some qj) n (n + w) w (n + 1) n
            (by dsimp [dickeElemQubits]; omega) (by dsimp [dickeElemQubits]; omega) (by omega)
            (fun c hc => by have : c = qj := Option.some.inj hc.symm; subst this; dsimp [qj]; omega))
            (embedDickeState n x r) =
          embedDickeState n x (if x j = 1 then modAddFn (n + 1) n r else r) := by
        intro x r hr
        have hc := ctrlModAddInPlace_correct (Q := dickeElemQubits n) (some qj) n (n + w) w (n + 1) n
          (by dsimp [dickeElemQubits]; omega) (by dsimp [dickeElemQubits]; omega) (by omega)
          (fun c hc => by have : c = qj := Option.some.inj hc.symm; subst this; dsimp [qj]; omega)
          (by omega) hnw (by omega) (embedDickeState n x r) (hclean x r)
        have hqj_val : embedDickeState n x r qj = decide (x j = 1) := by
          simp only [embedDickeState, qj, j.isLt, ↓reduceDIte]
          generalize x j = b; fin_cases b <;> decide
        funext i
        by_cases hi : n ≤ i.val ∧ i.val < n + w
        · have hbit := readReg_testBit n w (by dsimp [dickeElemQubits]; omega)
            (evalClassicalList (ctrlModAddInPlace (Q := dickeElemQubits n) (some qj) n (n + w) w (n + 1) n
              (by dsimp [dickeElemQubits]; omega) (by dsimp [dickeElemQubits]; omega) (by omega)
              (fun c hc => by have : c = qj := Option.some.inj hc.symm; subst this; dsimp [qj]; omega))
              (embedDickeState n x r)) ⟨i.val - n, by omega⟩
          have hfin : (⟨n + (i.val - n), by dsimp [dickeElemQubits]; omega⟩ : Fin (dickeElemQubits n)) = i :=
            Fin.ext (by dsimp; omega)
          rw [hfin] at hbit
          have h2 := hc.2; dsimp only at h2
          rw [← hbit, h2]
          simp only [hqj_val, hread x r hr]
          have h1 : ¬ (i.val < n) := by omega
          have h2' : i.val < n + w := by omega
          simp only [embedDickeState, w, h1, ↓reduceDIte, h2', ↓reduceIte]
          by_cases hx1 : x j = 1 <;> simp [hx1]
        · rw [hc.1 i (by omega)]
          by_cases h1 : i.val < n
          · simp [embedDickeState, h1]
          · have h2 : ¬ (i.val < n + w) := by omega
            simp [embedDickeState, w, h1, h2]
      constructor
      · intro x r s'
        simp only [compileDickeGate, evalRealRyCircuit_map_real]
        rw [evalRealCircuit_of_classical _ hcl]
        simp only [Matrix.of_apply, hact x r.val (lt_of_lt_of_le r.isLt hnw)]
        have hmod : (if x j = 1 then modAddFn (n + 1) n r.val else r.val) =
            (if x j = 1 then r - 1 else r).val := by
          by_cases hx1 : x j = 1
          · simp only [hx1, ↓reduceIte, modAddFn, r.isLt]
            have hsub : (r - 1 : Fin (n + 1)).val = (r.val + n) % (n + 1) := by
              rw [Fin.val_sub]
              have h1v : (1 : Fin (n + 1)).val = 1 % (n + 1) := rfl
              rw [h1v]
              by_cases hn0 : n = 0
              · subst hn0; omega
              · rw [Nat.mod_eq_of_lt (by omega : 1 < n + 1)]
                congr 1; omega
            exact hsub.symm
          · simp [hx1]
        rw [hmod]
        rw [Finset.sum_eq_single x]
        · rw [Finset.sum_eq_single (if x j = 1 then r - 1 else r)]
          · simp [DickeGate.toMatrix]
          · intro r' _ hr'; simp [DickeGate.toMatrix, hr']
          · simp
        · intro y _ hy
          refine Finset.sum_eq_zero fun r' _ => ?_
          simp [DickeGate.toMatrix, hy]
        · simp
      · intro x r hr_ge hr_lt s'
        simp only [compileDickeGate, evalRealRyCircuit_map_real]
        rw [evalRealCircuit_of_classical _ hcl]
        simp only [Matrix.of_apply, hact x r hr_lt]
        have hmod : (if x j = 1 then modAddFn (n + 1) n r else r) = r := by
          simp [modAddFn, show ¬ r < n + 1 by omega]
        rw [hmod]
  | ctrlRy j r_ctrl c s hcs =>
      let Q := dickeElemQubits n
      let qFlag : Fin Q := ⟨n + w, by dsimp [Q, dickeElemQubits]; omega⟩
      let qj : Fin Q := ⟨j.val, by dsimp [Q, dickeElemQubits]; omega⟩
      have hne_fj : qFlag ≠ qj := by intro h; have := congrArg Fin.val h; dsimp [qFlag, qj] at this; omega
      let eqG := eqConstToggle (Q := Q) n (n + w + 1) w r_ctrl.val qFlag
        (by dsimp [Q, dickeElemQubits]; omega) (by dsimp [Q, dickeElemQubits]; omega)
        (by omega) (by dsimp [qFlag]; omega) (by dsimp [qFlag]; omega)
      have heq_cl := eqConstToggle_classical (Q := Q) n (n + w + 1) w r_ctrl.val qFlag
        (by dsimp [Q, dickeElemQubits]; omega) (by dsimp [Q, dickeElemQubits]; omega)
        (by omega) (by dsimp [qFlag]; omega) (by dsimp [qFlag]; omega)
      have hθ := cos_sin_angleOfCosSin hcs
      have hgen : ∀ (x : QubitVec n) (r : ℕ), r < 2 ^ w → ∀ s' : Fin Q → Bool,
          evalRealRyCircuit (compileDickeGate n (DickeGate.ctrlRy j r_ctrl c s hcs)) s'
            (embedDickeState n x r) =
          if r = r_ctrl.val then
            if s' = embedDickeState n x r then (c : ℂ)
            else if s' = embedDickeState n (flipBit j x) r then
              (if x j = 0 then (s : ℂ) else (-s : ℂ))
            else 0
          else if s' = embedDickeState n x r then 1 else 0 := by
        intro x r hr s'
        simp only [compileDickeGate, evalRealRyCircuit_append, evalRealRyCircuit_map_real]
        rw [evalRealCircuit_of_classical eqG heq_cl,
          evalRealCircuit_of_classical eqG.reverse (fun g hg => heq_cl g (List.mem_reverse.mp hg))]
        have hst1 : evalClassicalList eqG (embedDickeState n x r) =
            Function.update (embedDickeState n x r) qFlag (decide (r = r_ctrl.val)) := by
          have hc := eqConstToggle_correct (Q := Q) n (n + w + 1) w r_ctrl.val qFlag
            (by dsimp [Q, dickeElemQubits]; omega) (by dsimp [Q, dickeElemQubits]; omega)
            (by omega) (by dsimp [qFlag]; omega) (by dsimp [qFlag]; omega)
            (lt_of_lt_of_le r_ctrl.isLt hnw) (embedDickeState n x r)
            (fun k => by simpa [Nat.add_assoc] using hclean x r ⟨1 + k.val, by omega⟩)
          have hf0 : embedDickeState n x r qFlag = false := by simpa [qFlag] using hclean x r ⟨0, by omega⟩
          simpa [hf0, hread x r hr] using hc
        have hst1_flip : evalClassicalList eqG (embedDickeState n (flipBit j x) r) =
            Function.update (embedDickeState n (flipBit j x) r) qFlag (decide (r = r_ctrl.val)) := by
          have hc := eqConstToggle_correct (Q := Q) n (n + w + 1) w r_ctrl.val qFlag
            (by dsimp [Q, dickeElemQubits]; omega) (by dsimp [Q, dickeElemQubits]; omega)
            (by omega) (by dsimp [qFlag]; omega) (by dsimp [qFlag]; omega)
            (lt_of_lt_of_le r_ctrl.isLt hnw) (embedDickeState n (flipBit j x) r)
            (fun k => by simpa [Nat.add_assoc] using hclean (flipBit j x) r ⟨1 + k.val, by omega⟩)
          have hf0 : embedDickeState n (flipBit j x) r qFlag = false := by
            simpa [qFlag] using hclean (flipBit j x) r ⟨0, by omega⟩
          simpa [hf0, hread (flipBit j x) r hr] using hc
        have hrev_x : evalClassicalList eqG.reverse
            (Function.update (embedDickeState n x r) qFlag (decide (r = r_ctrl.val))) =
            embedDickeState n x r := by
          rw [← hst1, evalClassicalList_reverse]
        have hrev_fl : evalClassicalList eqG.reverse
            (Function.update (embedDickeState n (flipBit j x) r) qFlag (decide (r = r_ctrl.val))) =
            embedDickeState n (flipBit j x) r := by
          rw [← hst1_flip, evalClassicalList_reverse]
        set st1 := Function.update (embedDickeState n x r) qFlag (decide (r = r_ctrl.val))
        have hfl_upd : Function.update st1 qj (!st1 qj) =
            Function.update (embedDickeState n (flipBit j x) r) qFlag (decide (r = r_ctrl.val)) := by
          funext i
          by_cases hif : i = qFlag
          · subst hif; simp [st1, hne_fj]
          · by_cases hij : i = qj
            · subst hij
              simp only [Function.update_self, Function.update_of_ne hif, st1, embedDickeState,
                qj, j.isLt, ↓reduceDIte, flipBit]
              generalize x j = b; fin_cases b <;> decide
            · simp only [Function.update_of_ne hij, Function.update_of_ne hif, st1, embedDickeState]
              by_cases h1 : i.val < n
              · simp only [h1, ↓reduceDIte, flipBit]
                have hne_ij : (⟨i.val, h1⟩ : Fin n) ≠ j := fun h => hij (Fin.ext (by simpa [qj] using congrArg Fin.val h))
                simp [hne_ij]
              · simp [h1]
        rw [Matrix.mul_apply]
        have hright : ∀ u : Fin Q → Bool,
            (evalRealRyCircuit (ctrlRy1Gates qFlag qj hne_fj (angleOfCosSin c s)) *
              Matrix.of (fun s'' st => if s'' = evalClassicalList eqG st then (1 : ℂ) else 0)) u
              (embedDickeState n x r) =
            evalRealRyCircuit (ctrlRy1Gates qFlag qj hne_fj (angleOfCosSin c s)) u st1 := by
          intro u
          rw [Matrix.mul_apply]
          rw [Finset.sum_eq_single st1]
          · simp only [Matrix.of_apply, hst1, st1, ↓reduceIte, mul_one]
          · intro v _ hv; simp only [Matrix.of_apply, hst1, st1, hv, ↓reduceIte, mul_zero]
          · simp
        trans (∑ u : Fin Q → Bool,
            (Matrix.of fun s'' u => if s'' = evalClassicalList eqG.reverse u then (1 : ℂ) else 0) s' u *
            evalRealRyCircuit (ctrlRy1Gates qFlag qj hne_fj (angleOfCosSin c s)) u st1)
        · exact Finset.sum_congr rfl fun u _ => congrArg _ (hright u)
        -- Only `u = st1` and `u = Function.update st1 qj (!st1 qj)` have nonzero `ctrlRy1Gates` entry!
        set st1' := Function.update st1 qj (!st1 qj)
        have hne_st : st1' ≠ st1 := fun h => by
          have := congrFun h qj; simp [st1'] at this
        have hsum2 : (∑ u : Fin Q → Bool,
              (Matrix.of fun s'' u => if s'' = evalClassicalList eqG.reverse u then (1 : ℂ) else 0) s' u *
              evalRealRyCircuit (ctrlRy1Gates qFlag qj hne_fj (angleOfCosSin c s)) u st1) =
            (if s' = evalClassicalList eqG.reverse st1 then (1 : ℂ) else 0) *
              evalRealRyCircuit (ctrlRy1Gates qFlag qj hne_fj (angleOfCosSin c s)) st1 st1 +
            (if s' = evalClassicalList eqG.reverse st1' then (1 : ℂ) else 0) *
              evalRealRyCircuit (ctrlRy1Gates qFlag qj hne_fj (angleOfCosSin c s)) st1' st1 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ st1)]
          have hmem : st1' ∈ Finset.univ.erase st1 := Finset.mem_erase.mpr ⟨hne_st, Finset.mem_univ _⟩
          rw [← Finset.add_sum_erase _ _ hmem]
          have hrest : ∑ u ∈ (Finset.univ.erase st1).erase st1',
              (Matrix.of fun s'' u => if s'' = evalClassicalList eqG.reverse u then (1 : ℂ) else 0) s' u *
              evalRealRyCircuit (ctrlRy1Gates qFlag qj hne_fj (angleOfCosSin c s)) u st1 = 0 := by
            refine Finset.sum_eq_zero fun u hu => ?_
            have hu1 : u ≠ st1' := (Finset.mem_erase.mp hu).1
            have hu0 : u ≠ st1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
            have hnot : ¬ ∀ i, i ≠ qj → u i = st1 i := by
              intro hall
              cases hq : u qj == st1 qj
              · apply hu1; funext i
                by_cases hi : i = qj
                · subst hi; simp only [st1', Function.update_self]
                  cases huq : u qj <;> cases hsq : st1 qj <;> simp_all
                · simp [st1', hi, hall i hi]
              · apply hu0; funext i
                by_cases hi : i = qj
                · subst hi; exact beq_iff_eq.mp hq
                · exact hall i hi
            rw [evalRealRyCircuit_ctrlRy1Gates, ite_eq_right hnot, mul_zero]
          rw [hrest, add_zero]; rfl
        rw [hsum2, hrev_x, hfl_upd, hrev_fl,
          evalRealRyCircuit_ctrlRy1Gates, evalRealRyCircuit_ctrlRy1Gates]
        have hall1 : ∀ i, i ≠ qj → st1 i = st1 i := fun _ _ => rfl
        have hall2 : ∀ i, i ≠ qj →
            Function.update (embedDickeState n (flipBit j x) r) qFlag (decide (r = r_ctrl.val)) i = st1 i := by
          intro i hi; rw [← hfl_upd]; exact Function.update_of_ne hi _ _
        rw [ite_eq_left hall1, ite_eq_left hall2]
        have hfl_eq : st1 qFlag = decide (r = r_ctrl.val) := by simp [st1]
        have hqj_val : st1 qj = qubitEquivBool (x j) := by
          simp [st1, hne_fj.symm, embedDickeState, qj, j.isLt]
        have hqj_fl : Function.update (embedDickeState n (flipBit j x) r) qFlag (decide (r = r_ctrl.val)) qj =
            !(qubitEquivBool (x j)) := by
          rw [← hfl_upd]; dsimp only [st1']; rw [Function.update_self, hqj_val]
        rw [hfl_eq, hqj_val, hqj_fl, hθ.1, hθ.2]
        have hne_emb : embedDickeState n (flipBit j x) r ≠ embedDickeState n x r := fun h =>
          flipBit_ne j x (embedDickeState_injective n hr hr h).1
        by_cases hrc : r = r_ctrl.val
        · subst hrc
          simp only [decide_true, ↓reduceIte]
          by_cases hs1 : s' = embedDickeState n x r_ctrl.val
          · subst hs1
            simp only [↓reduceIte, hne_emb.symm, one_mul, zero_mul, add_zero]
            generalize x j = b; fin_cases b <;> rfl
          · by_cases hs2 : s' = embedDickeState n (flipBit j x) r_ctrl.val
            · subst hs2
              simp only [↓reduceIte, hne_emb, zero_mul, zero_add, one_mul]
              generalize x j = b; fin_cases b <;> simp [qubitEquivBool]
            · simp [hs1, hs2]
        · simp only [hrc, decide_false, Bool.false_eq_true, ↓reduceIte]
          have hneq_b : ((!qubitEquivBool (x j)) = qubitEquivBool (x j)) = False := by
            cases qubitEquivBool (x j) <;> decide
          simp only [hneq_b, ↓reduceIte, mul_zero, add_zero, mul_one]
      constructor
      · intro x r s'
        rw [hgen x r.val (lt_of_lt_of_le r.isLt hnw) s']
        have hinner : ∀ y : QubitVec n,
            (∑ r' : Fin (n + 1),
              if s' = embedDickeState n y r'.val then
                (DickeGate.ctrlRy j r_ctrl c s hcs).toMatrix (y, r') (x, r) else 0) =
            if s' = embedDickeState n y r.val then
              if r = r_ctrl then
                if y = x then (c : ℂ)
                else if y = flipBit j x then (if x j = 0 then (s : ℂ) else (-s : ℂ))
                else 0
              else if y = x then 1 else 0
            else 0 := by
          intro y
          rw [Finset.sum_eq_single r]
          · simp [DickeGate.toMatrix]
          · intro r' _ hr'; simp [DickeGate.toMatrix, hr']
          · simp
        simp_rw [hinner]
        have hne_fl : flipBit j x ≠ x := flipBit_ne j x
        have hrc_iff : (r.val = r_ctrl.val) ↔ (r = r_ctrl) :=
          ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
        have hmem_fl : flipBit j x ∈ Finset.univ.erase x :=
          Finset.mem_erase.mpr ⟨hne_fl, Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase _ _ hmem_fl]
        have hrest : ∑ y ∈ (Finset.univ.erase x).erase (flipBit j x),
            (if s' = embedDickeState n y r.val then
              if r = r_ctrl then
                if y = x then (c : ℂ)
                else if y = flipBit j x then (if x j = 0 then (s : ℂ) else (-s : ℂ))
                else 0
              else if y = x then 1 else 0
            else 0) = 0 := by
          refine Finset.sum_eq_zero fun y hy => ?_
          have hy1 : y ≠ flipBit j x := (Finset.mem_erase.mp hy).1
          have hy0 : y ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
          simp [hy0, hy1]
        rw [hrest, add_zero]
        have hne_emb : embedDickeState n (flipBit j x) r.val ≠ embedDickeState n x r.val := fun h =>
          hne_fl (embedDickeState_injective n (lt_of_lt_of_le r.isLt hnw) (lt_of_lt_of_le r.isLt hnw) h).1
        by_cases hrc : r = r_ctrl
        · have hrc' : r.val = r_ctrl.val := hrc_iff.mpr hrc
          simp only [hrc, ↓reduceIte, hne_fl]
          by_cases hs1 : s' = embedDickeState n x r_ctrl.val
          · subst hs1
            have hne' : embedDickeState n x r_ctrl.val ≠ embedDickeState n (flipBit j x) r_ctrl.val := by
              rw [← hrc']; exact hne_emb.symm
            simp [hne']
          · by_cases hs2 : s' = embedDickeState n (flipBit j x) r_ctrl.val
            · subst hs2; simp [hs1]
            · simp [hs1, hs2]
        · have hrc' : r.val ≠ r_ctrl.val := fun h => hrc (hrc_iff.mp h)
          simp [hrc, hrc', hne_fl]
      · intro x r hr_ge hr_lt s'
        rw [hgen x r hr_lt s']
        have hne : r ≠ r_ctrl.val := by have := r_ctrl.isLt; omega
        rw [ite_eq_right hne]

/-- Elementary compilation of an entire `List (DickeGate n)` macro circuit into `{H, X, Z, CNOT,
    Toffoli, Ry(θ)}` gates on `dickeElemQubits n = n + 5 * Nat.clog 2 (n + 1) + 8` qubits. -/
def compileDickeCircuit (n : ℕ) (circ : List (DickeGate n)) :
    List (ElemRealRyGate (dickeElemQubits n)) :=
  circ.flatMap (compileDickeGate n)

lemma compileDickeCircuit_length_le (n : ℕ) (circ : List (DickeGate n)) :
    (compileDickeCircuit n circ).length ≤ circ.length * (233 * Nat.clog 2 (n + 1) + 140) := by
  induction circ with
  | nil => simp [compileDickeCircuit]
  | cons g gs ih =>
      simp only [compileDickeCircuit, List.flatMap_cons, List.length_append, List.length_cons]
      have hg := compileDickeGate_length_le n g
      have hih : (gs.flatMap (compileDickeGate n)).length ≤
          gs.length * (233 * Nat.clog 2 (n + 1) + 140) := ih
      nlinarith

lemma dickePrepCircuit_length_le (n : ℕ) :
    (dickePrepCircuit n).length ≤ n * (n / 2 + 1) + 1 := by
  have hcost_eq : ∀ g : DickeGate n, g.cost = n + 1 := by
    intro g; cases g <;> simp [DickeGate.cost]
  have htot : totalDickeCost (dickePrepCircuit n) = (dickePrepCircuit n).length * (n + 1) := by
    have haux : ∀ (l : List (DickeGate n)), totalDickeCost l = l.length * (n + 1) := by
      intro l
      induction l with
      | nil => simp [totalDickeCost]
      | cons a t ih =>
          rw [totalDickeCost, List.map_cons, List.sum_cons, hcost_eq a]
          change n + 1 + totalDickeCost t = (a :: t).length * (n + 1)
          rw [ih, List.length_cons]
          ring
    exact haux (dickePrepCircuit n)
  have hle := dickePrepCircuit_cost_le n
  rw [htot] at hle
  exact Nat.le_of_mul_le_mul_right (by nlinarith) (by omega : 0 < n + 1)

/-- **Full-circuit exact unitary simulation of ANY `List (DickeGate n)` by `compileDickeCircuit`**,
    preserving both the exact `evalDickeCircuit` action on `QubitVec n × Fin (n + 1)` with clean
    ancillas AND exact identity on every unused binary counter encoding `n + 1 ≤ r < 2 ^ clog 2 (n + 1)`. -/
theorem evalRealRyCircuit_compileDickeCircuit (n : ℕ) (circ : List (DickeGate n)) :
    (∀ (x : QubitVec n) (r : Fin (n + 1)) (s' : Fin (dickeElemQubits n) → Bool),
      evalRealRyCircuit (compileDickeCircuit n circ) s' (embedDickeState n x r.val) =
        ∑ y : QubitVec n, ∑ r' : Fin (n + 1),
          if s' = embedDickeState n y r'.val then evalDickeCircuit circ (y, r') (x, r) else 0) ∧
    (∀ (x : QubitVec n) (r : ℕ), n + 1 ≤ r → r < 2 ^ Nat.clog 2 (n + 1) →
      ∀ s' : Fin (dickeElemQubits n) → Bool,
        evalRealRyCircuit (compileDickeCircuit n circ) s' (embedDickeState n x r) =
          if s' = embedDickeState n x r then 1 else 0) := by
  induction circ with
  | nil =>
      constructor
      · intro x r s'
        simp only [compileDickeCircuit, List.flatMap_nil, evalRealRyCircuit, Matrix.one_apply,
          evalDickeCircuit]
        rw [Finset.sum_eq_single x]
        · rw [Finset.sum_eq_single r]
          · simp
          · intro r' _ hr'; simp [hr']
          · simp
        · intro y _ hy
          refine Finset.sum_eq_zero fun r' _ => ?_
          simp [hy]
        · simp
      · intro x r _ _ s'
        simp [compileDickeCircuit, evalRealRyCircuit, Matrix.one_apply]
  | cons g gs ih =>
      have hg := evalRealRyCircuit_compileDickeGate n g
      have hcons : compileDickeCircuit n (g :: gs) = compileDickeGate n g ++ compileDickeCircuit n gs := rfl
      constructor
      · intro x r s'
        rw [hcons, evalRealRyCircuit_append, evalDickeCircuit, Matrix.mul_apply]
        simp_rw [hg.1 x r]
        have hswap :
            (∑ u : Fin (dickeElemQubits n) → Bool,
              evalRealRyCircuit (compileDickeCircuit n gs) s' u *
              ∑ y : QubitVec n, ∑ r' : Fin (n + 1),
                if u = embedDickeState n y r'.val then g.toMatrix (y, r') (x, r) else 0) =
            ∑ y : QubitVec n, ∑ r' : Fin (n + 1),
              evalRealRyCircuit (compileDickeCircuit n gs) s' (embedDickeState n y r'.val) *
                g.toMatrix (y, r') (x, r) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r' _ => ?_
          rw [Finset.sum_eq_single (embedDickeState n y r'.val)]
          · simp
          · intro u _ hu; simp [hu]
          · simp
        rw [hswap]
        simp_rw [ih.1]
        have hswap2 :
            (∑ y : QubitVec n, ∑ r' : Fin (n + 1),
              (∑ z : QubitVec n, ∑ r'' : Fin (n + 1),
                if s' = embedDickeState n z r''.val then evalDickeCircuit gs (z, r'') (y, r') else 0) *
                g.toMatrix (y, r') (x, r)) =
            ∑ z : QubitVec n, ∑ r'' : Fin (n + 1),
              if s' = embedDickeState n z r''.val then
                ∑ p : QubitVec n × Fin (n + 1),
                  evalDickeCircuit gs (z, r'') p * g.toMatrix p (x, r)
              else 0 := by
          simp_rw [Finset.sum_mul]
          trans (∑ p : QubitVec n × Fin (n + 1), ∑ q : QubitVec n × Fin (n + 1),
              (if s' = embedDickeState n q.1 q.2.val then evalDickeCircuit gs q p else 0) *
                g.toMatrix p (x, r))
          · rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun r' _ => ?_
            rw [Fintype.sum_prod_type]
          · rw [Finset.sum_comm, Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun r'' _ => ?_
            by_cases hs' : s' = embedDickeState n z r''.val
            · simp only [hs', ↓reduceIte]
            · simp [hs']
        exact hswap2
      · intro x r hr_ge hr_lt s'
        rw [hcons, evalRealRyCircuit_append, Matrix.mul_apply]
        simp_rw [hg.2 x r hr_ge hr_lt]
        rw [Finset.sum_eq_single (embedDickeState n x r)]
        · simp only [↓reduceIte, mul_one]; exact ih.2 x r hr_ge hr_lt s'
        · intro u _ hu; simp [hu]
        · simp

end ShiftPhaseAndDicke

end WUP.FermionicPool
