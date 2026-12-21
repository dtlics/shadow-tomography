import WUP.FermionicPool.UpperFullList
import WUP.Foundations.StructuralCostModel

/-! Deterministic pair-degree guard. The fixed register layout contains the
active-set bits, the truncated cap and a scratch counter. Incidence lists are
public and depend only on the vertex set and distinguished index. -/
namespace WUP.FermionicPool
open WUP.Foundations

def pairCapWork (n : ℕ) : ℕ := 32 * (2*n+2)^8

namespace PairGuard

variable {k : ℕ}
abbrev State (k : ℕ) := SRamState (k+2) 0 (k+1)
abbrev Prog (k : ℕ) := SRamProg (k+2) 0 (k+1)
def acc : Fin (k+2) := ⟨0, by omega⟩
def cap : Fin (k+2) := ⟨1, by omega⟩
def addr (j : Fin k) : Fin (k+2) := ⟨j.val+2, by omega⟩

def Input (s : State k) (x : Fin k → ℕ) (d : ℕ) : Prop :=
  (s.regs cap).val = d ∧ ∀ j, (s.regs (addr j)).val = x j

def init (x : Fin k → ℕ) (d : ℕ) : State k :=
  ⟨fun i => sramWrap _ (if i.val = 1 then d else
    if h : i.val - 2 < k then x ⟨i.val - 2,h⟩ else 0), Fin.elim0, 0⟩

lemma init_spec (x : Fin k → ℕ) (d : ℕ) (hx : ∀ j, x j ≤ 1) (hd : d ≤ k) :
    Input (init x d) x d := by
  have h := Nat.lt_two_pow_self (n := k+1)
  constructor
  · simp [init, cap, Nat.mod_eq_of_lt (show d < 2^(k+1) by omega)]
  · intro j
    have := hx j
    simp [init, addr, show j.val+2 ≠ 1 by omega, Nat.mod_eq_of_lt (show x j < 2^(k+1) by omega)]

lemma Input.keep {s : State k} {x : Fin k → ℕ} {d : ℕ}
    (h : Input s x d) (y : Fin (2^(k+1))) : Input (s.setReg acc y) x d := by
  constructor
  · simpa only [SRamState.setReg, Function.update_of_ne (show (cap : Fin (k+2)) ≠ acc by
      intro ht; have := congrArg Fin.val ht; simp [acc, cap] at this)] using h.1
  · intro j
    simpa only [SRamState.setReg, Function.update_of_ne (show addr j ≠ acc by
      intro ht; have := congrArg Fin.val ht; simp [acc, addr] at this)] using h.2 j

def count : List (Fin k) → Prog k
  | [] => .instr (.loadConst acc (sramZero _))
  | j :: js => .seq (count js) (.instr (.addMod acc acc (addr j)))

def scan : List (List (Fin k)) → Prog k
  | [] => count []
  | row :: rows => .seq (count row) (.seq (.instr (.cmpLt acc cap acc))
      (.ifNz acc .nop (scan rows)))

lemma count_cost (l : List (Fin k)) :
    sramMaxCoins (count l) = 0 ∧ sramWorstBitOps (count l) = (l.length+1)*(4*(k+1)) := by
  induction l with
  | nil => simp [count, sramMaxCoins, sramInstrCoins, sramWorstBitOps, sramInstrCost,
      sramAluCost, sramWordWidth]
  | cons a l ih =>
    simp [count, sramMaxCoins, sramInstrCoins, sramWorstBitOps, sramInstrCost,
      sramAluCost, sramWordWidth, ih.1, ih.2]
    ring

lemma scan_cost (rows : List (List (Fin k))) (h : ∀ l ∈ rows, l.length ≤ k) :
    sramMaxCoins (scan rows) = 0 ∧
    sramWorstBitOps (scan rows) ≤ rows.length * (9*(k+1)^2) + 4*(k+1) := by
  induction rows with
  | nil => simp [scan, (count_cost (k := k) []).1, (count_cost (k := k) []).2]
  | cons l rows ih =>
    obtain ⟨hc,hb⟩ := ih fun j hj => h j (List.mem_cons_of_mem _ hj)
    have hl := h l (by simp)
    simp [scan, sramMaxCoins, sramInstrCoins, sramWorstBitOps, sramInstrCost,
      sramAluCost, sramWordWidth, hc, (count_cost l).1, (count_cost l).2]
    nlinarith

lemma count_spec (l : List (Fin k)) (coins : ℕ → Bool) (s : State k)
    (x : Fin k → ℕ) (d : ℕ) (hs : Input s x d) (hx : ∀ j, x j ≤ 1) (hl : l.length ≤ k) :
    let t := sramFinalState (count l) coins s
    Input t x d ∧ (t.regs acc).val = (l.map x).sum ∧ (l.map x).sum ≤ l.length := by
  induction l with
  | nil => exact ⟨hs.keep _, rfl, by simp⟩
  | cons j l ih =>
    rw [List.length_cons] at hl
    obtain ⟨hi,ha,hb⟩ := ih (by omega)
    let t := sramFinalState (count l) coins s
    let v := sramWrap (k+1) ((t.regs acc).val + (t.regs (addr j)).val)
    change Input (t.setReg acc v) x d ∧ _ ∧ _
    have he : (t.regs acc).val = (l.map x).sum := ha
    have hj : (t.regs (addr j)).val = x j := hi.2 j
    have hfit : (l.map x).sum + x j < 2^(k+1) := by
      have := hx j
      have := Nat.lt_two_pow_self (n := k+1)
      omega
    refine ⟨hi.keep v, ?_, ?_⟩
    · change ((t.setReg acc v).regs acc).val = _
      simp only [SRamState.setReg, Function.update_self, v, he, hj,
        sramWrap_val_of_lt hfit, List.map_cons, List.sum_cons]
      exact Nat.add_comm _ _
    · simp only [List.map_cons, List.sum_cons, List.length_cons]
      have := hx j
      omega

lemma scan_spec (rows : List (List (Fin k))) (h : ∀ l ∈ rows, l.length ≤ k)
    (coins : ℕ → Bool) (s : State k) (x : Fin k → ℕ) (d : ℕ)
    (hs : Input s x d) (hx : ∀ j, x j ≤ 1) :
    ((sramFinalState (scan rows) coins s).regs acc).val = 0 ↔
      ∀ l ∈ rows, (l.map x).sum ≤ d := by
  induction rows generalizing s with
  | nil => exact iff_of_true rfl (by simp)
  | cons l rows ih =>
    let t := sramFinalState (count l) coins s
    let v := sramWrap (k+1) (if (t.regs cap).val < (t.regs acc).val then 1 else 0)
    let u := t.setReg acc v
    have hc := count_spec l coins s x d hs hx (h l (by simp))
    have hu : Input u x d := hc.1.keep v
    have ha : (u.regs acc).val = if d < (l.map x).sum then 1 else 0 := by
      have he : (t.regs acc).val = (l.map x).sum := hc.2.1
      have hd : (t.regs cap).val = d := hc.1.1
      simp only [u, SRamState.setReg, Function.update_self, v, he, hd]
      exact sramWrap_val_of_lt (by have := Nat.lt_two_pow_self (n := k+1); split <;> omega)
    change ((execSRam (.ifNz acc .nop (scan rows)) coins u).1.regs acc).val = 0 ↔ _
    rw [execSRam]
    by_cases bad : d < (l.map x).sum
    · have hne : (u.regs acc).val ≠ 0 := by rw [ha, ite_eq_left bad]; decide
      rw [ite_eq_left hne]
      exact iff_of_false hne (fun hall => (not_le.mpr bad) (hall l (by simp)))
    · have he : (u.regs acc).val = 0 := by rw [ha, ite_eq_right bad]
      rw [ite_eq_right (not_not.mpr he)]
      change ((sramFinalState (scan rows) coins u).regs acc).val = 0 ↔ _
      rw [ih (fun j hj => h j (List.mem_cons_of_mem _ hj)) u hu]
      simp [not_lt.mp bad]


variable {n : ℕ}
abbrev Edge (n : ℕ) := Finset (Fin (2*n))

noncomputable def edge (i : Fin (2*n)) :
    Fin (triplesAt n i).card ≃ ↥(triplesAt n i) :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe (triplesAt n i))).symm

noncomputable def mask (i : Fin (2*n)) (S : Finset (Edge n))
    (j : Fin (triplesAt n i).card) : ℕ :=
  if (edge i j).val ∈ S then 1 else 0

noncomputable def row (i : Fin (2*n)) (uv : Fin (2*n) × Fin (2*n)) :=
  (Finset.univ.filter (fun j : Fin (triplesAt n i).card =>
    uv.1 ∈ (edge i j).val ∧ uv.2 ∈ (edge i j).val)).toList

def pairs (n : ℕ) :=
  Finset.univ.filter (fun uv : Fin (2*n) × Fin (2*n) => uv.1 ≠ uv.2)

noncomputable def rows (i : Fin (2*n)) := (pairs n).toList.map (row i)

lemma row_length (i : Fin (2*n)) (uv : Fin (2*n) × Fin (2*n)) :
    (row i uv).length ≤ (triplesAt n i).card := by
  unfold row
  rw [Finset.length_toList]
  exact (Finset.card_filter_le _ _).trans (by simp)

lemma row_sum (i : Fin (2*n)) (uv : Fin (2*n) × Fin (2*n))
    (S : Finset (Edge n)) (hS : S ⊆ triplesAt n i) :
    ((row i uv).map (mask i S)).sum = pairDegree S uv.1 uv.2 := by
  unfold row
  rw [← List.sum_toFinset _ (Finset.nodup_toList _), Finset.toList_toFinset]
  unfold mask pairDegree
  rw [Finset.sum_boole]
  refine Finset.card_bij (fun j _ => (edge i j).val) ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).2,
      (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2⟩
  · intro j _ k _ hjk
    exact (edge i).injective (Subtype.ext hjk)
  · intro e he
    obtain ⟨hmem, hboth⟩ := Finset.mem_filter.mp he
    refine ⟨(edge i).symm ⟨e,hS hmem⟩, ?_, ?_⟩ <;> simp [hmem, hboth]

lemma rows_length (i : Fin (2*n)) : (rows i).length ≤ (2*n)^2 := by
  simp only [rows, List.length_map, Finset.length_toList, pairs]
  exact (Finset.card_filter_le _ _).trans (by simp [sq])

lemma rows_bound (i : Fin (2*n)) : ∀ l ∈ rows i, l.length ≤ (triplesAt n i).card := by
  intro l hl
  obtain ⟨uv,_,rfl⟩ := List.mem_map.mp hl
  exact row_length i uv

lemma rows_spec (i : Fin (2*n)) (S : Finset (Edge n)) (Δ : ℕ) (hS : S ⊆ triplesAt n i) :
    (∀ l ∈ rows i, (l.map (mask i S)).sum ≤ min Δ (triplesAt n i).card) ↔ pairCapOk S Δ := by
  constructor
  · intro h u v huv
    have hm : row i (u,v) ∈ rows i :=
      List.mem_map.mpr ⟨(u,v), by simp [pairs, huv], rfl⟩
    exact (row_sum i (u,v) S hS).symm.le.trans ((h _ hm).trans (min_le_left _ _))
  · intro h l hl
    obtain ⟨uv,hm,rfl⟩ := List.mem_map.mp hl
    have huv : uv.1 ≠ uv.2 := (Finset.mem_filter.mp (Finset.mem_toList.mp hm)).2
    rw [row_sum i uv S hS]
    exact le_min (h _ _ huv) ((Finset.card_filter_le _ _).trans (Finset.card_le_card hS))

lemma rows_cost (i : Fin (2*n)) : sramWorstBitOps (scan (rows i)) ≤ pairCapWork n := by
  refine (scan_cost (rows i) (rows_bound i)).2.trans ?_
  set X := 2*n+2
  have hx : 1 ≤ X := by unfold X; omega
  have hk : (triplesAt n i).card+1 ≤ X^3 := by
    have h := card_triplesAt_le n i
    unfold X
    linarith [Nat.zero_le n, Nat.zero_le (n^2)]
  have hr : (rows i).length ≤ X^2 :=
    (rows_length i).trans (Nat.pow_le_pow_left (by unfold X; omega) _)
  calc _ ≤ X^2 * (9 * (X^3)^2) + 4 * X^3 := by
            exact Nat.add_le_add (Nat.mul_le_mul hr
              (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk _))) (Nat.mul_le_mul_left _ hk)
       _ ≤ 32 * X^8 := by
            linarith [Nat.pow_le_pow_right hx (by decide : 3 ≤ 8), Nat.zero_le (X^3)]

end PairGuard

open PairGuard in
theorem pairCapController (n : ℕ) (i : Fin (2*n)) :
    ∃ (R W : ℕ) (p : SRamProg R 0 W)
      (init : Finset (Finset (Fin (2*n))) → ℕ → SRamState R 0 W)
      (read : SRamState R 0 W → Bool),
      sramMaxCoins p = 0 ∧ sramWorstBitOps p ≤ pairCapWork n ∧
      ∀ S Δ, S ⊆ triplesAt n i → ∀ coins,
        read (sramFinalState p coins (init S Δ)) = true ↔ pairCapOk S Δ := by
  refine ⟨_, _, scan (rows i), fun S Δ => init (mask i S) (min Δ (triplesAt n i).card),
    fun s => decide ((s.regs acc).val = 0), (scan_cost _ (rows_bound i)).1,
    rows_cost i, ?_⟩
  intro S Δ hS coins
  have hx : ∀ j, mask i S j ≤ 1 := by intro j; unfold mask; split <;> omega
  rw [decide_eq_true_eq]
  exact (scan_spec _ (rows_bound i) coins _ _ _
    (init_spec (mask i S) _ hx (min_le_right Δ _)) hx).trans (rows_spec i S Δ hS)

end WUP.FermionicPool
