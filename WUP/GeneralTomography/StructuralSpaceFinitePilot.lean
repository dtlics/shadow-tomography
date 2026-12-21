/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import WUP.GeneralTomography.StructuralSpacePilot
import WUP.GeneralTomography.StructuralFiniteSampler

/-! Integer-mass preparation for the padded uniform LCU. The support and Hermiticity
arguments are adapted from StructuralSpaceH8Core to the actual finite branch words. -/
open scoped BigOperators Matrix ComplexOrder Kronecker RealInnerProductSpace
open WUP.Foundations WUP.WeakMeasurement WUP.BlockEncoding

namespace WUP.GeneralTomography

noncomputable section
open SynthesisWork
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
private lemma ite_pos_sh {P : Prop} [Decidable P] {α : Type} {a b : α} (h : P) :
    (if P then a else b) = a := by
  simp [h]

private lemma ite_neg_sh {P : Prop} [Decidable P] {α : Type} {a b : α} (h : ¬ P) :
    (if P then a else b) = b := by
  simp [h]

private lemma dite_pos_sh {P : Prop} [Decidable P] {α : Type} {a : P → α} {b : ¬ P → α} (h : P) :
    (if hp : P then a hp else b hp) = a h := by
  simp [h]

private lemma dite_neg_sh {P : Prop} [Decidable P] {α : Type} {a : P → α} {b : ¬ P → α} (h : ¬ P) :
    (if hp : P then a hp else b hp) = b h := by
  simp [h]

private lemma lcuSel_disj_prepAnc (N_s q_M q_D b_acc : ℕ) (r s : Fin q_M) :
    lcuSelEmb N_s q_M q_D b_acc r ≠ lcuPrepAncEmb N_s q_M q_D b_acc s := by
  intro h; have hv := congrArg Fin.val h
  simp only [Function.Embedding.trans_apply, offsetEmb_apply] at hv
  have hr := r.isLt
  unfold cohEffTotal effTotal at hv; omega

private lemma lcuPrepFlag_ne_sel (N_s q_M q_D b_acc : ℕ) (r : Fin q_M) :
    lcuPrepFlag N_s q_M q_D b_acc ≠ lcuSelEmb N_s q_M q_D b_acc r := by
  intro h; have hv := congrArg Fin.val h
  simp only [Function.Embedding.trans_apply, offsetEmb_apply] at hv
  have hr := r.isLt
  unfold cohEffTotal effTotal at hv; omega

private lemma lcuPrepFlag_ne_prepAnc (N_s q_M q_D b_acc : ℕ) (s : Fin q_M) :
    lcuPrepFlag N_s q_M q_D b_acc ≠ lcuPrepAncEmb N_s q_M q_D b_acc s := by
  intro h; have hv := congrArg Fin.val h
  rw [offsetEmb_apply] at hv; dsimp only at hv
  have := s.isLt; omega

private lemma natToQubitVec_zero : ∀ (k : ℕ) (r : Fin k), natToQubitVec k 0 r = 0
  | 0, r => r.elim0
  | k + 1, r => by
      refine Fin.cases ?_ ?_ r
      · rfl
      · intro j; exact natToQubitVec_zero k j

private lemma pilotQubitVecToNat_eq_qubitVecToNat : ∀ {r : ℕ} (q : QubitVec r),
    pilotQubitVecToNat q = qubitVecToNat q
  | 0, _ => by simp [pilotQubitVecToNat, qubitVecToNat]
  | r + 1, q => by
      unfold pilotQubitVecToNat
      rw [Fin.sum_univ_succ, qubitVecToNat]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
      have ih := pilotQubitVecToNat_eq_qubitVecToNat (fun i : Fin r => q i.succ)
      unfold pilotQubitVecToNat at ih
      have h2 : ∑ i : Fin r, (q i.succ).val * 2 ^ (i.val + 1) =
          2 * ∑ i : Fin r, (q i.succ).val * 2 ^ i.val := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [pow_succ']; ring
      rw [h2, ih]

private lemma lcuAncVecEquiv_zero (w_anc q_M q_D b_acc : ℕ) :
    lcuAncVecEquiv w_anc q_M q_D b_acc 0 = 0 := by
  have hfin0 : ∀ k : ℕ, (qubitVecEquivFin k).symm 0 = (0 : QubitVec k) := fun k => funext fun r => by
    exact natToQubitVec_zero k r
  have hsp0 : ∀ a b : ℕ, splitAddEquiv a b (0, 0) = (0 : QubitVec (a + b)) := fun a b => funext fun r => by
    dsimp only [splitAddEquiv, Equiv.coe_fn_mk]; split_ifs <;> rfl
  change splitAddEquiv _ _ (splitAddEquiv _ _ (splitAddEquiv _ _ (splitAddEquiv _ _ (0, (qubitVecEquivFin q_D).symm 0), 0),
    (qubitVecEquivFin q_M).symm 0), 0) = 0
  rw [hfin0, hfin0, hsp0, hsp0, hsp0, hsp0]

private lemma lcuSplitEquiv_apply {w_anc q_M q_D N_s b_acc : ℕ} {d_sys : Type}
    (e_s : (QubitVec w_anc × Fin (2 ^ q_D)) × d_sys ≃ QubitVec N_s)
    (coh : (QubitVec w_anc × Fin (2 ^ q_D)) × QubitVec (effExtraWidth (q_M + q_D) b_acc))
    (a : Fin (2 ^ q_M)) (p : QubitVec (q_M + 1)) (x : d_sys) (u : Fin (lcuTotal N_s q_M q_D b_acc)) :
    lcuSplitEquiv e_s (((coh, a), p), x) u =
      if h1 : u.val < cohEffTotal N_s q_M q_D b_acc then
        if h2 : u.val < N_s + q_M then
          if h3 : u.val < N_s then e_s (coh.1, x) ⟨u.val, h3⟩
          else (qubitVecEquivFin q_M).symm a ⟨u.val - N_s, by omega⟩
        else coh.2 ⟨u.val - (N_s + q_M), by unfold cohEffTotal effTotal at h1; omega⟩
      else p ⟨u.val - cohEffTotal N_s q_M q_D b_acc, by have := u.isLt; unfold lcuTotal at this; omega⟩ := rfl

private lemma lcuSplitEquiv_apply_coh {w_anc q_M q_D N_s b_acc : ℕ} {d_sys : Type}
    (e_s : (QubitVec w_anc × Fin (2 ^ q_D)) × d_sys ≃ QubitVec N_s)
    (coh : (QubitVec w_anc × Fin (2 ^ q_D)) × QubitVec (effExtraWidth (q_M + q_D) b_acc))
    (a : Fin (2 ^ q_M)) (p : QubitVec (q_M + 1)) (x : d_sys) (u : Fin (lcuTotal N_s q_M q_D b_acc)) :
    lcuSplitEquiv e_s (((coh, a), p), x) u =
      if h1 : u.val < cohEffTotal N_s q_M q_D b_acc then
        cohEffSplitEquiv (q_M := q_M) (b_acc := b_acc) e_s (coh, (a, x)) ⟨u.val, h1⟩
      else p ⟨u.val - cohEffTotal N_s q_M q_D b_acc, by have := u.isLt; unfold lcuTotal at this; omega⟩ := rfl


def finitePilotWeights (M q : ℕ) (x : QubitVec q) : ℕ :=
  if pilotQubitVecToNat x < M then 1 else 0

lemma finitePilotWeights_spec {M q : ℕ} (hM : 1 ≤ M) :
    ∃ Z : ℝ, 0 < Z ∧ (∀ x, (finitePilotWeights M q x : ℝ) = Z * (paddedUniformVec M q x)^2) ∧
      Nat.log 2 (∑ x, finitePilotWeights M q x) ≤ q := by
  have hpos : 0 < (M : ℝ) := by exact_mod_cast hM
  refine ⟨M,hpos,?_,?_⟩
  · intro x
    unfold finitePilotWeights paddedUniformVec
    split <;> simp [inv_pow, Real.sq_sqrt hpos.le, hpos.ne']
  · have hsum : ∑ x, finitePilotWeights M q x ≤ 2 ^ q := by
      refine (Finset.sum_le_sum (s := Finset.univ)
        (fun x _ => show finitePilotWeights M q x ≤ 1 by unfold finitePilotWeights; split <;> simp)).trans ?_
      simp [QubitVec, Qubit]
    exact (Nat.log_mono_right hsum).trans (by rw [Nat.log_pow (by decide : 1 < 2)])

lemma finitePilotPrepWork_le {M q : ℕ} (hM : 1 ≤ M) {p : ℕ} (hp : 1 ≤ p) :
    prepWork p (finitePilotWeights M q) ≤ prepWorkCap p q q := by
  obtain ⟨_,_,_,h⟩ := finitePilotWeights_spec (q := q) hM
  exact prepWork_le p hp _ q h

def finitePaddedLCUWord {M N_s q_M q_D b_acc : ℕ} (hqM : M ≤ 2 ^ q_M)
    (p_prep : ℕ)
    (addrEmb : Fin q_M ↪ Fin N_s) (yEmb : Fin q_D ↪ Fin N_s)
    (w_idx : List (CliffordTGate N_s))
    (acc : Fin M → Fin (2 ^ q_D) → ℕ) :
    List (CliffordTGate (lcuTotal N_s q_M q_D b_acc)) :=
  let w_prep : List (CliffordTGate (lcuTotal N_s q_M q_D b_acc)) :=
    finitePrep p_prep
      (lcuSelEmb N_s q_M q_D b_acc) (lcuPrepAncEmb N_s q_M q_D b_acc) (lcuPrepFlag N_s q_M q_D b_acc)
      (lcuSelEmb N_s q_M q_D b_acc).injective (lcuPrepAncEmb N_s q_M q_D b_acc).injective
      (lcuSel_disj_prepAnc N_s q_M q_D b_acc)
      (lcuPrepFlag_ne_sel N_s q_M q_D b_acc) (lcuPrepFlag_ne_prepAnc N_s q_M q_D b_acc)
      (finitePilotWeights M q_M)
  let w_coh := coherentIndexedEffectWord (b_acc := b_acc) addrEmb yEmb w_idx (padAccTable M hqM acc) false
  adjointCliffordTWord w_prep ++ embedCliffordTWord (lcuCohEmb N_s q_M q_D b_acc) w_coh ++ w_prep

lemma finitePaddedLCUWord_length_le {M N_s q_M q_D b_acc : ℕ} (hqM : M ≤ 2 ^ q_M)
    (p_prep : ℕ) (hp_prep : 1 ≤ p_prep)
    (addrEmb : Fin q_M ↪ Fin N_s) (yEmb : Fin q_D ↪ Fin N_s)
    (w_idx : List (CliffordTGate N_s))
    (acc : Fin M → Fin (2 ^ q_D) → ℕ) :
    (finitePaddedLCUWord (b_acc := b_acc) hqM p_prep addrEmb yEmb w_idx acc).length ≤
      2 * w_idx.length + 2 * q_M + 2 * b_acc +
        2 ^ q_M * 2 ^ q_D * (108 * (q_M + q_D) + 120 * b_acc + 51) +
        2 * (2 ^ q_M * (unconditionalFiniteSynthSpec.gateCount 2 p_prep + 108 * q_M + 12)) := by
  dsimp only [finitePaddedLCUWord]
  simp only [List.length_append, adjointCliffordTWord_length, embedCliffordTWord_length]
  have h1 := coherentIndexedEffectWord_length_le (b_acc := b_acc) addrEmb yEmb w_idx (padAccTable M hqM acc) false
  have h2 := finitePrep_length_le (N := lcuTotal N_s q_M q_D b_acc) p_prep
    (lcuSelEmb N_s q_M q_D b_acc) (lcuPrepAncEmb N_s q_M q_D b_acc) (lcuPrepFlag N_s q_M q_D b_acc)
    (lcuSelEmb N_s q_M q_D b_acc).injective (lcuPrepAncEmb N_s q_M q_D b_acc).injective
    (lcuSel_disj_prepAnc N_s q_M q_D b_acc)
    (lcuPrepFlag_ne_sel N_s q_M q_D b_acc) (lcuPrepFlag_ne_prepAnc N_s q_M q_D b_acc)
    (finitePilotWeights M q_M) hp_prep
  change _ ≤ _ + 2 * (2 ^ q_M * (finiteGateCount 2 p_prep + 108 * q_M + 12))
  omega

/-- Embedding of the `(2 * q_M + 1)` state-preparation wires `(sel, prepAnc, prepFlag)` into `lcuTotal`. -/
private def lcuPrepRegEmb (N_s q_M q_D b_acc : ℕ) :
    Fin (q_M + (q_M + 1)) ↪ Fin (lcuTotal N_s q_M q_D b_acc) where
  toFun r :=
    if h : r.val < q_M then
      lcuSelEmb N_s q_M q_D b_acc ⟨r.val, h⟩
    else if h2 : r.val - q_M < q_M then
      lcuPrepAncEmb N_s q_M q_D b_acc ⟨r.val - q_M, h2⟩
    else
      lcuPrepFlag N_s q_M q_D b_acc
  inj' r₁ r₂ h := by
    dsimp only at h
    by_cases h1 : r₁.val < q_M <;> by_cases h2 : r₂.val < q_M
    · rw [dite_pos_sh h1, dite_pos_sh h2] at h
      have hv := congrArg Fin.val ((lcuSelEmb N_s q_M q_D b_acc).injective h)
      exact Fin.ext hv
    · rw [dite_pos_sh h1, dite_neg_sh h2] at h
      split_ifs at h with h2'
      · exact False.elim (lcuSel_disj_prepAnc N_s q_M q_D b_acc _ _ h)
      · exact False.elim (lcuPrepFlag_ne_sel N_s q_M q_D b_acc _ h.symm)
    · rw [dite_neg_sh h1, dite_pos_sh h2] at h
      split_ifs at h with h1'
      · exact False.elim (lcuSel_disj_prepAnc N_s q_M q_D b_acc _ _ h.symm)
      · exact False.elim (lcuPrepFlag_ne_sel N_s q_M q_D b_acc _ h)
    · rw [dite_neg_sh h1, dite_neg_sh h2] at h
      by_cases h1' : r₁.val - q_M < q_M <;> by_cases h2' : r₂.val - q_M < q_M
      · rw [dite_pos_sh h1', dite_pos_sh h2'] at h
        have hv := congrArg Fin.val ((lcuPrepAncEmb N_s q_M q_D b_acc).injective h)
        exact Fin.ext (by dsimp only at hv; omega)
      · rw [dite_pos_sh h1', dite_neg_sh h2'] at h
        exact False.elim (lcuPrepFlag_ne_prepAnc N_s q_M q_D b_acc _ h.symm)
      · rw [dite_neg_sh h1', dite_pos_sh h2'] at h
        exact False.elim (lcuPrepFlag_ne_prepAnc N_s q_M q_D b_acc _ h)
      · exact Fin.ext (by have := r₁.isLt; have := r₂.isLt; omega)

private lemma lcuPrepRegEmb_apply (N_s q_M q_D b_acc : ℕ) (r : Fin (q_M + (q_M + 1))) :
    lcuPrepRegEmb N_s q_M q_D b_acc r =
      if h : r.val < q_M then
        lcuSelEmb N_s q_M q_D b_acc ⟨r.val, h⟩
      else if h2 : r.val - q_M < q_M then
        lcuPrepAncEmb N_s q_M q_D b_acc ⟨r.val - q_M, h2⟩
      else
        lcuPrepFlag N_s q_M q_D b_acc := rfl

private lemma lcuPrep_spectator_gate {N_s q_M q_D b_acc : ℕ}
    (g : CliffordTGate (lcuTotal N_s q_M q_D b_acc))
    (hg : ∀ w : Fin (lcuTotal N_s q_M q_D b_acc),
      (match g with
       | .H i => w = i
       | .T i => w = i
       | .Tdag i => w = i
       | .CNOT a b _ => w = a ∨ w = b) →
      w ∈ Set.range (lcuPrepRegEmb N_s q_M q_D b_acc)) :
    ∀ x y : QubitVec (lcuTotal N_s q_M q_D b_acc),
      (∃ u : Fin (lcuTotal N_s q_M q_D b_acc), u ∉ Set.range (lcuPrepRegEmb N_s q_M q_D b_acc) ∧ x u ≠ y u) →
      evalCliffordTGate g x y = 0 := by
  intro x y ⟨u, hu_out, hxy⟩
  cases g with
  | H i =>
      have hne : u ≠ i := fun h => hu_out (h ▸ hg i rfl)
      simp [evalCliffordTGate, liftSingleQubitGate, show ¬ ∀ j, j ≠ i → x j = y j from fun h => hxy (h u hne)]
  | T i =>
      have hne : u ≠ i := fun h => hu_out (h ▸ hg i rfl)
      simp [evalCliffordTGate, liftSingleQubitGate, show ¬ ∀ j, j ≠ i → x j = y j from fun h => hxy (h u hne)]
  | Tdag i =>
      have hne : u ≠ i := fun h => hu_out (h ▸ hg i rfl)
      simp [evalCliffordTGate, liftSingleQubitGate, show ¬ ∀ j, j ≠ i → x j = y j from fun h => hxy (h u hne)]
  | CNOT a b hab =>
      have hne : u ≠ b := fun h => hu_out (h ▸ hg b (Or.inr rfl))
      simp [evalCliffordTGate, cnotQubitGate, show ¬ ∀ j, j ≠ b → x j = y j from fun h => hxy (h u hne)]

private lemma lcuPrep_spectator_word {N_s q_M q_D b_acc : ℕ} :
    ∀ (w : List (CliffordTGate (lcuTotal N_s q_M q_D b_acc))),
      (∀ g ∈ w, ∀ u : Fin (lcuTotal N_s q_M q_D b_acc),
        (match g with
         | .H i => u = i
         | .T i => u = i
         | .Tdag i => u = i
         | .CNOT a b _ => u = a ∨ u = b) →
        u ∈ Set.range (lcuPrepRegEmb N_s q_M q_D b_acc)) →
      ∀ x y : QubitVec (lcuTotal N_s q_M q_D b_acc),
        evalCliffordTWord w x y ≠ 0 →
        ∀ u : Fin (lcuTotal N_s q_M q_D b_acc),
          u ∉ Set.range (lcuPrepRegEmb N_s q_M q_D b_acc) → x u = y u
  | [], _, x, y, hne, u, _ => by
      simp only [evalCliffordTWord, Matrix.one_apply] at hne
      have hxy : x = y := by by_contra h; exact hne (ite_neg_sh h)
      exact congrFun hxy u
  | g :: rest, hmem, x, y, hne, u, hu => by
      simp only [evalCliffordTWord, Matrix.mul_apply] at hne
      have hex : ∃ z, evalCliffordTGate g x z ≠ 0 ∧ evalCliffordTWord rest z y ≠ 0 := by
        by_contra hall; push Not at hall
        apply hne; refine Finset.sum_eq_zero fun z _ => ?_
        by_cases h1 : evalCliffordTGate g x z = 0
        · rw [h1, zero_mul]
        · rw [hall z h1, mul_zero]
      obtain ⟨z, hxz, hzy⟩ := hex
      have h1 : x u = z u := by
        by_contra hne_u
        exact hxz (lcuPrep_spectator_gate g (hmem g List.mem_cons_self) x z ⟨u, hu, hne_u⟩)
      have h2 : z u = y u :=
        lcuPrep_spectator_word rest (fun g' hg' => hmem g' (List.mem_cons_of_mem _ hg')) z y hzy u hu
      exact h1.trans h2

/-- Helper: `lcuSplitEquiv` writes `(0, 0, x)` onto wires outside `lcuPrepRegEmb` independently
    of `(a, prep_anc)`. -/
private lemma lcuSplitEquiv_outside_prep {w_anc q_M q_D N_s b_acc : ℕ} {d_sys : Type}
    (e_s : (QubitVec w_anc × Fin (2 ^ q_D)) × d_sys ≃ QubitVec N_s)
    (coh₁ coh₂ : (QubitVec w_anc × Fin (2 ^ q_D)) × QubitVec (effExtraWidth (q_M + q_D) b_acc))
    (a₁ a₂ : Fin (2 ^ q_M)) (p₁ p₂ : QubitVec (q_M + 1)) (x₁ x₂ : d_sys) :
    (∀ u : Fin (lcuTotal N_s q_M q_D b_acc), u ∉ Set.range (lcuPrepRegEmb N_s q_M q_D b_acc) →
      lcuSplitEquiv e_s (((coh₁, a₁), p₁), x₁) u = lcuSplitEquiv e_s (((coh₂, a₂), p₂), x₂) u) ↔
    (coh₁ = coh₂ ∧ x₁ = x₂) := by
  have hget : ∀ (coh : (QubitVec w_anc × Fin (2 ^ q_D)) × QubitVec (effExtraWidth (q_M + q_D) b_acc))
      (a : Fin (2 ^ q_M)) (p : QubitVec (q_M + 1)) (x : d_sys) (u : Fin (lcuTotal N_s q_M q_D b_acc)),
      lcuSplitEquiv e_s (((coh, a), p), x) u =
        if h1 : u.val < cohEffTotal N_s q_M q_D b_acc then
          if h2 : u.val < N_s + q_M then
            if h3 : u.val < N_s then e_s (coh.1, x) ⟨u.val, h3⟩
            else (qubitVecEquivFin q_M).symm a ⟨u.val - N_s, by omega⟩
          else coh.2 ⟨u.val - (N_s + q_M), by unfold cohEffTotal effTotal at h1; omega⟩
        else p ⟨u.val - cohEffTotal N_s q_M q_D b_acc, by have := u.isLt; unfold lcuTotal at this; omega⟩ := by
    intro coh a p x u
    rfl
  have hmem_iff : ∀ u : Fin (lcuTotal N_s q_M q_D b_acc),
      u ∈ Set.range (lcuPrepRegEmb N_s q_M q_D b_acc) ↔
        (N_s ≤ u.val ∧ u.val < N_s + q_M) ∨ cohEffTotal N_s q_M q_D b_acc ≤ u.val := by
    intro u
    constructor
    · rintro ⟨r, rfl⟩
      rw [lcuPrepRegEmb_apply]
      by_cases h1 : r.val < q_M
      · rw [dite_pos_sh h1]
        left
        have hv : (lcuSelEmb N_s q_M q_D b_acc ⟨r.val, h1⟩).val = N_s + r.val := by
          simp [lcuSelEmb, offsetEmb_apply]
        rw [hv]; omega
      · rw [dite_neg_sh h1]
        by_cases h2 : r.val - q_M < q_M
        · rw [dite_pos_sh h2]; right
          rw [offsetEmb_apply]; omega
        · rw [dite_neg_sh h2]; right; dsimp only; omega
    · rintro (⟨hlo, hhi⟩ | hge)
      · refine ⟨⟨u.val - N_s, by omega⟩, Fin.ext ?_⟩
        rw [lcuPrepRegEmb_apply]
        rw [dite_pos_sh (show u.val - N_s < q_M by omega)]
        simp [lcuSelEmb, offsetEmb_apply]; omega
      · by_cases hlt : u.val - cohEffTotal N_s q_M q_D b_acc < q_M
        · refine ⟨⟨q_M + (u.val - cohEffTotal N_s q_M q_D b_acc), by omega⟩, Fin.ext ?_⟩
          rw [lcuPrepRegEmb_apply]
          have h1 : ¬ q_M + (u.val - cohEffTotal N_s q_M q_D b_acc) < q_M := by omega
          have h2 : q_M + (u.val - cohEffTotal N_s q_M q_D b_acc) - q_M < q_M := by omega
          rw [dite_neg_sh h1, dite_pos_sh h2]
          rw [offsetEmb_apply]; dsimp only; omega
        · have hu_lt := u.isLt; unfold lcuTotal at hu_lt
          refine ⟨⟨q_M + q_M, by omega⟩, Fin.ext ?_⟩
          rw [lcuPrepRegEmb_apply]
          have h1 : ¬ q_M + q_M < q_M := by omega
          have h2 : ¬ q_M + q_M - q_M < q_M := by omega
          rw [dite_neg_sh h1, dite_neg_sh h2]
          dsimp only; omega
  constructor
  · intro h
    have h1 : e_s (coh₁.1, x₁) = e_s (coh₂.1, x₂) := funext fun r => by
      have hu : (⟨r.val, by unfold lcuTotal cohEffTotal effTotal; have := r.isLt; omega⟩ :
          Fin (lcuTotal N_s q_M q_D b_acc)) ∉ Set.range (lcuPrepRegEmb N_s q_M q_D b_acc) := by
        rw [hmem_iff]; dsimp only; unfold cohEffTotal effTotal; have := r.isLt; omega
      have heq := h _ hu
      rw [hget, hget] at heq
      have ha : r.val < cohEffTotal N_s q_M q_D b_acc := by unfold cohEffTotal effTotal; have := r.isLt; omega
      have hb : r.val < N_s + q_M := by have := r.isLt; omega
      rw [dite_pos_sh ha, dite_pos_sh hb, dite_pos_sh r.isLt,
        dite_pos_sh ha, dite_pos_sh hb, dite_pos_sh r.isLt] at heq
      exact heq
    have h1' := e_s.injective h1
    have h2 : coh₁.2 = coh₂.2 := funext fun r => by
      have htot : (N_s + q_M) + r.val < cohEffTotal N_s q_M q_D b_acc := by
        unfold cohEffTotal effTotal; have := r.isLt; omega
      have hu : (⟨(N_s + q_M) + r.val, by unfold lcuTotal; omega⟩ :
          Fin (lcuTotal N_s q_M q_D b_acc)) ∉ Set.range (lcuPrepRegEmb N_s q_M q_D b_acc) := by
        rw [hmem_iff]; dsimp only; omega
      have heq := h _ hu
      rw [hget, hget] at heq
      have hnl : ¬ (N_s + q_M) + r.val < N_s + q_M := by omega
      rw [dite_pos_sh htot, dite_neg_sh hnl, dite_pos_sh htot, dite_neg_sh hnl] at heq
      simpa only [show N_s + q_M + r.val - (N_s + q_M) = r.val by omega] using heq
    have h1a : coh₁.1 = coh₂.1 := (Prod.ext_iff.mp h1').1
    have h1b : x₁ = x₂ := (Prod.ext_iff.mp h1').2
    exact ⟨Prod.ext h1a h2, h1b⟩
  · rintro ⟨rfl, rfl⟩ u hu
    rw [hmem_iff] at hu
    have h1 : u.val < cohEffTotal N_s q_M q_D b_acc := by omega
    rw [hget, hget, dite_pos_sh h1, dite_pos_sh h1]
    by_cases h2 : u.val < N_s + q_M
    · have h3 : u.val < N_s := by omega
      rw [dite_pos_sh h2, dite_pos_sh h2, dite_pos_sh h3, dite_pos_sh h3]
    · rw [dite_neg_sh h2, dite_neg_sh h2]

private lemma lcuPrep_entry_indep_data {N_s q_M q_D b_acc : ℕ}
    (w : List (CliffordTGate (lcuTotal N_s q_M q_D b_acc)))
    (hmem : ∀ g ∈ w, ∀ u : Fin (lcuTotal N_s q_M q_D b_acc),
      (match g with
       | .H i => u = i
       | .T i => u = i
       | .Tdag i => u = i
       | .CNOT a b _ => u = a ∨ u = b) →
      u ∈ Set.range (lcuPrepRegEmb N_s q_M q_D b_acc)) :
    ∀ (x₁ y₁ x₂ y₂ : QubitVec (lcuTotal N_s q_M q_D b_acc)),
      (∀ r, x₁ (lcuPrepRegEmb N_s q_M q_D b_acc r) = x₂ (lcuPrepRegEmb N_s q_M q_D b_acc r)) →
      (∀ r, y₁ (lcuPrepRegEmb N_s q_M q_D b_acc r) = y₂ (lcuPrepRegEmb N_s q_M q_D b_acc r)) →
      (∀ u, u ∉ Set.range (lcuPrepRegEmb N_s q_M q_D b_acc) → x₁ u = y₁ u) →
      (∀ u, u ∉ Set.range (lcuPrepRegEmb N_s q_M q_D b_acc) → x₂ u = y₂ u) →
      evalCliffordTWord w x₁ y₁ = evalCliffordTWord w x₂ y₂ := by
  induction w with
  | nil =>
      intro x₁ y₁ x₂ y₂ hx hy h1 h2
      simp only [evalCliffordTWord, Matrix.one_apply]
      have hiff : x₁ = y₁ ↔ x₂ = y₂ := by
        constructor <;> intro h <;> funext u <;> by_cases hm : u ∈ Set.range (lcuPrepRegEmb N_s q_M q_D b_acc)
        · obtain ⟨r, rfl⟩ := hm; rw [← hx r, ← hy r, h]
        · exact h2 u hm
        · obtain ⟨r, rfl⟩ := hm; rw [hx r, hy r, h]
        · exact h1 u hm
      by_cases hxy : x₁ = y₁
      · rw [ite_pos_sh hxy, ite_pos_sh (hiff.mp hxy)]
      · rw [ite_neg_sh hxy, ite_neg_sh (mt hiff.mpr hxy)]
  | cons g rest ih =>
      intro x₁ y₁ x₂ y₂ hx hy h1 h2
      simp only [evalCliffordTWord, Matrix.mul_apply]
      let swapOut : QubitVec (lcuTotal N_s q_M q_D b_acc) ≃ QubitVec (lcuTotal N_s q_M q_D b_acc) :=
        { toFun := fun z u =>
            if u ∈ Set.range (lcuPrepRegEmb N_s q_M q_D b_acc) then z u
            else if z u = x₁ u then x₂ u else if z u = x₂ u then x₁ u else z u
          invFun := fun z u =>
            if u ∈ Set.range (lcuPrepRegEmb N_s q_M q_D b_acc) then z u
            else if z u = x₁ u then x₂ u else if z u = x₂ u then x₁ u else z u
          left_inv := fun z => funext fun u => by
            by_cases hm : u ∈ Set.range (lcuPrepRegEmb N_s q_M q_D b_acc)
            · simp [hm]
            · simp only [hm, ↓reduceIte]
              by_cases hzx1 : z u = x₁ u
              · by_cases hx12 : x₁ u = x₂ u <;> simp [hzx1, hx12]
              · by_cases hzx2 : z u = x₂ u
                · simp [hzx2]
                · simp [hzx1, hzx2]
          right_inv := fun z => funext fun u => by
            by_cases hm : u ∈ Set.range (lcuPrepRegEmb N_s q_M q_D b_acc)
            · simp [hm]
            · simp only [hm, ↓reduceIte]
              by_cases hzx1 : z u = x₁ u
              · by_cases hx12 : x₁ u = x₂ u <;> simp [hzx1, hx12]
              · by_cases hzx2 : z u = x₂ u
                · simp [hzx2]
                · simp [hzx1, hzx2] }
      rw [← Equiv.sum_comp swapOut.symm]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hg_in := hmem g List.mem_cons_self
      have hrest_in := fun g' hg' => hmem g' (List.mem_cons_of_mem _ hg')
      by_cases hz : ∀ u, u ∉ Set.range (lcuPrepRegEmb N_s q_M q_D b_acc) → z u = x₂ u
      · have hsz_out : ∀ u, u ∉ Set.range (lcuPrepRegEmb N_s q_M q_D b_acc) → swapOut.symm z u = x₁ u := fun u hu => by
          change (if u ∈ Set.range (lcuPrepRegEmb N_s q_M q_D b_acc) then z u
            else if z u = x₁ u then x₂ u else if z u = x₂ u then x₁ u else z u) = x₁ u
          rw [ite_neg_sh hu, hz u hu]
          by_cases heq : x₂ u = x₁ u
          · rw [ite_pos_sh heq, heq]
          · rw [ite_neg_sh heq, ite_pos_sh rfl]
        have hsz_in : ∀ r, swapOut.symm z (lcuPrepRegEmb N_s q_M q_D b_acc r) =
            z (lcuPrepRegEmb N_s q_M q_D b_acc r) := fun r => by
          change (if _ ∈ Set.range _ then _ else _) = _
          rw [ite_pos_sh ⟨r, rfl⟩]
        have h2' : evalCliffordTWord rest (swapOut.symm z) y₁ = evalCliffordTWord rest z y₂ :=
          ih hrest_in (swapOut.symm z) y₁ z y₂ hsz_in hy
            (fun u hu => (hsz_out u hu).trans (h1 u hu))
            (fun u hu => (hz u hu).trans (h2 u hu))
        have h1' : evalCliffordTGate g x₁ (swapOut.symm z) = evalCliffordTGate g x₂ z := by
          have hall : ∀ (i : Fin (lcuTotal N_s q_M q_D b_acc)),
              i ∈ Set.range (lcuPrepRegEmb N_s q_M q_D b_acc) →
              ((∀ j, j ≠ i → x₁ j = swapOut.symm z j) ↔ (∀ j, j ≠ i → x₂ j = z j)) := fun i _ => by
            constructor <;> intro hc j hj <;> by_cases hm : j ∈ Set.range (lcuPrepRegEmb N_s q_M q_D b_acc)
            · obtain ⟨r, rfl⟩ := hm; rw [← hx r, ← hsz_in r]; exact hc _ hj
            · exact (hz j hm).symm
            · obtain ⟨r, rfl⟩ := hm; rw [hx r, hsz_in r]; exact hc _ hj
            · exact (hsz_out j hm).symm
          cases g with
          | H i =>
              obtain ⟨r, hr⟩ := hg_in i rfl
              simp only [evalCliffordTGate, liftSingleQubitGate]
              by_cases hc : ∀ j, j ≠ i → x₁ j = swapOut.symm z j
              · rw [ite_pos_sh hc, ite_pos_sh ((hall i ⟨r, hr⟩).mp hc), ← hr, hx r, hsz_in r]
              · rw [ite_neg_sh hc, ite_neg_sh (mt (hall i ⟨r, hr⟩).mpr hc)]
          | T i =>
              obtain ⟨r, hr⟩ := hg_in i rfl
              simp only [evalCliffordTGate, liftSingleQubitGate]
              by_cases hc : ∀ j, j ≠ i → x₁ j = swapOut.symm z j
              · rw [ite_pos_sh hc, ite_pos_sh ((hall i ⟨r, hr⟩).mp hc), ← hr, hx r, hsz_in r]
              · rw [ite_neg_sh hc, ite_neg_sh (mt (hall i ⟨r, hr⟩).mpr hc)]
          | Tdag i =>
              obtain ⟨r, hr⟩ := hg_in i rfl
              simp only [evalCliffordTGate, liftSingleQubitGate]
              by_cases hc : ∀ j, j ≠ i → x₁ j = swapOut.symm z j
              · rw [ite_pos_sh hc, ite_pos_sh ((hall i ⟨r, hr⟩).mp hc), ← hr, hx r, hsz_in r]
              · rw [ite_neg_sh hc, ite_neg_sh (mt (hall i ⟨r, hr⟩).mpr hc)]
          | CNOT a b hab =>
              obtain ⟨ra, hra⟩ := hg_in a (Or.inl rfl)
              obtain ⟨rb, hrb⟩ := hg_in b (Or.inr rfl)
              simp only [evalCliffordTGate, cnotQubitGate]
              have heq_b : (x₁ b = if swapOut.symm z a = 1 then 1 - swapOut.symm z b else swapOut.symm z b) ↔
                  (x₂ b = if z a = 1 then 1 - z b else z b) := by
                rw [← hra, ← hrb, hx rb, hsz_in ra, hsz_in rb]
              by_cases hc : (∀ j, j ≠ b → x₁ j = swapOut.symm z j) ∧
                  x₁ b = if swapOut.symm z a = 1 then 1 - swapOut.symm z b else swapOut.symm z b
              · rw [ite_pos_sh hc, ite_pos_sh ⟨(hall b ⟨rb, hrb⟩).mp hc.1, heq_b.mp hc.2⟩]
              · rw [ite_neg_sh hc, ite_neg_sh (fun h => hc ⟨(hall b ⟨rb, hrb⟩).mpr h.1, heq_b.mpr h.2⟩)]
        rw [h1', h2']
      · push Not at hz
        obtain ⟨u, hu_out, hzu⟩ := hz
        have hR0 : evalCliffordTGate g x₂ z = 0 :=
          lcuPrep_spectator_gate g hg_in x₂ z ⟨u, hu_out, hzu.symm⟩
        have hL0 : evalCliffordTGate g x₁ (swapOut.symm z) = 0 := by
          apply lcuPrep_spectator_gate g hg_in x₁ (swapOut.symm z)
          refine ⟨u, hu_out, ?_⟩
          change x₁ u ≠ (if u ∈ Set.range (lcuPrepRegEmb N_s q_M q_D b_acc) then z u
            else if z u = x₁ u then x₂ u else if z u = x₂ u then x₁ u else z u)
          rw [ite_neg_sh hu_out]
          by_cases hzx1 : z u = x₁ u
          · rw [ite_pos_sh hzx1]; exact fun h => hzu (hzx1.trans h)
          · rw [ite_neg_sh hzx1, ite_neg_sh hzu]; exact fun h => hzx1 h.symm
        rw [hL0, hR0, zero_mul, zero_mul]

private lemma finitePrep_wires_in_prepReg {M N_s q_M q_D b_acc : ℕ}
    (p_prep : ℕ) :
    ∀ g ∈ finitePrep p_prep
      (lcuSelEmb N_s q_M q_D b_acc) (lcuPrepAncEmb N_s q_M q_D b_acc) (lcuPrepFlag N_s q_M q_D b_acc)
      (lcuSelEmb N_s q_M q_D b_acc).injective (lcuPrepAncEmb N_s q_M q_D b_acc).injective
      (lcuSel_disj_prepAnc N_s q_M q_D b_acc)
      (lcuPrepFlag_ne_sel N_s q_M q_D b_acc) (lcuPrepFlag_ne_prepAnc N_s q_M q_D b_acc)
      (finitePilotWeights M q_M),
      ∀ u : Fin (lcuTotal N_s q_M q_D b_acc),
        (match g with
         | .H i => u = i
         | .T i => u = i
         | .Tdag i => u = i
         | .CNOT a b _ => u = a ∨ u = b) →
        u ∈ Set.range (lcuPrepRegEmb N_s q_M q_D b_acc) := by
  have hsel_mem : ∀ r : Fin q_M, lcuSelEmb N_s q_M q_D b_acc r ∈ Set.range (lcuPrepRegEmb N_s q_M q_D b_acc) :=
    fun r => ⟨⟨r.val, by have := r.isLt; omega⟩, by
      rw [lcuPrepRegEmb_apply]; rw [dite_pos_sh r.isLt]⟩
  have hanc_mem : ∀ r : Fin q_M, lcuPrepAncEmb N_s q_M q_D b_acc r ∈ Set.range (lcuPrepRegEmb N_s q_M q_D b_acc) :=
    fun r => ⟨⟨q_M + r.val, by have := r.isLt; omega⟩, by
      rw [lcuPrepRegEmb_apply]
      rw [dite_neg_sh (by dsimp only; omega), dite_pos_sh (by dsimp only; have := r.isLt; omega)]
      congr 1; exact Fin.ext (by dsimp only; omega)⟩
  have hflag_mem : lcuPrepFlag N_s q_M q_D b_acc ∈ Set.range (lcuPrepRegEmb N_s q_M q_D b_acc) :=
    ⟨⟨q_M + q_M, by omega⟩, by
      rw [lcuPrepRegEmb_apply]
      rw [dite_neg_sh (by dsimp only; omega), dite_neg_sh (by dsimp only; omega)]⟩
  let good : CliffordTGate (lcuTotal N_s q_M q_D b_acc) → Prop := fun g =>
    ∀ u, (match g with | .H i => u = i | .T i => u = i | .Tdag i => u = i | .CNOT a b _ => u = a ∨ u = b) →
      u ∈ Set.range (lcuPrepRegEmb N_s q_M q_D b_acc)
  have hgood_embed : ∀ {k : ℕ} (emb : Fin k → Fin (lcuTotal N_s q_M q_D b_acc))
      (hemb : Function.Injective emb) (w : List (CliffordTGate k)),
      (∀ r, emb r ∈ Set.range (lcuPrepRegEmb N_s q_M q_D b_acc)) →
      ∀ g ∈ embedCliffordTWord ⟨emb, hemb⟩ w, good g := by
    intro k emb hemb w hm g hg
    simp only [embedCliffordTWord, List.mem_map] at hg
    obtain ⟨g0, _, rfl⟩ := hg
    cases g0 with
    | H i => intro u hu; subst hu; exact hm i
    | T i => intro u hu; subst hu; exact hm i
    | Tdag i => intro u hu; subst hu; exact hm i
    | CNOT a b hab => intro u hu; rcases hu with rfl | rfl; exact hm a; exact hm b
  have hgood_adj : ∀ w : List (CliffordTGate (lcuTotal N_s q_M q_D b_acc)),
      (∀ g ∈ w, good g) → ∀ g ∈ adjointCliffordTWord w, good g := by
    intro w hw g hg
    simp only [adjointCliffordTWord, List.mem_map, List.mem_reverse] at hg
    obtain ⟨g0, hg0, rfl⟩ := hg
    have hg0' := hw g0 hg0
    cases g0 with
    | H i => exact hg0'
    | T i => exact hg0'
    | Tdag i => exact hg0'
    | CNOT a b hab => exact hg0'
  have hgood_pauliX : ∀ i, i ∈ Set.range (lcuPrepRegEmb N_s q_M q_D b_acc) →
      ∀ g ∈ pauliXWord i, good g := by
    intro i hi g hg
    simp only [pauliXWord, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> intro u hu <;> subst hu <;> exact hi
  have hgood_toff : ∀ a b c (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c),
      a ∈ Set.range (lcuPrepRegEmb N_s q_M q_D b_acc) →
      b ∈ Set.range (lcuPrepRegEmb N_s q_M q_D b_acc) →
      c ∈ Set.range (lcuPrepRegEmb N_s q_M q_D b_acc) →
      ∀ g ∈ toffoliWord a b c hab hac hbc, good g := by
    intro a b c hab hac hbc ha hb hc
    refine hgood_embed _ _ toffoli3Word fun r => ?_
    fin_cases r <;> assumption
  have hgood_mcx : ∀ (k : ℕ) (ctrls ancs : Fin k → Fin (lcuTotal N_s q_M q_D b_acc))
      (tgt : Fin (lcuTotal N_s q_M q_D b_acc))
      (hdisj : ∀ r s, ctrls r ≠ ancs s) (hanc_inj : Function.Injective ancs)
      (ht_anc : ∀ s, tgt ≠ ancs s) (pat : QubitVec k),
      (∀ r, ctrls r ∈ Set.range (lcuPrepRegEmb N_s q_M q_D b_acc)) →
      (∀ s, ancs s ∈ Set.range (lcuPrepRegEmb N_s q_M q_D b_acc)) →
      tgt ∈ Set.range (lcuPrepRegEmb N_s q_M q_D b_acc) →
      ∀ g ∈ mcxPatternWord k ctrls ancs tgt hdisj hanc_inj ht_anc pat, good g := by
    intro k ctrls ancs tgt hdisj hanc_inj ht_anc pat hc ha ht
    have hcomp : ∀ (k : ℕ) (ctrls ancs : Fin k → Fin (lcuTotal N_s q_M q_D b_acc))
        (hdisj : ∀ r s, ctrls r ≠ ancs s) (hanc_inj : Function.Injective ancs)
        (pat : QubitVec k),
        (∀ r, ctrls r ∈ Set.range (lcuPrepRegEmb N_s q_M q_D b_acc)) →
        (∀ s, ancs s ∈ Set.range (lcuPrepRegEmb N_s q_M q_D b_acc)) →
        ∀ g ∈ prefixMatchCompute k ctrls ancs hdisj hanc_inj pat, good g := by
      intro k
      induction k with
      | zero => intro _ _ _ _ _ _ _ g hg; simp [prefixMatchCompute] at hg
      | succ m ih =>
          cases m with
          | zero =>
              intro ctrls ancs hdisj hanc_inj pat hc ha g hg
              dsimp only [prefixMatchCompute] at hg
              simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
              rcases hg with (hg | hg) | hg
              · split_ifs at hg
                · exact hgood_pauliX _ (hc _) g hg
                · simp at hg
              · subst hg; intro u hu; rcases hu with rfl | rfl; exact hc _; exact ha _
              · split_ifs at hg
                · exact hgood_pauliX _ (hc _) g hg
                · simp at hg
          | succ m' =>
              intro ctrls ancs hdisj hanc_inj pat hc ha g hg
              dsimp only [prefixMatchCompute] at hg
              simp only [List.mem_append] at hg
              rcases hg with ((hg | hg) | hg) | hg
              · split_ifs at hg
                · exact hgood_pauliX _ (hc _) g hg
                · simp at hg
              · exact hgood_toff _ _ _ _ _ _ (ha _) (hc _) (ha _) g hg
              · split_ifs at hg
                · exact hgood_pauliX _ (hc _) g hg
                · simp at hg
              · exact ih _ _ _ _ _ (fun r => hc r.castSucc) (fun s => ha s.castSucc) g hg
    cases k with
    | zero => exact hgood_pauliX tgt ht
    | succ k' =>
        intro g hg; dsimp only [mcxPatternWord] at hg
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with (hg | hg) | hg
        · exact hgood_adj _ (hcomp (k' + 1) ctrls ancs hdisj hanc_inj pat hc ha) g hg
        · subst hg; intro u hu; rcases hu with rfl | rfl; exact ha _; exact ht
        · exact hcomp (k' + 1) ctrls ancs hdisj hanc_inj pat hc ha g hg
  have hall : ∀ (m : ℕ) (hm : m ≤ q_M),
      ∀ g ∈ finiteLevels p_prep
        (lcuSelEmb N_s q_M q_D b_acc) (lcuPrepAncEmb N_s q_M q_D b_acc) (lcuPrepFlag N_s q_M q_D b_acc)
        (lcuSelEmb N_s q_M q_D b_acc).injective (lcuPrepAncEmb N_s q_M q_D b_acc).injective
        (lcuSel_disj_prepAnc N_s q_M q_D b_acc)
        (lcuPrepFlag_ne_sel N_s q_M q_D b_acc) (lcuPrepFlag_ne_prepAnc N_s q_M q_D b_acc)
        (finitePilotWeights M q_M) m hm,
        good g := by
    intro m hm
    induction m with
    | zero => intro _ hs; simp [finiteLevels] at hs
    | succ m ih =>
        intro g hg
        simp only [finiteLevels, List.mem_append] at hg
        rcases hg with hg | hg
        · simp only [List.mem_flatMap] at hg
          obtain ⟨j, _, hg⟩ := hg
          dsimp only [weightedBranch] at hg
          simp only [List.mem_append] at hg
          rcases hg with (hg | hg) | hg
          · exact hgood_adj _ (hgood_mcx m _ _ _ _ _ _ _ (fun r => hsel_mem _) (fun r => hanc_mem _) hflag_mem) g hg
          · refine hgood_embed _ _ _ (fun r => ?_) g hg
            fin_cases r
            · exact hflag_mem
            · exact hsel_mem _
          · exact hgood_mcx m _ _ _ _ _ _ _ (fun r => hsel_mem _) (fun r => hanc_mem _) hflag_mem g hg
        · exact ih (Nat.le_of_succ_le hm) g hg
  intro g hg u hu
  have hgood := hall q_M le_rfl g hg
  cases g with
  | H i => exact hgood u hu
  | T i => exact hgood u hu
  | Tdag i => exact hgood u hu
  | CNOT a b hab => exact hgood u hu

theorem evalCliffordTWord_finitePaddedLCU {M w_anc q_M q_D N_s b_acc : ℕ} {d_sys : Type}
    [Fintype d_sys] [DecidableEq d_sys]
    (hM : 1 ≤ M) (hqM : M ≤ 2 ^ q_M)
    (p_prep : ℕ) (hp_prep : 1 ≤ p_prep)
    (e_s : (QubitVec w_anc × Fin (2 ^ q_D)) × d_sys ≃ QubitVec N_s)
    (addrEmb : Fin q_M ↪ Fin N_s)
    (yEmb : Fin q_D ↪ Fin N_s)
    (hyEmb : ∀ av y x r, e_s ((av, y), x) (yEmb r) = (qubitVecEquivFin q_D).symm y r)
    (hAddrPerm : ∀ a : QubitVec q_M, ∃ σ_a : QubitVec w_anc ≃ QubitVec w_anc,
      ∀ av y x, xorPatternEquiv addrEmb a (e_s ((av, y), x)) = e_s ((σ_a av, y), x))
    (hAddrZero : ∀ x r, e_s ((0, 0), x) (addrEmb r) = 0)
    (w_idx : List (CliffordTGate N_s))
    (acc : Fin M → Fin (2 ^ q_D) → ℕ) (hacc : ∀ i y, acc i y ≤ 2 ^ b_acc) :
    let w_at : Fin M → List (CliffordTGate N_s) := fun i =>
      let w_x := xorPatternWord addrEmb (natToQubitVec q_M i.val)
      w_x ++ w_idx ++ w_x
    let V_real : Fin M → Matrix ((QubitVec w_anc × Fin (2 ^ q_D)) × d_sys)
        ((QubitVec w_anc × Fin (2 ^ q_D)) × d_sys) ℂ := fun i =>
      reindexMat e_s (evalCliffordTWord (w_at i))
    have hV_real : ∀ i, V_real i ∈ Matrix.unitaryGroup ((QubitVec w_anc × Fin (2 ^ q_D)) × d_sys) ℂ :=
      fun i => reindexMat_mem_unitary e_s (evalCliffordTWord_mem_unitary (w_at i))
    let E : Fin M → HermitianMat d_sys ℂ := fun i => compiledEffect (b := b_acc) V_real hV_real acc i
    let P : HermitianMat d_sys ℂ := ((M : ℝ)⁻¹) • ∑ i : Fin M, E i
    let w_C := finitePaddedLCUWord (b_acc := b_acc) hqM p_prep addrEmb yEmb w_idx acc
    let U_C := reindexMat (lcuSplitVecEquiv (q_M := q_M) (b_acc := b_acc) e_s) (evalCliffordTWord w_C)
    w_C.length ≤
      2 * w_idx.length + 2 * q_M + 2 * b_acc +
        2 ^ q_M * 2 ^ q_D * (108 * (q_M + q_D) + 120 * b_acc + 51) +
        2 * (2 ^ q_M * (unconditionalFiniteSynthSpec.gateCount 2 p_prep + 108 * q_M + 12)) ∧
    U_C ∈ Matrix.unitaryGroup (QubitVec (lcuAncWidth w_anc q_M q_D b_acc) × d_sys) ℂ ∧
    (zeroBlock U_C).IsHermitian ∧
    ‖zeroBlock U_C - (1 - P).mat‖ ≤ 2 * ((2 : ℝ) ^ q_M * (2 : ℝ) ^ (-(p_prep : ℝ))) := by
  intro w_at V_real hV_real E P w_C U_C
  have hlen := finitePaddedLCUWord_length_le (b_acc := b_acc) hqM p_prep hp_prep addrEmb yEmb w_idx acc
  have hUC_u : U_C ∈ Matrix.unitaryGroup (QubitVec (lcuAncWidth w_anc q_M q_D b_acc) × d_sys) ℂ :=
    reindexMat_mem_unitary _ (evalCliffordTWord_mem_unitary _)
  have hzb_vec_eq : ∀ (M_raw : Matrix (QubitVec (lcuTotal N_s q_M q_D b_acc))
      (QubitVec (lcuTotal N_s q_M q_D b_acc)) ℂ),
      zeroBlock (reindexMat (lcuSplitVecEquiv (q_M := q_M) (b_acc := b_acc) e_s) M_raw) =
        zeroBlock (reindexMat (lcuSplitEquiv (q_M := q_M) (b_acc := b_acc) e_s) M_raw) := fun M_raw => by
    have h0 : (lcuAncVecEquiv w_anc q_M q_D b_acc).symm 0 = 0 := by
      have h := lcuAncVecEquiv_zero w_anc q_M q_D b_acc
      exact (Equiv.symm_apply_eq _).mpr h.symm
    ext x₁ x₂
    change M_raw (lcuSplitEquiv e_s ((lcuAncVecEquiv w_anc q_M q_D b_acc).symm 0, x₁))
        (lcuSplitEquiv e_s ((lcuAncVecEquiv w_anc q_M q_D b_acc).symm 0, x₂)) =
      M_raw (lcuSplitEquiv e_s (0, x₁)) (lcuSplitEquiv e_s (0, x₂))
    rw [h0]
  let w_prep : List (CliffordTGate (lcuTotal N_s q_M q_D b_acc)) :=
    finitePrep p_prep
      (lcuSelEmb N_s q_M q_D b_acc) (lcuPrepAncEmb N_s q_M q_D b_acc) (lcuPrepFlag N_s q_M q_D b_acc)
      (lcuSelEmb N_s q_M q_D b_acc).injective (lcuPrepAncEmb N_s q_M q_D b_acc).injective
      (lcuSel_disj_prepAnc N_s q_M q_D b_acc)
      (lcuPrepFlag_ne_sel N_s q_M q_D b_acc) (lcuPrepFlag_ne_prepAnc N_s q_M q_D b_acc)
      (finitePilotWeights M q_M)
  let w_coh := coherentIndexedEffectWord (b_acc := b_acc) addrEmb yEmb w_idx (padAccTable M hqM acc) false
  let W_prep := evalCliffordTWord w_prep
  let W_coh_full := liftSubsetMat (lcuCohEmb N_s q_M q_D b_acc) (evalCliffordTWord w_coh)
  have hWC_eq : evalCliffordTWord w_C = W_prepᴴ * W_coh_full * W_prep := by
    dsimp only [w_C, finitePaddedLCUWord, W_prep, W_coh_full, w_prep, w_coh]
    rw [evalCliffordTWord_append, evalCliffordTWord_append, evalCliffordTWord_adjoint,
      evalCliffordTWord_embed]
  have hcoh_spec := evalCliffordTWord_coherentIndexedEffectWord (b_acc := b_acc) hqM e_s addrEmb yEmb hyEmb
    hAddrPerm hAddrZero w_idx acc hacc false
  have hcoh_zb : zeroBlock (reindexMat (cohEffSplitEquiv (q_M := q_M) (b_acc := b_acc) e_s)
      (evalCliffordTWord w_coh)) =
      paddedIndexedBlockDiag M hqM (fun i => (1 - E i).mat) 1 := by
    have hbe := hcoh_spec.2.2.1.2
    have h0 := sub_eq_zero.mp (norm_le_zero_iff.mp hbe)
    simp only [Complex.ofReal_one, one_smul] at h0
    refine h0.symm.trans ?_
    ext ⟨a₁, x₁⟩ ⟨a₂, x₂⟩
    simp only [paddedIndexedBlockDiag, Bool.false_eq_true, ↓reduceIte]
    by_cases ha : a₁ = a₂
    · rw [ite_pos_sh ha, ite_pos_sh ha]
      by_cases hlt : a₁.val < M
      · rw [dite_pos_sh hlt, dite_pos_sh hlt, HermitianMat.mat_sub, HermitianMat.mat_one]
      · rw [dite_neg_sh hlt, dite_neg_sh hlt]
    · rw [ite_neg_sh ha, ite_neg_sh ha]
  have hwprep_wires := finitePrep_wires_in_prepReg (M := M) (N_s := N_s) (q_M := q_M)
    (q_D := q_D) (b_acc := b_acc) p_prep
  -- Helper: `W_coh_full` fixes `prep_anc` and acts on the `cohEffTotal` coordinates by `evalCliffordTWord w_coh`
  have hWcoh_apply : ∀ (coh₁ coh₂ : (QubitVec w_anc × Fin (2 ^ q_D)) × QubitVec (effExtraWidth (q_M + q_D) b_acc))
      (a₁ a₂ : Fin (2 ^ q_M)) (p₁ p₂ : QubitVec (q_M + 1)) (x₁ x₂ : d_sys),
      W_coh_full (lcuSplitEquiv e_s (((coh₁, a₁), p₁), x₁)) (lcuSplitEquiv e_s (((coh₂, a₂), p₂), x₂)) =
        if p₁ = p₂ then
          (evalCliffordTWord w_coh)
            (cohEffSplitEquiv (q_M := q_M) (b_acc := b_acc) e_s (coh₁, (a₁, x₁)))
            (cohEffSplitEquiv (q_M := q_M) (b_acc := b_acc) e_s (coh₂, (a₂, x₂)))
        else 0 := by
    intro coh₁ coh₂ a₁ a₂ p₁ p₂ x₁ x₂
    dsimp only [W_coh_full, liftSubsetMat]
    have hproj : ∀ (coh : (QubitVec w_anc × Fin (2 ^ q_D)) × QubitVec (effExtraWidth (q_M + q_D) b_acc))
        (a : Fin (2 ^ q_M)) (p : QubitVec (q_M + 1)) (x : d_sys),
        (fun r => lcuSplitEquiv e_s (((coh, a), p), x) (lcuCohEmb N_s q_M q_D b_acc r)) =
          cohEffSplitEquiv (q_M := q_M) (b_acc := b_acc) e_s (coh, (a, x)) := fun coh a p x => funext fun r => by
      have hv : (lcuCohEmb N_s q_M q_D b_acc r).val = r.val := by rw [offsetEmb_apply]; simp
      have hlt : (lcuCohEmb N_s q_M q_D b_acc r).val < cohEffTotal N_s q_M q_D b_acc := hv ▸ r.isLt
      rw [lcuSplitEquiv_apply_coh, dite_pos_sh hlt]
      exact congrArg _ (Fin.ext hv)
    have hout_iff : (∀ u : Fin (lcuTotal N_s q_M q_D b_acc), u ∉ Set.range (lcuCohEmb N_s q_M q_D b_acc) →
        lcuSplitEquiv e_s (((coh₁, a₁), p₁), x₁) u = lcuSplitEquiv e_s (((coh₂, a₂), p₂), x₂) u) ↔ p₁ = p₂ := by
      constructor
      · intro h; funext r
        have hu : (⟨cohEffTotal N_s q_M q_D b_acc + r.val, by unfold lcuTotal; have := r.isLt; omega⟩ :
            Fin (lcuTotal N_s q_M q_D b_acc)) ∉ Set.range (lcuCohEmb N_s q_M q_D b_acc) := by
          rintro ⟨s, hs⟩; have hv := congrArg Fin.val hs; rw [offsetEmb_apply] at hv; dsimp only at hv; have := s.isLt; omega
        have heq := h _ hu
        rw [lcuSplitEquiv_apply_coh, lcuSplitEquiv_apply_coh, dite_neg_sh (by dsimp only; omega), dite_neg_sh (by dsimp only; omega)] at heq
        simpa only [show cohEffTotal N_s q_M q_D b_acc + r.val - cohEffTotal N_s q_M q_D b_acc = r.val by omega] using heq
      · rintro rfl u hu
        have hge : ¬ u.val < cohEffTotal N_s q_M q_D b_acc := fun hlt =>
          hu ⟨⟨u.val, hlt⟩, Fin.ext (by rw [offsetEmb_apply]; simp)⟩
        rw [lcuSplitEquiv_apply_coh, lcuSplitEquiv_apply_coh, dite_neg_sh hge, dite_neg_sh hge]
    by_cases hp : p₁ = p₂
    · rw [ite_pos_sh (hout_iff.mpr hp), ite_pos_sh hp, hproj, hproj]
    · rw [ite_neg_sh (mt hout_iff.mp hp), ite_neg_sh hp]
  -- (A) Exact Hermitian proof: `zeroBlock U_C = ∑ a p, |c(a,p)|^2 • block_a`
  have hzb_herm : (zeroBlock U_C).IsHermitian := by
    rw [hzb_vec_eq]
    have hcol : ∀ (a : Fin (2 ^ q_M)) (p : QubitVec (q_M + 1)) (x₁ x₂ : d_sys),
        W_prep (lcuSplitEquiv e_s (((0, a), p), x₁)) (lcuSplitEquiv e_s (((0, 0), 0), x₁)) =
        W_prep (lcuSplitEquiv e_s (((0, a), p), x₂)) (lcuSplitEquiv e_s (((0, 0), 0), x₂)) := by
      intro a p x₁ x₂
      refine lcuPrep_entry_indep_data w_prep hwprep_wires _ _ _ _ ?_ ?_ ?_ ?_
      · intro r
        rw [lcuPrepRegEmb_apply]
        by_cases h1 : r.val < q_M
        · rw [dite_pos_sh h1]
          have hv : (lcuSelEmb N_s q_M q_D b_acc ⟨r.val, h1⟩).val = N_s + r.val := by
            simp [lcuSelEmb, offsetEmb_apply]
          have hlt1 : (lcuSelEmb N_s q_M q_D b_acc ⟨r.val, h1⟩).val < cohEffTotal N_s q_M q_D b_acc := by
            rw [hv]; unfold cohEffTotal effTotal; omega
          have hlt2 : (lcuSelEmb N_s q_M q_D b_acc ⟨r.val, h1⟩).val < N_s + q_M := by rw [hv]; omega
          have hnl3 : ¬ (lcuSelEmb N_s q_M q_D b_acc ⟨r.val, h1⟩).val < N_s := by rw [hv]; omega
          rw [lcuSplitEquiv_apply, lcuSplitEquiv_apply,
            dite_pos_sh hlt1, dite_pos_sh hlt1, dite_pos_sh hlt2, dite_pos_sh hlt2,
            dite_neg_sh hnl3, dite_neg_sh hnl3]
        · rw [dite_neg_sh h1]
          by_cases h2 : r.val - q_M < q_M
          · rw [dite_pos_sh h2]
            have hnl : ¬ (lcuPrepAncEmb N_s q_M q_D b_acc ⟨r.val - q_M, h2⟩).val < cohEffTotal N_s q_M q_D b_acc := by
              rw [offsetEmb_apply]; omega
            rw [lcuSplitEquiv_apply_coh, lcuSplitEquiv_apply_coh, dite_neg_sh hnl, dite_neg_sh hnl]
          · rw [dite_neg_sh h2]
            have hnl : ¬ (lcuPrepFlag N_s q_M q_D b_acc).val < cohEffTotal N_s q_M q_D b_acc := by
              dsimp only; omega
            rw [lcuSplitEquiv_apply_coh, lcuSplitEquiv_apply_coh, dite_neg_sh hnl, dite_neg_sh hnl]
      · intro r
        rw [lcuPrepRegEmb_apply]
        by_cases h1 : r.val < q_M
        · rw [dite_pos_sh h1]
          have hv : (lcuSelEmb N_s q_M q_D b_acc ⟨r.val, h1⟩).val = N_s + r.val := by
            simp [lcuSelEmb, offsetEmb_apply]
          have hlt1 : (lcuSelEmb N_s q_M q_D b_acc ⟨r.val, h1⟩).val < cohEffTotal N_s q_M q_D b_acc := by
            rw [hv]; unfold cohEffTotal effTotal; omega
          have hlt2 : (lcuSelEmb N_s q_M q_D b_acc ⟨r.val, h1⟩).val < N_s + q_M := by rw [hv]; omega
          have hnl3 : ¬ (lcuSelEmb N_s q_M q_D b_acc ⟨r.val, h1⟩).val < N_s := by rw [hv]; omega
          rw [lcuSplitEquiv_apply, lcuSplitEquiv_apply,
            dite_pos_sh hlt1, dite_pos_sh hlt1, dite_pos_sh hlt2, dite_pos_sh hlt2,
            dite_neg_sh hnl3, dite_neg_sh hnl3]
        · rw [dite_neg_sh h1]
          by_cases h2 : r.val - q_M < q_M
          · rw [dite_pos_sh h2]
            have hnl : ¬ (lcuPrepAncEmb N_s q_M q_D b_acc ⟨r.val - q_M, h2⟩).val < cohEffTotal N_s q_M q_D b_acc := by
              rw [offsetEmb_apply]; omega
            rw [lcuSplitEquiv_apply_coh, lcuSplitEquiv_apply_coh, dite_neg_sh hnl, dite_neg_sh hnl]
          · rw [dite_neg_sh h2]
            have hnl : ¬ (lcuPrepFlag N_s q_M q_D b_acc).val < cohEffTotal N_s q_M q_D b_acc := by
              dsimp only; omega
            rw [lcuSplitEquiv_apply_coh, lcuSplitEquiv_apply_coh, dite_neg_sh hnl, dite_neg_sh hnl]
      · exact (lcuSplitEquiv_outside_prep e_s 0 0 a 0 p 0 x₁ x₁).mpr ⟨rfl, rfl⟩
      · exact (lcuSplitEquiv_outside_prep e_s 0 0 a 0 p 0 x₂ x₂).mpr ⟨rfl, rfl⟩
    have hzb_formula : ∀ x₁ x₂ : d_sys,
        zeroBlock (reindexMat (lcuSplitEquiv (q_M := q_M) (b_acc := b_acc) e_s) (evalCliffordTWord w_C)) x₁ x₂ =
          ∑ a : Fin (2 ^ q_M), ∑ p : QubitVec (q_M + 1),
            ((‖W_prep (lcuSplitEquiv e_s (((0, a), p), x₁)) (lcuSplitEquiv e_s (((0, 0), 0), x₁))‖ ^ 2 : ℝ) : ℂ) *
              (if h : a.val < M then (1 - E ⟨a.val, h⟩).mat x₁ x₂ else (1 : Matrix d_sys d_sys ℂ) x₁ x₂) := by
      intro x₁ x₂
      change (evalCliffordTWord w_C) (lcuSplitEquiv e_s (((0, 0), 0), x₁))
        (lcuSplitEquiv e_s (((0, 0), 0), x₂)) = _
      rw [hWC_eq, Matrix.mul_assoc, Matrix.mul_apply, ← Equiv.sum_comp (lcuSplitEquiv e_s)]
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (0 : (QubitVec w_anc × Fin (2 ^ q_D)) × QubitVec (effExtraWidth (q_M + q_D) b_acc))]
      · refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun p₁ _ => ?_
        rw [Finset.sum_eq_single x₁]
        · rw [Matrix.mul_apply, ← Equiv.sum_comp (lcuSplitEquiv e_s)]
          rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
          rw [Finset.sum_eq_single (0 : (QubitVec w_anc × Fin (2 ^ q_D)) × QubitVec (effExtraWidth (q_M + q_D) b_acc))]
          · rw [Finset.sum_eq_single a₁]
            · rw [Finset.sum_eq_single p₁]
              · rw [Finset.sum_eq_single x₂]
                · rw [Matrix.conjTranspose_apply, hWcoh_apply, ite_pos_sh rfl]
                  have hzb_entry := congrFun₂ hcoh_zb (a₁, x₁) (a₁, x₂)
                  change (evalCliffordTWord w_coh)
                      (cohEffSplitEquiv (q_M := q_M) (b_acc := b_acc) e_s (0, (a₁, x₁)))
                      (cohEffSplitEquiv (q_M := q_M) (b_acc := b_acc) e_s (0, (a₁, x₂))) = _ at hzb_entry
                  rw [hzb_entry, hcol a₁ p₁ x₂ x₁]
                  have hsq : star (W_prep (lcuSplitEquiv e_s (((0, a₁), p₁), x₁)) (lcuSplitEquiv e_s (((0, 0), 0), x₁))) *
                      W_prep (lcuSplitEquiv e_s (((0, a₁), p₁), x₁)) (lcuSplitEquiv e_s (((0, 0), 0), x₁)) =
                      ((‖W_prep (lcuSplitEquiv e_s (((0, a₁), p₁), x₁)) (lcuSplitEquiv e_s (((0, 0), 0), x₁))‖ ^ 2 : ℝ) : ℂ) := by
                    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
                  dsimp only [paddedIndexedBlockDiag]
                  rw [ite_pos_sh rfl, ← mul_assoc, mul_comm _ (W_prep _ _), ← mul_assoc, mul_comm (W_prep _ _), hsq]
                · intro x' _ hx'
                  have h0 : W_prep (lcuSplitEquiv e_s (((0, a₁), p₁), x')) (lcuSplitEquiv e_s (((0, 0), 0), x₂)) = 0 := by
                    by_contra hne
                    have := (lcuSplitEquiv_outside_prep e_s 0 0 a₁ 0 p₁ 0 x' x₂).mp
                      (lcuPrep_spectator_word w_prep hwprep_wires _ _ hne)
                    exact hx' this.2
                  rw [h0, mul_zero]
                · simp
              · intro p' _ hp'; refine Finset.sum_eq_zero fun _ _ => ?_
                rw [hWcoh_apply, ite_neg_sh hp'.symm, zero_mul]
              · simp
            · intro a' _ ha'
              refine Finset.sum_eq_zero fun p' _ => Finset.sum_eq_zero fun x' _ => ?_
              by_cases hp' : p₁ = p'
              · subst hp'
                rw [hWcoh_apply, ite_pos_sh rfl]
                have hzb_entry := congrFun₂ hcoh_zb (a₁, x₁) (a', x')
                change (evalCliffordTWord w_coh)
                    (cohEffSplitEquiv (q_M := q_M) (b_acc := b_acc) e_s (0, (a₁, x₁)))
                    (cohEffSplitEquiv (q_M := q_M) (b_acc := b_acc) e_s (0, (a', x'))) = _ at hzb_entry
                rw [hzb_entry]; simp [paddedIndexedBlockDiag, ha'.symm]
              · rw [hWcoh_apply, ite_neg_sh hp', zero_mul]
            · simp
          · intro coh' _ hcoh'
            refine Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun p' _ => Finset.sum_eq_zero fun x' _ => ?_
            have h0 : W_prep (lcuSplitEquiv e_s (((coh', a'), p'), x')) (lcuSplitEquiv e_s (((0, 0), 0), x₂)) = 0 := by
              by_contra hne
              have := (lcuSplitEquiv_outside_prep e_s coh' 0 a' 0 p' 0 x' x₂).mp
                (lcuPrep_spectator_word w_prep hwprep_wires _ _ hne)
              exact hcoh' this.1
            rw [h0, mul_zero]
          · simp
        · intro x' _ hx'
          have h0 : W_prepᴴ (lcuSplitEquiv e_s (((0, 0), 0), x₁)) (lcuSplitEquiv e_s (((0, a₁), p₁), x')) = 0 := by
            rw [Matrix.conjTranspose_apply, star_eq_zero]
            by_contra hne
            have := (lcuSplitEquiv_outside_prep e_s 0 0 a₁ 0 p₁ 0 x' x₁).mp
              (lcuPrep_spectator_word w_prep hwprep_wires _ _ hne)
            exact hx' this.2
          rw [h0, zero_mul]
        · simp
      · intro coh₁ _ hcoh₁
        refine Finset.sum_eq_zero fun a₁ _ => Finset.sum_eq_zero fun p₁ _ => Finset.sum_eq_zero fun x' _ => ?_
        have h0 : W_prepᴴ (lcuSplitEquiv e_s (((0, 0), 0), x₁)) (lcuSplitEquiv e_s (((coh₁, a₁), p₁), x')) = 0 := by
          rw [Matrix.conjTranspose_apply, star_eq_zero]
          by_contra hne
          have := (lcuSplitEquiv_outside_prep e_s coh₁ 0 a₁ 0 p₁ 0 x' x₁).mp
            (lcuPrep_spectator_word w_prep hwprep_wires _ _ hne)
          exact hcoh₁ this.1
        rw [h0, zero_mul]
      · simp
    ext x₁ x₂
    rw [Matrix.conjTranspose_apply, hzb_formula x₂ x₁, hzb_formula x₁ x₂, star_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [star_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, hcol a p x₂ x₁]
    congr 1
    by_cases hlt : a.val < M
    · rw [dite_pos_sh hlt, dite_pos_sh hlt]
      have hH := congrFun₂ (1 - E ⟨a.val, hlt⟩).H.eq x₁ x₂
      rw [Matrix.conjTranspose_apply, Complex.star_def] at hH
      exact hH
    · rw [dite_neg_sh hlt, dite_neg_sh hlt]
      simp [Matrix.one_apply, eq_comm]
  -- (B) Operator-norm error bound `‖zeroBlock U_C - (1 - P).mat‖ ≤ 2 * (2^{q_M} * 2^{-p_prep})`
  have hprep_spec := evalCliffordTWord_binaryTreePrep unconditionalFiniteSynthSpec p_prep hp_prep
    (lcuSelEmb N_s q_M q_D b_acc) (lcuPrepAncEmb N_s q_M q_D b_acc) (lcuPrepFlag N_s q_M q_D b_acc)
    (lcuSelEmb N_s q_M q_D b_acc).injective (lcuPrepAncEmb N_s q_M q_D b_acc).injective
    (lcuSel_disj_prepAnc N_s q_M q_D b_acc)
    (lcuPrepFlag_ne_sel N_s q_M q_D b_acc) (lcuPrepFlag_ne_prepAnc N_s q_M q_D b_acc)
    (paddedUniformVec M q_M)
    (fun s => by dsimp only [paddedUniformVec]; split_ifs <;> positivity)
    (paddedUniformVec_norm_sq hM hqM)
  let U_prep_t := binaryTreePrepTarget unconditionalFiniteSynthSpec p_prep
    (lcuSelEmb N_s q_M q_D b_acc) (lcuPrepAncEmb N_s q_M q_D b_acc) (lcuPrepFlag N_s q_M q_D b_acc)
    (lcuSelEmb N_s q_M q_D b_acc).injective (lcuPrepAncEmb N_s q_M q_D b_acc).injective
    (lcuSel_disj_prepAnc N_s q_M q_D b_acc)
    (lcuPrepFlag_ne_sel N_s q_M q_D b_acc) (lcuPrepFlag_ne_prepAnc N_s q_M q_D b_acc)
    (paddedUniformVec M q_M)
  have hfin := finitePrep_spec p_prep
    (lcuSelEmb N_s q_M q_D b_acc) (lcuPrepAncEmb N_s q_M q_D b_acc) (lcuPrepFlag N_s q_M q_D b_acc)
    (lcuSelEmb N_s q_M q_D b_acc).injective (lcuPrepAncEmb N_s q_M q_D b_acc).injective
    (lcuSel_disj_prepAnc N_s q_M q_D b_acc)
    (lcuPrepFlag_ne_sel N_s q_M q_D b_acc) (lcuPrepFlag_ne_prepAnc N_s q_M q_D b_acc)
    (finitePilotWeights M q_M) hp_prep (paddedUniformVec M q_M) q_M (finitePilotWeights_spec hM)
  obtain ⟨φ_p,hφ_p⟩ := hfin.2.2
  let U_C_ideal_raw := U_prep_tᴴ * W_coh_full * U_prep_t
  let U_C_ideal := reindexMat (lcuSplitVecEquiv (q_M := q_M) (b_acc := b_acc) e_s) U_C_ideal_raw
  have hraw_err : ‖evalCliffordTWord w_C - U_C_ideal_raw‖ ≤
      2 * ((2 : ℝ) ^ q_M * (2 : ℝ) ^ (-(p_prep : ℝ))) := by
    let Wp := Complex.exp (Complex.I * (φ_p : ℂ)) • W_prep
    have hWp_u : Wp ∈ Matrix.unitaryGroup (QubitVec (lcuTotal N_s q_M q_D b_acc)) ℂ := by
      have hu := evalCliffordTWord_mem_unitary w_prep
      rw [Matrix.mem_unitaryGroup_iff'] at hu ⊢
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul]
      have hphase : star (Complex.exp (Complex.I * (φ_p : ℂ))) * Complex.exp (Complex.I * (φ_p : ℂ)) = 1 := by
        rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
        simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
      rw [hphase, one_smul]; exact hu
    have hphase_cancel : evalCliffordTWord w_C = Wpᴴ * W_coh_full * Wp := by
      rw [hWC_eq]
      dsimp only [Wp]
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have hphase : star (Complex.exp (Complex.I * (φ_p : ℂ))) * Complex.exp (Complex.I * (φ_p : ℂ)) = 1 := by
        rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
        simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
      rw [hphase, one_smul]
    have hWcoh_norm : ‖W_coh_full‖ ≤ 1 := by
      have hu : W_coh_full ∈ Matrix.unitaryGroup (QubitVec (lcuTotal N_s q_M q_D b_acc)) ℂ := by
        dsimp only [W_coh_full]
        rw [← evalCliffordTWord_embed]
        exact evalCliffordTWord_mem_unitary _
      exact unitary_l2_opNorm_le_one hu
    have hWp_norm : ‖Wp‖ ≤ 1 := unitary_l2_opNorm_le_one hWp_u
    have hUt_norm : ‖U_prep_t‖ ≤ 1 := unitary_l2_opNorm_le_one hprep_spec.1
    have hsplit : Wpᴴ * W_coh_full * Wp - U_prep_tᴴ * W_coh_full * U_prep_t =
        (Wp - U_prep_t)ᴴ * W_coh_full * Wp + U_prep_tᴴ * W_coh_full * (Wp - U_prep_t) := by
      rw [Matrix.conjTranspose_sub]; noncomm_ring
    rw [hphase_cancel, hsplit]
    have ht1 : ‖(Wp - U_prep_t)ᴴ * W_coh_full * Wp‖ ≤ (2 : ℝ) ^ q_M * (2 : ℝ) ^ (-(p_prep : ℝ)) := by
      calc ‖(Wp - U_prep_t)ᴴ * W_coh_full * Wp‖
          ≤ ‖(Wp - U_prep_t)ᴴ * W_coh_full‖ * ‖Wp‖ := norm_mul_le _ _
        _ ≤ (‖(Wp - U_prep_t)ᴴ‖ * ‖W_coh_full‖) * ‖Wp‖ :=
            mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
        _ ≤ (((2 : ℝ) ^ q_M * (2 : ℝ) ^ (-(p_prep : ℝ))) * 1) * 1 := by
            rw [Matrix.l2_opNorm_conjTranspose]
            exact mul_le_mul (mul_le_mul hφ_p hWcoh_norm (norm_nonneg _) (by positivity))
              hWp_norm (norm_nonneg _) (by positivity)
        _ = (2 : ℝ) ^ q_M * (2 : ℝ) ^ (-(p_prep : ℝ)) := by ring
    have ht2 : ‖U_prep_tᴴ * W_coh_full * (Wp - U_prep_t)‖ ≤ (2 : ℝ) ^ q_M * (2 : ℝ) ^ (-(p_prep : ℝ)) := by
      calc ‖U_prep_tᴴ * W_coh_full * (Wp - U_prep_t)‖
          ≤ ‖U_prep_tᴴ * W_coh_full‖ * ‖Wp - U_prep_t‖ := norm_mul_le _ _
        _ ≤ (‖U_prep_tᴴ‖ * ‖W_coh_full‖) * ‖Wp - U_prep_t‖ :=
            mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
        _ ≤ (1 * 1) * ((2 : ℝ) ^ q_M * (2 : ℝ) ^ (-(p_prep : ℝ))) := by
            rw [Matrix.l2_opNorm_conjTranspose]
            exact mul_le_mul (mul_le_mul hUt_norm hWcoh_norm (norm_nonneg _) zero_le_one)
              hφ_p (norm_nonneg _) (by positivity)
        _ = (2 : ℝ) ^ q_M * (2 : ℝ) ^ (-(p_prep : ℝ)) := by ring
    exact (norm_add_le _ _).trans (by linarith)
  have hideal_zb : zeroBlock U_C_ideal = (1 - P).mat := by
    rw [hzb_vec_eq]
    have hUpt_col0 : ∀ (x : d_sys) (v : QubitVec (lcuTotal N_s q_M q_D b_acc)),
        U_prep_t v (lcuSplitEquiv e_s (((0, 0), 0), x)) =
          if ∀ u, u ∉ Set.range (lcuSelEmb N_s q_M q_D b_acc) → v u = lcuSplitEquiv e_s (((0, 0), 0), x) u then
            (paddedUniformVec M q_M (fun i => v (lcuSelEmb N_s q_M q_D b_acc i)) : ℂ)
          else 0 := by
      intro x v
      refine hprep_spec.2.2 (lcuSplitEquiv e_s (((0, 0), 0), x)) v ?_ ?_ ?_
      · intro i
        have hv : (lcuSelEmb N_s q_M q_D b_acc i).val = N_s + i.val := by simp [lcuSelEmb, offsetEmb_apply]
        have hlt1 : (lcuSelEmb N_s q_M q_D b_acc i).val < cohEffTotal N_s q_M q_D b_acc := by
          rw [hv]; unfold cohEffTotal effTotal; have := i.isLt; omega
        have hlt2 : (lcuSelEmb N_s q_M q_D b_acc i).val < N_s + q_M := by rw [hv]; have := i.isLt; omega
        have hnl3 : ¬ (lcuSelEmb N_s q_M q_D b_acc i).val < N_s := by rw [hv]; omega
        rw [lcuSplitEquiv_apply, dite_pos_sh hlt1, dite_pos_sh hlt2, dite_neg_sh hnl3]
        exact natToQubitVec_zero q_M _
      · intro r
        have hnl : ¬ (lcuPrepAncEmb N_s q_M q_D b_acc r).val < cohEffTotal N_s q_M q_D b_acc := by
          rw [offsetEmb_apply]; omega
        rw [lcuSplitEquiv_apply_coh, dite_neg_sh hnl]; rfl
      · have hnl : ¬ (lcuPrepFlag N_s q_M q_D b_acc).val < cohEffTotal N_s q_M q_D b_acc := by
          dsimp only; omega
        rw [lcuSplitEquiv_apply_coh, dite_neg_sh hnl]; rfl
    have hout_sel_iff : ∀ (coh : (QubitVec w_anc × Fin (2 ^ q_D)) × QubitVec (effExtraWidth (q_M + q_D) b_acc))
        (a : Fin (2 ^ q_M)) (p : QubitVec (q_M + 1)) (x y : d_sys),
        (∀ u, u ∉ Set.range (lcuSelEmb N_s q_M q_D b_acc) →
          lcuSplitEquiv e_s (((coh, a), p), x) u = lcuSplitEquiv e_s (((0, 0), 0), y) u) ↔
        (coh = 0 ∧ p = 0 ∧ x = y) := by
      intro coh a p x y
      constructor
      · intro h
        have h12 := (lcuSplitEquiv_outside_prep e_s coh 0 a 0 p 0 x y).mp (fun u hu =>
          h u fun ⟨r, hr⟩ => hu ⟨⟨r.val, by have := r.isLt; omega⟩, by
            rw [lcuPrepRegEmb_apply]
            rw [dite_pos_sh r.isLt]; exact hr⟩)
        have hp0 : p = 0 := funext fun r => by
          have hu : (⟨cohEffTotal N_s q_M q_D b_acc + r.val, by unfold lcuTotal; have := r.isLt; omega⟩ :
              Fin (lcuTotal N_s q_M q_D b_acc)) ∉ Set.range (lcuSelEmb N_s q_M q_D b_acc) := by
            rintro ⟨s, hs⟩; have hv := congrArg Fin.val hs
            simp only [lcuSelEmb, Function.Embedding.trans_apply, offsetEmb_apply] at hv
            unfold cohEffTotal effTotal at hv; have := s.isLt; omega
          have heq := h _ hu
          rw [lcuSplitEquiv_apply_coh, lcuSplitEquiv_apply_coh, dite_neg_sh (by dsimp only; omega), dite_neg_sh (by dsimp only; omega)] at heq
          dsimp only at heq
          exact (congrArg p (Fin.ext (by dsimp only; omega))).symm.trans heq
        exact ⟨h12.1, hp0, h12.2⟩
      · rintro ⟨rfl, rfl, rfl⟩ u hu
        rw [lcuSplitEquiv_apply, lcuSplitEquiv_apply]
        by_cases h1 : u.val < cohEffTotal N_s q_M q_D b_acc
        · rw [dite_pos_sh h1, dite_pos_sh h1]
          by_cases h2 : u.val < N_s + q_M
          · rw [dite_pos_sh h2, dite_pos_sh h2]
            have h3 : u.val < N_s := by
              by_contra hnl
              exact hu ⟨⟨u.val - N_s, by omega⟩, Fin.ext (by simp [lcuSelEmb, offsetEmb_apply]; omega)⟩
            rw [dite_pos_sh h3, dite_pos_sh h3]
          · rw [dite_neg_sh h2, dite_neg_sh h2]
        · rw [dite_neg_sh h1, dite_neg_sh h1]
    have hsel_proj : ∀ (a : Fin (2 ^ q_M)) (x : d_sys),
        (fun i => lcuSplitEquiv e_s (((0, a), 0), x) (lcuSelEmb N_s q_M q_D b_acc i)) =
          (qubitVecEquivFin q_M).symm a := fun a x => funext fun i => by
      have hv : (lcuSelEmb N_s q_M q_D b_acc i).val = N_s + i.val := by simp [lcuSelEmb, offsetEmb_apply]
      have hlt1 : (lcuSelEmb N_s q_M q_D b_acc i).val < cohEffTotal N_s q_M q_D b_acc := by
        rw [hv]; unfold cohEffTotal effTotal; have := i.isLt; omega
      have hlt2 : (lcuSelEmb N_s q_M q_D b_acc i).val < N_s + q_M := by rw [hv]; have := i.isLt; omega
      have hnl3 : ¬ (lcuSelEmb N_s q_M q_D b_acc i).val < N_s := by rw [hv]; omega
      rw [lcuSplitEquiv_apply, dite_pos_sh hlt1, dite_pos_sh hlt2, dite_neg_sh hnl3]
      exact congrArg ((qubitVecEquivFin q_M).symm a) (Fin.ext (by dsimp only; rw [hv]; omega))
    ext x₁ x₂
    change (U_prep_tᴴ * W_coh_full * U_prep_t) (lcuSplitEquiv e_s (((0, 0), 0), x₁))
      (lcuSplitEquiv e_s (((0, 0), 0), x₂)) = (1 - P).mat x₁ x₂
    rw [Matrix.mul_assoc, Matrix.mul_apply, ← Equiv.sum_comp (lcuSplitEquiv e_s)]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (0 : (QubitVec w_anc × Fin (2 ^ q_D)) × QubitVec (effExtraWidth (q_M + q_D) b_acc))]
    · have hsum_a :
          (∑ a₁ : Fin (2 ^ q_M), ∑ p₁ : QubitVec (q_M + 1), ∑ x' : d_sys,
            U_prep_tᴴ (lcuSplitEquiv e_s (((0, 0), 0), x₁)) (lcuSplitEquiv e_s (((0, a₁), p₁), x')) *
              (W_coh_full * U_prep_t) (lcuSplitEquiv e_s (((0, a₁), p₁), x'))
                (lcuSplitEquiv e_s (((0, 0), 0), x₂))) =
          ∑ a₁ : Fin (2 ^ q_M),
            ((paddedUniformVec M q_M ((qubitVecEquivFin q_M).symm a₁) ^ 2 : ℝ) : ℂ) *
              (if h : a₁.val < M then (1 - E ⟨a₁.val, h⟩).mat x₁ x₂ else (1 : Matrix d_sys d_sys ℂ) x₁ x₂) := by
        refine Finset.sum_congr rfl fun a₁ _ => ?_
        rw [Finset.sum_eq_single (0 : QubitVec (q_M + 1))]
        · rw [Finset.sum_eq_single x₁]
          · rw [Matrix.conjTranspose_apply, hUpt_col0, ite_pos_sh ((hout_sel_iff 0 a₁ 0 x₁ x₁).mpr ⟨rfl, rfl, rfl⟩),
              hsel_proj]
            rw [Matrix.mul_apply, ← Equiv.sum_comp (lcuSplitEquiv e_s)]
            rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
            rw [Finset.sum_eq_single (0 : (QubitVec w_anc × Fin (2 ^ q_D)) × QubitVec (effExtraWidth (q_M + q_D) b_acc))]
            · rw [Finset.sum_eq_single a₁]
              · rw [Finset.sum_eq_single (0 : QubitVec (q_M + 1))]
                · rw [Finset.sum_eq_single x₂]
                  · rw [hWcoh_apply, ite_pos_sh rfl, hUpt_col0,
                      ite_pos_sh ((hout_sel_iff 0 a₁ 0 x₂ x₂).mpr ⟨rfl, rfl, rfl⟩), hsel_proj]
                    have hzb_entry := congrFun₂ hcoh_zb (a₁, x₁) (a₁, x₂)
                    change (evalCliffordTWord w_coh)
                        (cohEffSplitEquiv (q_M := q_M) (b_acc := b_acc) e_s (0, (a₁, x₁)))
                        (cohEffSplitEquiv (q_M := q_M) (b_acc := b_acc) e_s (0, (a₁, x₂))) = _ at hzb_entry
                    rw [hzb_entry]
                    dsimp only [paddedIndexedBlockDiag]
                    rw [ite_pos_sh rfl, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_pow]
                    ring
                  · intro x' _ hx'
                    rw [hUpt_col0, ite_neg_sh (fun h => hx' ((hout_sel_iff 0 a₁ 0 x' x₂).mp h).2.2), mul_zero]
                  · simp
                · intro p' _ hp'; refine Finset.sum_eq_zero fun _ _ => ?_
                  rw [hWcoh_apply, ite_neg_sh hp'.symm, zero_mul]
                · simp
              · intro a' _ ha'
                refine Finset.sum_eq_zero fun p' _ => Finset.sum_eq_zero fun x' _ => ?_
                by_cases hp' : (0 : QubitVec (q_M + 1)) = p'
                · subst hp'
                  rw [hWcoh_apply, ite_pos_sh rfl]
                  have hzb_entry := congrFun₂ hcoh_zb (a₁, x₁) (a', x')
                  change (evalCliffordTWord w_coh)
                      (cohEffSplitEquiv (q_M := q_M) (b_acc := b_acc) e_s (0, (a₁, x₁)))
                      (cohEffSplitEquiv (q_M := q_M) (b_acc := b_acc) e_s (0, (a', x'))) = _ at hzb_entry
                  rw [hzb_entry]; simp [paddedIndexedBlockDiag, ha'.symm]
                · rw [hWcoh_apply, ite_neg_sh hp', zero_mul]
              · simp
            · intro coh' _ hcoh'
              refine Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun p' _ => Finset.sum_eq_zero fun x' _ => ?_
              rw [hUpt_col0, ite_neg_sh (fun h => hcoh' ((hout_sel_iff coh' a' p' x' x₂).mp h).1), mul_zero]
            · simp
          · intro x' _ hx'
            rw [Matrix.conjTranspose_apply, hUpt_col0,
              ite_neg_sh (fun h => hx' ((hout_sel_iff 0 a₁ 0 x' x₁).mp h).2.2), star_zero, zero_mul]
          · simp
        · intro p₁ _ hp₁; refine Finset.sum_eq_zero fun x' _ => ?_
          rw [Matrix.conjTranspose_apply, hUpt_col0,
            ite_neg_sh (fun h => hp₁ ((hout_sel_iff 0 a₁ p₁ x' x₁).mp h).2.1), star_zero, zero_mul]
        · simp
      rw [hsum_a]
      have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
      have hval_eq : ∀ a₁ : Fin (2 ^ q_M),
          pilotQubitVecToNat ((qubitVecEquivFin q_M).symm a₁) = a₁.val := fun a₁ => by
        rw [pilotQubitVecToNat_eq_qubitVecToNat]
        change qubitVecToNat (natToQubitVec q_M a₁.val) = a₁.val
        rw [qubitVecToNat_natToQubitVec, Nat.mod_eq_of_lt a₁.isLt]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a₁ : Fin (2 ^ q_M) => a₁.val < M)]
      have hge0 : ∑ a₁ ∈ Finset.univ.filter (fun a₁ : Fin (2 ^ q_M) => ¬ a₁.val < M),
          ((paddedUniformVec M q_M ((qubitVecEquivFin q_M).symm a₁) ^ 2 : ℝ) : ℂ) *
            (if h : a₁.val < M then (1 - E ⟨a₁.val, h⟩).mat x₁ x₂ else (1 : Matrix d_sys d_sys ℂ) x₁ x₂) = 0 :=
        Finset.sum_eq_zero fun a₁ ha₁ => by
          have hnl : ¬ a₁.val < M := (Finset.mem_filter.mp ha₁).2
          simp [paddedUniformVec, hval_eq, hnl]
      rw [hge0, add_zero]
      have h1P : (1 - P).mat x₁ x₂ = (((M : ℝ)⁻¹ : ℝ) : ℂ) * ∑ i : Fin M, (1 - E i).mat x₁ x₂ := by
        dsimp only [P]
        rw [HermitianMat.mat_sub, HermitianMat.mat_one, HermitianMat.mat_smul,
          HermitianMat.mat_finset_sum, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply,
          Complex.real_smul]
        have hsub : ∑ i : Fin M, (1 - E i).mat x₁ x₂ = ∑ i : Fin M, ((1 : Matrix d_sys d_sys ℂ) x₁ x₂ - (E i).mat x₁ x₂) :=
          Finset.sum_congr rfl fun i _ => by rw [HermitianMat.mat_sub, HermitianMat.mat_one, Matrix.sub_apply]
        rw [hsub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_sub, ← mul_assoc, Complex.ofReal_inv, Complex.ofReal_natCast,
          inv_mul_cancel₀ (by positivity : (M : ℂ) ≠ 0), one_mul]
      rw [h1P, Finset.mul_sum]
      refine Finset.sum_bij (fun a₁ ha₁ => (⟨a₁.val, (Finset.mem_filter.mp ha₁).2⟩ : Fin M))
        (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro a₁ _ a₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin M → ℕ) h)
      · intro i _
        exact ⟨⟨i.val, lt_of_lt_of_le i.isLt hqM⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩
      · intro a₁ ha₁
        have hlt : a₁.val < M := (Finset.mem_filter.mp ha₁).2
        rw [dite_pos_sh hlt]
        simp only [paddedUniformVec, hval_eq, hlt, ↓reduceIte, inv_pow, Real.sq_sqrt hMpos.le]
    · intro coh₁ _ hcoh₁
      refine Finset.sum_eq_zero fun a₁ _ => Finset.sum_eq_zero fun p₁ _ => Finset.sum_eq_zero fun x' _ => ?_
      rw [Matrix.conjTranspose_apply, hUpt_col0,
        ite_neg_sh (fun h => hcoh₁ ((hout_sel_iff coh₁ a₁ p₁ x' x₁).mp h).1), star_zero, zero_mul]
    · simp
  refine ⟨hlen, hUC_u, hzb_herm, ?_⟩
  rw [← hideal_zb]
  have hzb_sub : zeroBlock U_C - zeroBlock U_C_ideal = zeroBlock (U_C - U_C_ideal) := by
    ext x y; rfl
  rw [hzb_sub]
  have hre : U_C - U_C_ideal = reindexMat (lcuSplitVecEquiv (q_M := q_M) (b_acc := b_acc) e_s) (evalCliffordTWord w_C - U_C_ideal_raw) := by
    ext p q; rfl
  calc ‖zeroBlock (U_C - U_C_ideal)‖
      ≤ ‖U_C - U_C_ideal‖ := zeroBlock_norm_le _
    _ = ‖reindexMat (lcuSplitVecEquiv (q_M := q_M) (b_acc := b_acc) e_s) (evalCliffordTWord w_C - U_C_ideal_raw)‖ := by rw [hre]
    _ ≤ ‖evalCliffordTWord w_C - U_C_ideal_raw‖ := reindexMat_l2_opNorm_le _ _
    _ ≤ 2 * ((2 : ℝ) ^ q_M * (2 : ℝ) ^ (-(p_prep : ℝ))) := hraw_err

def finitePilotLCUWord {n M a S k_q j l : ℕ} {ε : ℝ}
    {C : Fin M → LocalGateCircuitDesc a n S} {O : Fin M → HermitianMat (QubitVec n) ℂ}
    (r : FreshLevelSampler (ε := ε) unconditionalFiniteSynthSpec C O k_q j l)
    (p_prep : ℕ)
    (acc : Fin M → Fin (2 ^ r.base.q_D) → ℕ) :
    List (CliffordTGate (lcuAncWidth r.base.w_anc r.base.q_M r.base.q_D 0 +
      peelingK M k_q j l*n)) :=
  embedCliffordTWord (pilotRoute (p := r.base.q_M+1) r.e_coh_wire).toEmbedding
    (finitePaddedLCUWord (b_acc := 0) r.hqM_le p_prep r.addrEmb r.base.yEmb r.base.w_idx acc)

private lemma pilotEffect_congr {M : ℕ} {W Y d : Type} [Fintype W] [DecidableEq W] [Zero W]
    [Fintype Y] [DecidableEq Y] [Zero Y] [Fintype d] [DecidableEq d]
    {U V : Fin M → Matrix ((W × Y) × d) ((W × Y) × d) ℂ} (h : U = V)
    (hU : ∀ i, U i ∈ Matrix.unitaryGroup ((W × Y) × d) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup ((W × Y) × d) ℂ)
    (acc : Fin M → Y → ℕ) (i : Fin M) :
    compiledEffect (b := 0) U hU acc i = compiledEffect (b := 0) V hV acc i := by
  subst V
  rfl

/-- The LCU word routed to a clean ancilla prefix and row-major data suffix. -/
theorem exists_finitePilotLCU {n M a S k_q j l : ℕ} {ε : ℝ}
    {C : Fin M → LocalGateCircuitDesc a n S} {O : Fin M → HermitianMat (QubitVec n) ℂ}
    (r : FreshLevelSampler (ε := ε) unconditionalFiniteSynthSpec C O k_q j l)
    (hM : 1 ≤ M) (p_prep : ℕ) (hp : 1 ≤ p_prep)
    (acc : Fin M → Fin (2 ^ r.base.q_D) → ℕ) (hacc : ∀ i y, acc i y ≤ 2 ^ 0) :
    let K := peelingK M k_q j l
    let a_C := lcuAncWidth r.base.w_anc r.base.q_M r.base.q_D 0
    let E := fun i => compiledEffect (b := 0) r.base.V_real r.base.hV_u acc i
    let P := ((M : ℝ)⁻¹) • ∑ i, E i
    ∃ w_C : List (CliffordTGate (a_C + K*n)),
      w_C.length ≤ 2 * r.base.w_idx.length + 2 * r.base.q_M + 2 * 0 +
        2 ^ r.base.q_M * 2 ^ r.base.q_D * (108 * (r.base.q_M + r.base.q_D) + 120 * 0 + 51) +
        2 * (2 ^ r.base.q_M * (unconditionalFiniteSynthSpec.gateCount 2 p_prep + 108 * r.base.q_M + 12)) ∧
      (zeroBlock (reindexMat (pilotDataLayout a_C K n) (evalCliffordTWord w_C))).IsHermitian ∧
      ‖zeroBlock (reindexMat (pilotDataLayout a_C K n) (evalCliffordTWord w_C)) - (1-P).mat‖ ≤
        2 * ((2 : ℝ) ^ r.base.q_M * (2 : ℝ) ^ (-(p_prep : ℝ))) ∧
      w_C = finitePilotLCUWord r p_prep acc := by
  intro K a_C E P
  let c := finitePaddedLCUWord (b_acc := 0) r.hqM_le p_prep r.addrEmb r.base.yEmb r.base.w_idx acc
  have h := evalCliffordTWord_finitePaddedLCU (b_acc := 0) hM r.hqM_le p_prep hp
    r.base.e_s r.addrEmb r.base.yEmb r.base.hyEmb r.hAddrPerm r.hAddrZero r.base.w_idx acc hacc
  refine ⟨embedCliffordTWord (pilotRoute (p := r.base.q_M+1) r.e_coh_wire).toEmbedding c, ?_, ?_⟩
  · rw [embedCliffordTWord_length]; exact h.1
  rw [pilotLCU_reindex r.base.e_s r.e_coh_wire r.hAlign c]
  refine ⟨h.2.2.1, ?_, rfl⟩
  have hV : r.base.V_real = fun i =>
      let w_x := xorPatternWord r.addrEmb (natToQubitVec r.base.q_M i.val)
      reindexMat r.base.e_s (evalCliffordTWord (w_x ++ r.base.w_idx ++ w_x)) := by
    funext i; rw [r.base.hV_eq, r.w_at_eq]
  dsimp only [P, E]
  simp only [pilotEffect_congr hV r.base.hV_u (fun i => reindexMat_mem_unitary _ (evalCliffordTWord_mem_unitary _)) acc]
  exact h.2.2.2

private lemma pilotSplitL {a b : ℕ} (x : QubitVec a) (y : QubitVec b) (i : Fin a) :
    splitAddEquiv a b (x,y) (finSumFinEquiv (.inl i)) = x i := by
  dsimp only [splitAddEquiv, Equiv.coe_fn_mk]
  split
  · rfl
  · rename_i h; exact (h i.isLt).elim

private lemma pilotSplitR {a b : ℕ} (x : QubitVec a) (y : QubitVec b) (i : Fin b) :
    splitAddEquiv a b (x,y) (finSumFinEquiv (.inr i)) = y i := by
  dsimp only [splitAddEquiv, Equiv.coe_fn_mk]
  split
  · rename_i h; change a + i.val < a at h; omega
  exact congrArg y (Fin.ext (by change a+i.val-a = i.val; omega))

private def pilotERoute {a m d N : ℕ} (e : Fin a ⊕ (Fin m ⊕ Fin d) ≃ Fin N) :
    Fin N ≃ Fin (a+(m+d)) :=
  e.symm.trans ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv)

private lemma pilotEInit {N w m d K n : ℕ}
    (e_s : (QubitVec w × Fin (2 ^ d)) × (Fin K → QubitVec n) ≃ QubitVec N)
    (e : Fin (w+d+effExtraWidth (m+d) 0) ⊕ (Fin m ⊕ Fin (K*n)) ≃ Fin (cohEffTotal N m d 0))
    (h : CohWireAligned e_s e) (i : Fin (2^m)) (x : Fin K → QubitVec n) :
    (wireRelabelEquiv (pilotERoute e)).symm
      (splitAddEquiv (w+d+effExtraWidth (m+d) 0) (m+K*n)
        (0,splitAddEquiv m (K*n) ((qubitVecEquivFin m).symm i,batchFlatEquiv K n x))) =
      cohEffSplitEquiv (q_M := m) (b_acc := 0) e_s (0,i,x) := by
  obtain ⟨ea,ha,he⟩ := h
  funext u
  rw [he,ha]
  change splitAddEquiv (w+d+effExtraWidth (m+d) 0) (m+K*n)
    (0,splitAddEquiv m (K*n) ((qubitVecEquivFin m).symm i,batchFlatEquiv K n x))
    (pilotERoute e u) = _
  dsimp only [pilotERoute, Equiv.trans_apply]
  rcases e.symm u with r | (r|r)
  · exact pilotSplitL _ _ _
  · exact (pilotSplitR _ _ _).trans (pilotSplitL _ _ _)
  · exact (pilotSplitR _ _ _).trans (pilotSplitR _ _ _)

/-- Exact indexed effect with label and batch data on adjacent wire ranges. -/
def finitePilotEWord {n M a S k_q j l : ℕ} {ε : ℝ}
    {C : Fin M → LocalGateCircuitDesc a n S} {O : Fin M → HermitianMat (QubitVec n) ℂ}
    (r : FreshLevelSampler (ε := ε) unconditionalFiniteSynthSpec C O k_q j l)
    (acc : Fin M → Fin (2 ^ r.base.q_D) → ℕ) :
    List (CliffordTGate (r.base.w_anc + r.base.q_D + effExtraWidth (r.base.q_M + r.base.q_D) 0 +
      (r.base.q_M + peelingK M k_q j l*n))) :=
  embedCliffordTWord (pilotERoute r.e_coh_wire).toEmbedding
    (coherentIndexedEffectWord (b_acc := 0) r.addrEmb r.base.yEmb r.base.w_idx
      (padAccTable M r.hqM_le acc) true)

theorem exists_finitePilotE {n M a S k_q j l : ℕ} {ε : ℝ}
    {C : Fin M → LocalGateCircuitDesc a n S} {O : Fin M → HermitianMat (QubitVec n) ℂ}
    (r : FreshLevelSampler (ε := ε) unconditionalFiniteSynthSpec C O k_q j l)
    (acc : Fin M → Fin (2 ^ r.base.q_D) → ℕ) (hacc : ∀ i y, acc i y ≤ 2 ^ 0) :
    let K := peelingK M k_q j l
    let a_E := r.base.w_anc + r.base.q_D + effExtraWidth (r.base.q_M + r.base.q_D) 0
    let E := fun i => compiledEffect (b := 0) r.base.V_real r.base.hV_u acc i
    ∃ w_E : List (CliffordTGate (a_E + (r.base.q_M + K*n))),
      w_E.length ≤ 2 * r.base.w_idx.length + 2 * r.base.q_M + 2 ^ r.base.q_M * 2 ^ r.base.q_D *
        (108 * (r.base.q_M + r.base.q_D) + 96) ∧
      let eAD := (Equiv.prodCongr (qubitVecEquivFin r.base.q_M).symm (batchFlatEquiv K n)).trans
        (splitAddEquiv r.base.q_M (K*n))
      reindexMat eAD (zeroBlock (reindexMat (splitAddEquiv a_E (r.base.q_M + K*n))
        (evalCliffordTWord w_E))) = paddedIndexedBlockDiag M r.hqM_le (fun i => (E i).mat) 0 ∧
        w_E = finitePilotEWord r acc := by
  intro K a_E E
  let c := coherentIndexedEffectWord (b_acc := 0) r.addrEmb r.base.yEmb r.base.w_idx
    (padAccTable M r.hqM_le acc) true
  refine ⟨embedCliffordTWord (pilotERoute r.e_coh_wire).toEmbedding c, ?_, ?_⟩
  · rw [embedCliffordTWord_length]
    refine (coherentIndexedEffectWord_length_le (b_acc := 0) r.addrEmb r.base.yEmb r.base.w_idx
      (padAccTable M r.hqM_le acc) true).trans ?_
    simp only [mul_zero, add_zero]
    exact Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ (Nat.add_le_add le_rfl (by decide)))
  intro eAD
  refine ⟨?_,rfl⟩
  rw [evalCliffordTWord_relabelEquiv]
  have h := (r.hcoh_effect 0 0 (by simp) acc hacc true).2.2.2
  have h0 := sub_eq_zero.mp (norm_le_zero_iff.mp h)
  simp only [Complex.ofReal_one, one_smul, ↓reduceIte] at h0
  refine Eq.trans ?_ h0.symm
  ext ⟨i,x⟩ ⟨j,y⟩
  change evalCliffordTWord c ((wireRelabelEquiv (pilotERoute r.e_coh_wire)).symm
      (splitAddEquiv a_E (r.base.q_M + K*n)
        (0,splitAddEquiv r.base.q_M (K*n) ((qubitVecEquivFin r.base.q_M).symm i,batchFlatEquiv K n x))))
      ((wireRelabelEquiv (pilotERoute r.e_coh_wire)).symm
      (splitAddEquiv a_E (r.base.q_M + K*n)
        (0,splitAddEquiv r.base.q_M (K*n) ((qubitVecEquivFin r.base.q_M).symm j,batchFlatEquiv K n y)))) = _
  rw [pilotEInit r.base.e_s r.e_coh_wire r.hAlign i x, pilotEInit r.base.e_s r.e_coh_wire r.hAlign j y]
  rfl

open ResetFreshTree

def finitePilotRepeat {n B : ℕ} {α : Type} (T : ResetFreshTree n B α) :
    (m : ℕ) → ResetFreshTree n B (Fin m → α)
  | 0 => .halt Fin.elim0
  | m+1 =>
    (T.bind fun a => (finitePilotRepeat T m).map (Prod.mk a)).map
      (fun p => Fin.cons p.1 p.2)

def finitePilotTree {K n a B X : ℕ} (hK : K ≤ B) (hX : 1 ≤ X) (k_q p : ℕ)
    (w : List (CliffordTGate (a+K*n))) : ResetFreshTree n B (Fin X) :=
  let H := 4096*(1+k_q)
  let s := pilotRealizedStep hK X unconditionalFiniteSynthSpec p w
  let dec := pilotRealizedDecode hK hX unconditionalFiniteSynthSpec p w
  let T : ResetFreshTree n B (Fin X) := .measure s fun y => .halt (dec y)
  (finitePilotRepeat T H).map (kthOrderStat hX (1 + H / 1024))

/-- Realize the independent product by repeated calls on disjoint fresh copies. -/
private theorem pilotRepeatFinite {n B : ℕ} {C G Q D : ℝ} {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {T : ResetFreshTree n B α} (h : T.BoundsR C G Q D) (m : ℕ) :
    ∃ U : ResetFreshTree n B (Fin m → α), U.BoundsR (m*C) (m*G) Q (m*D) ∧
      (∀ ρ, U.law ρ = probProdPi (fun _ : Fin m => T.law ρ)) ∧ U = finitePilotRepeat T m := by
  induction m with
  | zero =>
    refine ⟨.halt Fin.elim0, ⟨by trivial, by simp, by simp, h.width, by simp⟩, ?_, rfl⟩
    intro ρ
    ext f
    have hf : f = Fin.elim0 := funext fun i => Fin.elim0 i
    subst hf
    simp [law, ProbDistribution.constant, probProdPi_apply]
  | succ m ih =>
    obtain ⟨U, hu, hlub, heq⟩ := ih
    let e : α × (Fin m → α) → Fin (m+1) → α := fun p => Fin.cons p.1 p.2
    refine ⟨(T.bind fun a => U.map (Prod.mk a)).map e, ?_, ?_, by rw [heq]; rfl⟩
    · convert (h.bind (f := fun a => U.map (Prod.mk a)) (fun a => hu.map (Prod.mk a))).map e using 1 <;>
        push_cast <;> ring
    intro ρ
    rw [law_map, law_bind_pair, hlub]
    ext x
    rw [probMap_apply, probProdPi_apply, Fin.prod_univ_succ]
    have hf : Finset.univ.filter (fun p : α × (Fin m → α) => e p = x) =
        {(x 0, fun i : Fin m => x i.succ)} := by
      ext ⟨a,b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · intro hh
        exact ⟨by simpa [e] using congrFun hh 0, funext fun i => by simpa [e] using congrFun hh i.succ⟩
      · rintro ⟨rfl,rfl⟩
        funext i
        cases i using Fin.cases <;> simp [e]
    rw [hf, Finset.sum_singleton, probBind_apply, probProdPi_apply]

/-- Repeating the counter pilot uses H fresh batches with no growth in live width. -/
theorem exists_finitePilotTree {K n a B X : ℕ} (hK : K ≤ B) (hX : 1 ≤ X) (k_q : ℕ)
    (p : ℕ) (hp : 1 ≤ p) (w : List (CliffordTGate (a+K*n)))
    (P : HermitianMat (Fin K → QubitVec n) ℂ) (h0 : 0 ≤ P) (h1 : P ≤ 1)
    {δ : ℝ} (hz : ‖zeroBlock (reindexMat (pilotDataLayout a K n) (evalCliffordTWord w)) -
      (1-P).mat‖ ≤ δ) :
    let H := 4096*(1+k_q)
    let G := (X - 1) * (w.length * max 15 (ctrlLocalGateCount unconditionalFiniteSynthSpec p) +
      108 * a + 139 * counterBits (X-1) + 36)
    let Q := K*n+pilotAncWidth X a
    ∃ T : ResetFreshTree n B (Fin X), T.BoundsR ((H:ℝ)*K) ((H:ℝ)*G) Q ((H:ℝ)*Q) ∧
      (∀ ρ, tvDist (T.law ρ) ((pilotOrderStatProto P h0 h1 hX k_q).protocolLaw (ρ ⊗ᴹ^ K)) ≤
        (H:ℝ) * (((X-1 : ℕ) : ℝ) * (w.length : ℝ) * (2 : ℝ) ^ (-(p : ℝ)) +
          (X : ℝ) * ((X-1 : ℕ) : ℝ) * δ)) ∧ T = finitePilotTree hK hX k_q p w := by
  intro H G Q
  let s := pilotRealizedStep hK X unconditionalFiniteSynthSpec p w
  let dec := pilotRealizedDecode hK hX unconditionalFiniteSynthSpec p w
  let T : ResetFreshTree n B (Fin X) := .measure s fun y => .halt (dec y)
  have hG : s.stepGateCount ≤ G := by
    unfold RealizedQuantumStep.stepGateCount
    dsimp only [s, pilotRealizedStep]
    rw [embedCliffordTWord_length]
    exact compiledPilotStepWord_length_le (X := X) (a_C := a) (d := K*n) unconditionalFiniteSynthSpec p hp w
  have hb : T.BoundsR K G Q Q := by
    refine ⟨?_, by positivity, by positivity, by positivity, by positivity⟩
    simp only [Nat.floor_natCast]
    exact ⟨le_rfl, hG, le_rfl, le_rfl, fun _ => trivial⟩
  let _ : Nonempty (Fin X) := ⟨⟨0,hX⟩⟩
  obtain ⟨U,hU,hu,heq⟩ := pilotRepeatFinite hb H
  let k_ord := 1 + H / 1024
  refine ⟨U.map (kthOrderStat hX k_ord), hU.map _, ?_, by rw [heq]; rfl⟩
  intro ρ
  let ω := ρ ⊗ᴹ^ K
  have hid :
      (pilotOrderStatProto P h0 h1 hX k_q).protocolLaw ω =
        probMap (kthOrderStat hX k_ord)
          (probProdPi (fun _ : Fin H => (pilotStepPOVM P h0 h1 hX).measure ω)) := by
    unfold pilotOrderStatProto AdaptiveBatchProtocol.protocolLaw
    rw [outputLaw_protoMapOut, outputLaw_protoRepeatIndep]
    congr 1; congr 1; funext _
    ext j
    have hpt : ∀ {β : Type} [Fintype β] [DecidableEq β] (μ : ProbDistribution β) (a : β),
        (μ a : ℝ) = probExpect μ (fun x => if x = a then (1 : ℝ) else 0) := fun μ a => by
      unfold probExpect; rw [Finset.sum_eq_single a]; · simp
      · intro x _ hx; simp [hx]
      · simp
    rw [hpt, hpt]
    unfold AdaptiveBatchProtocol.outputLaw
    rw [probExpect_map, probExpect_transcriptLaw_protoSingleStep (h := fun x => if x = j then (1 : ℝ) else 0)]
    change probExpect ((singleCopyPOVM (pilotStepPOVM P h0 h1 hX)).measure (ω ⊗ᴹ^ 1)) _ = _
    rw [singleCopyPOVM_measure]; rfl

  have ht : T.law ρ = probMap dec (s.stepPOVM.measure ω) := by
    ext j
    have hpt : ∀ (μ : ProbDistribution (Fin X)),
        (μ j : ℝ) = probExpect μ (fun x => if x = j then (1 : ℝ) else 0) := fun μ => by
      simp [probExpect]
    rw [hpt, hpt, probExpect_law]
    exact (probExpect_map dec (s.stepPOVM.measure ω) (fun x => if x = j then (1 : ℝ) else 0)).symm
  rw [law_map, hu, hid]
  refine (tvDist_probMap_le _ _ _).trans ?_
  refine (tvDist_probProdPi_fin_le _ _).trans ?_
  simp only [ht, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left (pilotRealizedStep_tv hK hX unconditionalFiniteSynthSpec p hp w P h0 h1 hz ω)
    (Nat.cast_nonneg H)


end
end WUP.GeneralTomography

