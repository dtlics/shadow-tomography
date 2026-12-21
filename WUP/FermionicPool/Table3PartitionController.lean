import WUP.FermionicPool.Table3PartitionLinks
import WUP.FermionicPool.UpperFullList

/-! A single static RAM program computes the colored links for all vertices.
The two input blocks list the active triples and the marked vertices. -/
namespace WUP.FermionicPool.LinkTable
open WUP.PauliTomography WUP.Foundations NatProgram
variable {n : ℕ}

private def pairs (n : ℕ) : Finset (Edge n) := Finset.powersetCard 2 Finset.univ

private lemma pairs_card (n : ℕ) : (pairs n).card ≤ (2*n)^2 := by
  rw [pairs, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have h := Nat.descFactorial_le_pow (2*n) 2
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h
  exact le_trans (Nat.le_mul_of_pos_left _ (Nat.factorial_pos 2)) h

private def tIndex (T : Finset (Edge n)) : ↥T ≃ Fin T.card :=
  (@enumerate _ (edgeOrder n) T).symm

private def src (T : Finset (Edge n)) (e : Edge n) : ℕ :=
  if h : e ∈ T then (tIndex T ⟨e,h⟩).val else 0

private def outIndex (n : ℕ) :
    (Fin (2*n) × ↥(pairs n)) ≃ Fin (2*n*(pairs n).card) :=
  ((Equiv.refl _).prodCongr (tIndex (pairs n))).trans finProdFinEquiv

private def addr (out : ℕ) (v : Fin (2*n)) (p : Edge n) : ℕ :=
  if h : p ∈ pairs n then out + (outIndex n (v,⟨p,h⟩)).val else 0

private lemma addr_inj (out : ℕ) (v w : Fin (2*n)) (p q : Edge n)
    (hp : p ∈ pairs n) (hq : q ∈ pairs n) (he : addr out v p = addr out w q) :
    v = w ∧ p = q := by
  simp only [addr, dite_eq_left hp, dite_eq_left hq, Nat.add_right_inj] at he
  have h := (outIndex n).injective (Fin.ext he)
  exact ⟨congrArg Prod.fst h, congrArg (fun x => x.2.val) h⟩

private def input (T S : Finset (Edge n)) (M : Edge n) (j : ℕ) : ℕ :=
  if h : j < T.card then
    if ((tIndex T).symm ⟨j,h⟩).val ∈ S then 1 else 0
  else if h : j-T.card < 2*n then
    if (⟨j-T.card,h⟩ : Fin (2*n)) ∈ M then 1 else 0
  else 0

private lemma input_src (T S : Finset (Edge n)) (M : Edge n) (e : Edge n) (he : e ∈ T) :
    src T e < T.card + 2*n ∧ input T S M (src T e) = if e ∈ S then 1 else 0 := by
  have h := (tIndex T ⟨e,he⟩).isLt
  simp only [src, dite_eq_left he, input, dite_eq_left h, Fin.eta, Equiv.symm_apply_apply]
  exact ⟨by omega,trivial⟩

private lemma input_mark (T S : Finset (Edge n)) (M : Edge n) :
    MarkInput M (fun v => .load (T.card+v.val)) (input T S M) (T.card+2*n) := by
  apply mark_load
  intro w
  refine ⟨by omega,?_⟩
  simp [input, w.isLt]

private lemma compile_cost_bound (i : Fin (2*n)) (Δ : ℕ) (a : NatProgram)
    (ha : cost a ≤ 2*n * ((pairs n).card * (6*n+10) +
      (pairs n).card * (5 + 2*Δ * (3 + 5*(pairs n).card)))) :
    let N := (triplesAt n i).card + 2*n + 2*n*(pairs n).card
    let W := width N (2*Δ+1)
    sramWorstBitOps (compile (cost a) N W a) ≤ 10000000*(2*n+Δ+2)^20 := by
  let N := (triplesAt n i).card + 2*n + 2*n*(pairs n).card
  let W := width N (2*Δ+1)
  let x := 2*n+Δ+2
  have hx : 1 ≤ x := by unfold x; omega
  have hnx : 2*n ≤ x := by unfold x; omega
  have hdx : Δ ≤ x := by unfold x; omega
  have h13 : x ≤ x^3 := by simpa using Nat.pow_le_pow_right hx (by decide : 1 ≤ 3)
  have hp := (pairs_card n).trans (Nat.pow_le_pow_left hnx 2)
  have ht := (card_triplesAt_le n i).trans (Nat.pow_le_pow_left hnx 3)
  have hN : N ≤ 3*x^3 := by
    have hm := Nat.mul_le_mul hnx hp
    rw [show x*x^2 = x^3 by ring] at hm
    unfold N
    omega
  have hW : W ≤ 3*x^3 := by
    apply Nat.clog_le_of_le_pow
    have hh : max N (2*Δ+1) ≤ 3*x^3 := by omega
    exact lt_of_le_of_lt hh Nat.lt_two_pow_self
  have haddr : sramAddrWidth N ≤ 3*x^3 := by
    exact max_le (by omega) (Nat.clog_le_of_le_pow (hN.trans Nat.lt_two_pow_self.le))
  have hsum : sramAddrWidth N + W + 1 ≤ 7*x^3 := by omega
  have hc : cost a ≤ 40*x^6 := by
    refine ha.trans ?_
    calc
      _ ≤ x * (x^2 * (16*x^3) + x^2 * (21*x^3)) := by
        have h₁ : 6*n+10 ≤ 16*x^3 := by omega
        have h₂ : 5 + 2*Δ * (3 + 5*(pairs n).card) ≤ 21*x^3 := by
          have h₂' : 2*Δ * (3 + 5*(pairs n).card) ≤ 2*x * (8*x^2) := by
            exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hdx)
              (by have := Nat.pow_le_pow_right hx (by decide : 0 ≤ 2); simp only [pow_zero] at this; omega)
          rw [show 2*x*(8*x^2) = 16*x^3 by ring] at h₂'
          omega
        exact Nat.mul_le_mul hnx (Nat.add_le_add (Nat.mul_le_mul hp h₁) (Nat.mul_le_mul hp h₂))
      _ = 37*x^6 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by decide)
  refine (compile_cost a (cost a) N W).2.trans ?_
  calc
    _ ≤ 40*x^6 * (40 * (7*x^3)^2) := Nat.mul_le_mul hc
      ((NatExpr.unitCost_le N W).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsum 2)))
    _ = 78400*x^12 := by ring
    _ ≤ 10000000*x^20 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right hx (by decide))

theorem partitionController (i : Fin (2*n)) (Δ : ℕ) :
    ∃ (R N W : ℕ) (p : SRamProg R N W)
      (init : Finset (Edge n) → Edge n → SRamState R N W)
      (read : SRamState R N W → Fin (2*n) → Edge n → ℕ),
      sramMaxCoins p = 0 ∧ sramWorstBitOps p ≤ 10000000*(2*n+Δ+2)^20 ∧
      ∀ S M (assign : Edge n → Fin (2*n)), S ⊆ triplesAt n i →
        (∀ e ∈ S, assign e ∈ e ∩ M ∧ ∀ w ∈ e ∩ M, assign e ≤ w) →
        ∀ coins v (q : Edge n), q.card = 2 →
          read (sramFinalState p coins (init S M)) v q =
            if q ∈ linkSet S assign v then color (linkSet S assign v) Δ q + 1 else 0 := by
  let T := triplesAt n i
  let out := T.card+2*n
  let N := out+2*n*(pairs n).card
  let W := width N (2*Δ+1)
  let mark : Fin (2*n) → NatExpr := fun w => .load (T.card+w.val)
  let a := buildLinks T (pairs n) (src T) mark (addr out) Δ
  let init : Finset (Edge n) → Edge n → SRamState (cost a+1) N W :=
    fun S M => ⟨fun _ => sramZero W, fun k => sramWrap W (input T S M k.val), 0⟩
  refine ⟨_,_,_,compile (cost a) N W a,init,fun s v q => (s.readMemNat (addr out v q)).val,
    (compile_cost a _ _ _).1, compile_cost_bound i Δ a
      (buildLinks_cost T (pairs n) (src T) mark (addr out) Δ (fun _ => le_rfl)), ?_⟩
  intro S M assign hS hassign coins v q hq
  have ha (w : Fin (2*n)) (p : Edge n) (hp : p ∈ pairs n) :
      out ≤ addr out w p ∧ addr out w p < N := by
    rw [addr, dite_eq_left hp]
    exact ⟨Nat.le_add_right .., Nat.add_lt_add_left (outIndex n (w,⟨p,hp⟩)).isLt _⟩
  have he (w : Fin (2*n)) : linkSet S assign w ⊆ pairs n := by
    intro p hp
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨he,hw⟩ := Finset.mem_filter.mp he
    have hmem := (Finset.mem_inter.mp (hassign e he).1).1
    rw [hw] at hmem
    refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_erase_of_mem hmem, (triplesAt_mem_iff.mp (hS he)).1]
  obtain ⟨hf,_,hv⟩ := buildLinks_spec T (pairs n) S M (src T) mark (addr out) Δ assign
    (input T S M) (N := N) (H := 2*Δ+1) (out := out) hS hassign
    (input_src T S M) (input_mark T S M) (Nat.le_add_right ..) le_rfl (addr_inj out) ha he
  have hi (k : ℕ) (hk : k < N) : ((init S M).readMemNat k).val = input T S M k := by
    have hN : 0 < N := by omega
    have hW : 2*Δ+1 < 2^W := (width_spec N _).2
    have hb : input T S M k < 2^W := by unfold input; split_ifs <;> omega
    simp [SRamState.readMemNat,hN,init,Nat.mod_eq_of_lt hk,Nat.mod_eq_of_lt hb]
  have hp : q ∈ pairs n := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hq⟩
  exact (compile_spec a (input T S M) coins (init S M) hi hf le_rfl (width_spec N _).1
    (width_spec N _).2 _ (ha v q hp).2).trans (hv v q hp)

end WUP.FermionicPool.LinkTable
