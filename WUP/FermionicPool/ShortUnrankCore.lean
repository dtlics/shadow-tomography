import WUP.FermionicPool.ShortUnrankDefs

namespace WUP.FermionicPool.ShortUnrank
open WUP.Foundations WUP.LowerBounds
noncomputable section

variable {Q : ℕ}

def Good (L : List (RealGate Q)) : Prop := ∀ g ∈ L, g.isClassical

lemma Good.append {L M : List (RealGate Q)} (h : Good L) (k : Good M) :
    Good (L ++ M) := by
  intro g hg
  exact (List.mem_append.mp hg).elim (h g) (k g)

def StepSpec (n : ℕ) (Q : ℕ) (hQ : total n ≤ Q) : Prop :=
  ∀ (b k : ℕ) (_ : b < n) (_ : k ≤ n),
    ∃ L : List (RealGate Q), L.length ≤ 1000 * (n+1) ∧
      (∀ g ∈ L, g.isClassical) ∧ ∀ (s : Fin Q → Bool) (a r : ℕ), Reg n Q hQ s a r →
      (a = k → s ⟨b,by unfold total at hQ; omega⟩ = false) →
      let t := evalClassicalList L s
      let c := Nat.choose b k
      Reg n Q hQ t a (if a = k ∧ c ≤ r then r-c else r) ∧
      (∀ i : Fin Q, i.val < n → t i = if a = k ∧ i.val = b then decide (c ≤ r) else s i)

variable {n : ℕ} (hQ : total n ≤ Q)
include hQ

lemma addCount (ctrl : Option (Fin Q)) (hc : ∀ c, ctrl = some c → c.val < n)
    (d : ℕ) (hd : d ≤ n) :
    ∃ L : List (RealGate Q), L.length ≤ 400 * (n+1) ∧ Good L ∧
    ∀ (s : Fin Q → Bool) (a r : ℕ), Reg n Q hQ s a r →
      let t := evalClassicalList L s
      let act := match ctrl with | none => true | some c => s c
      Reg n Q hQ t (if act then modAddFn (n+1) d a else a) r ∧
      ∀ i : Fin Q, i.val < n → t i = s i := by
  have bound : 20*n+60 ≤ Q := hQ
  let w := width n
  have hw : w = n + 1 := rfl
  have hi : n+w+w ≤ Q := by omega
  have hs : n + 2*w + 4*w + 8 ≤ Q := by omega
  have hctrl : ∀ c, ctrl = some c →
      (c.val < n+w ∨ n+w+w ≤ c.val) ∧
      (c.val < n+2*w ∨ n+2*w+4*w+8 ≤ c.val) := by
    intro c h; have := hc c h; omega
  refine ⟨ctrlModAddInPlace ctrl (n+w) (n+2*w) w (n+1) d hi hs (by omega) hctrl,
    (ctrlModAddInPlace_length_le ..).trans (by omega), ctrlModAddInPlace_classical ctrl (n+w) (n+2*w) w (n+1) d hi hs (by omega) hctrl, ?_⟩
  intro s a r h
  have hh := ctrlModAddInPlace_correct ctrl (n+w) (n+2*w) w (n+1) d hi hs
    (by omega) hctrl (by omega) (Nat.lt_two_pow_self (n := n+1)).le (by omega)
    s (fun j => h.2.2 _ (by dsimp; omega))
  dsimp only at hh ⊢
  refine ⟨⟨?_, ?_, ?_⟩, fun i hi => hh.1 i (by omega)⟩
  · rw [hh.2, h.1]; cases ctrl <;> rfl
  · exact (readReg_eq_of_eq_on _ _ _ fun i _ hi => hh.1 i (.inl hi)).trans h.2.1
  · intro i hi
    exact (hh.1 i (by unfold width at hi; omega)).trans (h.2.2 i hi)

lemma scan (step : StepSpec n Q hQ) (b : ℕ) (hb : b < n) (m : ℕ) (hm : m ≤ n+1) :
    ∃ L : List (RealGate Q), L.length ≤ m * (1000 * (n+1)) ∧ Good L ∧
      ∀ (s : Fin Q → Bool) (a r : ℕ), Reg n Q hQ s a r →
      s ⟨b,by unfold total at hQ; omega⟩ = false →
      let t := evalClassicalList L s
      let c := Nat.choose b a
      Reg n Q hQ t a (if a < m ∧ c ≤ r then r-c else r) ∧
      (∀ i : Fin Q, i.val < n → t i = if a < m ∧ i.val = b then decide (c ≤ r) else s i) := by
  induction m with
  | zero =>
    refine ⟨[], by simp, by simp [Good], ?_⟩
    intro s a r h _
    simp [evalClassicalList, h]
  | succ m ih =>
    obtain ⟨L,hL,gL,pL⟩ := ih (by omega)
    obtain ⟨M,hM,gM,pM⟩ := step b m hb (by omega)
    refine ⟨L ++ M, by rw [List.length_append, Nat.succ_mul]; omega, gL.append gM, ?_⟩
    intro s a r h hz
    rw [evalClassicalList_append]
    obtain ⟨h₁,h₂⟩ := pL s a r h hz
    obtain ⟨h₃,h₄⟩ := pM _ _ _ h₁ (by
      intro he
      rw [h₂ _ hb]
      simp [he, hz])
    dsimp only at h₃ h₄ ⊢
    by_cases he : a = m
    · subst a
      simp only [lt_self_iff_false, false_and, ↓reduceIte, true_and, Nat.lt_succ_self] at h₃ h₄ ⊢
      exact ⟨h₃, fun i hi => by rw [h₄ i hi, h₂ i hi]; simp⟩
    · have hs : a < m+1 ↔ a < m := by omega
      simp only [he, false_and, ↓reduceIte, hs] at h₃ h₄ ⊢
      exact ⟨h₃, fun i hi => (h₄ i hi).trans (h₂ i hi)⟩

/-- Scan all possible counts at each successive mode, then decrement the
remaining occupation count controlled by the new output bit. -/
lemma loop (step : StepSpec n Q hQ) (m : ℕ) (hm : m ≤ n) :
    ∃ L : List (RealGate Q), L.length ≤ m * (1400 * (n+1)^2) ∧ Good L ∧
      ∀ (s : Fin Q → Bool) (a r : ℕ), Reg n Q hQ s a r →
      r < Nat.choose m a → (∀ i : Fin Q, i.val < m → s i = false) →
      let t := evalClassicalList L s
      Reg n Q hQ t 0 0 ∧ ∀ i : Fin Q, i.val < n →
        t i = if i.val < m then bits m a r i.val else s i := by
  induction m with
  | zero =>
    refine ⟨[], by simp, by simp [Good], ?_⟩
    intro s a r h hr _
    have ha : a = 0 := by
      by_contra ha
      rw [Nat.choose_eq_zero_of_lt (by omega : 0 < a)] at hr
      omega
    subst a
    simp only [Nat.choose_zero_right] at hr
    have : r = 0 := by omega
    subst r
    simp [evalClassicalList, h]
  | succ b ih =>
    obtain ⟨L,hL,gL,pL⟩ := scan hQ step b hm (n+1) le_rfl
    let q : Fin Q := ⟨b,by unfold total at hQ; omega⟩
    obtain ⟨M,hM,gM,pM⟩ := addCount hQ (some q) (by
      intro c hc; have := Option.some.inj hc; subst c; exact hm) n le_rfl
    obtain ⟨N,hN,gN,pN⟩ := ih (by omega)
    refine ⟨L ++ M ++ N, ?_, (gL.append gM).append gN, ?_⟩
    · rw [List.length_append, List.length_append, Nat.succ_mul]
      nlinarith
    intro s a r h hr hz
    rw [evalClassicalList_append, evalClassicalList_append]
    have ha : a ≤ b+1 := by
      by_contra ha
      rw [Nat.choose_eq_zero_of_lt (by omega : b+1 < a)] at hr
      omega
    have han : a < n+1 := by omega
    obtain ⟨h₁,h₂⟩ := pL _ _ _ h (hz q (by exact Nat.lt_succ_self b))
    simp only [han, true_and] at h₁ h₂
    obtain ⟨h₃,h₄⟩ := pM _ _ _ h₁
    dsimp only at h₃ h₄
    have hq : evalClassicalList L s q = decide (Nat.choose b a ≤ r) := by
      rw [h₂ q hm]; simp [q]
    simp only [hq, decide_eq_true_eq] at h₃
    have hzero : ∀ i : Fin Q, i.val < b → evalClassicalList M (evalClassicalList L s) i = false := by
      intro i hi
      rw [h₄ i (by omega), h₂ i (by omega), ite_eq_right (by omega), hz i (by omega)]
    have hp : Nat.choose b a ≤ r → 0 < a := by
      intro hc
      by_contra h
      have : a = 0 := by omega
      subst a; simp at hr hc; omega
    have hd : Nat.choose b a ≤ r → modAddFn (n+1) n a = a-1 := by
      intro hc
      have := hp hc
      rw [modAddFn, ite_eq_left han, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    have hnext : (if Nat.choose b a ≤ r then r - Nat.choose b a else r) <
        Nat.choose b (if Nat.choose b a ≤ r then modAddFn (n+1) n a else a) := by
      split_ifs with hc
      · rw [hd hc]
        have := hp hc
        cases a with
        | zero => omega
        | succ a =>
          rw [Nat.choose_succ_succ] at hr
          simp only [Nat.succ_sub_one, Nat.succ_eq_add_one] at hr ⊢; omega
      · omega
    obtain ⟨ht, hi⟩ := pN _ _ _ h₃ hnext hzero
    refine ⟨ht, ?_⟩
    intro i hin
    rw [hi i hin, h₄ i hin, h₂ i hin]
    by_cases he : i.val = b
    · simp [he, bits]
    by_cases hl : i.val < b
    · have hl' : i.val < b+1 := by omega
      simp only [hl, hl', bits, he, ↓reduceIte]
      split_ifs with hc
      · rw [hd hc]
      · rfl
    · have hl' : ¬ i.val < b+1 := by omega
      simp only [hl, hl', he, ↓reduceIte]

lemma initReg (r : Fin (Nat.choose n (n/2))) :
    Reg n Q hQ (input n Q r.val) 0 r.val := by
  have hr : r.val < 2 ^ (width n) := by
    have := r.isLt.trans_le (Nat.choose_le_two_pow _ _)
    rw [width, pow_succ]
    omega
  refine ⟨?_, ?_, ?_⟩
  · rw [readReg_eq_iff_bits _ _ _ _ (by positivity)]
    intro j
    simp [input, width, show ¬ n + (n+1) + j.val < n + (n+1) by omega]
  · rw [readReg_eq_iff_bits _ _ _ _ hr]
    intro j
    have : j.val < n+1 := j.isLt
    simp [input, this]
  · intro i hi
    unfold width at hi
    simp [input, show ¬ i.val < n + (n+1) by omega]

omit hQ in
lemma zeroReg {off w : ℕ} {h : off + w ≤ Q} {s : Fin Q → Bool}
    (he : readReg off w h s = 0) (i : Fin Q) (hl : off ≤ i.val) (hu : i.val < off + w) :
    s i = false := by
  have ht := readReg_testBit off w h s ⟨i.val-off, by omega⟩
  have heq : (⟨off+(i.val-off), by omega⟩ : Fin Q) = i := Fin.ext (by dsimp; omega)
  rw [he, heq] at ht
  simpa using ht.symm

theorem circuitOfStep (step : StepSpec n Q hQ) :
    ∃ L : List (RealGate Q), L.length ≤ 2000 * (n + 1)^3 ∧ (∀ g ∈ L, g.isClassical) ∧
    ∀ r : Fin (Nat.choose n (n/2)),
      evalClassicalList L (input n Q r.val) =
      output n Q (fun i => bits n (n/2) r.val i.val) := by
  obtain ⟨L,hL,gL,pL⟩ := addCount hQ none (by simp) (n/2) (by omega)
  obtain ⟨M,hM,gM,pM⟩ := loop hQ step n le_rfl
  refine ⟨L ++ M, ?_, gL.append gM, ?_⟩
  · rw [List.length_append]; nlinarith [Nat.zero_le (n^3)]
  intro r
  rw [evalClassicalList_append]
  obtain ⟨h₁,h₂⟩ := pL _ _ _ (initReg hQ r)
  have hd : (n / 2) < n+1 := by omega
  simp only [modAddFn, Nat.zero_lt_succ, ↓reduceIte, zero_add, Nat.mod_eq_of_lt hd] at h₁
  obtain ⟨h₃,h₄⟩ := pM _ _ _ h₁ r.isLt (by
    intro i hi; rw [h₂ i hi]; simp [input, Nat.not_le_of_gt hi])
  funext i
  by_cases hi : i.val < n
  · rw [h₄ i hi]; simp [output, hi]
  simp only [output, hi, ↓reduceDIte]
  by_cases h₅ : i.val < n + width n
  · exact zeroReg h₃.2.1 i (by omega) h₅
  by_cases h₆ : i.val < n + width n + width n
  · exact zeroReg h₃.1 i (by omega) h₆
  exact h₃.2.2 i (by omega)

end
end WUP.FermionicPool.ShortUnrank

