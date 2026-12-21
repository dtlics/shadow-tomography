import WUP.FermionicPool.ShortUnrankDefs

namespace WUP.FermionicPool.ShortUnrank
open WUP.LowerBounds
noncomputable section

set_option maxHeartbeats 1000000
private abbrev base (n : ℕ) := n + 2 * width n
private abbrev scr (n : ℕ) := base n + 2
variable {n Q : ℕ} (H : total n ≤ Q)
private abbrev e (H : total n ≤ Q) : Fin Q := ⟨base n, by unfold total at H; unfold base width; omega⟩
private abbrev f (H : total n ≤ Q) : Fin Q := ⟨base n + 1, by unfold total at H; unfold base width; omega⟩

private structure Snap (H : total n ≤ Q) (s : Fin Q → Bool) (a r : ℕ)
    (x : Fin Q → Bool) (u v : Bool) : Prop where
  count : readReg (n + width n) (width n) (by unfold total at H; unfold width; omega) s = a
  rank : readReg n (width n) (by unfold total at H; unfold width; omega) s = r
  clean : ∀ i : Fin Q, scr n ≤ i.val → s i = false
  out : ∀ i : Fin Q, i.val < n → s i = x i
  eq : s (e H) = u
  flag : s (f H) = v

variable {H} {s : Fin Q → Bool} {a r : ℕ} {x : Fin Q → Bool} {u v : Bool}
private lemma change (h : Snap H s a r x u v) (j : Fin Q)
    (hj : j.val < n ∨ base n ≤ j.val ∧ j.val < scr n) (z : Bool) :
    Snap H (Function.update s j z) a r (Function.update x j z)
      (if e H = j then z else u) (if f H = j then z else v) := by
  unfold scr base width at hj
  constructor
  · refine Eq.trans (readReg_congr _ _ _ ?_) h.count
    intro i
    apply Function.update_of_ne
    intro heq
    have := congrArg Fin.val heq
    simp only [width] at this
    have hi := i.isLt
    unfold width at hi
    omega
  · refine Eq.trans (readReg_congr _ _ _ ?_) h.rank
    intro i
    apply Function.update_of_ne
    intro heq
    have := congrArg Fin.val heq
    simp only [width] at this
    have hi := i.isLt
    unfold width at hi
    omega
  · intro i hi
    unfold scr base width at hi
    rw [Function.update_of_ne (by omega)]
    exact h.clean i hi
  · intro i hi
    simp [Function.update_apply, h.out i hi]
  · simp [Function.update_apply, h.eq]
  · simp [Function.update_apply, h.flag]

private lemma chflag (h : Snap H s a r x u v) (z : Bool) :
    Snap H (Function.update s (f H) z) a r x u z := by
  have t := change h (f H) (by right; unfold scr; simp) z
  have ne : e H ≠ f H := by simp [e,f]
  rw [ite_eq_right ne, ite_eq_left rfl] at t
  refine { t with out := ?_ }
  intro i hi
  rw [t.out i hi, Function.update_of_ne (by intro hi'; have := congrArg Fin.val hi'; simp [base,width] at this; omega)]

private lemma cheq (h : Snap H s a r x u v) (z : Bool) :
    Snap H (Function.update s (e H) z) a r x z v := by
  have t := change h (e H) (by right; unfold scr; simp) z
  have ne : f H ≠ e H := by simp [e,f]
  rw [ite_eq_right ne, ite_eq_left rfl] at t
  refine { t with out := ?_ }
  intro i hi
  rw [t.out i hi, Function.update_of_ne (by intro hi'; have := congrArg Fin.val hi'; simp [base,width] at this; omega)]

variable (H)
private lemma eqG (k : ℕ) (hk : k ≤ n) :
    ∃ L : List (RealGate Q), L.length ≤ 4 * width n + 3 ∧ (∀ g ∈ L, g.isClassical) ∧
      ∀ {s a r x u v}, Snap H s a r x u v →
        Snap H (evalClassicalList L s) a r x (xor u (decide (a = k))) v := by
  have hh := H
  unfold total at hh
  have hi : n + width n + width n ≤ Q := by unfold width; omega
  have ha : scr n + width n + 1 ≤ Q := by unfold scr base width; omega
  have hd : n + width n + width n ≤ scr n := by unfold scr base; omega
  have ht : n + width n + width n ≤ (e H).val := by simp only [base]; omega
  have he : (e H).val < scr n := by simp [scr]
  refine ⟨_, eqConstToggle_length_le _ _ _ k _ hi ha (.inl hd) (.inr ht) (.inl he),
    eqConstToggle_classical _ _ _ _ _ _ _ _ _ _, ?_⟩
  intro s a r x u v h
  have hk' : k < 2 ^ width n := lt_trans (by unfold width; omega : k < width n) Nat.lt_two_pow_self
  rw [eqConstToggle_correct _ _ _ _ _ _ _ _ _ _ hk' s (fun i => h.clean _ (by simp)), h.count, h.eq]
  exact cheq h _

private lemma ltG (c : ℕ) :
    ∃ L : List (RealGate Q), L.length ≤ 8 * width n + 1 ∧ (∀ g ∈ L, g.isClassical) ∧
      ∀ {s a r x u v}, Snap H s a r x u v →
        Snap H (evalClassicalList L s) a r x u (xor v (decide (r < c))) := by
  have hh := H
  unfold total at hh
  have hi : n + width n ≤ Q := by unfold width; omega
  have ha : scr n + width n + 1 ≤ Q := by unfold scr base width; omega
  have hd : n + width n ≤ scr n := by unfold scr base; omega
  have ht : n + width n ≤ (f H).val := by simp only [base]; omega
  have he : (f H).val < scr n := by simp [scr]
  refine ⟨_, ltConstToggle_length_le _ _ _ (min c (2 ^ width n)) _ hi ha (.inl hd) (.inr ht) (.inl he),
    ltConstToggle_classical _ _ _ _ _ _ _ _ _ _, ?_⟩
  intro s a r x u v h
  have hr := readReg_lt n (width n) hi s
  rw [h.rank] at hr
  rw [ltConstToggle_correct _ _ _ _ _ _ _ _ _ _ (min_le_right _ _) s (fun i => h.clean _ (by simp)), h.rank, h.flag]
  simp only [lt_min_iff, hr, and_true]
  exact chflag h _


private lemma subG (c : ℕ) :
    ∃ L : List (RealGate Q), L.length ≤ 233 * width n + 140 ∧ (∀ g ∈ L, g.isClassical) ∧
      ∀ {s a r x u v}, Snap H s a r x u v → (v = true → c ≤ r) →
        Snap H (evalClassicalList L s) a (if v then r-c else r) x u v := by
  have hh := H
  unfold total at hh
  have hi : n + width n ≤ Q := by unfold width; omega
  have ha : scr n + 4 * width n + 8 ≤ Q := by unfold scr base width; omega
  have hd : n + width n ≤ scr n := by unfold scr base; omega
  have ht : n + width n ≤ (f H).val := by simp only [base]; omega
  have he : (f H).val < scr n := by simp [scr]
  let p := 2 ^ width n
  have hp : 0 < p := by unfold p; positivity
  refine ⟨_, ctrlModAddInPlace_length_le (some (f H)) n (scr n) (width n) p ((p-c)%p)
    hi ha (.inl hd) (by intro i h; cases h; exact ⟨.inr ht,.inl he⟩),
    ctrlModAddInPlace_classical _ _ _ _ _ _ _ _ _ _, ?_⟩
  intro s a r x u v h hv
  obtain ⟨ho,hr⟩ := ctrlModAddInPlace_correct (some (f H)) n (scr n) (width n) p ((p-c)%p)
    hi ha (.inl hd) (by intro i h; cases h; exact ⟨.inr ht,.inl he⟩)
    hp le_rfl (Nat.mod_lt _ hp) s (fun i => h.clean _ (by simp))
  constructor
  · refine Eq.trans (readReg_eq_of_eq_on _ _ _ ?_) h.count
    exact fun i hi _ => ho i (.inr hi)
  · change _ = if s (f H) then modAddFn p ((p-c)%p) (readReg n (width n) hi s) else _ at hr
    rw [h.rank, h.flag] at hr
    rw [hr]
    split
    · next hvt =>
        have hcr := hv hvt
        have hrp : r < p := h.rank ▸ readReg_lt n (width n) hi s
        rw [modAddFn, ite_eq_left hrp, Nat.add_mod_mod,
          show r + (p-c) = r-c+p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · rfl
  · exact fun i hi => (ho i (.inr (hd.trans hi))).trans (h.clean _ hi)
  · exact fun i hi => (ho i (.inl hi)).trans (h.out _ hi)
  · exact (ho _ (.inr (by simp only [base]; omega))).trans h.eq
  · exact (ho _ (.inr ht)).trans h.flag

private lemma flipG (j : Fin Q) (hj : j.val < n) :
    ∃ L : List (RealGate Q), L.length ≤ 1 ∧ (∀ g ∈ L, g.isClassical) ∧
      ∀ {s a r x u v}, Snap H s a r x u v →
        Snap H (evalClassicalList L s) a r (Function.update x j (xor (x j) (u && v))) u v := by
  have h1 : e H ≠ j := by intro he; have := congrArg Fin.val he; simp [base] at this; omega
  have h2 : f H ≠ j := by intro he; have := congrArg Fin.val he; simp [base] at this; omega
  refine ⟨[.gateToffoli _ _ _ h1 h2], le_rfl, ?_, ?_⟩
  · intro g hg; obtain rfl := List.mem_singleton.mp hg; trivial
  intro s a r x u v h
  simp only [evalClassicalList, RealGate.classicalAct, h.out j hj, h.eq, h.flag]
  simpa only [ite_eq_right h1, ite_eq_right h2] using change h j (.inl hj) (xor (x j) (u && v))

private lemma flagG (j : Fin Q) (hj : j.val < n) :
    ∃ L : List (RealGate Q), L.length ≤ 1 ∧ (∀ g ∈ L, g.isClassical) ∧
      ∀ {s a r x u v}, Snap H s a r x u v →
        Snap H (evalClassicalList L s) a r x u (xor v (u && x j)) := by
  have h1 : e H ≠ f H := by simp [e,f]
  have h2 : j ≠ f H := by intro he; have := congrArg Fin.val he; simp [base] at this; omega
  refine ⟨[.gateToffoli _ _ _ h1 h2], le_rfl, ?_, ?_⟩
  · intro g hg; obtain rfl := List.mem_singleton.mp hg; trivial
  intro s a r x u v h
  simp only [evalClassicalList, RealGate.classicalAct, h.out j hj, h.eq, h.flag]
  exact chflag h _

private lemma negG {H : total n ≤ Q} (h : Snap H s a r x u v) :
    Snap H (evalClassicalList [.gateX (f H)] s) a r x u (!v) := by
  simp only [evalClassicalList, RealGate.classicalAct, h.flag]
  exact chflag h _

private lemma finish {H : total n ≤ Q} (h : Snap H s a r x false false) :
    Reg n Q H s a r := by
  refine ⟨h.count,h.rank,?_⟩
  intro i hi
  by_cases hi' : scr n ≤ i.val
  · exact h.clean _ hi'
  unfold scr at hi'
  change base n ≤ i.val at hi
  have he : i = e H ∨ i = f H := by
    by_cases hj : i.val = base n
    · exact .inl (Fin.ext hj)
    · exact .inr (Fin.ext (show i.val = base n + 1 by omega))
  rcases he with rfl | rfl
  · exact h.eq
  · exact h.flag

/-- A single count branch of a descending unranking step. The threshold comparison
is uncomputed before changing the rank. Its scratch bit can then be reused for
the joint control on the count match and the emitted occupation bit. -/
theorem step (n Q : ℕ) (hQ : total n ≤ Q) (b k : ℕ) (hb : b < n) (hk : k ≤ n) :
    ∃ L : List (RealGate Q), L.length ≤ 1000 * (n+1) ∧ (∀ g ∈ L, g.isClassical) ∧
      ∀ (s : Fin Q → Bool) (a r : ℕ), Reg n Q hQ s a r →
        (a = k → s ⟨b,by unfold total at hQ; omega⟩ = false) →
        let t := evalClassicalList L s
        let c := Nat.choose b k
        Reg n Q hQ t a (if a = k ∧ c ≤ r then r-c else r) ∧
          (∀ i : Fin Q, i.val < n → t i = if a = k ∧ i.val = b then decide (c ≤ r) else s i) := by
  let j : Fin Q := ⟨b, by unfold total at hQ; omega⟩
  let c := Nat.choose b k
  obtain ⟨E,lE,gE,hE⟩ := eqG hQ k hk
  obtain ⟨T,lT,gT,hT⟩ := ltG hQ c
  obtain ⟨B,lB,gB,hB⟩ := flipG hQ j hb
  obtain ⟨F,lF,gF,hF⟩ := flagG hQ j hb
  obtain ⟨A,lA,gA,hA⟩ := subG hQ c
  let X : List (RealGate Q) := [.gateX (f hQ)]
  refine ⟨E ++ T ++ X ++ B ++ X ++ T ++ F ++ A ++ F ++ E, ?_, ?_, ?_⟩
  · simp only [List.length_append, X, List.length_singleton]
    unfold width at *
    omega
  · intro g hg
    simp only [List.mem_append, X, List.mem_singleton] at hg
    rcases hg with ((((((((h|h)|rfl)|h)|rfl)|h)|h)|h)|h)|h
    · exact gE g h
    · exact gT g h
    · trivial
    · exact gB g h
    · trivial
    · exact gT g h
    · exact gF g h
    · exact gA g h
    · exact gF g h
    · exact gE g h
  intro s a r h hzero
  change a = k → s j = false at hzero
  have h0 : Snap hQ s a r s false false :=
    ⟨h.1,h.2.1,fun i hi => h.2.2 _ (le_trans (Nat.le_add_right _ 2) hi),
     fun _ _ => rfl,h.2.2 _ le_rfl,h.2.2 _ (Nat.le_succ _)⟩
  have h1 := hT (negG (hB (negG (hT (hE h0)))))
  simp only [Bool.false_xor, Bool.not_not, Bool.xor_self] at h1
  have h2 := hF h1
  simp only [Bool.false_xor, Function.update_self] at h2
  have hact : (decide (a = k) && xor (s j) (decide (a = k) && !decide (r < c))) =
      decide (a = k ∧ c ≤ r) := by
    by_cases ha : a = k
    · by_cases hc : c ≤ r <;> simp [ha,hzero ha,hc,show r < c ↔ ¬ c ≤ r by omega]
    · simp [ha]
  rw [hact] at h2
  have h3 := hE (hF (hA h2 (fun ht => (of_decide_eq_true ht).2)))
  simp only [Function.update_self,hact,Bool.xor_self,decide_eq_true_eq] at h3
  simp only [evalClassicalList_append]
  refine ⟨finish h3,?_⟩
  intro i hi
  rw [h3.out i hi]
  by_cases hij : i = j
  · subst i
    by_cases ha : a = k
    · by_cases hc : b.choose k ≤ r <;> simp [ha,hzero ha,j,c,hc,show r < b.choose k ↔ ¬ b.choose k ≤ r by omega]
    · simp [ha,j]
  · have hn : i.val ≠ b := fun he => hij (Fin.ext he)
    simp [Function.update_of_ne hij,hn]

end
end WUP.FermionicPool.ShortUnrank

