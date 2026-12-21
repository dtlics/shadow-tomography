import WUP.FermionicPool.Table3LinkTable
import WUP.PauliTomography.UniformNatProgramCompiler

/-! In-place link coloring on a public ordered list of candidate edges.
Each input word is an activity bit, replaced by zero or the color plus one. -/
namespace WUP.FermionicPool.LinkTable

open WUP.PauliTomography WUP.Foundations

variable {n : ℕ}

def checkUsed (addr : Edge n → ℕ) (k : ℕ) : List (Edge n) → NatExpr
  | [] => .const 0
  | q :: qs => .mux (.eq (.load (addr q)) (.const (k+1))) (.const 1) (checkUsed addr k qs)

def selectColor (addr : Edge n → ℕ) (qs : List (Edge n)) : List ℕ → NatExpr
  | [] => .const 1
  | k :: ks => .mux (checkUsed addr k qs) (selectColor addr qs ks) (.const (k+1))

theorem checkUsed_spec (addr : Edge n → ℕ) (k : ℕ) (qs : List (Edge n)) (m : ℕ → ℕ) :
    (checkUsed addr k qs).eval m ≠ 0 ↔ ∃ q ∈ qs, m (addr q) = k+1 := by
  induction qs with
  | nil => simp [checkUsed, NatExpr.eval]
  | cons q qs ih =>
    by_cases h : m (addr q) = k+1 <;> simp [checkUsed, NatExpr.eval, h, ih]


theorem selectColor_spec (addr : Edge n → ℕ) (qs : List (Edge n)) (m : ℕ → ℕ)
    (Δ : ℕ) (used : Finset ℕ)
    (hu : ∀ k, (∃ q ∈ qs, m (addr q) = k+1) ↔ k ∈ used) :
    (selectColor addr qs (List.range (2*Δ))).eval m = leastFree Δ used + 1 := by
  let A := Finset.range (2*Δ) \ used
  have hs : ∀ k, (checkUsed addr k qs).eval m ≠ 0 ↔ k ∈ used :=
    fun k => (checkUsed_spec addr k qs m).trans (hu k)
  unfold leastFree
  dsimp only
  by_cases ha : A.Nonempty
  · rw [dite_eq_left ha]
    let c := A.min' ha
    have hc := Finset.mem_sdiff.mp (Finset.min'_mem A ha)
    have hmain : ∀ L : List ℕ, L.Pairwise (· < ·) → c ∈ L →
        (selectColor addr qs L).eval m = c + 1 := by
      intro L
      induction L with
      | nil => simp
      | cons k L ih =>
        intro hpr hmem
        rw [List.pairwise_cons] at hpr
        rw [selectColor, NatExpr.eval]
        rcases List.mem_cons.mp hmem with heq | hm
        · subst k
          exact ite_eq_right (mt (hs _).mp hc.2)
        · have hkc := hpr.1 c hm
          have hk : k ∈ used := by
            by_contra h
            exact (not_le.mpr hkc) (Finset.min'_le A _
              (Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr
                (hkc.trans (Finset.mem_range.mp hc.1)), h⟩))
          rw [ite_eq_left ((hs _).mpr hk)]
          exact ih hpr.2 hm
    exact hmain _ List.pairwise_lt_range (List.mem_range.mpr (Finset.mem_range.mp hc.1))

  · rw [dite_eq_right ha]
    have hmain : ∀ L : List ℕ, (∀ k ∈ L, k < 2*Δ) →
        (selectColor addr qs L).eval m = 1 := by
      intro L
      induction L with
      | nil => intro; rfl
      | cons k L ih =>
        intro h
        have hk : k ∈ used := by
          by_contra hnot
          exact ha ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (h _ (by simp)), hnot⟩⟩
        rw [selectColor, NatExpr.eval, ite_eq_left ((hs _).mpr hk)]
        exact ih (fun _ hm => h _ (List.mem_cons_of_mem _ hm))
    exact hmain _ (fun _ h => List.mem_range.mp h)


theorem mux_le {H : ℕ} {m : ℕ → ℕ} {a b c : NatExpr}
    (ha : a.peak m ≤ H) (hb : b.peak m ≤ H) (hc : c.peak m ≤ H) :
    (NatExpr.mux a b c).peak m ≤ H := by
  rw [NatExpr.peak, NatExpr.eval]
  refine max_le (max_le (max_le ha hb) hc) ?_
  split
  · exact (b.eval_le_peak m).trans hb
  · exact (c.eval_le_peak m).trans hc

theorem checkUsed_bounds (addr : Edge n → ℕ) (k : ℕ) (qs : List (Edge n)) (m : ℕ → ℕ)
    {N H : ℕ} (hk : k < H) (ha : ∀ q ∈ qs, addr q < N) (hm : ∀ q ∈ qs, m (addr q) ≤ H) :
    (checkUsed addr k qs).span ≤ N ∧ (checkUsed addr k qs).peak m ≤ H := by
  induction qs with
  | nil => simp [checkUsed, NatExpr.span, NatExpr.peak]
  | cons q qs ih =>
    obtain ⟨ht,hp⟩ := ih (fun _ h => ha _ (List.mem_cons_of_mem _ h))
      (fun _ h => hm _ (List.mem_cons_of_mem _ h))
    have hi := ha q (by simp)
    have hj := hm q (by simp)
    rw [checkUsed]
    refine ⟨by simp only [NatExpr.span]; omega, mux_le ?_ (by rw [NatExpr.peak]; omega) hp⟩
    simp only [NatExpr.peak, NatExpr.eval]
    by_cases h : m (addr q) = k+1 <;> simp only [h, ↓reduceIte] <;> omega


theorem selectColor_bounds (addr : Edge n → ℕ) (qs : List (Edge n)) (m : ℕ → ℕ)
    (ks : List ℕ) {N H : ℕ} (hH : 1 ≤ H) (hk : ∀ k ∈ ks, k < H)
    (ha : ∀ q ∈ qs, addr q < N) (hm : ∀ q ∈ qs, m (addr q) ≤ H) :
    (selectColor addr qs ks).span ≤ N ∧ (selectColor addr qs ks).peak m ≤ H := by
  induction ks with
  | nil => simp [selectColor, NatExpr.span, NatExpr.peak, hH]
  | cons k ks ih =>
    obtain ⟨ht,hp⟩ := ih (fun _ h => hk _ (List.mem_cons_of_mem _ h))
    have hi := hk k (by simp)
    obtain ⟨hs,hv⟩ := checkUsed_bounds addr k qs m hi ha hm
    rw [selectColor]
    exact ⟨by simp only [NatExpr.span]; omega, mux_le hv hp (by rw [NatExpr.peak]; omega)⟩

theorem selectColor_size (addr : Edge n → ℕ) (qs : List (Edge n)) (ks : List ℕ) :
    (selectColor addr qs ks).size = 1 + ks.length * (3 + 5 * qs.length) := by
  have hb : ∀ k, (checkUsed addr k qs).size = 1 + 5 * qs.length := by
    intro k
    induction qs with
    | nil => rfl
    | cons q qs ih => simp only [checkUsed, NatExpr.size, ih, List.length_cons]; omega
  induction ks with
  | nil => simp [selectColor, NatExpr.size]
  | cons k ks ih =>
    simp only [selectColor, NatExpr.size, hb, ih, List.length_cons]
    ring


def neighbors (p : Edge n) (qs : List (Edge n)) : List (Edge n) :=
  qs.filter fun q => decide ((p ∩ q).Nonempty)

def paint (addr : Edge n → ℕ) (Δ : ℕ) (p : Edge n) (qs : List (Edge n)) : NatExpr :=
  .mux (.load (addr p)) (selectColor addr (neighbors p qs) (List.range (2*Δ))) (.const 0)

def paintAll (addr : Edge n → ℕ) (Δ : ℕ) : List (Edge n) → NatProgram
  | [] => []
  | p :: qs => paintAll addr Δ qs ++ [(addr p, paint addr Δ p qs)]

def linkColor (addr : Edge n → ℕ) (Δ : ℕ) (U : Finset (Edge n)) : NatProgram :=
  paintAll addr Δ (sortedEdges U)

theorem paintAll_cost (addr : Edge n → ℕ) (Δ : ℕ) (L : List (Edge n)) :
    NatProgram.cost (paintAll addr Δ L) ≤ L.length * (5 + 2*Δ * (3 + 5*L.length)) := by
  induction L with
  | nil => simp [paintAll, NatProgram.cost]
  | cons p qs ih =>
    have h : (neighbors p qs).length ≤ qs.length := List.length_filter_le _ _
    have h' := Nat.mul_le_mul_left (2*Δ) (show 3 + 5*(neighbors p qs).length ≤ 3 + 5*qs.length by omega)
    simp only [paintAll, NatProgram.cost_append, NatProgram.cost, paint, NatExpr.size,
      selectColor_size, List.length_range, List.length_cons]
    nlinarith


theorem sorted_length {α : Type} [LinearOrder α] (S : Finset α) :
    (sorted S).length = S.card := by simp [sorted]

theorem linkColor_cost (addr : Edge n → ℕ) (Δ : ℕ) (U : Finset (Edge n)) :
    NatProgram.cost (linkColor addr Δ U) ≤ U.card * (5 + 2*Δ * (3 + 5*U.card)) := by
  have h := paintAll_cost addr Δ (sortedEdges U)
  rw [show (sortedEdges U).length = U.card from @sorted_length _ (edgeOrder n) U] at h
  exact h

theorem sorted_filter {α : Type} [LinearOrder α] (U E : Finset α) (he : E ⊆ U)
    (f : α → Bool) (hf : ∀ x, f x = true ↔ x ∈ E) :
    (sorted U).filter f = sorted E := by
  have hperm : ((sorted U).filter f).Perm (sorted E) := by
    apply (List.perm_ext_iff_of_nodup ((sorted_spec U).1.filter f) (sorted_spec E).1).mpr
    intro p
    rw [List.mem_filter, (sorted_spec U).2, (sorted_spec E).2, hf]
    exact ⟨And.right, fun h => ⟨he h, h⟩⟩
  have hl : (sorted U).Pairwise (· ≤ ·) := Finset.pairwise_sort U (· ≤ ·)
  have hr : (sorted E).Pairwise (· ≤ ·) := Finset.pairwise_sort E (· ≤ ·)
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) (hl.filter f) hr

theorem sortedEdges_filter (U E : Finset (Edge n)) (he : E ⊆ U) :
    (sortedEdges U).filter (fun p => decide (p ∈ E)) = sortedEdges E :=
  @sorted_filter _ (edgeOrder n) U E he (fun p => decide (p ∈ E)) (fun _ => decide_eq_true_iff)

def activeList (E : Finset (Edge n)) (L : List (Edge n)) :=
  L.filter (fun q => decide (q ∈ E))

@[simp] theorem mem_activeList {E : Finset (Edge n)} {L : List (Edge n)} {q : Edge n} :
    q ∈ activeList E L ↔ q ∈ L ∧ q ∈ E := by simp [activeList]

theorem paint_active (addr : Edge n → ℕ) (Δ : ℕ) (p : Edge n) (qs : List (Edge n))
    (E : Finset (Edge n)) (m : ℕ → ℕ) (hp : m (addr p) = 1)
    (hm : ∀ q ∈ qs, m (addr q) =
      if q ∈ E then lookup (greedy Δ (activeList E qs)) q + 1 else 0) :
    (paint addr Δ p qs).eval m = lookup (greedy Δ (p :: activeList E qs)) p + 1 := by
  let adj := p.biUnion fun a => (activeList E qs).toFinset.filter (fun q => a ∈ q)
  let c := lookup (greedy Δ (activeList E qs))
  have h : ∀ k, (∃ q ∈ neighbors p qs, m (addr q) = k+1) ↔ k ∈ adj.image c := by
    intro k
    constructor
    · rintro ⟨q,hq,hmk⟩
      obtain ⟨hql,hq'⟩ := List.mem_filter.mp hq
      obtain ⟨a, ha⟩ := of_decide_eq_true hq'
      obtain ⟨hap,haq⟩ := Finset.mem_inter.mp ha
      rw [hm q hql] at hmk
      split at hmk
      next hqe =>
        exact Finset.mem_image.mpr ⟨q, Finset.mem_biUnion.mpr ⟨a,hap,Finset.mem_filter.mpr
          ⟨List.mem_toFinset.mpr (mem_activeList.mpr ⟨hql,hqe⟩),haq⟩⟩, Nat.succ.inj hmk⟩
      next => omega

    · intro hk
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨a,hap,ha⟩ := Finset.mem_biUnion.mp hq
      obtain ⟨hqa,haq⟩ := Finset.mem_filter.mp ha
      obtain ⟨hql,hqe⟩ := mem_activeList.mp (List.mem_toFinset.mp hqa)
      exact ⟨q, List.mem_filter.mpr ⟨hql, decide_eq_true ⟨a, Finset.mem_inter.mpr ⟨hap,haq⟩⟩⟩,
        (hm q hql).trans (ite_eq_left hqe)⟩
  simp only [paint, NatExpr.eval, hp]
  rw [ite_eq_left (by decide : 1 ≠ (0 : ℕ)),
      selectColor_spec addr _ m Δ _ h]
  simp [greedy, lookup, adj, c]

theorem paintAll_spec (addr : Edge n → ℕ) (Δ : ℕ) (L : List (Edge n)) (E : Finset (Edge n))
    (m : ℕ → ℕ) {N H : ℕ} (hL : L.Nodup) (ha : ∀ p ∈ L, addr p < N)
    (hi : ∀ p ∈ L, ∀ q ∈ L, addr p = addr q → p = q)
    (hH : 2*Δ+1 ≤ H) (hm : ∀ p ∈ L, m (addr p) = if p ∈ E then 1 else 0) :
    let pr := paintAll addr Δ L
    NatProgram.Fits N H pr m ∧
    (∀ j, (∀ p ∈ L, addr p ≠ j) → NatProgram.run pr m j = m j) ∧
    (∀ p ∈ L, NatProgram.run pr m (addr p) ≤ H) ∧
    ∀ p ∈ L, NatProgram.run pr m (addr p) =
      if p ∈ E then lookup (greedy Δ (activeList E L)) p + 1 else 0 := by
  induction L with
  | nil => simp [paintAll, NatProgram.Fits, NatProgram.run]
  | cons p qs ih =>

    have hsub : ∀ q ∈ qs, q ∈ p :: qs := fun _ h => List.mem_cons_of_mem _ h
    have hneq : ∀ q ∈ qs, addr q ≠ addr p := by
      intro q hq he
      exact (List.nodup_cons.mp hL).1 ((hi q (hsub q hq) p (by simp) he) ▸ hq)
    obtain ⟨hf,hfr,hv,ho⟩ := ih (List.nodup_cons.mp hL).2
      (fun q h => ha _ (hsub q h)) (fun q h r hr => hi _ (hsub q h) _ (hsub r hr))
      (fun q h => hm _ (hsub q h))
    let m' := NatProgram.run (paintAll addr Δ qs) m
    have hmp : m' (addr p) = if p ∈ E then 1 else 0 :=
      (hfr _ hneq).trans (hm p (by simp))
    have hap := ha p (by simp)
    have hmp' : m' (addr p) ≤ H := by rw [hmp]; split <;> omega
    obtain ⟨hs,hb⟩ := selectColor_bounds addr (neighbors p qs) m' (List.range (2*Δ))
      (N := N) (H := H) (by omega) (fun k hk => (List.mem_range.mp hk).trans_le (by omega))
      (fun q h => ha _ (hsub q (List.mem_filter.mp h).1))
      (fun q h => hv q (List.mem_filter.mp h).1)
    have hspan : (paint addr Δ p qs).span ≤ N := by
      simp only [paint, NatExpr.span]; omega
    have hpeak : (paint addr Δ p qs).peak m' ≤ H := by
      unfold paint
      exact mux_le hmp' hb (Nat.zero_le _)
    dsimp only
    rw [paintAll, NatProgram.fits_append, NatProgram.run_append]
    refine ⟨⟨hf, hap, hspan, hpeak, trivial⟩, ?_, ?_, ?_⟩

    · intro j hj
      simp only [NatProgram.run, Function.update_of_ne (Ne.symm (hj p (by simp)))]
      exact hfr j fun q hq => hj q (hsub q hq)
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | h
      · simp only [NatProgram.run, Function.update_self]
        exact (NatExpr.eval_le_peak _ _).trans hpeak
      · simp only [NatProgram.run, Function.update_of_ne (hneq q h)]
        exact hv q h
    · intro q hq
      rcases List.mem_cons.mp hq with heq | h
      · subst q
        simp only [NatProgram.run, Function.update_self]
        by_cases hp : p ∈ E
        · rw [ite_eq_left hp] at hmp ⊢
          rw [show activeList E (p::qs) = p :: activeList E qs by simp [activeList,hp]]
          exact paint_active addr Δ p qs E m' hmp ho
        · rw [ite_eq_right hp] at hmp ⊢
          change (paint addr Δ p qs).eval m' = 0
          simp [paint,NatExpr.eval,hmp]
      · have hn : q ≠ p := fun he => hneq q h (congrArg addr he)
        simp only [NatProgram.run, Function.update_of_ne (hneq q h), ho q h]
        by_cases hp : p ∈ E
        · rw [show activeList E (p::qs) = p :: activeList E qs by simp [activeList,hp]]
          simp [greedy,lookup,hn]
        · simp [activeList,hp]


theorem linkColor_spec (addr : Edge n → ℕ) (Δ : ℕ) (U E : Finset (Edge n)) (m : ℕ → ℕ)
    {N H : ℕ} (hE : E ⊆ U) (ha : ∀ p ∈ U, addr p < N) (hi : Set.InjOn addr ↑U)
    (hH : 2*Δ+1 ≤ H) (hm : ∀ p ∈ U, m (addr p) = if p ∈ E then 1 else 0) :
    let pr := linkColor addr Δ U
    NatProgram.Fits N H pr m ∧
    (∀ j, (∀ p ∈ U, addr p ≠ j) → NatProgram.run pr m j = m j) ∧
    ∀ p ∈ U, NatProgram.run pr m (addr p) = if p ∈ E then color E Δ p + 1 else 0 := by
  have hs : (sortedEdges U).Nodup ∧ (∀ p, p ∈ sortedEdges U ↔ p ∈ U) :=
    @sorted_spec _ (edgeOrder n) U
  obtain ⟨hf,hfr,_,ho⟩ := paintAll_spec addr Δ (sortedEdges U) E m hs.1
    (fun p h => ha p ((hs.2 p).mp h)) (fun p h q hq => @hi p ((hs.2 p).mp h) q ((hs.2 q).mp hq))
    hH (fun p h => hm p ((hs.2 p).mp h))
  rw [show activeList E (sortedEdges U) = sortedEdges E from sortedEdges_filter U E hE] at ho
  exact ⟨hf,fun j hj => hfr j (fun p h => hj p ((hs.2 p).mp h)),
    fun p hp => ho p ((hs.2 p).mpr hp)⟩

end WUP.FermionicPool.LinkTable
