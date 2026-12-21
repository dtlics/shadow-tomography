import WUP.FermionicPool.Table3LinkTable
import WUP.PauliTomography.UniformNatProgramCompiler

/-! Construct each vertex link from the public triple universe and two
dynamic input masks. No assignment or link is supplied as advice. -/

namespace WUP.FermionicPool.LinkTable
open WUP.PauliTomography

variable {n : ℕ}

def pairAssign (hn : 0 < 2*n) (e : Edge n) : Fin (2*n) :=
  if h : e.Nonempty then e.min' h else ⟨0, hn⟩

def markAssign (hn : 0 < 2*n) (M : Edge n) (e : Edge n) : Fin (2*n) :=
  if h : (e ∩ M).Nonempty then (e ∩ M).min' h else ⟨0, hn⟩

lemma pairAssign_spec (hn : 0 < 2*n) (S : Finset (Edge n)) (h3 : ∀ e ∈ S, e.card = 3) :
    ∀ e ∈ S, pairAssign hn e ∈ e ∩ Finset.univ ∧
      ∀ w ∈ e ∩ Finset.univ, pairAssign hn e ≤ w := by
  intro e he
  have h : e.Nonempty := Finset.card_pos.mp (by rw [h3 e he]; decide)
  rw [Finset.inter_univ, pairAssign, dite_eq_left h]
  exact ⟨Finset.min'_mem e h, fun w hw => Finset.min'_le e w hw⟩

lemma markAssign_spec (hn : 0 < 2*n) (M : Edge n) (S : Finset (Edge n))
    (hM : ∀ e ∈ S, (e ∩ M).Nonempty) :
    ∀ e ∈ S, markAssign hn M e ∈ e ∩ M ∧ ∀ w ∈ e ∩ M, markAssign hn M e ≤ w := by
  intro e he
  rw [markAssign, dite_eq_left (hM e he)]
  exact ⟨Finset.min'_mem _ _, fun w hw => Finset.min'_le _ w hw⟩

def MarkInput (M : Edge n) (mark : Fin (2*n) → NatExpr) (m : ℕ → ℕ) (out : ℕ) : Prop :=
  ∀ w, ∀ s : ℕ → ℕ, (∀ j < out, s j = m j) →
    (mark w).eval s = (if w ∈ M then 1 else 0) ∧ (mark w).peak s ≤ 1 ∧ (mark w).span ≤ out

lemma mark_load (M : Edge n) (a : Fin (2*n) → ℕ) (m : ℕ → ℕ) {out : ℕ}
    (ha : ∀ w, a w < out ∧ m (a w) = if w ∈ M then 1 else 0) :
    MarkInput M (fun w => .load (a w)) m out := by
  intro w s h
  obtain ⟨hb,he⟩ := ha w
  simp only [NatExpr.eval, NatExpr.peak, NatExpr.span, h _ hb, he]
  by_cases hw : w ∈ M <;> simp [hw] <;> omega

lemma mark_univ (n : ℕ) (m : ℕ → ℕ) (out : ℕ) :
    MarkInput (Finset.univ : Edge n) (fun _ => .const 1) m out := by
  intro w s h
  simp [NatExpr.eval, NatExpr.peak, NatExpr.span]

private def noMarks (mark : Fin (2*n) → NatExpr) : List (Fin (2*n)) → NatExpr
  | [] => .const 1
  | w :: ws => .mux (mark w) (.const 0) (noMarks mark ws)

private lemma mux_bounds {c t f : NatExpr} {s : ℕ → ℕ} {out : ℕ}
    (hc : c.peak s ≤ 1 ∧ c.span ≤ out)
    (ht : t.peak s ≤ 1 ∧ t.span ≤ out)
    (hf : f.peak s ≤ 1 ∧ f.span ≤ out) :
    (NatExpr.mux c t f).peak s ≤ 1 ∧ (NatExpr.mux c t f).span ≤ out := by
  have ht' := (t.eval_le_peak s).trans ht.1
  have hf' := (f.eval_le_peak s).trans hf.1
  simp only [NatExpr.peak, NatExpr.eval, NatExpr.span]
  split <;> omega

private lemma noMarks_spec {M : Edge n} {mark : Fin (2*n) → NatExpr} {m s : ℕ → ℕ} {out : ℕ}
    (hm : MarkInput M mark m out) (h : ∀ j < out, s j = m j) (l : List (Fin (2*n))) :
    ((noMarks mark l).eval s ≠ 0 ↔ ∀ w ∈ l, w ∉ M) ∧
      (noMarks mark l).peak s ≤ 1 ∧ (noMarks mark l).span ≤ out := by
  induction l with
  | nil => simp [noMarks, NatExpr.eval, NatExpr.peak, NatExpr.span]
  | cons w ws ih =>
    refine ⟨?_, mux_bounds (hm w s h).2 (by simp [NatExpr.peak, NatExpr.span]) ih.2⟩
    by_cases hw : w ∈ M <;> simp [noMarks, NatExpr.eval, (hm w s h).1, hw, ih.1]

private lemma noMarks_size {mark : Fin (2*n) → NatExpr}
    (hs : ∀ w, (mark w).size ≤ 1) (l : List (Fin (2*n))) :
    (noMarks mark l).size ≤ 3*l.length+1 := by
  induction l with
  | nil => simp [noMarks, NatExpr.size]
  | cons w ws ih =>
    have := hs w
    simp only [noMarks, NatExpr.size, List.length_cons]
    omega

def linkBit (T : Finset (Edge n)) (v : Fin (2*n)) (src : Edge n → ℕ)
    (mark : Fin (2*n) → NatExpr) (p : Edge n) : NatExpr :=
  if v ∉ p ∧ insert v p ∈ T then
    .mux (.load (src (insert v p)))
      (.mux (mark v) (noMarks mark (sorted (p.filter (· < v)))) (.const 0)) (.const 0)
  else .const 0

private lemma link_iff (T S : Finset (Edge n)) (M : Edge n) (v : Fin (2*n))
    (assign : Edge n → Fin (2*n)) (hS : S ⊆ T)
    (hassign : ∀ e ∈ S, assign e ∈ e ∩ M ∧ ∀ w ∈ e ∩ M, assign e ≤ w) (p : Edge n) :
    p ∈ (S.filter (fun e => assign e = v)).image (fun e => e.erase v) ↔
    (v ∉ p ∧ insert v p ∈ T) ∧ insert v p ∈ S ∧ v ∈ M ∧
      ∀ w ∈ (sorted (p.filter (· < v))), w ∉ M := by
  constructor
  · intro h
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨he,hv⟩ := Finset.mem_filter.mp he
    obtain ⟨hmem,hmin⟩ := hassign e he
    rw [hv] at hmem hmin
    obtain ⟨hve,hvm⟩ := Finset.mem_inter.mp hmem
    rw [Finset.insert_erase hve]
    refine ⟨⟨Finset.notMem_erase _ _,hS he⟩,he,hvm,?_⟩
    intro w hw hm
    obtain ⟨he',hlt⟩ := Finset.mem_filter.mp (((sorted_spec _).2 w).mp hw)
    exact (not_lt.mpr (hmin w (Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp he').2,hm⟩))) hlt
  · rintro ⟨⟨hvp,_⟩,he,hvm,hmin⟩
    refine Finset.mem_image.mpr ⟨insert v p, Finset.mem_filter.mpr ⟨he,?_⟩, Finset.erase_insert hvp⟩
    obtain ⟨hmem,hlo⟩ := hassign (insert v p) he
    have hle := hlo v (Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _,hvm⟩)
    apply le_antisymm hle
    by_contra! hlt
    obtain ⟨hin,hm⟩ := Finset.mem_inter.mp hmem
    have hp := (Finset.mem_insert.mp hin).resolve_left (ne_of_lt hlt)
    exact hmin _ (((sorted_spec _).2 _).mpr (Finset.mem_filter.mpr ⟨hp,hlt⟩)) hm

private lemma linkBit_spec (T S : Finset (Edge n)) (M : Edge n) (v : Fin (2*n))
    (src : Edge n → ℕ) (mark : Fin (2*n) → NatExpr) (assign : Edge n → Fin (2*n))
    (m : ℕ → ℕ) {out : ℕ}
    (hS : S ⊆ T) (hassign : ∀ e ∈ S, assign e ∈ e ∩ M ∧ ∀ w ∈ e ∩ M, assign e ≤ w)
    (hsrc : ∀ e ∈ T, src e < out ∧ m (src e) = if e ∈ S then 1 else 0)
    (hm : MarkInput M mark m out) (p : Edge n) (s : ℕ → ℕ) (h : ∀ j < out, s j = m j) :
    let a := linkBit T v src mark p
    a.eval s = (if p ∈ (S.filter (fun e => assign e = v)).image (fun e => e.erase v) then 1 else 0) ∧
      a.peak s ≤ 1 ∧ a.span ≤ out := by
  dsimp only [linkBit]
  simp only [link_iff T S M v assign hS hassign]
  by_cases hc : v ∉ p ∧ insert v p ∈ T
  · rw [ite_eq_left hc]
    obtain ⟨hb,he⟩ := hsrc _ hc.2
    have ht := noMarks_spec hm h (sorted (p.filter (· < v)))
    refine ⟨?_, mux_bounds ?_ (mux_bounds (hm v s h).2 ht.2
      (by simp [NatExpr.peak, NatExpr.span])) (by simp [NatExpr.peak, NatExpr.span])⟩
    · have hle := ((noMarks mark (sorted (p.filter (· < v)))).eval_le_peak s).trans ht.2.1
      have ht' := ht.1
      unfold sorted at hle
      by_cases hs : insert v p ∈ S <;> by_cases hv : v ∈ M <;>
        simp [sorted, hc, hs, hv, NatExpr.eval, h _ hb, he, (hm v s h).1]
      simp [sorted] at ht'
      split
      · next hh => have := ht'.mpr hh; omega
      · next hh => exact not_not.mp (mt ht'.mp hh)
    · simp only [NatExpr.peak, NatExpr.span, h _ hb, he]
      split <;> omega
  · simp [hc, NatExpr.eval, NatExpr.peak, NatExpr.span]

private def edgeList (U : Finset (Edge n)) : List ↥U :=
  letI := edgeOrder n
  sorted U.attach

private lemma edgeList_spec (U : Finset (Edge n)) :
    (edgeList U).Nodup ∧ ∀ p : ↥U, p ∈ edgeList U := by
  simp [edgeList, sorted]

def fillLinks (T U : Finset (Edge n)) (v : Fin (2*n)) (src : Edge n → ℕ)
    (mark : Fin (2*n) → NatExpr) (addr : Edge n → ℕ) : NatProgram :=
  NatProgram.writes (edgeList U) (fun p => addr p.val) (fun p => linkBit T v src mark p.val)

theorem fillLinks_cost (T U : Finset (Edge n)) (v : Fin (2*n)) (src : Edge n → ℕ)
    (mark : Fin (2*n) → NatExpr) (addr : Edge n → ℕ) (hs : ∀ w, (mark w).size ≤ 1) :
    NatProgram.cost (fillLinks T U v src mark addr) ≤ U.card * (6*n+10) := by
  have hu : (edgeList U).length = U.card := by simp [edgeList, sorted]
  rw [← hu]
  refine NatProgram.writes_cost _ _ _ ?_
  intro p
  have hc : (p.val.filter (· < v)).card ≤ 2*n := by simpa using Finset.card_le_univ (p.val.filter (· < v))
  have hl := noMarks_size hs (sorted (p.val.filter (· < v)))
  simp only [sorted, Finset.length_sort] at hl
  have := hs v
  unfold linkBit
  split <;> simp only [sorted, NatExpr.size] <;> omega

theorem fillLinks_spec (T U S : Finset (Edge n)) (M : Edge n) (v : Fin (2*n))
    (src : Edge n → ℕ) (mark : Fin (2*n) → NatExpr) (addr : Edge n → ℕ)
    (assign : Edge n → Fin (2*n)) (m : ℕ → ℕ) {N H out : ℕ}
    (hS : S ⊆ T)
    (hassign : ∀ e ∈ S, assign e ∈ e ∩ M ∧ ∀ w ∈ e ∩ M, assign e ≤ w)
    (hsrc : ∀ e ∈ T, src e < out ∧ m (src e) = if e ∈ S then 1 else 0)
    (hm : MarkInput M mark m out) (hout : out ≤ N) (hH : 1 ≤ H)
    (hinj : Set.InjOn addr ↑U) (ha : ∀ p ∈ U, out ≤ addr p ∧ addr p < N) :
    let q := fillLinks T U v src mark addr
    NatProgram.Fits N H q m ∧
      (∀ j, (∀ p ∈ U, addr p ≠ j) → NatProgram.run q m j = m j) ∧
      ∀ p ∈ U, NatProgram.run q m (addr p) =
        if p ∈ (S.filter (fun e => assign e = v)).image (fun e => e.erase v) then 1 else 0 := by
  have haddr : Function.Injective (fun p : ↥U => addr p.val) :=
    fun a b h => Subtype.ext (hinj a.property b.property h)
  obtain ⟨hf,hu,hv⟩ := NatProgram.writes_spec (edgeList U) (fun p => addr p.val)
    (fun p => linkBit T v src mark p.val)
    (fun p => if p.val ∈ (S.filter (fun e => assign e = v)).image (fun e => e.erase v) then 1 else 0)
    (N := N) (H := H) (out := out) (m := m) (edgeList_spec U).1 haddr
    (fun p => ha _ p.property) (fun p s h => by
      obtain ⟨he,hp,hsp⟩ := linkBit_spec T S M v src mark assign m hS hassign hsrc hm p.val s h
      exact ⟨he,hp.trans hH,hsp.trans hout⟩)
  exact ⟨hf, fun j hj => hu j (fun p _ => hj _ p.property),
    fun p hp => hv ⟨p,hp⟩ ((edgeList_spec U).2 _)⟩

end WUP.FermionicPool.LinkTable
