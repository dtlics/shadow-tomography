import WUP.Paper.K1

/-!
# Appendix K.1. Padding a mixture of quadratic and quartic words

The greedy matching library has an even-sized ambient vertex type. The image
of the fixed index is excluded, leaving exactly two formal symbols and the
remaining Majorana labels. Only the matching calculation uses these labels.
Every observable and every state below still lives on the original n qubits.
-/

noncomputable section

namespace WUP.FermionicPool

open Finset WUP.Foundations

namespace K1

variable {n : ℕ}

def label (x : Fin (2 * n)) : Fin (2 * (n+1)) := ⟨x.val, by omega⟩
def star (n : ℕ) : Fin (2 * (n+1)) := ⟨2*n, by omega⟩
def diamond (n : ℕ) : Fin (2 * (n+1)) := ⟨2*n+1, by omega⟩

lemma label_inj : Function.Injective (label (n := n)) :=
  fun _ _ h => Fin.ext (by simpa only [label] using congrArg Fin.val h)

lemma label_star (x : Fin (2 * n)) : label x ≠ star n := by
  intro h
  have h' : x.val = 2*n := by simpa only [label, star] using congrArg Fin.val h
  omega

lemma label_diamond (x : Fin (2 * n)) : label x ≠ diamond n := by
  intro h
  have h' : x.val = 2*n+1 := by simpa only [label, diamond] using congrArg Fin.val h
  omega

lemma star_diamond (n : ℕ) : star n ≠ diamond n := by
  intro h
  have h' : 2*n = 2*n+1 := by simpa only [star, diamond] using congrArg Fin.val h
  omega

variable {i : Fin (2 * n)} {S T : Finset (Fin (2 * n))}

def base (i : Fin (2 * n)) (T : Finset (Fin (2 * n))) := (T.erase i).image label

lemma star_absent (i : Fin (2 * n)) (T : Finset (Fin (2 * n))) :
    star n ∉ base i T := by simp [base, label_star]

lemma diamond_absent (i : Fin (2 * n)) (T : Finset (Fin (2 * n))) :
    diamond n ∉ base i T := by simp [base, label_diamond]

lemma star_absent' (i : Fin (2 * n)) (T : Finset (Fin (2 * n))) :
    star n ∉ insert (diamond n) (base i T) := by simp [star_diamond, star_absent]

/-- Delete the fixed index. For a quadratic word, add both formal labels. -/
def pad (i : Fin (2 * n)) (T : Finset (Fin (2 * n))) :=
  if T.card = 2 then insert (star n) (insert (diamond n) (base i T)) else base i T

/-- Read the original support, ignoring both formal labels. -/
def unpad (i : Fin (2 * n)) (e : Finset (Fin (2 * (n+1)))) : Finset (Fin (2 * n)) :=
  insert i (univ.filter fun x => label x ∈ e)

lemma label_mem_pad (i x : Fin (2 * n)) (T : Finset (Fin (2 * n))) :
    label x ∈ pad i T ↔ x ≠ i ∧ x ∈ T := by
  unfold pad
  split <;> simp [base, label_star, label_diamond, label_inj.eq_iff]

lemma unpad_pad (hi : i ∈ T) : unpad i (pad i T) = T := by
  ext x
  by_cases h : x = i
  · subst x
    simp [unpad, hi]
  · simp [unpad, label_mem_pad, h]

lemma pad_ne (hs : i ∈ S) (ht : i ∈ T) (hne : S ≠ T) : pad i S ≠ pad i T := by
  intro h
  apply hne
  simpa only [unpad_pad hs, unpad_pad ht] using congrArg (unpad i) h

lemma vertices_card (i : Fin (2 * n)) :
    (univ.erase (label i)).card = 2*n+1 := by
  rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  omega

lemma pad_subset (i : Fin (2 * n)) (T : Finset (Fin (2 * n))) :
    pad i T ⊆ univ.erase (label i) := by
  intro x hx
  refine mem_erase.mpr ⟨?_, mem_univ _⟩
  intro h
  subst x
  simp [label_mem_pad] at hx

lemma pad_card (hi : i ∈ T) (hc : T.card = 2 ∨ T.card = 4) :
    (pad i T).card = 3 := by
  have hb : (base i T).card = T.card - 1 := by
    rw [base, card_image_of_injective _ label_inj, card_erase_of_mem hi]
  unfold pad
  split
  · rw [card_insert_of_notMem (star_absent' _ _), card_insert_of_notMem (diamond_absent _ _)]
    omega
  · omega

private lemma base_inter (hs : i ∈ S) (ht : i ∈ T) :
    (base i S ∩ base i T).card + 1 = (S ∩ T).card := by
  have h : base i S ∩ base i T = ((S ∩ T).erase i).image label := by
    ext x
    simp only [base, mem_inter, mem_image, mem_erase]
    constructor
    · rintro ⟨⟨a, ⟨ha, haS⟩, rfl⟩, ⟨b, ⟨_, hbT⟩, hb⟩⟩
      obtain rfl := label_inj hb
      exact ⟨_, ⟨ha, haS, hbT⟩, rfl⟩
    · rintro ⟨a, ⟨ha, haS, haT⟩, rfl⟩
      exact ⟨⟨a, ⟨ha, haS⟩, rfl⟩, ⟨a, ⟨ha, haT⟩, rfl⟩⟩
  have hi : i ∈ S ∩ T := mem_inter.mpr ⟨hs, ht⟩
  rw [h, card_image_of_injective _ label_inj, card_erase_of_mem hi]
  have := card_pos.mpr ⟨i, hi⟩
  omega

private lemma mixed_inter (i : Fin (2 * n)) (S T : Finset (Fin (2 * n))) :
    insert (star n) (insert (diamond n) (base i S)) ∩ base i T =
      base i S ∩ base i T := by
  ext x
  by_cases h : x = star n
  · subst x
    simp [star_absent]
  by_cases h' : x = diamond n
  · subst x
    simp [diamond_absent]
  simp [h, h']

/-- The common fixed index disappears. Two padded singletons gain two
common formal labels, so the correction to intersection parity is uniform. -/
lemma pad_inter (hs : i ∈ S) (ht : i ∈ T) :
    (pad i S ∩ pad i T).card + 1 =
      (S ∩ T).card + if S.card = 2 ∧ T.card = 2 then 2 else 0 := by
  have hb := base_inter hs ht
  unfold pad
  by_cases hS : S.card = 2 <;> by_cases hT : T.card = 2
  · simp only [hS, hT, and_self, ↓reduceIte]
    rw [insert_inter_insert_card (star_absent' _ _) (star_absent' _ _),
      insert_inter_insert_card (diamond_absent _ _) (diamond_absent _ _)]
    omega
  · simp [hS, hT, mixed_inter, hb]
  · rw [ite_eq_right hS, Finset.inter_comm (base i S)]
    simp [hS, hT, mixed_inter, base_inter ht hs, Finset.inter_comm T S]
  · simp [hS, hT, hb]

lemma padded_singles_inter (hs : i ∈ S) (ht : i ∈ T)
    (cs : S.card = 2) (ct : T.card = 2) (hne : S ≠ T) :
    (pad i S ∩ pad i T).card = 2 := by
  have h := pad_inter hs ht
  rw [ite_eq_left ⟨cs, ct⟩] at h
  have hpos : 0 < (S ∩ T).card := card_pos.mpr ⟨i, mem_inter.mpr ⟨hs, ht⟩⟩
  have := triple_inter_card_le_two (pad_card hs (.inl cs)) (pad_card ht (.inl ct))
    (pad_ne hs ht hne)
  omega

lemma pad_anticomm (hs : i ∈ S) (ht : i ∈ T)
    (cs : S.card = 2 ∨ S.card = 4) (ct : T.card = 2 ∨ T.card = 4)
    (hne : S ≠ T) (h : (pad i S ∩ pad i T).card ≠ 1) :
    majoranaWord n S * majoranaWord n T = -(majoranaWord n T * majoranaWord n S) := by
  have hb := triple_inter_card_le_two (pad_card hs cs) (pad_card ht ct) (pad_ne hs ht hne)
  have hp := pad_inter hs ht
  apply majoranaWord_even_anticomm (.inl (Nat.even_iff.mpr (by omega)))
  apply Nat.odd_iff.mpr
  split at hp <;> omega

/-- For distinct words, commutation is equivalent to meeting at one vertex. -/
theorem pad_comm_iff (hs : i ∈ S) (ht : i ∈ T)
    (cs : S.card = 2 ∨ S.card = 4) (ct : T.card = 2 ∨ T.card = 4)
    (hne : S ≠ T) :
    majoranaWord n S * majoranaWord n T = majoranaWord n T * majoranaWord n S ↔
      (pad i S ∩ pad i T).card = 1 := by
  constructor
  · intro hc
    by_contra h
    have ha := pad_anticomm hs ht cs ct hne h
    rw [hc] at ha
    have hI := congrArg (fun X => majoranaWord n T * X * majoranaWord n S) ha
    simp only [mul_neg, neg_mul, ← mul_assoc, majoranaWord_sq_one, one_mul] at hI
    let z : QubitVec n := fun _ => 0
    have hz := congrArg (fun X : Matrix (QubitVec n) (QubitVec n) ℂ => X z z) hI
    norm_num [Matrix.one_apply, Matrix.neg_apply] at hz
  · intro h
    have hp := pad_inter hs ht
    apply majoranaWord_even_comm (.inl (Nat.even_iff.mpr (by omega)))
    apply Nat.even_iff.mpr
    split at hp <;> omega

/-- The original quadratic words represented by two padded singletons anticommute. -/
lemma padded_singles_anticomm (hs : i ∈ S) (ht : i ∈ T)
    (cs : S.card = 2) (ct : T.card = 2) (hne : S ≠ T) :
    majoranaWord n S * majoranaWord n T = -(majoranaWord n T * majoranaWord n S) :=
  pad_anticomm hs ht (.inl cs) (.inl ct) hne (by
    rw [padded_singles_inter hs ht cs ct hne]
    decide)

/-- All original operators selected at a vertex by the greedy matching commute,
including when the vertex is one of the two formal symbols. -/
theorem pad_greedy_comm (i : Fin (2 * n)) (E : Finset (Finset (Fin (2 * n))))
    (hE : ∀ T ∈ E, i ∈ T ∧ (T.card = 2 ∨ T.card = 4))
    (w : Finset (Fin (2 * (n+1))) → ℝ) (v : Fin (2 * (n+1)))
    (e f : Finset (Fin (2 * (n+1))))
    (he : e ∈ greedyMatchingAt (E.image (pad i)) w v)
    (hf : f ∈ greedyMatchingAt (E.image (pad i)) w v) :
    majoranaWord n (unpad i e) * majoranaWord n (unpad i f) =
      majoranaWord n (unpad i f) * majoranaWord n (unpad i e) := by
  by_cases h : e = f
  · rw [h]
  have hd := greedyMatchingAt_disjoint _ w v e he f hf h
  obtain ⟨he', hve⟩ := mem_filter.mp (greedyMatchingAt_subset _ w v he)
  obtain ⟨hf', hvf⟩ := mem_filter.mp (greedyMatchingAt_subset _ w v hf)
  have hint : e ∩ f = {v} := by
    ext x
    rw [mem_inter, mem_singleton]
    constructor
    · rintro ⟨hx, hy⟩
      by_contra hxv
      exact disjoint_left.mp hd (mem_erase.mpr ⟨hxv, hx⟩) (mem_erase.mpr ⟨hxv, hy⟩)
    · rintro rfl
      exact ⟨hve, hvf⟩
  obtain ⟨S, hS, rfl⟩ := mem_image.mp he'
  obtain ⟨T, hT, rfl⟩ := mem_image.mp hf'
  obtain ⟨hs, cs⟩ := hE S hS
  obtain ⟨ht, ct⟩ := hE T hT
  rw [unpad_pad hs, unpad_pad ht]
  apply (pad_comm_iff hs ht cs ct (fun h' => h (congrArg (pad i) h'))).mpr
  rw [hint, card_singleton]

/-- A single measurement on the n original qubits reads every selected word
in expectation. The indexing equivalence enumerates the whole matching. -/
theorem pad_greedy_readout (i : Fin (2 * n)) (E : Finset (Finset (Fin (2 * n))))
    (hE : ∀ T ∈ E, i ∈ T ∧ (T.card = 2 ∨ T.card = 4))
    (w : Finset (Fin (2 * (n+1))) → ℝ) (v : Fin (2 * (n+1))) :
    let G := greedyMatchingAt (E.image (pad i)) w v
    let q := (Fintype.equivFinOfCardEq (Fintype.card_coe G)).symm
    ∃ M : POVM (Fin G.card → Bool) (QubitVec n),
      ∀ (r : Fin G.card) (ρ : MState (QubitVec n)),
        probExpect (M.measure ρ) (fun b => if b r then (1 : ℝ) else -1) =
          ρ.exp_val (majoranaWordHerm n (unpad i (q r).1)) := by
  intro G q
  let A := fun r : Fin G.card => majoranaWordHerm n (unpad i (q r).1)
  have hsq : ∀ r, (A r).mat * (A r).mat = 1 := fun r => majoranaWord_sq_one n _
  have hc : ∀ r s, (A r).mat * (A s).mat = (A s).mat * (A r).mat :=
    fun r s => pad_greedy_comm i E hE w v (q r).1 (q s).1 (q r).2 (q s).2
  exact ⟨commutingInvolutionPOVM A hsq hc, commutingInvolutionPOVM_exp_single A hsq hc⟩

/-- The excluded index never changes the maximum. Even when all weights
vanish, a vertex among the 2n+1 available labels attains it. -/
theorem pad_max_attained (i : Fin (2 * n)) (E : Finset (Finset (Fin (2 * n))))
    (w : Finset (Fin (2 * (n+1))) → ℝ) (hw : ∀ T ∈ E, 0 ≤ w (pad i T)) :
    ∃ v ∈ univ.erase (label i), ∑ e ∈ greedyMatchingAt (E.image (pad i)) w v, w e =
      maxGreedyMatchingWeight (n := n+1) (by omega) (E.image (pad i)) w := by
  let F := E.image (pad i)
  obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_sup'
    (Finset.univ_nonempty_iff.mpr ⟨star n⟩)
    (fun v => ∑ e ∈ greedyMatchingAt F w v, w e)
  by_cases h : v = label i
  · subst v
    have hzero : ∑ e ∈ greedyMatchingAt F w (label i), w e = 0 := by
      refine sum_eq_zero fun e he => ?_
      obtain ⟨he', hi⟩ := mem_filter.mp (greedyMatchingAt_subset F w (label i) he)
      obtain ⟨T, _, rfl⟩ := mem_image.mp he'
      simp [label_mem_pad] at hi
    refine ⟨star n, mem_erase.mpr ⟨(label_star i).symm, mem_univ _⟩,
      le_antisymm (sum_greedyMatchingAt_le_max _ _ _ _) ?_⟩
    have hz : maxGreedyMatchingWeight (n := n+1) (by omega) F w = 0 := hv.trans hzero
    rw [hz]
    refine sum_nonneg fun e he => ?_
    obtain ⟨T, hT, rfl⟩ := mem_image.mp (mem_filter.mp (greedyMatchingAt_subset _ _ _ he)).1
    exact hw T hT
  · exact ⟨v, mem_erase.mpr ⟨h, mem_univ _⟩, hv.symm⟩

end K1

open K1

/-- Lemma K.1 for a single family mixing singles and doubles. The weights
and both sums use the original Majorana supports. The same greedy maximum
on padded triples bounds both the state means and the shifted components. -/
theorem lem_triple_padded {n : ℕ} (i : Fin (2 * n))
    (E : Finset (Finset (Fin (2 * n))))
    (hE : ∀ T ∈ E, i ∈ T ∧ (T.card = 2 ∨ T.card = 4))
    (w : Finset (Fin (2 * n)) → ℝ) (hw : ∀ T ∈ E, 0 ≤ w T) :
    let W := maxGreedyMatchingWeight (n := n+1) (by omega) (E.image (pad i))
      (fun e => w (unpad i e))
    (∀ σ : MState (QubitVec n),
      ∑ T ∈ E, w T * (σ.exp_val (majoranaWordHerm n T)) ^ 2 ≤ 6 * W) ∧
    (∀ (H : FermionicObjective n) (ρ : MState (QubitVec n)),
      ∑ T ∈ E, w T * (H.componentZ ρ i T) ^ 2 ≤ 6 * W) := by
  intro W
  have hcard : ∀ e ∈ E.image (pad i), e.card = 3 := by
    intro e he
    obtain ⟨T, hT, rfl⟩ := mem_image.mp he
    exact pad_card (hE T hT).1 (hE T hT).2
  have hanti : ∀ e ∈ E.image (pad i), ∀ f ∈ E.image (pad i), e ≠ f → (e ∩ f).card ≠ 1 →
      (majoranaWordHerm n (unpad i e)).mat * (majoranaWordHerm n (unpad i f)).mat =
        -((majoranaWordHerm n (unpad i f)).mat * (majoranaWordHerm n (unpad i e)).mat) := by
    intro e he f hf hne h
    obtain ⟨S, hS, rfl⟩ := mem_image.mp he
    obtain ⟨T, hT, rfl⟩ := mem_image.mp hf
    obtain ⟨hs, cs⟩ := hE S hS
    obtain ⟨ht, ct⟩ := hE T hT
    rw [unpad_pad hs, unpad_pad ht]
    exact pad_anticomm hs ht cs ct (fun h' => hne (congrArg (pad i) h')) h
  have hw' : ∀ e ∈ E.image (pad i), 0 ≤ w (unpad i e) := by
    intro e he
    obtain ⟨T, hT, rfl⟩ := mem_image.mp he
    rw [unpad_pad (hE T hT).1]
    exact hw T hT
  have hinj : Set.InjOn (pad i) ↑E := by
    intro S hS T hT heq
    by_contra h
    exact pad_ne (hE S hS).1 (hE T hT).1 h heq
  have hsum (g : Finset (Fin (2 * n)) → ℝ) :
      ∑ e ∈ E.image (pad i), w (unpad i e) * g (unpad i e) ^ 2 =
      ∑ T ∈ E, w T * g T ^ 2 := by
    rw [sum_image hinj]
    refine sum_congr rfl fun T hT => ?_
    rw [unpad_pad (hE T hT).1]
  obtain ⟨hσ, hz⟩ := lem_triple_mixed (r := n+1) (by omega) i (E.image (pad i)) hcard
    (unpad i) hanti (fun e => w (unpad i e)) hw'
  constructor
  · intro σ
    rw [← hsum (fun T => σ.exp_val (majoranaWordHerm n T))]
    exact hσ σ
  · intro H ρ
    rw [← hsum (fun T => H.componentZ ρ i T)]
    exact hz H ρ

end WUP.FermionicPool
