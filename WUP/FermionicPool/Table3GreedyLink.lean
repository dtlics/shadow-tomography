import WUP.FermionicPool.UpperCore
import WUP.Foundations.BitCost

/-! A fixed link is sorted by a stable insertion network. Each record carries
the occupied vertices (excluding the pivot) and its one-hot label. The scan
updates both masks with the same acceptance bit. -/
noncomputable section
namespace WUP.FermionicPool
open WUP.Foundations
namespace LinkScan
variable {α : Type} {k t n : ℕ}

private theorem insert_front (enc : α → BitWord k) (cmp : BitWord k → BitWord k → BitComp Bool)
    (r : α → α → Bool) (hc : ∀ a b, (cmp (enc a) (enc b)).val = r a b)
    (a : α) (l : List α) (hs : (a :: l).Pairwise (fun i j => r i j = true)) :
    (bitInsertCore k cmp (enc a) (l.map enc)).val = (a :: l).map enc := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih =>
    obtain ⟨ha, hb⟩ := List.pairwise_cons.mp hs
    simp only [List.map_cons, bitInsertCore, BitComp.bind_val, BitComp.map_val,
      wordMux_val, hc, ha b List.mem_cons_self, ite_true]
    exact congrArg (List.cons (enc a)) (ih b hb)

private theorem sort_spec (enc : α → BitWord k) (cmp : BitWord k → BitWord k → BitComp Bool)
    (r : α → α → Bool) (hc : ∀ a b, (cmp (enc a) (enc b)).val = r a b)
    (ht : ∀ a b c, r a b = true → r b c = true → r a c = true)
    (hall : ∀ a b, (r a b || r b a) = true) (l : List α) :
    (bitInsertSortList k cmp (l.map enc)).val = (l.mergeSort r).map enc := by
  induction l with
  | nil => simp [bitInsertSortList]
  | cons a l ih =>
    obtain ⟨u,v,huv,hrest,hlt⟩ := List.mergeSort_cons ht hall a l
    have hsort := List.pairwise_mergeSort ht hall (a :: l)
    rw [huv, List.pairwise_append] at hsort
    rw [List.map_cons, bitInsertSortList, BitComp.bind_val, ih, huv, hrest]
    have hv := hsort.2.1
    clear hsort huv hrest
    induction u with
    | nil => exact insert_front enc cmp r hc a v hv
    | cons b u ih' =>
      have hf : r a b = false := by simpa using hlt b List.mem_cons_self
      simp only [List.cons_append, List.map_cons, bitInsertCore, BitComp.bind_val,
        BitComp.map_val, wordMux_val, hc, hf, Bool.false_eq_true, ite_false]
      exact congrArg (List.cons (enc b)) (ih' (fun x hx => hlt x (List.mem_cons_of_mem b hx)))

private lemma low (x : BitWord k) (y : BitWord t) :
    wordLow k t (wordConcat k t x y) = x := by
  funext i
  simp [wordLow, wordConcat, i.isLt]

private lemma high (x : BitWord k) (y : BitWord t) :
    wordHigh k t (wordConcat k t x y) = y := by
  funext i
  simp [wordHigh, wordConcat]

private def scanStep (d b : ℕ) (x y : BitWord (d+b)) : BitComp (BitWord (d+b)) :=
  (BitComp.mapFin d fun i => bAnd (wordLow d b x i) (wordLow d b y i)).bind fun common =>
  (wordEq d common (zeroWord d)).bind fun free =>
  (BitComp.mapFin (d+b) fun i => bOr (x i) (y i)).bind fun both =>
  wordMux (d+b) free both x

private def scan (d b t : ℕ) (x : BitWord (d+b)) :
    List (BitWord (t+(d+b))) → BitComp (BitWord (d+b))
  | [] => BitComp.pure x
  | a :: l => (scanStep d b x (wordHigh t (d+b) a)).bind fun z => scan d b t z l

private lemma scan_steps (d b t : ℕ) (x : BitWord (d+b)) (l : List (BitWord (t+(d+b)))) :
    (scan d b t x l).steps ≤ l.length * (6*d+2*b) := by
  induction l generalizing x with
  | nil => simp [scan]
  | cons a l ih =>
    rw [scan, BitComp.bind_steps, List.length_cons, Nat.succ_mul, Nat.add_comm (l.length * _)]
    refine Nat.add_le_add ?_ (ih _)
    unfold scanStep
    simp only [BitComp.bind_steps, wordMux_steps, BitComp.mapFin_steps_eq, bAnd, bOr,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have h := wordEq_steps_le d
    generalize BitComp.val _ = u
    specialize h u (zeroWord d)
    omega

abbrev Edge (n : ℕ) := Finset (Fin (2*n))
variable (F : Finset (Edge n)) (v : Fin (2*n))

private def index : {e // e ∈ F} ≃ Fin F.card :=
  Fintype.equivFinOfCardEq (Fintype.card_coe F)

private def payload (e : Edge n) : BitWord (2*n + F.card) :=
  wordConcat _ _ (fun i => decide (i ∈ e.erase v)) (fun j => decide (((index F).symm j).val = e))

private def bits (S : Finset (Edge n)) : BitWord (2*n + F.card) :=
  fun i => decide (∃ e ∈ S, payload F v e i = true)

private lemma bits_low (S : Finset (Edge n)) (i : Fin (2*n)) :
    wordLow (2*n) F.card (bits F v S) i = true ↔ ∃ e ∈ S, i ∈ e.erase v := by
  simp [wordLow, bits, payload, wordConcat, i.isLt]

private lemma bits_high (S : Finset (Edge n)) (e : Edge n) (he : e ∈ F) :
    wordHigh (2*n) F.card (bits F v S) (index F ⟨e,he⟩) = true ↔ e ∈ S := by
  simp [wordHigh, bits, payload, wordConcat]

private lemma scanStep_spec (S : Finset (Edge n)) (e : Edge n) :
    (scanStep (2*n) F.card (bits F v S) (payload F v e)).val = bits F v (greedyStep v S e) := by
  let free := ∀ f ∈ S, Disjoint (e.erase v) (f.erase v)
  have hempty : (fun i => wordLow (2*n) F.card (bits F v S) i &&
        wordLow (2*n) F.card (payload F v e) i) = zeroWord (2*n) ↔ free := by
    simp only [payload, low]
    constructor
    · intro h f hf
      refine Finset.disjoint_left.mpr fun i hi hfi => ?_
      have hh := congrFun h i
      have hb := (bits_low F v S i).mpr ⟨f,hf,hfi⟩
      simp [hb, hi, zeroWord] at hh
    · intro h
      funext i
      by_cases hi : i ∈ e.erase v
      · have hc : wordLow (2*n) F.card (bits F v S) i = false := by
          apply Bool.eq_false_iff.mpr
          intro hp
          obtain ⟨f, hf, hfi⟩ := (bits_low F v S i).mp hp
          exact Finset.disjoint_left.mp (h f hf) hi hfi
        simp [hc, zeroWord]
      · simp [hi, zeroWord]
  have hm (k : ℕ) (f : Fin k → BitComp Bool) :
      (BitComp.mapFin k f).val = fun i => (f i).val := funext (BitComp.mapFin_val k f)
  simp only [scanStep, BitComp.bind_val, hm, wordMux_val, wordEq_val,
    bAnd, bOr, decide_eq_true_eq, hempty]
  by_cases h : free
  · rw [ite_eq_left h, greedyStep, ite_eq_left h]
    funext i
    apply Bool.eq_iff_iff.mpr
    simp [bits, or_comm]
  · rw [ite_eq_right h, greedyStep, ite_eq_right h]

private def encode (m : Edge n → BitWord t) (e : Edge n) :=
  wordConcat t (2*n+F.card) (m e) (payload F v e)

private def compareKey (t b : ℕ) (x y : BitWord (t+b)) :=
  bitCmp t (wordLow t b y) (wordLow t b x)

private lemma scan_spec (m : Edge n → BitWord t) (S : Finset (Edge n)) (l : List (Edge n)) :
    (scan (2*n) F.card t (bits F v S) (l.map (encode F v m))).val =
      bits F v (l.foldl (greedyStep v) S) := by
  induction l generalizing S with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, scan, BitComp.bind_val, List.foldl_cons]
    simp only [encode, high, scanStep_spec]
    exact ih _
end LinkScan

open LinkScan

variable {n : ℕ}
def greedyLinkBits (F : Finset (Finset (Fin (2*n)))) (t : ℕ)
    (m : Finset (Fin (2*n)) → BitWord t) (v : Fin (2*n)) :
    BitComp (Finset (Fin (2*n)) → Bool) :=
  let L := (F.filter (fun e => v ∈ e)).toList
  (bitInsertSortList _ (compareKey t (2*n+F.card)) (L.map (encode F v m))).bind fun sorted =>
  (scan (2*n) F.card t (zeroWord _) sorted).map fun out e =>
    if he : e ∈ F then wordHigh (2*n) F.card out (index F ⟨e,he⟩) else false

theorem greedyLinkBits_val (F : Finset (Finset (Fin (2*n)))) (t : ℕ)
    (m : Finset (Fin (2*n)) → BitWord t) (v : Fin (2*n)) (e : Finset (Fin (2*n))) (he : e ∈ F) :
    (greedyLinkBits F t m v).val e = true ↔
      e ∈ greedyMatchingAt F (fun a => (wordToNat (m a) : ℝ)) v := by
  let r := fun a b => decide ((wordToNat (m b) : ℝ) ≤ wordToNat (m a))
  have hc : ∀ a b, (compareKey t _ (encode F v m a) (encode F v m b)).val = r a b := by
    intro a b
    simp [compareKey, encode, low, bitCmp_val, r]
  have ht : ∀ a b c, r a b = true → r b c = true → r a c = true := by
    simp only [r, decide_eq_true_eq]
    exact fun _ _ _ h g => g.trans h
  have hall : ∀ a b, (r a b || r b a) = true := by
    simp only [r, Bool.or_eq_true, decide_eq_true_eq]
    exact fun _ _ => le_total _ _
  have hz : zeroWord (2*n+F.card) = bits F v ∅ := by funext i; simp [zeroWord, bits]
  simp only [greedyLinkBits, BitComp.bind_val, BitComp.map_val, dite_eq_left he]
  rw [sort_spec _ _ _ hc ht hall, hz, scan_spec, bits_high]
  rfl

private lemma gl_poly (n k t : ℕ) :
    k*k*(8*t+2*(t+(2*n+k))) + k*(6*(2*n)+2*k) ≤
    100 * (2*n+1)^2 * (k+1)^3 * (t+1) := by
  zify
  apply sub_nonneg.mp
  ring_nf
  positivity

theorem greedyLinkBits_steps (F : Finset (Finset (Fin (2*n)))) (t : ℕ)
    (m : Finset (Fin (2*n)) → BitWord t) (v : Fin (2*n)) :
    (greedyLinkBits F t m v).steps ≤ 100 * (2*n+1)^2 * (F.card+1)^3 * (t+1) := by
  let rows := (F.filter (fun e => v ∈ e)).toList.map (encode F v m)
  have hlen : rows.length ≤ F.card := by
    simp only [rows, List.length_map, Finset.length_toList]
    exact Finset.card_filter_le _ _
  let cmp := compareKey t (2*n+F.card)
  have hsort := bitInsertSortList_steps_le _ cmp (8*t) (fun a b => bitCmp_steps_le t _ _) rows
  have hscan := scan_steps (2*n) F.card t (zeroWord _) (bitInsertSortList _ cmp rows).val
  rw [(bitInsertSortList_perm _ cmp rows).length_eq] at hscan
  simp only [greedyLinkBits, BitComp.bind_steps, BitComp.map_steps]
  refine (Nat.add_le_add hsort hscan).trans (le_trans ?_ (gl_poly n F.card t))
  gcongr

end WUP.FermionicPool
