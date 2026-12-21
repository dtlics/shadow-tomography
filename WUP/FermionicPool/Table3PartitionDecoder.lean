import WUP.FermionicPool.Table3PartitionMasks
import WUP.FermionicPool.UpperFullList

/-! Read the vertex-matching partition from the color words. The decoder
uses vertex labels and equality to a nonzero color, independently of the
assignment rule and of the link-coloring algorithm. -/
namespace WUP.FermionicPool.LinkTable

variable {n : ℕ}

abbrev ColorWords (n : ℕ) := Fin (2*n) → Edge n → ℕ

def encoded (S : Finset (Edge n)) (assign : Edge n → Fin (2*n))
    (d : Fin (2*n) → ℕ) : ColorWords n := fun v p =>
  let E := (S.filter (fun e => assign e = v)).image (fun e => e.erase v)
  if p ∈ E then color E (d v) p + 1 else 0

def readGroup (S : Finset (Edge n)) (m : ColorWords n) (v : Fin (2*n)) (k : ℕ) :=
  S.filter (fun e => v ∈ e ∧ m v (e.erase v) = k+1)

theorem readGroup_spec (S : Finset (Edge n)) (h3 : ∀ e ∈ S, e.card = 3)
    (assign : Edge n → Fin (2*n)) (ha : ∀ e ∈ S, assign e ∈ e)
    (d : Fin (2*n) → ℕ) (m : ColorWords n)
    (hm : ∀ v p, p.card = 2 → m v p = encoded S assign d v p)
    (v : Fin (2*n)) (k : ℕ) :
    readGroup S m v k = S.filter (fun e => assign e = v ∧
      color ((S.filter (fun e => assign e = v)).image (fun e => e.erase v))
        (d v) (e.erase v) = k) := by
  apply Finset.filter_congr
  intro e he

  by_cases hv : v ∈ e
  · have hc : (e.erase v).card = 2 := by rw [Finset.card_erase_of_mem hv,h3 e he]
    rw [hm _ _ hc, encoded]
    split
    next h =>
      obtain ⟨e',he',her⟩ := Finset.mem_image.mp h
      have heq := (Finset.mem_filter.mp he').2
      have hv' : v ∈ e' := heq ▸ ha e' (Finset.mem_filter.mp he').1
      have : e' = e := by rw [← Finset.insert_erase hv',← Finset.insert_erase hv,her]
      subst e'
      simp [hv,heq]
    next h =>
      have hne : assign e ≠ v := fun ht =>
        h (Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨he,ht⟩,rfl⟩)
      simp [hne]
  · have hne : assign e ≠ v := fun ht => hv (ht ▸ ha e he)
    simp [hv,hne]

structure GroupData (n : ℕ) where
  count : ℕ
  group : Fin count → Finset (Edge n)
  vertex : Fin count → Fin (2*n)

def readGroups (S : Finset (Edge n)) (d : Fin (2*n) → ℕ) (m : ColorWords n) : GroupData n :=
  ⟨∑ v, 2*d v, fun g => readGroup S m (flatEnum d g).1 (flatEnum d g).2.val,
    fun g => (flatEnum d g).1⟩

def data {S : Finset (Edge n)} (P : TriplePartition n S) : GroupData n :=
  ⟨P.numGroups,P.group,P.vertex⟩


theorem readGroups_spec (S : Finset (Edge n)) (h3 : ∀ e ∈ S, e.card = 3)
    (assign : Edge n → Fin (2*n)) (ha : ∀ e ∈ S, assign e ∈ e)
    (d : Fin (2*n) → ℕ) (m : ColorWords n)
    (hm : ∀ v p, p.card = 2 → m v p = encoded S assign d v p) :
    readGroups S d m = ⟨∑ v, 2*d v, fun g =>
      let vk := flatEnum d g
      S.filter (fun e => assign e = vk.1 ∧
        color ((S.filter (fun e => assign e = vk.1)).image (fun e => e.erase vk.1))
          (d vk.1) (e.erase vk.1) = vk.2.val), fun g => (flatEnum d g).1⟩ := by
  simp only [readGroups, readGroup_spec S h3 assign ha d m hm]

theorem readGroups_pair (hn : 0 < 2*n) (S : Finset (Edge n)) (h3 : ∀ e ∈ S, e.card = 3)
    (Δ : ℕ) (hcap : pairCapOk S Δ) (m : ColorWords n)
    (hm : ∀ v p, p.card = 2 → m v p = encoded S (pairAssign hn) (fun _ => Δ) v p) :
    readGroups S (fun _ => Δ) m = data (pairCapPartition S h3 Δ hcap).1 := by
  have ha := fun e he => (Finset.mem_inter.mp (pairAssign_spec hn S h3 e he).1).1
  rw [readGroups_spec S h3 (pairAssign hn) ha _ _ hm]
  cases n with
  | zero => omega
  | succ n => rfl

def markDegrees (M : Edge n) (v : Fin (2*n)) := if v ∈ M then 2*n else 0


theorem readGroups_marked (hn : 0 < 2*n) (M : Edge n) (S : Finset (Edge n))
    (h3 : ∀ e ∈ S, e.card = 3) (hM : ∀ e ∈ S, (e ∩ M).Nonempty)
    (m : ColorWords n) (hm : ∀ v p, p.card = 2 →
      m v p = encoded S (markAssign hn M) (fun _ => 2*n) v p) :
    readGroups S (markDegrees M) m = data (markedVertexPartition M S h3 hM).1 := by
  have ha := fun e he => (Finset.mem_inter.mp (markAssign_spec hn M S hM e he).1).1
  have hm' : ∀ v p, p.card = 2 → m v p = encoded S (markAssign hn M) (markDegrees M) v p := by
    intro v p hp
    rw [hm v p hp]
    by_cases hv : v ∈ M
    · simp [encoded,markDegrees,hv]
    · have he : S.filter (fun e => markAssign hn M e = v) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro e he heq
        exact hv (heq ▸ (Finset.mem_inter.mp (markAssign_spec hn M S hM e he).1).2)
      simp [encoded,he]
  rw [readGroups_spec S h3 (markAssign hn M) ha _ _ hm']
  cases n with
  | zero => omega
  | succ n => rfl

end WUP.FermionicPool.LinkTable
