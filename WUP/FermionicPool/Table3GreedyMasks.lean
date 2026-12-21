import WUP.FermionicPool.Table3GreedyScan
import WUP.FermionicPool.Table3GreedyLink
import WUP.FermionicPool.Table3GreedyScore
import WUP.FermionicPool.Table3GreedyDyadic

/-! Computing all matching-group masks on the fixed universe of triples.
Every comparison and sum uses bounded integer words, with room to sum an entire link. -/

noncomputable section
namespace WUP.FermionicPool
open WUP.Foundations
namespace GreedyScan
variable {n W : ℕ}

def recordAt (F : Finset (Edge n)) (m : Edge n → BitWord W) (v : Fin (2*n)) :
    BitComp (Record (Edge n) W) :=
  (greedyLinkBits F W m v).bind fun g =>
    (greedyScoreBits F m g).map fun s => (s,g)

lemma link_scale (F : Finset (Edge n)) (m : Edge n → BitWord W) (v : Fin (2*n))
    (w : Edge n → ℝ) (D : ℝ) (hD : 0 < D)
    (hm : ∀ e ∈ F, (wordToNat (m e) : ℝ) = D * w e) :
    greedyMatchingAt F (fun e => (wordToNat (m e) : ℝ)) v = greedyMatchingAt F w v := by
  let L := (F.filter (fun e => v ∈ e)).toList
  have h : ∀ e ∈ L, (wordToNat (m e) : ℝ) = D * w e :=
    fun e he => hm e (Finset.mem_filter.mp (Finset.mem_toList.mp he)).1
  have he := List.map_mergeSort (l := L) (f := id)
    (r := fun a b => decide ((wordToNat (m b) : ℝ) ≤ wordToNat (m a)))
    (s := fun a b => decide (w b ≤ w a))
    (by intro a ha b hb; simp only [id, h a ha, h b hb, mul_le_mul_iff_right₀ hD])
  simp only [List.map_id] at he
  exact congrArg (greedyMatchingFold v) he

lemma recordAt_val (F : Finset (Edge n)) (m : Edge n → BitWord W) (v : Fin (2*n))
    (w : Edge n → ℝ) (D : ℝ) (hD : 0 < D)
    (hm : ∀ e ∈ F, (wordToNat (m e) : ℝ) = D * w e)
    (hs : ∑ e ∈ F, wordToNat (m e) < 2^W) :
    (wordToNat (recordAt F m v).val.1 : ℝ) = D * score F w v ∧
    ∀ e ∈ F, (recordAt F m v).val.2 e = true ↔ e ∈ greedyMatchingAt F w v := by
  let g := (greedyLinkBits F W m v).val
  have hmem : ∀ e ∈ F, g e = true ↔ e ∈ greedyMatchingAt F w v := by
    intro e he
    rw [← link_scale F m v w D hD hm]
    exact greedyLinkBits_val F W m v e he
  have hf : F.filter (fun e => g e = true) = greedyMatchingAt F w v := by
    ext e
    rw [Finset.mem_filter]
    exact ⟨fun h => (hmem e h.1).mp h.2, fun h => by
      have he := (Finset.mem_filter.mp (greedyMatchingAt_subset F w v h)).1
      exact ⟨he, (hmem e he).mpr h⟩⟩
  refine ⟨?_,hmem⟩
  change (wordToNat (greedyScoreBits F m g).val : ℝ) = _
  rw [greedyScoreBits_val F m g hs, ← Finset.sum_filter, hf, Nat.cast_sum, score, Finset.mul_sum]
  exact Finset.sum_congr rfl fun e he =>
    hm e (Finset.mem_filter.mp (greedyMatchingAt_subset F w v he)).1

def masked (F : Finset (Edge n)) (keep : Edge n → Bool) (m : Edge n → BitWord W) :=
  tabulate (zeroWord W) (fun e => wordMux W (keep e) (m e) (zeroWord W)) F.toList

def select (hn : 1 ≤ n) (F : Finset (Edge n)) (keep : Edge n → Bool)
    (m : Edge n → BitWord W) : BitComp (Edge n → Bool) :=
  (masked F keep m).bind fun u =>
    (run F (recordAt F u) ⟨0, by omega⟩ (List.finRange (2*n))).bind fun best =>
      tabulate false (fun e => bAnd (keep e) (best.2 e)) F.toList

def scanCost (n K W : ℕ) : ℕ :=
  K*W + ((2*n+1) * ((100 * (2*n+1)^2 * (K+1)^3 * (W+1) + K*(9*W)) + (9*W+K)) + K)

lemma select_steps (hn : 1 ≤ n) (F : Finset (Edge n)) (keep : Edge n → Bool)
    (m : Edge n → BitWord W) : (select hn F keep m).steps ≤ scanCost n F.card W := by
  let u := (masked F keep m).val
  let z : Fin (2*n) := ⟨0, by omega⟩
  let L := List.finRange (2*n)
  let best := (run F (recordAt F u) z L).val
  have hm := tabulate_steps (zeroWord W) (fun e => wordMux W (keep e) (m e) (zeroWord W))
    F.toList W (fun _ => (wordMux_steps _ _ _ _).le)
  have hf := tabulate_steps false (fun e => bAnd (keep e) (best.2 e)) F.toList 1 (fun _ => le_rfl)
  rw [Finset.length_toList] at hm hf
  rw [Nat.mul_one] at hf
  have hr := run_steps F (recordAt F u) z L
    (100 * (2*n+1)^2 * (F.card+1)^3 * (W+1) + F.card*(9*W)) (by
      intro v
      rw [recordAt, BitComp.bind_steps, BitComp.map_steps]
      exact Nat.add_le_add (greedyLinkBits_steps F W u v) (greedyScoreBits_steps _ _ _))
  rw [show L.length = 2*n by simp [L]] at hr
  rw [select, BitComp.bind_steps, BitComp.bind_steps]
  exact Nat.add_le_add hm (Nat.add_le_add hr hf)

lemma select_spec (hn : 1 ≤ n) (F E : Finset (Edge n)) (keep : Edge n → Bool)
    (hk : ∀ e ∈ F, keep e = true ↔ e ∈ E) (T : ℕ) (hW : F.card+T ≤ W) :
    DyadicPickSpec F (select (W := W) hn F keep) (pickHeavyExplicit hn F E) T := by
  intro t ht m w hm hb e he
  let u := (masked F keep m).val
  have hu : ∀ x ∈ F, u x = if keep x then m x else zeroWord W := by
    intro x hx
    exact (tabulate_val _ _ _ _ (Finset.mem_toList.mpr hx)).trans (wordMux_val _ _ _ _)
  have hval : ∀ x ∈ F, (wordToNat (u x) : ℝ) = 2^t * maskWeight E w x := by
    intro x hx
    rw [hu x hx, maskWeight]
    by_cases h : keep x = true
    · rw [ite_eq_left h, ite_eq_left ((hk x hx).mp h), hm x hx]
    · rw [ite_eq_right h, ite_eq_right (mt (hk x hx).mpr h), wordToNat_zeroWord]
      simp
  have hs : ∑ x ∈ F, wordToNat (u x) < 2^W := by
    calc
      _ ≤ ∑ _x ∈ F, 2^t := Finset.sum_le_sum (by
        intro x hx
        rw [hu x hx]
        split
        · exact hb x hx
        · rw [wordToNat_zeroWord]; exact Nat.zero_le _)
      _ = F.card * 2^t := by simp
      _ < 2^F.card * 2^t := Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (by positivity)
      _ ≤ 2^W := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  let sc := score F (maskWeight E w)
  have hv := fun v => recordAt_val F u v (maskWeight E w) (2^t) (by positivity) hval hs
  let z : Fin (2*n) := ⟨0,by omega⟩
  have hr := (run_val F (recordAt F u) z (List.finRange (2*n)) sc (2^t) (by positivity)
    (fun i => (hv i).1)).2 e he
  simp only [select, BitComp.bind_val]
  rw [tabulate_val _ _ _ _ (Finset.mem_toList.mpr he)]
  change (keep e && (run F (recordAt F u) z (List.finRange (2*n))).val.2 e) = true ↔ _
  rw [Bool.and_eq_true, hk e he, hr, (hv _).2 e he]
  exact and_comm.trans Finset.mem_filter.symm

end GreedyScan
open GreedyScan

variable {n : ℕ}

def halvingWidth (n T : ℕ) : ℕ := (2*n)^3 + T + 1

def halvingCost (n T : ℕ) : ℕ :=
  T * (scanCost n ((2*n)^3) (halvingWidth n T) + (2*n)^3 * (6 * halvingWidth n T))

lemma halvingCost_mono {n T T' : ℕ} (h : T ≤ T') : halvingCost n T ≤ halvingCost n T' := by
  unfold halvingCost scanCost halvingWidth
  gcongr

def halvingMasks (hn1 : 1 ≤ n) (i : Fin (2*n)) (Tcap : ℕ)
    (keep : ↥(triplesAt n i) → Bool) : BitComp (Fin Tcap → ↥(triplesAt n i) → Bool) :=
  let F := triplesAt n i
  let k := fun e => if h : e ∈ F then keep ⟨e,h⟩ else false
  (dyadicScheduleBit F (GreedyScan.select (W := halvingWidth n Tcap) hn1 F k) Tcap).map
    fun out s e => out s e.val

theorem halvingMasks_spec (hn1 : 1 ≤ n) (i : Fin (2*n)) (Tcap : ℕ)
    (keep : ↥(triplesAt n i) → Bool) (Strip : Finset (Edge n))
    (_hStrip : Strip ⊆ triplesAt n i) (hkeep : ∀ e, keep e = true ↔ e.val ∈ Strip)
    (s : Fin Tcap) (e : ↥(triplesAt n i)) :
    (halvingMasks hn1 i Tcap keep).val s e = true ↔
      e.val ∈ halvingGroup (pickHeavyExplicit hn1 (triplesAt n i) Strip) s.val := by
  let F := triplesAt n i
  let k := fun e => if h : e ∈ F then keep ⟨e,h⟩ else false
  have hc : F.card ≤ (2*n)^3 := card_triplesAt_le n i
  have hk : ∀ a ∈ F, k a = true ↔ a ∈ Strip := by
    intro a ha
    simp only [k, dite_eq_left ha]
    exact hkeep ⟨a,ha⟩
  exact dyadicScheduleBit_spec F (GreedyScan.select (W := halvingWidth n Tcap) hn1 F k)
    (pickHeavyExplicit hn1 F Strip) Tcap (by unfold halvingWidth; omega)
    (select_spec hn1 F Strip k hk Tcap (by unfold halvingWidth; omega)) s e.val e.property

theorem halvingMasks_steps (hn1 : 1 ≤ n) (i : Fin (2*n)) (Tcap : ℕ)
    (keep : ↥(triplesAt n i) → Bool) :
    (halvingMasks hn1 i Tcap keep).steps ≤ halvingCost n Tcap := by
  let F := triplesAt n i
  let k := fun e => if h : e ∈ F then keep ⟨e,h⟩ else false
  have hc : F.card ≤ (2*n)^3 := card_triplesAt_le n i
  have hs := dyadicScheduleBit_steps_le F (GreedyScan.select (W := halvingWidth n Tcap) hn1 F k)
    Tcap _ (select_steps hn1 F k)
  rw [halvingMasks, BitComp.map_steps]
  refine hs.trans ?_
  unfold halvingCost scanCost
  gcongr

end WUP.FermionicPool
