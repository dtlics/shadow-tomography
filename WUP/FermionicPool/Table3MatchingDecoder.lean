import WUP.FermionicPool.Table3MatchingCompact

namespace WUP.FermionicPool
open WUP.Foundations
noncomputable section
set_option maxHeartbeats 1400000

def matchingPost (n _D N : ℕ) :=
  ((2*n)^2+(2*n)^4) * (N*(512*(2*n+1)^8) + (7*N + N*(8*N)))

namespace MatchPack
variable {n N : ℕ}

lemma wordBound (n : ℕ) : Fintype.card (PreloadWord n) ≤ (2*n)^2 + (2*n)^4 := by
  let U : Finset (Finset (Fin (2*n))) :=
    Finset.powersetCard 2 Finset.univ ∪ Finset.powersetCard 4 Finset.univ
  have hin (T : PreloadWord n) : T.val ∈ U := by
    simpa [U, Finset.mem_powersetCard] using T.property
  have hc := Fintype.card_le_of_injective (fun T : PreloadWord n => (⟨T.val,hin T⟩ : ↥U))
      (fun _ _ h => Subtype.ext (congrArg (fun z : ↥U => z.val) h))
  rw [Fintype.card_coe] at hc
  apply hc.trans
  apply (Finset.card_union_le _ _).trans
  rw [Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  exact Nat.add_le_add (Nat.choose_le_pow _ _) (Nat.choose_le_pow _ _)

private lemma coveredReadout_sign {n : ℕ} (π : Equiv.Perm (Fin (2 * n)))
    (T : Finset (Fin (2 * n))) (y : Fin n → Bool) (h : permCovers π T) :
    matchingReadout π T y = 1 ∨ matchingReadout π T y = -1 := by
  unfold matchingReadout
  split_ifs with h2 h4
  · dsimp only
    cases y (Classical.choose h2) <;> norm_num
  · dsimp only
    have hspec := Classical.choose_spec (Classical.choose_spec h4)
    have hs := (Classical.choose_spec (permPair_mul_sign π (ne_of_lt hspec.1))).1
    rcases hs with hs1 | hs1 <;> rw [hs1] <;>
      cases y (Classical.choose h4) <;> cases y (Classical.choose (Classical.choose_spec h4)) <;>
      norm_num
  · exact False.elim (h.elim h2 h4)

abbrev MatchOutcomes {n : ℕ} (H : FermionicObjective n) (N : ℕ) :=
  Fin N → Fin (Fintype.card ((Equiv.Perm (Fin (2 * n)) × (H.ι × Bool)) × (Fin n → Bool)))

abbrev Route (n : ℕ) := Equiv.Perm (Fin (2*n)) → Finset (Fin (2*n)) → Bool →
    BitWord n → BitComp (Bool × Bool)

def run (R : Route n) (H : FermionicObjective n) (outcomes : MatchOutcomes H N)
    (T : PreloadWord n) : BitComp (EmpiricalScore (2*N)) :=
  let e := (Fintype.equivFin ((Equiv.Perm (Fin (2 * n)) × (H.ι × Bool)) × (Fin n → Bool))).symm
  (BitComp.mapFin N fun i =>
    let a := e (outcomes i)
    R a.1.1 T.val a.1.2.2 a.2).bind fun b => compact (fun i => (b i).1) (fun i => (b i).2)

def decode (R : Route n) (H : FermionicObjective n) (outcomes : MatchOutcomes H N) :
    BitComp (Rows12Scores (2*N) n) :=
  let e := Fintype.equivFin (PreloadWord n)
  (BitComp.mapFin _ fun i => run R H outcomes (e.symm i)).map fun a T j =>
    if j = 0 then a (e T) else ⟨0, Nat.zero_le _, Fin.elim0⟩

lemma decode_steps (R : Route n) (hr : ∀ π T b y, (R π T b y).steps ≤ 512*(2*n+1)^8)
    (H : FermionicObjective n) (outcomes : MatchOutcomes H N) :
    (decode R H outcomes).steps ≤ matchingPost n (Fintype.card H.ι) N := by
  unfold decode
  rw [BitComp.map_steps]
  apply le_trans _ (Nat.mul_le_mul_right _ (wordBound n))
  apply BitComp.mapFin_steps_le
  intro i
  unfold run
  simp only [BitComp.bind_steps]
  exact Nat.add_le_add (BitComp.mapFin_steps_le _ _ _ (fun _ => hr _ _ _ _)) (compact_steps _ _)

lemma decode_eq (R : Route n) (hr : ∀ π T (b : Bool) y, (R π T b y).val =
    (decide (permCovers π T), decide ((if b then (1:ℝ) else -1) * matchingReadout π T y = 1)))
    (H : FermionicObjective n)
    (outcomes : MatchOutcomes H N) (T : PreloadWord n) :
    let eOut := (Fintype.equivFin ((Equiv.Perm (Fin (2 * n)) × (H.ι × Bool)) × (Fin n → Bool))).symm
    let hits := Finset.univ.filter (fun t : Fin N => permCovers (eOut (outcomes t)).1.1 T.val)
    scoreEstimate H true (decode R H outcomes).val T =
      if hits.card = 0 then 0
      else H.lambdaH * (hits.card : ℝ)⁻¹ *
        ∑ t ∈ hits, (if (eOut (outcomes t)).1.2.2 then (1 : ℝ) else -1) *
          matchingReadout (eOut (outcomes t)).1.1 T.val (eOut (outcomes t)).2 := by
  intro eOut hits
  let f : Fin N → ℝ := fun t =>
    (if (eOut (outcomes t)).1.2.2 then (1 : ℝ) else -1) *
      matchingReadout (eOut (outcomes t)).1.1 T.val (eOut (outcomes t)).2
  have hf : ∀ t ∈ hits, f t = 1 ∨ f t = -1 := by
    intro t ht
    have hs := coveredReadout_sign _ T.val (eOut (outcomes t)).2 (Finset.mem_filter.mp ht).2
    dsimp only [f]
    rcases hs with h | h <;> rw [h] <;> split <;> norm_num
  have he : scoreEstimate H true (decode R H outcomes).val T =
      H.lambdaH * (run R H outcomes T).val.mean := by
    unfold scoreEstimate
    rw [Finset.sum_eq_single (0 : Fin 4)]
    · simp [scoreWeight, decode, BitComp.mapFin_val]
    · intro j _ hj
      simp [scoreWeight, hj]
    · simp
  rw [he]
  simp only [run, BitComp.bind_val, compact_mean, BitComp.mapFin_val, hr, decide_eq_true_eq]
  have hsum : (∑ i ∈ hits, if f i = 1 then (1:ℝ) else -1) = ∑ i ∈ hits, f i := by
    apply Finset.sum_congr rfl
    intro i hi
    rcases hf i hi with h|h <;> rw [h] <;> norm_num
  change H.lambdaH * ((hits.card : ℝ)⁻¹ * ∑ i ∈ hits, if f i = 1 then (1:ℝ) else -1) =
    if hits.card = 0 then 0 else H.lambdaH * (hits.card : ℝ)⁻¹ * ∑ i ∈ hits, f i
  rw [hsum]
  split_ifs with h
  · simp [h]
  · ring

end MatchPack
end
end WUP.FermionicPool
