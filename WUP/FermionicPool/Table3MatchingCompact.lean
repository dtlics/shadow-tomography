import WUP.FermionicPool.Table3MatchingEmpirical
import WUP.Foundations.BitCost

/-! Pack hit signs using two population counts. The order is immaterial to
the empirical mean. Positive hits occupy the prefix of the sign vector. -/
namespace WUP.FermionicPool.MatchPack
open WUP.Foundations
variable {N n : ℕ}

def count (b : BitWord N) : BitComp ℕ := (bitPopcount N b).map bitsToNat

lemma count_eq (b : BitWord N) :
    (count b).val = (Finset.univ.filter fun i => b i).card := by
  rw [count, BitComp.map_val, bitsToNat_bitPopcount]
  suffices (∑ i, (b i).toNat) = ∑ i, if b i then (1 : ℕ) else 0 by
    simpa only [Finset.sum_boole, Nat.cast_id] using this
  exact Finset.sum_congr rfl fun i _ => by cases b i <;> rfl

lemma count_le (b : BitWord N) : (count b).val ≤ N := by
  rw [count_eq]
  simpa using Finset.card_le_univ (Finset.univ.filter fun i => b i)

def compact (hit pos : BitWord N) : BitComp (EmpiricalScore (2*N)) :=
  let k := count hit
  let good := BitComp.mapFin N fun i => bAnd (hit i) (pos i)
  let out := good.bind fun b => (count b).bind fun p =>
    BitComp.mapFin N fun i => bitLt N (natToWord N i.val) (natToWord N p)
  let hk : k.val ≤ N := count_le _
  -- The count wire determines the length. All N possible output bits are computed.
  k.bind fun _ => out.map fun bits =>
    ⟨k.val, by omega, fun i => bits ⟨i.val,i.isLt.trans_le hk⟩⟩

lemma compact_steps (hit pos : BitWord N) :
    (compact hit pos).steps ≤ 7*N + N*(8*N) := by
  simp only [compact, BitComp.bind_steps, BitComp.map_steps]
  have h (b : BitWord N) : (count b).steps ≤ 3*N := bitPopcount_steps_le _ _
  have h1 : (BitComp.mapFin N fun i => bAnd (hit i) (pos i)).steps ≤ N*1 :=
    BitComp.mapFin_steps_le _ _ _ fun i => le_rfl
  have h2 (p : ℕ) : (BitComp.mapFin N fun i => bitLt N (natToWord N i.val)
      (natToWord N p)).steps ≤ N*(8*N) :=
    BitComp.mapFin_steps_le _ _ _ fun i => bitLt_steps_le _ _ _
  apply le_trans (Nat.add_le_add (h _) (Nat.add_le_add h1 (Nat.add_le_add (h _) (h2 _))))
  omega

private lemma sign_sum {α : Type} (s : Finset α) (b : α → Bool) :
    (∑ i ∈ s, if b i then (1 : ℝ) else -1) =
    2 * ((s.filter fun i => b i).card : ℝ) - s.card := by
  calc _ = ∑ i ∈ s, (2 * (if b i then (1 : ℝ) else 0) - 1) := by
          apply Finset.sum_congr rfl
          intro i _
          cases b i <;> norm_num
       _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]; simp

lemma compact_mean (hit pos : BitWord N) :
    let hits := Finset.univ.filter fun i => hit i
    (compact hit pos).val.mean = (hits.card : ℝ)⁻¹ *
      ∑ i ∈ hits, if pos i then (1 : ℝ) else -1 := by
  intro hits
  let k := (count hit).val
  let good := (BitComp.mapFin N fun i => bAnd (hit i) (pos i)).val
  let p := (count good).val
  have hk : k = hits.card := count_eq hit
  have hp : p = (hits.filter fun i => pos i).card := by
    rw [show p = _ from count_eq good]
    congr 1
    ext i
    simp [good, BitComp.mapFin_val, bAnd, hits]
  have hpk : p ≤ k := by rw [hp,hk]; exact Finset.card_filter_le _ _
  have hs (i : Fin k) : (compact hit pos).val.pos i = decide (i.val < p) := by
    let j : Fin N := ⟨i.val, i.isLt.trans_le (count_le hit)⟩
    change (BitComp.mapFin N fun a => bitLt N (natToWord N a.val) (natToWord N p)).val j = _
    rw [BitComp.mapFin_val, bitLt_val, wordToNat_natToWord_of_lt (j.isLt.trans Nat.lt_two_pow_self),
      wordToNat_natToWord_of_lt ((count_le good).trans_lt Nat.lt_two_pow_self)]
  have hc (s : Fin k → Bool) (hs : ∀ i, s i = decide (i.val < p)) :
      (Finset.univ.filter fun i => s i).card = p := by
    trans (Finset.range p).card
    · refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
      · simp [hs]
      · exact fun i _ j _ h => Fin.ext h
      · intro j hj
        have hjp := Finset.mem_range.mp hj
        exact ⟨⟨j,hjp.trans_le hpk⟩,by simp [hs,hjp],rfl⟩
    · exact Finset.card_range _
  rw [EmpiricalScore.mean, sign_sum, sign_sum]
  erw [hc _ hs]
  change (k : ℝ)⁻¹ * (2 * (p : ℝ) - (Finset.univ : Finset (Fin k)).card) = _
  rw [Finset.card_univ, Fintype.card_fin,hk,hp]

end WUP.FermionicPool.MatchPack
