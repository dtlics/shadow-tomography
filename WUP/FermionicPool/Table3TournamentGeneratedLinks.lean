import WUP.FermionicPool.Table3TournamentGeneratedPlan
import WUP.FermionicPool.Table3PartitionController
import WUP.FermionicPool.Table3PartitionDecoder

/-! Run the link-coloring controller on each supplied vertex mask.
The marked set is a singleton, so its minimum rule agrees with the
assignment on all active triples of the row. -/
namespace WUP.FermionicPool.Tournament
open WUP.Foundations LinkTable
variable {n : ℕ}

def linkWork (n : ℕ) := 2*n * ((2*n)^3 * (3*(2*n)) + 10000000*(2*n+(2*n+2)^4+2)^20)

private theorem rowMask (i : Fin (2*n)) (S : Finset (Edge n))
    (assign : Edge n → Fin (2*n)) (v : Fin (2*n)) (hs : S ⊆ triplesAt n i) :
    ∃ c : BitComp (Finset (Edge n)), c.val = S.filter (fun e => assign e = v) ∧
      c.steps ≤ (2*n)^3 * (3*(2*n)) := by
  let E : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let w (u : Fin (2*n)) := natToWord (2*n) u.val
  have hw (u : Fin (2*n)) : wordToNat (w u) = u.val :=
    wordToNat_natToWord_of_lt (lt_trans u.isLt Nat.lt_two_pow_self)
  have inj : Function.Injective w := by
    intro a b h
    exact Fin.ext ((hw a).symm.trans ((congrArg wordToNat h).trans (hw b)))
  let flags := BitComp.mapFin S.card
    (fun j => wordEq (2*n) (w (assign (E j).val)) (w v))
  refine ⟨flags.map (fun bits => S.filter (fun a =>
    if h : a ∈ S then bits (E.symm ⟨a,h⟩) else false)),?_,?_⟩
  · rw [BitComp.map_val]
    apply Finset.filter_congr
    intro a ha
    simp [ha,flags,BitComp.mapFin_val,wordEq_val,inj.eq_iff]
  · rw [BitComp.map_steps]
    exact (BitComp.mapFin_steps_le _ _ _ (fun _ => wordEq_steps_le _ _ _)).trans
      (Nat.mul_le_mul_right _ ((Finset.card_le_card hs).trans (card_triplesAt_le n i)))

theorem linkPlan (i : Fin (2*n)) (S : Finset (Edge n))
    (assign : Edge n → Fin (2*n)) (d : Fin (2*n) → ℕ)
    (hs : S ⊆ triplesAt n i) (ha : ∀ e ∈ S, assign e ∈ e)
    (hd : ∀ v, d v ≤ (2*n+2)^4) :
    ∃ P : Table3Controller n 1 (ColorWords n), Plan P (linkWork n) (encoded S assign d) := by
  have row (v : Fin (2*n)) : ∃ P : Table3Controller n 1 (Edge n → ℕ),
      Plan P ((2*n)^3 * (3*(2*n)) + 10000000*(2*n+(2*n+2)^4+2)^20) (encoded S assign d v) := by
    let A := S.filter (fun e => assign e = v)
    have hA : A ⊆ triplesAt n i := (Finset.filter_subset _ _).trans hs
    have hm (e : Edge n) (he : e ∈ A) :
        assign e ∈ e ∩ ({v} : Edge n) ∧ ∀ w ∈ e ∩ ({v} : Edge n), assign e ≤ w := by
      obtain ⟨he',hv⟩ := Finset.mem_filter.mp he
      refine ⟨Finset.mem_inter.mpr ⟨ha e he',Finset.mem_singleton.mpr hv⟩,?_⟩
      intro w hw
      exact le_of_eq (hv.trans (Finset.mem_singleton.mp (Finset.mem_inter.mp hw).2).symm)
    obtain ⟨R,N,W,p,init,read,hp,hc,hr⟩ := partitionController i (d v)
    let decode (s : SRamState R N W) (q : Edge n) := if q.card = 2 then read s v q else 0
    have he : decode (sramFinalState p (fun _ => false) (init A {v})) =
        encoded S assign d v := by
      funext q
      change (if q.card = 2 then _ else 0) =
        if q ∈ linkSet S assign v then color (linkSet S assign v) (d v) q + 1 else 0
      by_cases hq : q.card = 2
      · rw [ite_eq_left hq, hr A {v} assign hA hm _ v q hq]
        simp [linkSet,A,Finset.filter_filter]
      · have hne : q ∉ linkSet S assign v := by
          intro h
          obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp h
          obtain ⟨he,hv⟩ := Finset.mem_filter.mp he
          have hv' := ha e he
          rw [hv] at hv'
          apply hq
          rw [Finset.card_erase_of_mem hv', (triplesAt_mem_iff.mp (hs he)).1]
        rw [ite_eq_right hq, ite_eq_right hne]
    have h := (Plan.ram (n := n) p hp (init A {v})).wire decode
    rw [he] at h
    obtain ⟨c,hval,hsteps⟩ := rowMask i S assign v hs
    let K : Finset (Edge n) → Table3Controller n 1 (Edge n → ℕ) := fun U =>
      .bind (.ram p hp (init U {v})) (fun s => .bits (.pure (decode s)))
    have hk : Plan (K c.val) (sramWorstBitOps p) (encoded S assign d v) := by
      rw [hval]
      exact h
    have hj := (Plan.compute (n := n) c).bind (K := K) hk
    exact ⟨_, hj.mono (Nat.add_le_add hsteps (hc.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.add_le_add_right (Nat.add_le_add_left (hd v) _) _) _))))⟩
  choose P hP using row
  exact ⟨_, Plan.seq (Ps := P) (x := encoded S assign d) hP⟩

end WUP.FermionicPool.Tournament
