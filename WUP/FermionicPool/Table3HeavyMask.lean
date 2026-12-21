import WUP.FermionicPool.UpperFullList
import WUP.PauliTomography.UniformNatCompiler

/-! Recovery tests for a dynamic survivor mask, compiled to deterministic SRAM. -/
noncomputable section
namespace WUP.FermionicPool
open WUP.Foundations WUP.PauliTomography
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

def recoveryVertices {n : ℕ} (S : Finset (Finset (Fin (2*n)))) (m : ℕ) :=
  Finset.univ.filter fun v : Fin (2*n) => 3*m^2 < (S.filter (fun e => v ∈ e)).card

namespace RecoveryRAM
variable {α : Type} [DecidableEq α] {n : ℕ}

def count (f : α → NatExpr) : List α → NatExpr
  | [] => .const 0
  | x::xs => .add (f x) (count f xs)

lemma count_spec (f : α → NatExpr) (mem : ℕ → ℕ) (P : α → Prop) [DecidablePred P]
    (L : List α) (hn : L.Nodup) (s M : ℕ)
    (h : ∀ x ∈ L, (f x).eval mem = (if P x then 1 else 0) ∧
      (f x).size ≤ s ∧ (f x).span ≤ M ∧ (f x).peak mem ≤ M) (hl : L.length ≤ M) :
    (count f L).eval mem = (L.toFinset.filter P).card ∧
    (count f L).size ≤ L.length * (s+1) + 1 ∧ (count f L).span ≤ M ∧
    (count f L).peak mem ≤ M := by
  induction L with
  | nil => simp [count,NatExpr.eval,NatExpr.size,NatExpr.span,NatExpr.peak]
  | cons x L ih =>
    obtain ⟨hx,hn⟩ := List.nodup_cons.mp hn
    obtain ⟨he,hs,hsp,hp⟩ := h x (by simp)
    simp only [List.length_cons, Nat.succ_mul] at hl ⊢
    obtain ⟨he',hs',hsp',hp'⟩ := ih hn (fun y hy => h y (by simp [hy])) (by omega)
    have hb := (Finset.card_le_card (Finset.filter_subset P L.toFinset)).trans (List.toFinset_card_le L)
    have hv : (f x).eval mem + (count f L).eval mem =
        ((x::L).toFinset.filter P).card := by
      rw [he,he',List.toFinset_cons,Finset.filter_insert]
      split
      · rw [Finset.card_insert_of_notMem (by simp [hx])]
        omega
      · omega
    simp only [count,NatExpr.eval,NatExpr.size,NatExpr.span,NatExpr.peak]
    exact ⟨hv, by omega, by omega, by split_ifs at he <;> omega⟩

lemma count_set (f : α → NatExpr) (mem : ℕ → ℕ) (P : α → Prop) [DecidablePred P]
    (T : Finset α) (s M : ℕ)
    (h : ∀ x ∈ T, (f x).eval mem = (if P x then 1 else 0) ∧
      (f x).size ≤ s ∧ (f x).span ≤ M ∧ (f x).peak mem ≤ M) (hl : T.card ≤ M) :
    (count f T.toList).eval mem = (T.filter P).card ∧
    (count f T.toList).size ≤ T.card * (s+1) + 1 ∧ (count f T.toList).span ≤ M ∧
    (count f T.toList).peak mem ≤ M := by
  simpa using count_spec f mem P T.toList T.nodup_toList s M (by simpa using h) (by simpa)

def addr (T : Finset α) (x : α) : ℕ :=
  if hx : x ∈ T then (Fintype.equivFin ↥T ⟨x,hx⟩).val else T.card

def mask (T S : Finset α) (j : ℕ) :=
  if hj : j < Fintype.card ↥T then
    if ((Fintype.equivFin ↥T).symm ⟨j,hj⟩).val ∈ S then 1 else 0
  else 0

lemma mask_addr (T S : Finset α) (x : α) (hx : x ∈ T) :
    mask T S (addr T x) = (if x ∈ S then 1 else 0) ∧ addr T x < T.card := by
  have h := (Fintype.equivFin ↥T ⟨x,hx⟩).isLt
  unfold addr mask
  rw [dite_eq_left hx, dite_eq_left h]
  simp [show (Fintype.equivFin ↥T ⟨x,hx⟩).val < T.card by simpa using h]

def cells (n : ℕ) := (2*n)^3 + 2*n + 1

lemma cells_triples (i : Fin (2*n)) : (triplesAt n i).card < cells n := by
  unfold cells
  have h := card_triplesAt_le n i
  omega

def degree (i v : Fin (2*n)) :=
  count (fun e => .load (addr (triplesAt n i) e))
    ((triplesAt n i).filter (fun e => v ∈ e)).toList

lemma degree_spec (i v : Fin (2*n)) (S : Finset (Finset (Fin (2*n))))
    (hS : S ⊆ triplesAt n i) :
    let b := mask (triplesAt n i) S
    (degree i v).eval b = (S.filter (fun e => v ∈ e)).card ∧
    (degree i v).size ≤ cells n * 2 + 1 ∧ (degree i v).span ≤ cells n ∧
    (degree i v).peak b ≤ cells n := by
  let T := (triplesAt n i).filter (fun e => v ∈ e)
  have hT : T.card ≤ cells n :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans (cells_triples i).le
  have he : T.filter (fun e => e ∈ S) = S.filter (fun e => v ∈ e) := by
    ext e
    simp only [T,Finset.mem_filter]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hS h.1,h.2⟩,h.1⟩⟩
  have h := count_set (fun e => .load (addr (triplesAt n i) e))
    (mask (triplesAt n i) S) (fun e => e ∈ S) T 1 (cells n) (by
      intro e h
      obtain ⟨ha,hl⟩ := mask_addr (triplesAt n i) S e (Finset.mem_filter.mp h).1
      have hlt := hl.trans (cells_triples i)
      have hp : 0 < cells n := by unfold cells; omega
      exact ⟨ha,le_rfl,hlt,ha.le.trans (by split <;> omega)⟩) hT
  rw [he] at h
  exact ⟨h.1, h.2.1.trans (Nat.add_le_add_right (Nat.mul_le_mul_right 2 hT) 1),h.2.2⟩

def heavy (i : Fin (2*n)) (m : ℕ) (v : Fin (2*n)) : NatExpr :=
  .le (.const (min (3*m^2 + 1) (cells n))) (degree i v)

lemma heavy_spec (i : Fin (2*n)) (m : ℕ) (S : Finset (Finset (Fin (2*n))))
    (hS : S ⊆ triplesAt n i) (v : Fin (2*n)) :
    let b := mask (triplesAt n i) S
    (heavy i m v).eval b = (if v ∈ recoveryVertices S m then 1 else 0) ∧
    (heavy i m v).size ≤ cells n * 2 + 3 ∧ (heavy i m v).span ≤ cells n ∧
    (heavy i m v).peak b ≤ cells n := by
  obtain ⟨he,hs,hsp,hp⟩ := degree_spec i v S hS
  have ht := (Finset.card_le_card ((Finset.filter_subset (fun e => v ∈ e) S).trans hS)).trans_lt
    (cells_triples i)
  simp only [heavy,NatExpr.eval,NatExpr.size,NatExpr.span,NatExpr.peak,he,
    recoveryVertices,Finset.mem_filter,Finset.mem_univ,true_and]
  split_ifs <;> omega

def guardExpr (i : Fin (2*n)) (m : ℕ) : NatExpr :=
  .le (count (heavy i m) Finset.univ.toList) (.const (min (3*m) (cells n)))

lemma guard_spec (i : Fin (2*n)) (m : ℕ) (S : Finset (Finset (Fin (2*n))))
    (hS : S ⊆ triplesAt n i) :
    let b := mask (triplesAt n i) S
    (guardExpr i m).eval b = (if (recoveryVertices S m).card ≤ 3*m then 1 else 0) ∧
    (guardExpr i m).size ≤ 2*n*(cells n * 2 + 4)+3 ∧ (guardExpr i m).span ≤ cells n ∧
    (guardExpr i m).peak b ≤ cells n := by
  have hv : 2*n ≤ cells n := by unfold cells; omega
  obtain ⟨he,hs,hsp,hp⟩ := count_set (heavy i m) (mask (triplesAt n i) S)
    (fun v => v ∈ recoveryVertices S m) Finset.univ (cells n * 2 + 3) (cells n)
    (fun v _ => heavy_spec i m S hS v) (by simpa)
  have ht := Finset.card_le_univ (recoveryVertices S m)
  simp only [Finset.card_univ,Fintype.card_fin,Finset.filter_mem_eq_inter,Finset.univ_inter] at he hs ht
  rw [Nat.add_assoc (cells n*2) 3 1] at hs
  norm_num only [show 3+1=(4:ℕ) by rfl] at hs
  have hp' : 0 < cells n := by unfold cells; omega
  simp only [guardExpr,NatExpr.eval,NatExpr.size,NatExpr.span,NatExpr.peak,he]
  split_ifs <;> omega

def start (i : Fin (2*n)) (S : Finset (Finset (Fin (2*n)))) (R : ℕ) :
    SRamState (R+1) (cells n) (cells n) :=
  ⟨fun _ => sramZero _,fun j => sramWrap _ (mask (triplesAt n i) S j.val),0⟩

lemma start_read (i : Fin (2*n)) (S : Finset (Finset (Fin (2*n)))) (R : ℕ)
    (k : ℕ) (hk : k < cells n) :
    ((start i S R).readMemNat k).val = mask (triplesAt n i) S k := by
  have hp : 0 < cells n := by omega
  simp only [SRamState.readMemNat,hp,↓reduceDIte,start,Nat.mod_eq_of_lt hk]
  apply sramWrap_val_of_lt
  apply lt_of_le_of_lt _ (show cells n < 2^cells n from Nat.lt_two_pow_self)
  unfold mask
  split_ifs <;> omega

lemma work_le (n : ℕ) :
    (2*n*(cells n * 2 + 4)+4) * NatExpr.unitCost (cells n) (cells n) ≤
      10000*(2*n+2)^16 := by
  have hs : Nat.clog 2 (cells n) ≤ cells n :=
    (Nat.clog_le_iff_le_pow one_lt_two).mpr Nat.lt_two_pow_self.le
  have hc : 1 ≤ cells n := by unfold cells; omega
  have hu : NatExpr.unitCost (cells n) (cells n) ≤
      4*(4*cells n) + (cells n+cells n) + cells n + 16*(cells n)^2 := by
    simp only [NatExpr.unitCost,sramAluCost,sramMemOpCost,sramWordWidth,sramAddrWidth,
      sramMulCost,max_eq_right hc]
    omega
  refine (Nat.mul_le_mul_left _ hu).trans ?_
  unfold cells
  ring_nf
  omega

theorem heavyController (i : Fin (2*n)) (m : ℕ) :
    ∃ (R : ℕ) (p : SRamProg (R+1) (cells n) (cells n)),
      sramMaxCoins p = 0 ∧ sramWorstBitOps p ≤ 10000*(2*n+2)^16 ∧
      ∀ S, S ⊆ triplesAt n i → ∀ cs,
        ((sramFinalState p cs (start i S R)).readMemNat 0).val = 1 ↔
          (recoveryVertices S m).card ≤ 3*m := by
  let R := 2*n*(cells n*2+4)+3
  let p := (guardExpr i m).store R (cells n) (cells n) 0
  obtain ⟨hc,hb⟩ := (guardExpr i m).store_cost R (cells n) (cells n) 0
  have hs := (guard_spec i m ∅ (Finset.empty_subset _)).2.1
  refine ⟨R,p,hc,hb.trans ((Nat.mul_le_mul_right _ (Nat.add_le_add_right hs 1)).trans
    (work_le n)), ?_⟩
  intro S hS cs
  obtain ⟨he,hs,hsp,hp⟩ := guard_spec i m S hS
  have hpos : 0 < cells n := by unfold cells; omega
  have hpow : cells n < 2^cells n := Nat.lt_two_pow_self
  have h := (guardExpr i m).store_spec _ cs _ (start_read i S R) 0 hs hsp hpos
    (hp.trans_lt hpow) hpow 0 hpos
  unfold p
  rw [h,he]
  simp

end RecoveryRAM
end WUP.FermionicPool
