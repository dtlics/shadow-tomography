import WUP.FermionicPool.Table3PartitionController
import WUP.FermionicPool.Table3PartitionDecoder
import WUP.FermionicPool.Table3AdaptiveController

namespace WUP.FermionicPool
open WUP.Foundations LinkTable

def partitionWork (n Δ : ℕ) := 10000000 * (2*n+Δ+2)^20

namespace LinkTable

variable {n : ℕ}

def GroupData.Valid (D : GroupData n) (S : Finset (Edge n)) (c : ℕ) : Prop :=
  D.count = c ∧ (∀ g, D.group g ⊆ S) ∧
  (∀ g, IsVertexMatching (D.vertex g) (D.group g)) ∧ (∀ e ∈ S, ∃! g, e ∈ D.group g)

def GroupData.asPartition (D : GroupData n) {S : Finset (Edge n)} {c : ℕ}
    (h : D.Valid S c) : TriplePartition n S :=
  ⟨D.count,D.group,D.vertex,h.2.1,h.2.2.1,h.2.2.2⟩

theorem valid_data {S : Finset (Edge n)} {c : ℕ} (P : TriplePartition n S)
    (hp : P.numGroups = c) : (data P).Valid S c :=
  ⟨hp,P.group_sub,P.group_matching,P.covers⟩

end LinkTable


namespace Table3Schedule

variable {n B : ℕ} {A : Type} {H : FermionicObjective n}

theorem Executed.prependPartition {S : Finset (Edge n)} {c : ℕ} (P : TriplePartition n S)
    (hc : P.numGroups = c) {R L₀ W cost p N L post : ℕ}
    (prog : SRamProg R L₀ W) (hp : sramMaxCoins prog = 0)
    (init : SRamState R L₀ W) (read : SRamState R L₀ W → GroupData n)
    (hr : read (sramFinalState prog (fun _ => false) init) = data P)
    (hb : sramWorstBitOps prog ≤ cost)
    (V : TriplePartition n S → Table3Schedule H A B) (z : A)
    (hV : ∀ Q : TriplePartition n S, Q.numGroups = c → (V Q).Executed p N L post) :
    (V P).Executed p N L (cost + post) := by
  classical
  let K := fun D : GroupData n =>
    if h : D.Valid S c then V (D.asPartition h) else .halt z 0
  refine Executed.prependRAM (V P) prog hp init read K ?_ hb ?_
  · rw [hr]
    dsimp only [K]
    rw [dite_eq_left (valid_data P hc)]
    rfl
  · intro D
    dsimp only [K]
    split
    next h => exact hV _ h.1
    next => exact Executed.halt _ _


theorem Executed.prependPairPartition (i : Fin (2*n))
    (S : Finset (Finset (Fin (2*n)))) (h3 : ∀ e ∈ S, e.card = 3)
    (Δ : ℕ) (hcap : pairCapOk S Δ) {p N L post : ℕ} (hS : S ⊆ triplesAt n i)
    (V : TriplePartition n S → Table3Schedule H A B) (z : A)
    (hV : ∀ Q : TriplePartition n S, Q.numGroups = 4*n*Δ → (V Q).Executed p N L post) :
    (V (pairCapPartition S h3 Δ hcap).1).Executed p N L (partitionWork n Δ + post) := by
  obtain ⟨R,N₀,W,prog,init,read,hp,hb,hs⟩ := partitionController i Δ
  have hn : 0 < 2*n := Nat.zero_lt_of_lt i.isLt
  refine Executed.prependPartition _ (pairCapPartition S h3 Δ hcap).2 prog hp
    (init S Finset.univ) (fun st => readGroups S (fun _ => Δ) (read st)) ?_ hb V z hV
  exact readGroups_pair hn S h3 Δ hcap _
    (hs S Finset.univ (pairAssign hn) hS (pairAssign_spec hn S h3) (fun _ => false))

theorem Executed.prependMarkedPartition (i : Fin (2*n)) (M : Finset (Fin (2*n)))
    (S : Finset (Finset (Fin (2*n)))) (h3 : ∀ e ∈ S, e.card = 3)
    (hM : ∀ e ∈ S, (e ∩ M).Nonempty) {p N L post : ℕ} (hS : S ⊆ triplesAt n i)
    (V : TriplePartition n S → Table3Schedule H A B) (z : A)
    (hV : ∀ Q : TriplePartition n S, Q.numGroups = 4*n*M.card → (V Q).Executed p N L post) :
    (V (markedVertexPartition M S h3 hM).1).Executed p N L (partitionWork n (2*n) + post) := by
  obtain ⟨R,N₀,W,prog,init,read,hp,hb,hs⟩ := partitionController i (2*n)
  have hn : 0 < 2*n := Nat.zero_lt_of_lt i.isLt
  refine Executed.prependPartition _ (markedVertexPartition M S h3 hM).2 prog hp
    (init S M) (fun st => readGroups S (markDegrees M) (read st)) ?_ hb V z hV
  exact readGroups_marked hn M S h3 hM _
    (hs S M (markAssign hn M) hS (markAssign_spec hn M S hM) (fun _ => false))

end Table3Schedule

end WUP.FermionicPool
