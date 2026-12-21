import WUP.FermionicPool.Table3PartitionDecoder
import WUP.FermionicPool.Table3FiniteGroups

namespace WUP.FermionicPool
namespace LinkTable
variable {n : ℕ} (S : Finset (Edge n))

def tourT := Nat.sqrt (S.card / n) + 1
def tourFreq := (S.biUnion (fun e => e.powersetCard 2)).filter
  (fun p => tourT S < (S.filter (fun e => p ⊆ e)).card)
def tourLow := S.filter (fun e => ((tourFreq S).filter (fun p => p ⊆ e)).card ≤ 1)
def tourHigh := S.filter (fun e => 2 ≤ ((tourFreq S).filter (fun p => p ⊆ e)).card)
def tourDeg (v : Fin (2*n)) := ((tourFreq S).filter (fun p => v ∈ p)).card
def tourEligLow (e : Edge n) := e.filter (fun v => ∀ p ∈ tourFreq S, p ⊆ e → v ∉ p)
def tourEligHigh (e : Edge n) := e.filter (fun v => ∀ u ∈ e.erase v, ({v,u} : Edge n) ∈ tourFreq S)
def tourAssignLow (hn : 0 < 2*n) (S : Finset (Edge n)) (e : Edge n) :=
  if h : (tourEligLow S e).Nonempty ∧ e.card = 3 then (tourEligLow S e).min' h.1 else ⟨0,hn⟩
def tourAssignHigh (hn : 0 < 2*n) (S : Finset (Edge n)) (e : Edge n) :=
  if h : (tourEligHigh S e).Nonempty ∧ e.card = 3 then (tourEligHigh S e).min' h.1 else ⟨0,hn⟩
end LinkTable

namespace Tournament
open LinkTable
variable {n : ℕ}

structure SplitData (n : ℕ) where
  left : Finset (Edge n)
  right : Finset (Edge n)
  a₁ : Edge n → Fin (2*n)
  a₂ : Edge n → Fin (2*n)
  d₁ : Fin (2*n) → ℕ
  d₂ : Fin (2*n) → ℕ

def splitData (hn : 1 ≤ n) (S : Finset (Edge n)) : SplitData n :=
  ⟨tourLow S, tourHigh S, tourAssignLow (by omega) S, tourAssignHigh (by omega) S,
    fun _ => tourT S, tourDeg S⟩

def appendData (P Q : GroupData n) : GroupData n :=
  ⟨P.count + Q.count,
   fun g => if h : g.val < P.count then P.group ⟨g.val,h⟩ else Q.group ⟨g.val-P.count,by omega⟩,
   fun g => if h : g.val < P.count then P.vertex ⟨g.val,h⟩ else Q.vertex ⟨g.val-P.count,by omega⟩⟩

def singletonData (hn : 1 ≤ n) (S : Finset (Edge n)) : GroupData n :=
  let E := @LinkTable.enumerate _ (LinkTable.edgeOrder n) S
  ⟨S.card, fun g => {(E g).val}, fun g =>
    if h : (E g).val.Nonempty then (E g).val.min' h else ⟨0,by omega⟩⟩

end Tournament
end WUP.FermionicPool

