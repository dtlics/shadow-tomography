import WUP.PauliTomography.UniformPairDefs
import WUP.PauliTomography.UniformScheduleProgram

/-! The pair protocol has a different pulse cap, product-formula count,
gate precision and coin precision. Each field below is a natural expression
on the same six public words, with no dependence on a measurement record. -/
namespace WUP.PauliTomography.UniformPair
open Schedule WUP.Foundations
set_option maxHeartbeats 2400000

namespace PairFields
open Schedule.Fields Schedule.Code

def pairCap : Code Public.pairCap := T.mul (((lit 18).mul N).mul (cube ν))
def pairC : Code Public.pairC := (lit 1).mx pairCap
def pairA : Code Public.pairA := ((lit 2).mul pairC).mul err
def pairMax : Code Public.pairMax := ((lit 4).mul s).mul invT
def pairVerif : Code Public.pairVerif := (((lit 64).mul m).mul s).mul invT
def pairD : Code Public.pairD :=
  let w := ((lit 4).add ((lit 16).mul (sq pairMax))).add ((lit 16).mul pairMax)
  ((m.mul w).add M).mx (pairVerif.add M)
def pairR : Code Public.pairR := (lit 1).mx ((sq pairD).mul pairA)
def pairSk : Code Public.pairSk :=
  (lit 1).mx ((((lit 2).mul (pairR.mul ((lit 6).mul m))).mul pairA).clog 2)
def pairCoin : Code Public.pairCoin := ((s.add (m.mul invT)).add pairVerif).add M
def pairBits : Code Public.pairBits :=
  (lit 1).mx (((((lit 2).mul pairC).mul (pairCoin.add (lit 1))).mul err).clog 2)

end PairFields

open Schedule.Fields PairFields in
def fields : Fin 24 → Σ f, Code f :=
  ![⟨_,a⟩, ⟨_,j⟩, ⟨_,J⟩, ⟨_,h⟩, ⟨_,ν⟩, ⟨_,k⟩, ⟨_,m⟩, ⟨_,l⟩,
    ⟨_,L⟩, ⟨_,t⟩, ⟨_,r⟩, ⟨_,s⟩, ⟨_,B⟩, ⟨_,N⟩, ⟨_,T⟩, ⟨_,pairCap⟩,
    ⟨_,pairR⟩, ⟨_,pairSk⟩, ⟨_,pairBits⟩, ⟨_,small⟩, ⟨_,reps⟩, ⟨_,K⟩,
    ⟨_,V _ J⟩, ⟨_,V _ ν⟩]

def output (p : Public) (i : Fin 24) := (fields i).1 p

namespace Selector
def fieldDegree : ℕ := 1 + Finset.univ.sup (fun i => (fields i).2.deg)
def degree := fieldDegree + fieldDegree + 2

def program (a : Layout) (out W : ℕ) : NatProgram :=
  NatProgram.writes (List.finRange 24) (fun i => out+i.val) (fun i => (fields i).2.expr a W)

private lemma field_le (i : Fin 24) : (fields i).2.deg ≤ fieldDegree :=
  (Finset.le_sup (f := fun j => (fields j).2.deg) (Finset.mem_univ i)).trans
    (Nat.le_add_left _ _)

private lemma size_total {W : ℕ} (hw : 65536 ≤ W) (d : ℕ) :
    24 * (W^d + 1) ≤ W^(d+d+2) := by
  have h1 : 1 ≤ W := by omega
  have hd := Nat.one_le_pow d W h1
  have hk := Nat.mul_le_mul_left (W^d) (show 48 ≤ W by omega)
  have hl := Nat.pow_le_pow_right h1 (show d+1 ≤ d+d+2 by omega)
  rw [pow_succ W d] at hl
  omega

theorem program_cost (a : Layout) (out W : ℕ) (hw : 65536 ≤ W) :
    (program a out W).cost ≤ W^degree := by
  let n := Finset.univ.sup a + 1
  have ha : ∀ i, a i < n := fun i => Nat.lt_succ_of_le (Finset.le_sup (f := a) (Finset.mem_univ i))
  have h1 : 1 ≤ W := by omega
  refine le_trans (NatProgram.writes_cost _ _ _ (K := W^fieldDegree+1) ?_) ?_
  · intro i
    exact Nat.succ_le_succ (((fields i).2.limit a hw ha).size.trans
      (Nat.pow_le_pow_right h1 (field_le i)))
  · rw [List.length_finRange]
    exact size_total hw _

theorem program_spec {p : Public} {W out N : ℕ} (a : Layout) (mem : ℕ → ℕ)
    (v : Valid p W) (ha : ∀ i, a i < out) (hm : ∀ i, mem (a i) = p.read i)
    (hmem : ∀ i < out, mem i ≤ W) (hN : out + 24 ≤ N) :
    let pr := program a out W
    NatProgram.Fits N (2^(W^degree)) pr mem ∧ (∀ j < out, pr.run mem j = mem j) ∧
      ∀ i : Fin 24, pr.run mem (out+i.val) = output p i := by
  have hw := v.big
  have h1 : 1 ≤ W := by omega
  have h : ∀ i : Fin 24, ∀ t : ℕ → ℕ, (∀ j < out, t j = mem j) →
      ((fields i).2.expr a W).eval t = output p i ∧
      ((fields i).2.expr a W).peak t ≤ 2^(W^degree) ∧
      ((fields i).2.expr a W).span ≤ N := by
    intro i t ht
    let x := (fields i).2
    have hl := x.limit a hw ha
    refine ⟨x.ok a t v (fun j => (ht _ (ha j)).trans (hm j)), ?_, hl.span.trans (by omega)⟩
    have hwi : W ≤ W^x.deg := by simpa using Nat.pow_le_pow_right h1 x.pos
    have hpk := NatExpr.peak_lt (mem := t) _ (show 0 < W^x.deg by omega) hl.lit
      (fun j hj => by
        have hjo := hj.trans_le hl.span
        rw [ht _ hjo]
        exact ((hmem j hjo).trans hwi).trans_lt Nat.lt_two_pow_self)
    have hd : x.deg+x.deg ≤ degree :=
      (Nat.add_le_add (field_le i) (field_le i)).trans (Nat.le_add_right _ _)
    refine hpk.le.trans (Nat.pow_le_pow_right (by decide) ?_)
    exact (Nat.mul_le_mul_left _ hl.size).trans (by rw [← pow_add]; exact Nat.pow_le_pow_right h1 hd)
  have specs := NatProgram.writes_spec (List.finRange 24) (fun i => out+i.val)
    (fun i => (fields i).2.expr a W) (output p) (List.nodup_finRange 24)
    (fun _ _ h => Fin.ext (Nat.add_left_cancel h)) (fun i => by constructor <;> omega) h
  exact ⟨specs.1, fun j hj => specs.2.1 j (fun i _ => by omega),
    fun i => specs.2.2 i (List.mem_finRange i)⟩

end Selector
end WUP.PauliTomography.UniformPair
