import WUP.PauliTomography.UniformPath
import WUP.PauliTomography.UniformNatProgramCompiler

/-! Produce the full coefficient array of a feedback pulse by a single
deterministic word-RAM program. The output region starts immediately after
the read-only input. A signed numerator occupies two unsigned words. -/

namespace WUP.PauliTomography
open WUP.InfoGain WUP.FeedbackInfo WUP.Foundations

namespace RatArray

variable {M m b K : ℕ}

private theorem eval_readonly (e : NatExpr) {s t : ℕ → ℕ}
    (h : ∀ i < e.span, s i = t i) : e.eval s = e.eval t := by
  induction e with
  | const n => rfl
  | load i => exact h i (Nat.lt_succ_self _)
  | add x y ih ik | sub x y ih ik | mul x y ih ik | div x y ih ik
  | le x y ih ik | eq x y ih ik =>
    rw [NatExpr.eval, NatExpr.eval, ih (fun i hi => h i (hi.trans_le (le_max_left _ _))),
      ik (fun i hi => h i (hi.trans_le (le_max_right _ _)))]
  | sqrt x ih => rw [NatExpr.eval, NatExpr.eval, ih h]
  | mux c x y ic ix iy =>
    simp only [NatExpr.span] at h
    rw [NatExpr.eval, NatExpr.eval, ic (fun i hi => h i (by omega)),
      ix (fun i hi => h i (by omega)), iy (fun i hi => h i (by omega))]

def col (x : RatExpr) (i : Fin 3) : NatExpr :=
  if i = 0 then x.num.pos else if i = 1 then x.num.neg else x.den

def addr (M : ℕ) (ij : Fin m × Fin 3) := M + 3*ij.1.val + ij.2.val

def rows (m : ℕ) : List (Fin m × Fin 3) :=
  (List.finRange (m*3)).map finProdFinEquiv.symm

def program (M : ℕ) (e : Fin m → RatExpr) :=
  NatProgram.writes (rows m) (addr M) (fun ij => col (e ij.1) ij.2)

def regs (m K : ℕ) := m*3*(K+1)
def cells (M m : ℕ) := M + 3*m
def width (M m b K : ℕ) := 1 + cells M m + b*K

def machine (M b K : ℕ) (e : Fin m → RatExpr) :=
  NatProgram.compile (regs m K) (cells M m) (width M m b K) (program M e)

def Stored (M : ℕ) (out : ℕ → ℕ) (q : Fin m → RatPair) : Prop := ∀ i,
  (out (addr M (i,0)) : ℤ) - (out (addr M (i,1)) : ℤ) = (q i).num ∧
    out (addr M (i,2)) = (q i).den


theorem machine_spec {mem : ℕ → ℕ} {e : Fin m → RatExpr} {q : Fin m → RatPair}
    (he : ∀ i, RatExpr.Valid mem M b K (e i) (q i))
    (hb : 0 < b) (hm : ∀ i < M, mem i < 2^b)
    (cs : ℕ → Bool) (s : SRamState (regs m K + 1) (cells M m) (width M m b K))
    (hs : ∀ i < cells M m, (s.readMemNat i).val = mem i) :
    let A := machine M b K e
    let out := fun i => ((sramFinalState A cs s).readMemNat i).val
    Stored M out q ∧ (∀ i < M, out i = mem i) ∧
      sramMaxCoins A = 0 ∧ NatExpr.syntaxNodes A ≤ 7*regs m K + 1 ∧
      sramBitOps A cs s ≤ regs m K * (40 * (cells M m + width M m b K + 2)^2) := by
  intro A out
  let N := cells M m
  let W := width M m b K
  let p := program M e
  let f := fun ij : Fin m × Fin 3 => col (e ij.1) ij.2
  have hsize (ij : Fin m × Fin 3) : (f ij).size+1 ≤ K+1 := by
    have h := (he ij.1).size
    unfold RatExpr.size IntExpr.size at h
    dsimp only [f, col]
    split_ifs <;> omega
  have hc : NatProgram.cost p ≤ regs m K := by
    refine (NatProgram.writes_cost (rows m) (addr M) f hsize).trans ?_
    simp [rows, regs]
  have hn : (rows m).Nodup := (List.nodup_finRange _).map finProdFinEquiv.symm.injective
  have hmem (ij : Fin m × Fin 3) : ij ∈ rows m := by
    exact List.mem_map.mpr ⟨finProdFinEquiv ij, by simp, Equiv.symm_apply_apply _ _⟩
  have ha : Function.Injective (addr (m := m) M) := by
    rintro ⟨i,j⟩ ⟨i',j'⟩ heq
    dsimp [addr] at heq
    exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
  have hr (ij : Fin m × Fin 3) : M ≤ addr M ij ∧ addr M ij < N := by
    unfold addr N cells
    omega
  have hf (ij : Fin m × Fin 3) (t : ℕ → ℕ) (ht : ∀ i < M, t i = mem i) :
      (f ij).eval t = (f ij).eval mem ∧ (f ij).peak t ≤ 2^(b*K) ∧ (f ij).span ≤ N := by
    have hsp := (he ij.1).span
    have hli := (he ij.1).lit
    unfold RatExpr.span IntExpr.span at hsp
    unfold RatExpr.literal IntExpr.literal at hli
    have hsub : (f ij).span ≤ M ∧ (f ij).literal < 2^b := by
      dsimp only [f, col]
      split_ifs <;> omega
    have hpk := (f ij).peak_lt (mem := t) hb hsub.2 (fun i hi => by
      have hi' := hi.trans_le hsub.1
      rw [ht i hi']
      exact hm i hi')
    have hi := hsize ij
    exact ⟨eval_readonly _ (fun i h => ht _ (h.trans_le hsub.1)),
      hpk.le.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))),
      hsub.1.trans (Nat.le_add_right _ _)⟩
  obtain ⟨hfits,hbefore,hval⟩ := NatProgram.writes_spec (rows m) (addr M) f
    (fun ij => (f ij).eval mem) hn ha hr hf
  have hN : N < 2^W := lt_of_le_of_lt (by unfold N W width; omega : N ≤ W) Nat.lt_two_pow_self
  have hW : 2^(b*K) < 2^W := Nat.pow_lt_pow_right (by decide) (by unfold W width; omega)
  have hrun : ∀ i < N, out i = NatProgram.run p mem i :=
    NatProgram.compile_spec p mem cs s hs hfits hc hN hW
  have hcol (ij : Fin m × Fin 3) : out (addr M ij) = (f ij).eval mem :=
    (hrun _ (hr ij).2).trans (hval ij (hmem ij))
  refine ⟨?_, ?_, (NatProgram.compile_cost p _ _ _).1,
    (NatProgram.compile_nodes p _ _ _).trans (by omega), ?_⟩
  · intro i
    rw [hcol, hcol, hcol]
    exact (he i).rep
  · intro i hi
    exact (hrun i (by unfold N cells; omega)).trans (hbefore i (fun ij _ => ne_of_gt (hi.trans_le (hr ij).1)))
  · have haddr : sramAddrWidth N ≤ N+1 := by
      have : Nat.clog 2 N ≤ N := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
      unfold sramAddrWidth
      omega
    exact (NatProgram.compile_bitOps p (regs m K) N W cs s).trans
      (Nat.mul_le_mul hc (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (by change sramAddrWidth N + W + 1 ≤ N + W + 2; omega) _)))

end RatArray


namespace UniformPath
open RatArray

variable {m n G M V H U J E uExp : ℕ} {α : ℝ} {db : DetPairSavedBundle n m G}
  {p z : Fin m → RatPair} {A : Fin m → Layout} {mem : ℕ → ℕ}
  {j : Fin (2*rotStep (pauliR α) 1+1)}
  {pref : DepPrefix (pairTransitionStepV α ((2:ℝ)^(-(uExp : ℤ))) db.toIdeal) j.val}

theorem PairRecord.exec_all (h : PairRecord mem A J E M V H U α uExp db p z j pref)
    (cs : ℕ → Bool) :
    let r := pauliR α
    let K := empiricalSize (predSize r 2 n V H 1)
    let b := bits r V H 1 U
    let N := cells M (6*m)
    let R := regs (6*m) K
    let W := width M (6*m) b K
    let e := pairEmpirical n J E A r (pairB α) db.tExp uExp (pairIndex j)
    let code := machine M b K e
    ∀ s : SRamState (R+1) N W, (∀ i < N, (s.readMemNat i).val = mem i) →
      (∀ i < M, mem i < 2^b) →
      let out := fun i => ((sramFinalState code cs s).readMemNat i).val
      Stored M out (detPairTrainCoeff uExp (detPairPred (pairExt α uExp db p z j pref) j)) ∧
      (∀ i < M, out i = mem i) ∧ sramMaxCoins code = 0 ∧
      NatExpr.syntaxNodes code ≤ 7*R + 1 ∧ sramBitOps code cs s ≤ R * (40*(N+W+2)^2) := by
  intro r K b N R W e code s hs hm
  exact machine_spec h.empirical (by unfold bits; omega) hm cs s hs


section Main
variable {L aExp : ℕ} {main : DetSavedGroupBundle n m G}
    {index : Fin (1*(256*pauliR ((2:ℝ)^(-(aExp:ℤ))))+1)}
    {pre : DepPrefix (oneTransitionStepV ((2:ℝ)^(-(aExp:ℤ))) ((2:ℝ)^(-(uExp:ℤ))) main.toIdeal) index.val}

theorem MainRecord.exec_all (h : ∀ i, MainRecord mem (A i) J E M V H L U aExp uExp main p z i index pre)
    (cs : ℕ → Bool) :
    let α := (2:ℝ)^(-(aExp:ℤ))
    let r := pauliR α
    let K := 4*predSize r 1 n V H L+103
    let b := bits r V H L U
    let N := cells M m
    let R := regs m K
    let W := width M m b K
    let e := fun i => mainField n J E (A i) r (pauliB α) main.tExp uExp
      (main.circ (main.grp i)).slotExp (pauliSlotCountExp m main.k uExp) index
    let code := machine M b K e
    ∀ s : SRamState (R+1) N W, (∀ i < N, (s.readMemNat i).val = mem i) →
      (∀ i < M, mem i < 2^b) →
      let out := fun i => ((sramFinalState code cs s).readMemNat i).val
      Stored M out (fun i => mainRawField aExp uExp main p z i index pre) ∧
      (∀ i < M, out i = mem i) ∧ sramMaxCoins code = 0 ∧
      NatExpr.syntaxNodes code ≤ 7*R + 1 ∧ sramBitOps code cs s ≤ R * (40*(N+W+2)^2) := by
  intro α r K b N R W e code s hs hm
  exact machine_spec (fun i => (h i).field) (by unfold bits; omega) hm cs s hs

end Main

end UniformPath
end WUP.PauliTomography
