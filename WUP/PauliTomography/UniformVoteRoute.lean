import WUP.PauliTomography.UniformRetryBranch
import WUP.PauliTomography.UniformNatCompiler

/-! # Retry vote routing with canonical inactive outputs

Both the initial scatter and the left-biased retry merge are implemented with
two optional-vote columns. A false vote is distinct from a missing vote.
-/
namespace WUP.PauliTomography.UniformRetry
open WUP.Foundations

variable {M N : ℕ}

def voteCode (present : Bool) (v : Option Bool) : ℕ :=
  if present then v.isSome.toNat else (v.getD false).toNat

lemma voteCode_le (p : Bool) (v : Option Bool) : voteCode p v ≤ 1 := by
  cases p <;> cases v with
  | none => decide
  | some b => cases b <;> decide

def voteRoute (active result sign : Fin M → ℕ) (i : Fin M) (p : Bool) : NatExpr :=
  if p then pass active result i
  else .mux (pass active result i) (pass active sign i) (.const 0)

def routed {S : Finset (Fin M)} (out signs : Fin S.card → Bool) (i : Fin M) : Option Bool :=
  if hi : i ∈ passed (S:=S) out then
    some (signs (S.pauliActiveOrder ⟨i,(Finset.mem_filter.mp hi).1⟩)) else none

theorem voteRoute_spec {a b c : Fin M → ℕ} {mem : ℕ → ℕ} {S : Finset (Fin M)}
    {out signs : Fin S.card → Bool} (ha : Mask mem a S)
    (hb : Compact mem b out) (hc : Compact mem c signs) (i : Fin M) (p : Bool) :
    (voteRoute a b c i p).eval mem = voteCode p (routed (S:=S) out signs i) := by
  have h₁ := (pass_spec ha hb i).1
  have h₂ := (pass_spec ha hc i).1
  by_cases hi : i ∈ S
  · cases p <;> cases ho : out (S.pauliActiveOrder ⟨i,hi⟩) <;>
      cases hs : signs (S.pauliActiveOrder ⟨i,hi⟩) <;>
      simp [voteRoute, NatExpr.eval,h₁,h₂,routed,voteCode,passed,hi,ho,hs]
  · cases p <;> simp [voteRoute,NatExpr.eval,h₁,routed,voteCode,passed,hi]

def voteMerge (first second : Bool → ℕ) (p : Bool) : NatExpr :=
  .mux (.load (first true)) (.load (first p)) (.load (second p))

theorem voteMerge_spec {first second : Bool → ℕ} {mem : ℕ → ℕ} {v w : Option Bool}
    (hv : ∀ p, mem (first p) = voteCode p v)
    (hw : ∀ p, mem (second p) = voteCode p w) (p : Bool) :
    (voteMerge first second p).eval mem =
      voteCode p (match v with | some b => some b | none => w) := by
  cases v <;> simp only [voteMerge,NatExpr.eval,hv,hw] <;> rfl

def routeRegs (M : ℕ) := 2 * gateBudget M + 4
def routeWidth (M N : ℕ) := N + M*(M+1) + 2

def routeMachine (M N : ℕ) (e : NatExpr) :=
  e.compile (routeRegs M) N (routeWidth M N) 0

theorem routeMachine_cost {e : NatExpr} (hs : e.size ≤ routeRegs M) (N : ℕ) :
    let p := routeMachine M N e
    sramMaxCoins p = 0 ∧ NatExpr.syntaxNodes p ≤ 7*routeRegs M ∧
    sramWorstBitOps p ≤ routeRegs M * (40 * (N + routeWidth M N + 2)^2) := by
  have h := e.compile_resources (routeRegs M) N (routeWidth M N) 0
  have ha : sramAddrWidth N ≤ N + 1 := by
    have : Nat.clog 2 N ≤ N := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
    unfold sramAddrWidth; omega
  refine ⟨h.1,h.2.2.trans (Nat.mul_le_mul_left _ hs),h.2.1.trans (Nat.mul_le_mul hs ?_)⟩
  exact (NatExpr.unitCost_le _ _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))

theorem routeMachine_spec {e : NatExpr} {mem : ℕ → ℕ}
    (st : SRamState (routeRegs M + 1) N (routeWidth M N)) (cs : ℕ → Bool)
    (hx : ∀ j < N, (st.readMemNat j).val = mem j)
    (hs : e.size ≤ routeRegs M) (hp : e.peak mem ≤ M*(M+1)+1) (ha : e.span ≤ N) :
    NatExpr.Holds 0 (e.eval mem) st (sramFinalState (routeMachine M N e) cs st) := by
  have hh : routeWidth M N < 2^routeWidth M N := Nat.lt_two_pow_self
  refine e.compile_bounded mem cs st (fun j hj => hx j (hj.trans_le ha)) 0
    (by omega) ?_ ?_ ?_ <;> unfold routeWidth at * <;> omega

theorem voteRoute_bounds {a b c : Fin M → ℕ} {mem : ℕ → ℕ} {S : Finset (Fin M)}
    {out signs : Fin S.card → Bool} (ha : Mask mem a S)
    (hb : Compact mem b out) (hc : Compact mem c signs)
    (hA : ∀ j, a j < N) (hB : ∀ j, b j < N) (hC : ∀ j, c j < N)
    (i : Fin M) (p : Bool) :
    let e := voteRoute a b c i p
    e.size ≤ routeRegs M ∧ e.peak mem ≤ M*(M+1)+1 ∧ e.span ≤ N := by
  obtain ⟨sa,_,za,_,pa,_⟩ := pass_bounds ha hb hA hB i
  obtain ⟨sb,_,zb,_,pb,_⟩ := pass_bounds ha hc hA hC i
  have he := (voteRoute_spec ha hb hc i p).le.trans (voteCode_le _ _)
  cases p <;> simp only [routeRegs,voteRoute,↓reduceIte,Bool.false_eq_true,
    NatExpr.size,NatExpr.peak,NatExpr.span,max_le_iff] at he ⊢ <;> omega

theorem voteMerge_bounds {first second : Bool → ℕ} {mem : ℕ → ℕ} {v w : Option Bool}
    (hv : ∀ p, mem (first p) = voteCode p v)
    (hw : ∀ p, mem (second p) = voteCode p w)
    (hf : ∀ p, first p < N) (hs : ∀ p, second p < N) (p : Bool) (M : ℕ) :
    let e := voteMerge first second p
    e.size ≤ routeRegs M ∧ e.peak mem ≤ M*(M+1)+1 ∧ e.span ≤ N := by
  have h1 := (hv p).le.trans (voteCode_le _ _)
  have h2 := (hv true).le.trans (voteCode_le _ _)
  have h3 := (hw p).le.trans (voteCode_le _ _)
  have he := (voteMerge_spec hv hw p).le.trans (voteCode_le _ _)
  have := hf true; have := hf p; have := hs p
  simp only [routeRegs,voteMerge,NatExpr.size,NatExpr.peak,NatExpr.span,max_le_iff] at he ⊢
  omega

end WUP.PauliTomography.UniformRetry
