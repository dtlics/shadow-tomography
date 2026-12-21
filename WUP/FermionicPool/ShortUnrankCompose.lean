import WUP.FermionicPool.ShortUnrankComposeMeasurement
import WUP.FermionicPool.ShortUnrank

noncomputable section
namespace WUP.FermionicPool.ShortUnrank

open BigOperators Finset WUP.Foundations WUP.LowerBounds
open scoped Matrix

/-- Cost upper bound charges even failed trials the entire continuation and
one flag measurement. Trials use fresh zero-initialized registers. -/
def trialCost {Q : ℕ} (H R : List (RealGate Q)) : ℕ :=
  H.length + 1 + R.length

def projected {Q : ℕ} (H R : List (RealGate Q)) (t : Fin Q) (y : Fin Q → Bool) : ℂ :=
  ∑ z : Fin Q → Bool, if z t then evalRealCircuit R y z *
    evalRealCircuit H z (fun _ => false) else 0

def budget (n G : ℕ) := G + 2000 * (n+1)^3 + 20*n + 60

/-- Finite gates, one measured flag, clean workspace on success. The last
two clauses account for expected work using independent fresh trials. -/
def RejectionFamily (n B : ℕ) : Set (Ket (HalfFilled n)) :=
  {ψ | IsRealKet ψ ∧
    (∀ x : HalfFilled n, ‖ψ.vec x‖ ^ 2 = (Fintype.card (HalfFilled n) : ℝ)⁻¹) ∧
    ∃ (a : ℕ) (H R : List (RealGate (n+a))) (t : Fin (n+a)),
      a ≤ B ∧ trialCost H R ≤ B ∧
      (1/2 : ℝ) < success n ∧ success n ≤ 1 ∧
      (∑ z, if z t then ‖evalRealCircuit H z (fun _ => false)‖^2 else 0) = success n ∧
      (∑ y, ‖projected H R t y‖ ^ 2) = success n ∧
      (∀ y, projected H R t y / (Real.sqrt (success n) : ℂ) = cleanAmp ψ a y) ∧
      HasSum (fun k : ℕ => (trialCost H R : ℝ) *
        (((k+1 : ℕ) : ℝ) * (1 - success n)^k * success n))
        ((trialCost H R : ℝ) * (success n)⁻¹) ∧
      (trialCost H R : ℝ) * (success n)⁻¹ ≤ 2 * (B : ℝ)}

/-- Alternative preparation of every short signed half-filled state
(app_pool_lower.tex, lines 328–335). No rotation gates are used. -/
theorem finite_gate_preparation {n G B : ℕ} (hB : budget n G ≤ B) :
    ShortCircuitUniformHF n G ⊆ RejectionFamily n B := by
  intro ψ hψ
  obtain ⟨hr, hw, D, a, P, ha, hlen, _, hp⟩ := hψ
  let b := a + total n
  have hq : total n ≤ n+b := by unfold b; omega
  obtain ⟨U,hU,hu,he⟩ := circuit n (n+b) hq
  obtain ⟨R,hR,hrp⟩ := lift_phase (show a ≤ b by unfold b; omega) ψ P hp
  obtain ⟨C,t,hC,hc,ht⟩ := comparator n (n+b) hq
  let V := C.reverse ++ (U ++ R)
  have hv : ∀ y, branch (n := n) C V t y = (Real.sqrt (success n) : ℂ) * cleanAmp ψ b y :=
    compose ψ C U R t (equiv n) hc ht hu he hrp
  obtain ⟨H,hH,hprob,hbranch⟩ := measurement hq C t hc ht
  have hproj (y) : projected H V t y = (Real.sqrt (success n) : ℂ) * cleanAmp ψ b y :=
    (hbranch V y).symm.trans (hv y)
  have hcost : trialCost H V ≤ B := by
    unfold trialCost
    rw [hH, hadamardLayer_length]
    simp only [V, List.length_append, List.length_reverse]
    have hm := digits_le n
    unfold budget at hB
    omega
  obtain ⟨_,_,_,hl,hh,_,hs,hi⟩ := dicke_rejection_sampling_spec n
  change (1/2 : ℝ) < success n at hl
  change (success n)⁻¹ < 2 at hi
  refine ⟨hr,hw,b,H,V,t,?_,hcost,hl,hh,hprob,branch_mass ψ _ hproj,?_,hs.mul_left _,?_⟩
  · unfold b total
    unfold budget at hB
    omega
  · intro y
    have hp : 0 < success n := by linarith
    have hnz : (Real.sqrt (success n) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne'
    rw [hproj, mul_comm, mul_div_cancel_right₀ _ hnz]
  · rw [mul_comm (2 : ℝ)]
    exact mul_le_mul (by exact_mod_cast hcost) hi.le (inv_nonneg.mpr (by linarith)) (by positivity)




theorem pool_short_prep_circuits_rejection (C_poly : ℝ) (hC : 0 ≤ C_poly) :
    ∃ (n₀ C_circ K_circ : ℕ) (c_pool : ℝ), 0 < c_pool ∧
      ∀ {n B : ℕ}, n₀ ≤ n → Even n → 1 ≤ B →
        ∀ {lamH ε δ N : ℝ},
          0 < lamH → 0 < ε → 192 ≤ lamH / ε → 0 < δ → δ ≤ 1 / 3 →
          lamH / ε ≤ (n : ℝ) ^ C_poly → δ⁻¹ ≤ (n : ℝ) ^ C_poly → 0 ≤ N →
          let L := lamH / ε
          let s := min (n : ℝ) L
          let RejectFam := RejectionFamily n (C_circ * n ^ K_circ)
          (∀ P : AdaptiveBatchProtocol (QubitVec n) (PoolGate n → ℝ) B,
            IsPoolListMagProtocol n B lamH ε δ N RejectFam P →
            c_pool * L ^ 2 * Real.log ((n : ℝ) / δ) ≤ N ∧
            (B = 1 → c_pool * (n : ℝ) ^ 2 * L ^ 2 * Real.log (s / δ) ≤ N) ∧
            c_pool * (L ^ 2 * Real.log ((n : ℝ) / δ) + s ^ 2 * L ^ 2 * Real.log ((n : ℝ) / δ) / (B : ℝ)) ≤ N) ∧
          (∀ P : AdaptiveBatchProtocol (QubitVec n) (PoolGate n) B,
            IsPoolGapSelectProtocol n B lamH ε δ N RejectFam P →
            c_pool * L ^ 2 * Real.log ((n : ℝ) / δ) ≤ N ∧
            (B = 1 → c_pool * (n : ℝ) ^ 2 * L ^ 2 * Real.log (1 / δ) ≤ N) ∧
            c_pool * (L ^ 2 * Real.log ((n : ℝ) / δ) + s ^ 2 * L ^ 2 * Real.log ((n : ℝ) / (s * δ)) / (B : ℝ)) ≤ N) := by
  obtain ⟨n₀, C_circ, K_circ, c_pool, hc_pos, hmain⟩ := pool_short_prep_circuits C_poly hC

  refine ⟨max n₀ 1, C_circ + 16080, max K_circ 3, c_pool, hc_pos, ?_⟩
  intro n B hn heven hB1 lamH ε δ N hlam hε hL hδ0 hδ1 hL_poly hδ_poly hN_nn
  have hn₀ : n₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hsub : ShortCircuitUniformHF n (C_circ * n ^ K_circ) ⊆
      RejectionFamily n ((C_circ + 16080) * n ^ max K_circ 3) := by
    apply finite_gate_preparation
    have h₁ := Nat.mul_le_mul_left C_circ
      (Nat.pow_le_pow_right hn1 (le_max_left K_circ 3))
    have h₂ := Nat.pow_le_pow_right hn1 (le_max_right K_circ 3)
    have h₃ : n ≤ n^3 := by simpa using Nat.pow_le_pow_right hn1 (show 1 ≤ 3 by decide)
    have h₄ : (n+1)^3 ≤ 8*n^3 := by
      calc (n+1)^3 ≤ (2*n)^3 := Nat.pow_le_pow_left (by omega) _
           _ = 8*n^3 := by ring
    unfold budget
    rw [Nat.add_mul]
    omega
  have hbase := hmain hn₀ heven hB1 hlam hε hL hδ0 hδ1 hL_poly hδ_poly hN_nn
  exact ⟨fun P hP => hbase.1 P (fun ψ hψ => hP ψ (hsub hψ)),
    fun P hP => hbase.2 P (fun ψ hψ => hP ψ (hsub hψ))⟩

end WUP.FermionicPool.ShortUnrank



