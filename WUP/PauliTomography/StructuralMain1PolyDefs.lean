import WUP.PauliTomography.StructuralMain1Run
import WUP.PauliTomography.StructuralMain1TransitionCert

noncomputable section

namespace WUP.PauliTomography

open BigOperators Matrix MeasureTheory Set WUP.Foundations WUP.InfoGain WUP.WeakMeasurement
  WUP.FeedbackInfo WUP.GeneralTomography
open scoped ComplexOrder Kronecker HermitianMat RealInnerProductSpace Matrix.Norms.L2Operator


/-- Common deterministic run budgets, calculated before choosing the branch. -/
def detRunParams {n M : ℕ} (_hM : 2 ≤ M) (P : Fin M → PauliString n)
    (ε : ℝ) (hε0 : 0 < ε) (_hε1 : ε < 1) : ℕ × ℕ × ℕ × ℕ × ℕ :=
    let labelSet : Finset (PauliString n) := (Finset.univ.image P).erase (pauliId n)
    let L := labelSet.card
    let M₀ := max 2 L
    let d₀ := (pauliCommMatrix P).rank / 2
    let prm := Classical.choice (exists_pairNoCapParams (show 2 ≤ M₀ by omega) d₀
      (lt_min hε0 (by norm_num : (0 : ℝ) < 1 / 2)) (lt_of_le_of_lt (min_le_right _ _) (by norm_num)))
    let k_cs := if hn4 : 4 ≤ n then (pauli_countsketch_width_le_two_n hn4).choose_spec.choose else 1
    let m_max := 2 * M₀
    let t_min := pauliStartStrength ((2 ^ prm.hExp) ^ 2) m_max prm.a
    let L_max := pauliSlotCount m_max k_cs (pauliC1 * prm.a)
    let T := 16 * prm.J / prm.ν
    let C_loop : ℕ := max 1 (T * (11 * pauliN prm.a * (2 ^ prm.hExp) ^ 3))
    let s_a := pauliS prm.a
    let D_max : ℝ := 64 * (m_max : ℝ) * (s_a : ℝ) * Real.sqrt (L_max : ℝ) / t_min + 2 * (m_max : ℝ)
    let α_step : ℝ := (2 : ℝ) ^ (-(8 * (prm.J : ℤ))) / (2 * (C_loop : ℝ) * (L_max : ℝ))
    let R_trot := max 1 (Nat.ceil (D_max ^ 2 / α_step))
    let p_sk := max 1 (Nat.ceil (Real.logb 2 (2 * (R_trot : ℝ) * ((2 * m_max : ℕ) : ℝ) / α_step)))
    let eMax := Nat.ceil (Real.logb 2 (1 / t_min))
    let K_dir := max 1 (Nat.ceil (40 * (prm.J : ℝ) / prm.a ^ 2))
    let B_coin : ℝ := (s_a : ℝ) + D_max + 2 * (L_max : ℝ) * (m_max : ℝ)
    let p_bits : ℕ := max 1 (Nat.ceil (Real.logb 2 (2 * (C_loop : ℝ) * (B_coin + 1) * (2 : ℝ) ^ (8 * prm.J))))
    let V_J := pauliV prm.a prm.J
    let cap := T * (11 * pauliN prm.a * (2 ^ prm.hExp) ^ 3)
    let G := L * (K_dir * (3*n)) +
      (V_J*(2*n) + cap * detGUnit uniformFiniteSynth1_of_finiteSK n m_max L_max R_trot p_sk)
    let D := L * (K_dir * (1+n)) +
      (V_J*(2*n+2*n) + cap * detDUnit n m_max L_max p_bits eMax)
    (R_trot, p_sk, eMax, G, D)

def detRunR {n M : ℕ} (hM : 2 ≤ M) (P : Fin M → PauliString n)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) : ℕ :=
  (detRunParams hM P ε hε0 hε1).1

def detRunPSk {n M : ℕ} (hM : 2 ≤ M) (P : Fin M → PauliString n)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) : ℕ :=
  (detRunParams hM P ε hε0 hε1).2.1

def detRunEMax {n M : ℕ} (hM : 2 ≤ M) (P : Fin M → PauliString n)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) : ℕ :=
  (detRunParams hM P ε hε0 hε1).2.2.1

def detRunGates {n M : ℕ} (hM : 2 ≤ M) (P : Fin M → PauliString n)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) : ℕ :=
  (detRunParams hM P ε hε0 hε1).2.2.2.1

def detRunDraws {n M : ℕ} (hM : 2 ≤ M) (P : Fin M → PauliString n)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) : ℕ :=
  (detRunParams hM P ε hε0 hε1).2.2.2.2

end WUP.PauliTomography
