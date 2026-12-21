import WUP.PauliTomography.UniformSchedule
import WUP.PauliTomography.UniformScheduleSRam
import WUP.PauliTomography.StructuralMain1Poly

/-! The public schedule chooses the parameters of the existing deterministic
implementation exactly. Consequently its polynomial estimate applies without
inflating any error or resource allocation. -/
noncomputable section
namespace WUP.PauliTomography.Schedule
open WUP.InfoGain WUP.Foundations WUP.FeedbackInfo WUP.WeakMeasurement
set_option maxHeartbeats 1200000

theorem schedule_exact_of (p : Public) (hM : 2 ≤ p.M) {ε : ℝ}
    (hε : ε = (2:ℝ)^(-(p.εExp:ℤ))) (prm : PairNoCapParams p.M p.d ε)
    (hb : IntegerBatch p.Λ) :
    let m_max := 2 * p.M
    let t_min := pauliStartStrength ((2 ^ prm.hExp) ^ 2) m_max prm.a
    let L_max := pauliSlotCount m_max p.k (pauliC1 * prm.a)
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
    (R_trot, p_sk, eMax, K_dir, p_bits, V_J, cap) =
      (p.R, p.sk, p.t, direct p.a p.J, p.bits, shots p.a p.J, p.cap) := by
  subst ε
  exact schedule_exact p hM prm hb

def ofInput {n M : ℕ} (P : Fin M → PauliString n) (e δ : ℕ) : Public where
  n := n
  M := max 2 ((Finset.univ.image P).erase (pauliId n)).card
  d := (pauliCommMatrix P).rank / 2
  εExp := e
  δExp := δ
  Λ := Nat.ceil pauliLambda

/-- This bound uses just the original dimensions, the two accuracy exponents
and a single global constant. It is independent of rank and the deduplicated list. -/
def inputSize (n M e δ : ℕ) := 65536 + n + M + e + δ + Nat.ceil pauliLambda

lemma valid_ofInput {n M : ℕ} (P : Fin M → PauliString n) (e δ : ℕ) :
    Valid (ofInput P e δ) (inputSize n M e δ) := by
  have hcard : ((Finset.univ.image P).erase (pauliId n)).card ≤ M :=
    (Finset.card_le_card (Finset.erase_subset _ _)).trans
      (by simpa using Finset.card_image_le (f := P) (s := Finset.univ))
  have hr := pauliCommMatrix_rank_le P
  constructor
  · unfold inputSize; omega
  · intro i
    fin_cases i <;> norm_num [Public.read, ofInput, inputSize] <;> omega

def gates (p : Public) (L : ℕ) :=
  L * (direct p.a p.J * (3*p.n)) +
    (shots p.a p.J * (2*p.n) +
      p.cap * detGUnit uniformFiniteSynth1_of_finiteSK p.n p.m p.L p.R p.sk)

def draws (p : Public) (L : ℕ) :=
  L * (direct p.a p.J * (1+p.n)) +
    (shots p.a p.J * (2*p.n+2*p.n) +
      p.cap * detDUnit p.n p.m p.L p.bits p.t)

theorem detRunParams_eq {n M : ℕ} (hM : 2 ≤ M) (P : Fin M → PauliString n)
    (e δ : ℕ) (he : 1 ≤ e) (hε0 : 0 < (2:ℝ)^(-(e:ℤ))) (hε1 : (2:ℝ)^(-(e:ℤ)) < 1) :
    let p := ofInput P e δ
    let L := ((Finset.univ.image P).erase (pauliId n)).card
    detRunParams hM P ((2:ℝ)^(-(e:ℤ))) hε0 hε1 = (p.R,p.sk,p.t,gates p L,draws p L) := by
  intro p L
  have hM' : 2 ≤ p.M := le_max_left 2 L
  let prm := Classical.choice (exists_pairNoCapParams hM' p.d
    (lt_min hε0 (by norm_num : (0 : ℝ) < 1 / 2)) (lt_of_le_of_lt (min_le_right _ _) (by norm_num)))
  have h := schedule_exact_of p hM' (min_eq_left (dyadic_le_half he)) prm integerBatch
  have hL : pauliSlotCount p.m p.k (pauliC1 * prm.a) = p.L := by
    rw [prm.ha_eq, ← (canonical p he prm).1]
    exact (slot_eq (m := p.m) (bins_pos _) _).1
  let pack := fun (W : ℕ) (z : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    let (R,sk,t,K,b,V,c) := z
    (R,sk,t,L * (K * (3*n)) +
      (V * (2*n) + c * detGUnit uniformFiniteSynth1_of_finiteSK n p.m W R sk),
      L * (K * (1+n)) + (V * (2*n+2*n) + c * detDUnit n p.m W b t))
  have h' := congrArg (pack (pauliSlotCount p.m p.k (pauliC1 * prm.a))) h
  unfold detRunParams
  dsimp only
  rw [← bins_eq n]
  refine h'.trans ?_
  rw [hL]
  rfl

end WUP.PauliTomography.Schedule

namespace WUP.PauliTomography.Schedule
open WUP.Foundations
set_option maxHeartbeats 1400000

theorem selected_budget_poly : ∃ (A : ℝ) (d : ℕ), 0 < A ∧
    ∀ {n M : ℕ} (hM : 2 ≤ M) (P : Fin M → PauliString n) (e δ : ℕ) (_he : 1 ≤ e)
      (h0 : 0 < (2:ℝ)^(-(e:ℤ))) (h1 : (2:ℝ)^(-(e:ℤ)) < 1),
      let p := ofInput P e δ
      let L := ((Finset.univ.image P).erase (pauliId n)).card
      ((gates p L + draws p L + detPauliOutDen hM P ((2:ℝ)^(-(e:ℤ))) h0 h1 : ℕ) : ℝ)
        ≤ A * ((n:ℝ) + (M:ℝ) + (2:ℝ)^e)^d := by
  obtain ⟨A,d,hA,H⟩ := detRun_poly
  refine ⟨A,d,hA,?_⟩
  intro n M hM P e δ he h0 h1 p L
  have h := H hM P _ h0 h1
  have hi : ((2:ℝ)^(-(e:ℤ)))⁻¹ = (2:ℝ)^e := by rw [_root_.zpow_neg, inv_inv, zpow_natCast]
  unfold detRunGates detRunDraws at h
  rw [detRunParams_eq hM P e δ he h0 h1, hi] at h
  exact h

/-- One machine for a fixed dimension and requested precision. No matrix rank
or count of distinct labels is used to generate its instructions. -/
theorem machine_input {n M : ℕ} (P : Fin M → PauliString n) (e δ : ℕ)
    (cs : ℕ → Bool)
    (st : SRamState ((inputSize n M e δ)^degree+1) 30 ((inputSize n M e δ)^degree+5))
    (init : ∀ i : Fin 6, (st.readMemNat i.val).val = (ofInput P e δ).read i) :
    let W := inputSize n M e δ
    let final := sramFinalState (machine W) cs st
    (∀ i : Fin 24, (final.readMemNat (6+i.val)).val = output (ofInput P e δ) i) ∧
    sramMaxCoins (machine W) = 0 ∧ NatExpr.syntaxNodes (machine W) ≤ 7*W^degree+1 ∧
    sramWorstBitOps (machine W) ≤ W^degree * (40 * (sramAddrWidth 30 + (W^degree+5) + 1)^2) := by
  have h := machine_spec (valid_ofInput P e δ) cs st init
  exact ⟨h.1,h.2.2⟩

end WUP.PauliTomography.Schedule
