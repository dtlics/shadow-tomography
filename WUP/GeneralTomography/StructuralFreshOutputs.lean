import WUP.PauliTomography.UniformFeedback

open WUP.Foundations WUP.PauliTomography
namespace WUP.GeneralTomography.FreshPredict

/-- A bounded expression on a read-only prefix, with one extra output cell. -/
structure Output (mem : ℕ → ℕ) (D w K : ℕ) (e : NatExpr) (n : ℕ) : Prop where
  value : e.eval mem = n
  span : e.span ≤ D
  lit : e.literal < 2^w
  size : e.size ≤ K

variable {mem : ℕ → ℕ} {D w K b n : ℕ} {x : RatExpr} {q : RatPair} {v : ℝ} {e : NatExpr}

def sign (x : RatExpr) : NatExpr := x.num.lt (.const 0)
def mag (x : RatExpr) (b : ℕ) : NatExpr :=
  .div (.mul x.num.natAbs (.const (2^b))) x.den

theorem sign_output (h : RatExpr.Valid mem D w K x q) (hw : 0 < w) (hv : q.toReal = v) :
    Output mem D w (4*K+10) (sign x) (if v < 0 then 1 else 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hh : v < 0 ↔ q.num < 0 := by
      rw [← hv, RatPair.toReal, div_lt_iff₀ q.den_pos_real, zero_mul]
      exact_mod_cast Iff.rfl
    simp only [sign, IntExpr.eval_lt, h.rep.1, IntExpr.eval_const, hh]
  · have hs := h.span
    simp only [RatExpr.span, IntExpr.span, sign, IntExpr.lt, IntExpr.const, NatExpr.span] at *
    omega
  · have hl := h.lit
    have h1 : 1 < 2^w := Nat.one_lt_pow hw.ne' (by decide)
    simp only [RatExpr.literal, IntExpr.literal, sign, IntExpr.lt, IntExpr.const,
      NatExpr.literal, neg_zero, Int.toNat_zero] at *
    omega
  · have hs := h.size
    simp only [RatExpr.size, IntExpr.size, sign, IntExpr.lt, IntExpr.const, NatExpr.size] at *
    omega

theorem mag_output (h : RatExpr.Valid mem D w K x q) (hb : b < w) (hv : q.toReal = v) :
    Output mem D w (4*K+10) (mag x b) ⌊|v| * 2^b⌋₊ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hh := q.abs.floorDyadic_eq_floor (by simp [RatPair.abs]) b
    rw [RatPair.toReal_abs, hv, ← Int.natCast_floor_eq_floor (by positivity)] at hh
    simp only [mag, NatExpr.eval, IntExpr.eval_natAbs, h.rep.1, h.rep.2]
    simpa only [RatPair.floorDyadic, RatPair.abs, Int.toNat_natCast] using (Int.ofNat_inj.mp hh)
  · have hs := h.span
    simp only [RatExpr.span, IntExpr.span, mag, IntExpr.natAbs, NatExpr.span] at *
    omega
  · have hl := h.lit
    have hp : 2^b < (2 : ℕ)^w := Nat.pow_lt_pow_right (by decide) hb
    simp only [RatExpr.literal, IntExpr.literal, mag, IntExpr.natAbs, NatExpr.literal] at *
    omega
  · have hs := h.size
    simp only [RatExpr.size, IntExpr.size, mag, IntExpr.natAbs, NatExpr.size] at *
    omega

private lemma eval_prefix (e : NatExpr) {m m' : ℕ → ℕ} (he : ∀ i < e.span, m i = m' i) :
    e.eval m = e.eval m' := by
  induction e with
  | const => rfl
  | load i => exact he i (Nat.lt_succ_self _)
  | sqrt x ih => simp only [NatExpr.eval, ih he]
  | mux c x y ihc ihx ihy =>
    simp only [NatExpr.span] at he
    simp only [NatExpr.eval, ihc (fun i hi => he i (by omega)),
      ihx (fun i hi => he i (by omega)), ihy (fun i hi => he i (by omega))]
  | add x y ihx ihy | sub x y ihx ihy | mul x y ihx ihy | div x y ihx ihy
  | eq x y ihx ihy | le x y ihx ihy =>
    simp only [NatExpr.span] at he
    simp only [NatExpr.eval, ihx (fun i hi => he i (by omega)), ihy (fun i hi => he i (by omega))]

/-- Deterministic single-output execution, including the cutoff expression.
The initial output cell can contain any word. -/
theorem Output.run (h : Output mem D w K e n) (hw : 0 < w) (hm : ∀ i < D, mem i < 2^w) :
    let W := RatExpr.width (D+1) w K
    let A := e.store K (D+1) W D
    sramMaxCoins A = 0 ∧
    sramWorstBitOps A ≤ (K+1) * (40 * (sramAddrWidth (D+1) + W + 1)^2) ∧
    ∀ (cs : ℕ → Bool) (st : SRamState (K+1) (D+1) W),
      (∀ i < D, (st.readMemNat i).val = mem i) →
      ∀ i < D+1, ((sramFinalState A cs st).readMemNat i).val =
        if i = D then n else mem i := by
  intro W A
  obtain ⟨hc,hcost⟩ := e.store_cost K (D+1) W D
  refine ⟨hc, hcost.trans (Nat.mul_le_mul (Nat.add_le_add_right h.size 1)
    (NatExpr.unitCost_le _ _)), ?_⟩
  intro cs st hs i hi
  let m := fun j => (st.readMemNat j).val
  have hp : e.peak m < 2^W := by
    have he : ∀ j < e.span, m j < 2^w := by
      intro j hj
      have hj' := hj.trans_le h.span
      exact (hs j hj').trans_lt (hm j hj')
    exact (NatExpr.peak_lt e hw h.lit he).trans_le
      (Nat.pow_le_pow_right (by decide) ((Nat.mul_le_mul_left w h.size).trans (Nat.le_add_left _ _)))
  have hd : D+1 < 2^W := lt_of_le_of_lt (by unfold W RatExpr.width; omega : D+1 ≤ W)
    Nat.lt_two_pow_self
  have hh := e.store_spec m cs st (fun _ _ => rfl) D h.size (Nat.le.step h.span)
    (Nat.lt_succ_self _) hp hd i hi
  rw [show e.eval m = n from (eval_prefix e (m := m) (m' := mem) (fun j hj => hs j (hj.trans_le h.span))).trans h.value] at hh
  rw [hh]
  split
  · rfl
  · exact hs i (by omega)

end WUP.GeneralTomography.FreshPredict

