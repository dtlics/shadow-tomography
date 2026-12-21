import WUP.Foundations.SKTraceEvents
import WUP.Foundations.SKTraceOuter
import WUP.Foundations.SKTraceInput
import WUP.Foundations.SKTraceTransfer

/-!
# Fixed-arity bit cost of the finite-input algorithm

The compiler is fixed first. Its two size constants are chosen once per arity, independently
of the requested number of digits and all entries. The input-width promise is proved for any
compatible target. The numerical budget is independent of the matrix, so an adaptive caller
can reserve it before learning the bits. The older step projection is used only to aggregate
the number and precision of synthesis requests.
-/
namespace WUP.Foundations.SKTrace
open scoped Matrix.Norms.L2Operator
noncomputable section

def volumeFactor (q : ℕ) := (tFiniteSynthComp_bound q).choose
def volumeDegree (q : ℕ) := (tFiniteSynthComp_bound q).choose_spec.choose
def capacity (q p : ℕ) := volumeFactor q * (p+1)^volumeDegree q

theorem capacity_le {q p : ℕ} {U : FiniteEntryMat q (finiteEntryBits q p)}
    (hp : 1 ≤ p) (hU : MFit (finiteEntryBits q p + 2) U) :
    (tFiniteSynthComp q p U).price ≤ capacity q p :=
  (tFiniteSynthComp_bound q).choose_spec.choose_spec hp hU

def bitCap (q p : ℕ) := 8192 * (capacity q p + 16)^3

def tracedBits (q p : ℕ) (U : FiniteEntryMat q (finiteEntryBits q p)) :=
  (tFiniteSynthComp q p U).bitWork (capacity q p)

/-- Precision, word width, work and output refer to the same evaluated trace. -/
structure Certified (q p : ℕ) (U : FiniteEntryMat q (finiteEntryBits q p)) : Prop where
  exactRun : (tFiniteSynthComp q p U).raw = finiteSynthComp q p U
  executed : Executed (capacity q p) (tFiniteSynthComp q p U)
  charged : tracedBits q p U ≤ bitCap q p
  gates : (tFiniteSynthComp q p U).raw.val.length ≤ finiteGateCount q p
  compatible : ∀ V : Matrix (Fin q → Qubit) (Fin q → Qubit) ℂ,
    V ∈ Matrix.unitaryGroup (Fin q → Qubit) ℂ →
    (∀ i j, ‖decodeFiniteMat q (finiteEntryBits q p) U i j - V i j‖ ≤
      (2 : ℝ) ^ (-(finiteEntryBits q p : ℝ))) →
    ∃ φ : ℝ, ‖Complex.exp (Complex.I * (φ : ℂ)) •
      evalCliffordTWord (tFiniteSynthComp q p U).raw.val - V‖ ≤ (2 : ℝ)^(-(p:ℝ))

theorem certify {q p : ℕ} {U : FiniteEntryMat q (finiteEntryBits q p)}
    (hp : 1 ≤ p) (hU : MFit (finiteEntryBits q p + 2) U) : Certified q p U := by
  have hx := Calc.execute (capacity_le hp hU)
  obtain ⟨hg, _, _, _, ha⟩ := finiteSynth_uniform_spec q p hp U
  refine ⟨tFiniteSynthComp_raw q p U, hx, hx.bill, ?_, ?_⟩
  · rw [tFiniteSynthComp_raw]
    exact hg
  · rw [tFiniteSynthComp_raw]
    exact ha

theorem certify_of_approx {q p : ℕ} {U : FiniteEntryMat q (finiteEntryBits q p)}
    {V : Matrix (Fin q → Qubit) (Fin q → Qubit) ℂ}
    (hp : 1 ≤ p) (hV : V ∈ Matrix.unitaryGroup (Fin q → Qubit) ℂ)
    (h : ∀ i j, ‖decodeFiniteMat q (finiteEntryBits q p) U i j - V i j‖ ≤
      (2 : ℝ) ^ (-(finiteEntryBits q p : ℝ))) :
    Certified q p U :=
  certify hp (MFit.of_unitary hV h)

theorem bound_cubic {L A d p : ℕ} (h : L ≤ A * (p+1)^d) :
    8192 * (L+16)^3 ≤ (8192 * (A+16)^3) * (p+1)^(d*3) := by
  have h16 := Nat.le_mul_of_pos_right 16 (show 0 < (p+1)^d by positivity)
  have hl : L + 16 ≤ (A+16) * (p+1)^d := by rw [add_mul]; exact Nat.add_le_add h h16
  calc
    _ ≤ 8192 * ((A+16) * (p+1)^d)^3 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl _)
    _ = _ := by rw [mul_pow, pow_mul, mul_assoc]

theorem bitCap_poly (q : ℕ) : ∃ A d : ℕ, ∀ p : ℕ, bitCap q p ≤ A * (p+1)^d :=
  ⟨8192 * (volumeFactor q + 16)^3, volumeDegree q * 3, fun _ =>
    bound_cubic (L := capacity q _) (A := volumeFactor q) (d := volumeDegree q) le_rfl⟩

theorem bitCap_uniform (Q : ℕ) :
    ∃ A d : ℕ, ∀ q p : ℕ, q ≤ Q → bitCap q p ≤ A * (p+1)^d := by
  induction Q with
  | zero =>
    obtain ⟨A,d,h⟩ := bitCap_poly 0
    exact ⟨A,d,fun q p hq => by obtain rfl := Nat.eq_zero_of_le_zero hq; exact h p⟩
  | succ Q ih =>
    obtain ⟨A,d,h⟩ := ih
    obtain ⟨B,e,g⟩ := bitCap_poly (Q+1)
    refine ⟨A+B,d+e,?_⟩
    intro q p hq
    rcases Nat.eq_or_lt_of_le hq with rfl | hl
    · exact (g p).trans (Nat.mul_le_mul (by omega)
        (Nat.pow_le_pow_right (by omega) (by omega)))
    · exact (h q p (by omega)).trans (Nat.mul_le_mul (by omega)
        (Nat.pow_le_pow_right (by omega) (by omega)))

theorem tracedBits_poly : FixedArityPoly tracedBits := by
  intro q
  obtain ⟨A,d,h⟩ := bitCap_poly q
  exact ⟨A,d,fun {p} {_} hp hU => (certify hp hU).charged.trans (h p)⟩

/-- Keep the caller's existing work as overhead and reserve the whole additional
bit cost. Neither the number of calls nor their precision has to be fixed in advance. -/
theorem upgrade_budget (Q : ℕ) :
    ∃ A d : ℕ, ∀ {ι : Type*} (s : Finset ι) (q p old : ι → ℕ) (n : ℕ),
      (∀ i ∈ s, q i ≤ Q) → (∀ i ∈ s, 1 ≤ p i) → (∀ i ∈ s, p i ≤ old i) →
      n + (∑ i ∈ s, old i) + (∑ i ∈ s, bitCap (q i) (p i)) ≤
        A * (n + (∑ i ∈ s, old i) + 1)^d := by
  obtain ⟨A,d,h⟩ := bitCap_uniform Q
  refine ⟨A+1,d+1,?_⟩
  intro ι s q p old n hq hp ho
  let t := n + ∑ i ∈ s, old i
  have num : s.card ≤ t := by
    have hc : s.card ≤ ∑ i ∈ s, old i := by
      simpa only [Finset.sum_const, smul_eq_mul, mul_one] using
        Finset.sum_le_sum (s := s) (f := fun _ => 1) (g := old)
          (fun i hi => (hp i hi).trans (ho i hi))
    exact hc.trans (Nat.le_add_left _ _)
  have aux (i) (hi : i ∈ s) : p i ≤ t :=
    (ho i hi).trans ((Finset.single_le_sum (f := old) (fun _ _ => Nat.zero_le _) hi).trans
      (Nat.le_add_left _ _))
  have hsum : (∑ i ∈ s, bitCap (q i) (p i)) ≤ (t+1) * (A * (t+1)^d) := by
    calc
      _ ≤ ∑ _i ∈ s, A * (t+1)^d := Finset.sum_le_sum fun i hi =>
        (h _ _ (hq i hi)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
          (Nat.succ_le_succ (aux i hi)) _))
      _ = s.card * (A * (t+1)^d) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have ht : t ≤ (t+1) * (t+1)^d :=
    (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (by positivity))
  exact (Nat.add_le_add ht hsum).trans (by
    change _ ≤ (A+1) * (t+1)^(d+1)
    exact le_of_eq (by rw [pow_succ]; ring))

end
end WUP.Foundations.SKTrace
