import WUP.FermionicPool.ShortUnrankDefs
import WUP.FermionicPool.PoolAndWeylTight

noncomputable section
namespace WUP.FermionicPool.ShortUnrank

open BigOperators Finset WUP.Foundations WUP.LowerBounds
open scoped Matrix

abbrev dimHF (n : ℕ) := Nat.choose n (n / 2)
abbrev digits (n : ℕ) := Nat.clog 2 (dimHF n)
def success (n : ℕ) : ℝ := (dimHF n : ℝ) / 2 ^ digits n

lemma digits_le (n : ℕ) : digits n ≤ n := by
  apply Nat.clog_le_of_le_pow
  rw [← Nat.sum_range_choose]
  exact single_le_sum (f := Nat.choose n) (fun i _ => Nat.zero_le _)
    (mem_range.mpr (show n / 2 < n + 1 by omega))

lemma dim_bound (n : ℕ) : dimHF n ≤ 2 ^ digits n :=
  Nat.le_pow_clog (by decide) _

lemma lift_eval {p q : ℕ} (f : Fin p → Fin q) (hf : Function.Injective f)
    (L : List (RealGate p)) (y x : Fin q → Bool) :
    evalRealCircuit (L.map (liftRealGate f hf)) y x =
      if ∀ i : Fin q, (∀ j : Fin p, f j ≠ i) → y i = x i then
        evalRealCircuit L (y ∘ f) (x ∘ f)
      else 0 := by
  have h := evalRealRyCircuit_lift f hf (L.map ElemRealRyGate.real) y x
  rw [show (L.map ElemRealRyGate.real).map (liftRealRyGate f hf) =
    (L.map (liftRealGate f hf)).map ElemRealRyGate.real by
      rw [List.map_map, List.map_map]; rfl,
    evalRealRyCircuit_map_real, evalRealRyCircuit_map_real] at h
  exact h

lemma lift_phase {n a b : ℕ} (hab : a ≤ b) (ψ : Ket (HalfFilled n))
    (P : List (RealGate (n+a)))
    (hp : ∀ x : HalfFilled n, ∀ y,
      evalRealCircuit P y (embedQubitClean a x.1) =
      if y = embedQubitClean a x.1 then
        ((Real.sqrt (Fintype.card (HalfFilled n) : ℝ)) : ℂ) * ψ.vec x else 0) :
    ∃ R : List (RealGate (n+b)), R.length = P.length ∧
      ∀ x : HalfFilled n, ∀ y,
      evalRealCircuit R y (embedQubitClean b x.1) =
      if y = embedQubitClean b x.1 then
        ((Real.sqrt (dimHF n : ℝ)) : ℂ) * ψ.vec x else 0 := by
  let f : Fin (n+a) → Fin (n+b) := fun i => ⟨i.val, by omega⟩
  have hf : Function.Injective f := fun _ _ h => Fin.ext (congrArg (@Fin.val (n+b)) h)
  refine ⟨P.map (liftRealGate f hf), List.length_map _,  ?_⟩
  intro x y
  have hx : embedQubitClean b x.val ∘ f = embedQubitClean a x.val := by
    funext i; simp [embedQubitClean, f]
  rw [lift_eval, hx, hp, card_halfFilled]
  by_cases he : y = embedQubitClean b x.val
  · subst y; rw [hx]; simp [dimHF]
  rw [ite_eq_right he]
  split
  · rename_i hout
    rw [ite_eq_right (show y ∘ f ≠ embedQubitClean a x.val from by
      intro hin
      apply he
      funext i
      by_cases hi : ∃ j, f j = i
      · obtain ⟨j,rfl⟩ := hi
        exact congrFun (hin.trans hx.symm) j
      · exact hout i (not_exists.mp hi))]
  · rfl

/-- The comparator writes to a fresh flag. The extra work bits return to zero. -/
theorem comparator (n Q : ℕ) (hq : total n ≤ Q) :
    ∃ (C : List (RealGate Q)) (t : Fin Q), C.length ≤ 8 * digits n + 1 ∧
      (∀ g ∈ C, g.isClassical) ∧
      ∀ r : ℕ, r < 2 ^ digits n →
        evalClassicalList C (input n Q r) t = decide (r < dimHF n) := by
  have hm := digits_le n
  unfold total at hq
  let t : Fin Q := ⟨4*n+5, by omega⟩
  let a := 2*n+2
  have hi : n + digits n ≤ Q := by omega
  have ha : a + digits n + 1 ≤ Q := by unfold a; omega
  have hd : n + digits n ≤ a ∨ a + digits n + 1 ≤ n := by unfold a; omega
  have ht : t.val < n ∨ n + digits n ≤ t.val := by simp only [t]; omega
  have hu : t.val < a ∨ a + digits n + 1 ≤ t.val := by simp only [t,a]; omega
  refine ⟨ltConstToggle n a (digits n) (dimHF n) t hi ha hd ht hu, t,
    ltConstToggle_length_le .., ltConstToggle_classical n a (digits n) (dimHF n) t hi ha hd ht hu, ?_⟩
  intro r hr
  have hread : readReg n (digits n) hi (input n Q r) = r := by
    apply (readReg_eq_iff_bits _ _ _ _ hr).mpr
    intro i
    simp [input, show n + i.val < n + (n+1) by omega]
  rw [ltConstToggle_correct _ _ _ _ _ _ _ _ _ _ (dim_bound n) _ (by
    intro k
    simp [input, a, show ¬ 2*n+2+k.val < n+(n+1) by omega]), Function.update_self, hread]
  simp [input,t, show ¬ 4*n+5 < n+(n+1) by omega]



/-- Place the Hadamard register starting at wire n with all other wires clean. -/
def place (n Q : ℕ) (s : Fin (digits n) → Bool) : Fin Q → Bool :=
  fun i => if h : n ≤ i.val ∧ i.val - n < digits n then s ⟨i.val-n,h.2⟩ else false

abbrev value {m : ℕ} (s : Fin m → Bool) := readReg 0 m (by omega) s

lemma place_value (n Q : ℕ) (s : Fin (digits n) → Bool) :
    place n Q s = input n Q (value s) := by
  have hm := digits_le n
  funext i
  unfold place input
  split
  · rename_i h
    rw [ite_eq_left (by omega)]
    simpa [value] using (readReg_testBit 0 (digits n) (by omega) s ⟨i.val-n,h.2⟩).symm
  · rename_i h
    split
    · exact (Nat.testBit_lt_two_pow ((readReg_lt 0 (digits n) (by omega) s).trans_le
        (Nat.pow_le_pow_right (by omega) (by omega)))).symm
    · rfl

/-- One trial, with a single computational-basis flag measurement between the circuits.
The amplitude is unnormalized and only the flag-one branch is retained. -/
def branch {n Q : ℕ} (C R : List (RealGate Q)) (t : Fin Q)
    (y : Fin Q → Bool) : ℂ :=
  ∑ s : Fin (digits n) → Bool, (∑ z : Fin Q → Bool,
    if z t then evalRealCircuit R y z * evalRealCircuit C z (place n Q s) else 0) *
      evalRealCircuit (hadamardLayer (digits n)) s (fun _ => false)

lemma branch_eq (n Q : ℕ) (C L : List (RealGate Q)) (t : Fin Q)
    (hc : ∀ g ∈ C, g.isClassical)
    (ht : ∀ r : ℕ, r < 2 ^ digits n →
      evalClassicalList C (input n Q r) t = decide (r < dimHF n))
    (y : Fin Q → Bool) :
    branch (n := n) C (C.reverse ++ L) t y =
    ∑ r : Fin (dimHF n), evalRealCircuit L y (input n Q r.val) *
      ((((Real.sqrt 2)⁻¹ ^ digits n) : ℝ) : ℂ) := by
  classical
  have haux (s : Fin (digits n) → Bool) :
      (∑ z : Fin Q → Bool,
        if z t then evalRealCircuit (C.reverse ++ L) y z *
          evalRealCircuit C z (place n Q s) else 0) *
      evalRealCircuit (hadamardLayer (digits n)) s (fun _ => false) =
      if value s < dimHF n then evalRealCircuit L y (input n Q (value s)) *
        ((((Real.sqrt 2)⁻¹ ^ digits n) : ℝ) : ℂ) else 0 := by
    rw [place_value, evalRealCircuit_of_classical C hc, evalRealCircuit_hadamardLayer,
      Finset.sum_eq_single (evalClassicalList C (input n Q (value s)))]
    · rw [ht _ (readReg_lt 0 _ _ s), Matrix.of_apply, ite_eq_left rfl,
        evalRealCircuit_append, evalRealCircuit_of_classical C.reverse
          (fun g h => hc g (List.mem_reverse.mp h)), Matrix.mul_apply]
      simp [evalClassicalList_reverse, ite_mul]
    · intro z _ hz
      simp [hz]
    · simp
  unfold branch
  simp_rw [haux]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun s h => (⟨value s, (Finset.mem_filter.mp h).2⟩ : Fin (dimHF n)))
    (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro s _ u _ he
    have hv : value s = value u := congrArg Fin.val he
    have hb := (readReg_eq_iff_bits 0 _ (by omega) s (readReg_lt 0 _ (by omega) u)).mp hv
    funext i
    simpa using (hb i).trans (readReg_testBit 0 _ (by omega) u i)
  · intro r _
    let s : Fin (digits n) → Bool := fun i => r.val.testBit i.val
    have hs : value s = r.val :=
      (readReg_eq_iff_bits 0 _ (by omega) s (r.isLt.trans_le (dim_bound n))).mpr
        (fun i => by simp [s])
    exact ⟨s, mem_filter.mpr ⟨mem_univ _, hs ▸ r.isLt⟩, Fin.ext hs⟩


def cleanAmp {n : ℕ} (ψ : Ket (HalfFilled n)) (a : ℕ) (y : Fin (n+a) → Bool) : ℂ :=
  ∑ x : HalfFilled n, if y = embedQubitClean a x.val then ψ.vec x else 0

lemma clean_norm {n : ℕ} (ψ : Ket (HalfFilled n)) (a : ℕ) :
    ∑ y, ‖cleanAmp ψ a y‖ ^ 2 = 1 := by
  have hinj : Function.Injective (fun x : HalfFilled n => embedQubitClean a x.val) := by
    intro x z he
    apply Subtype.ext
    funext i
    apply qubitEquivBool.injective
    simpa [embedQubitClean, i.isLt] using congrFun he ⟨i.val, by omega⟩
  have hsq (y : Fin (n+a) → Bool) : ‖cleanAmp ψ a y‖ ^ 2 =
      ∑ x : HalfFilled n, if y = embedQubitClean a x.val then ‖ψ.vec x‖ ^ 2 else 0 := by
    by_cases h : ∃ x : HalfFilled n, y = embedQubitClean a x.val
    · obtain ⟨x,rfl⟩ := h
      have he (z : HalfFilled n) : embedQubitClean a x.val = embedQubitClean a z.val ↔ x = z :=
        hinj.eq_iff
      simp [cleanAmp, he]
    · simp [cleanAmp, not_exists.mp h]
  simp_rw [hsq]
  rw [Finset.sum_comm]
  simpa using ψ.normalized'

lemma branch_mass {n a : ℕ} (ψ : Ket (HalfFilled n)) (v : (Fin (n+a) → Bool) → ℂ)
    (hv : ∀ y, v y = (Real.sqrt (success n) : ℂ) * cleanAmp ψ a y) :
    ∑ y, ‖v y‖ ^ 2 = success n := by
  have hp : 0 ≤ success n := by unfold success; positivity
  simp_rw [hv, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, Real.sq_sqrt hp]
  rw [← Finset.mul_sum, clean_norm, mul_one]

lemma scale (n : ℕ) :
    Real.sqrt (success n) = Real.sqrt (dimHF n : ℝ) * (Real.sqrt 2)⁻¹ ^ digits n := by
  have hs (k : ℕ) : Real.sqrt (2 ^ k) = (Real.sqrt 2)^k := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]
  rw [success, Real.sqrt_div (by positivity), hs, div_eq_mul_inv, inv_pow]

theorem compose {n a : ℕ} (ψ : Ket (HalfFilled n))
    (C U P : List (RealGate (n+a))) (t : Fin (n+a))
    (e : Fin (dimHF n) ≃ HalfFilled n)
    (hc : ∀ g ∈ C, g.isClassical)
    (ht : ∀ r : ℕ, r < 2 ^ digits n →
      evalClassicalList C (input n (n+a) r) t = decide (r < dimHF n))
    (hu : ∀ g ∈ U, g.isClassical)
    (he : ∀ r, evalClassicalList U (input n (n+a) r.val) = embedQubitClean a (e r).val)
    (hp : ∀ x : HalfFilled n, ∀ y,
      evalRealCircuit P y (embedQubitClean a x.1) =
      if y = embedQubitClean a x.1 then
        ((Real.sqrt (dimHF n : ℝ)) : ℂ) * ψ.vec x else 0)
    (y : Fin (n+a) → Bool) :
    branch (n := n) C (C.reverse ++ (U ++ P)) t y =
      (Real.sqrt (success n) : ℂ) * cleanAmp ψ a y := by
  rw [branch_eq _ _ _ _ _ hc ht, cleanAmp, Finset.mul_sum, ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [evalRealCircuit_append, evalRealCircuit_of_classical U hu, Matrix.mul_apply]
  simp only [Matrix.of_apply, he, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, hp, scale]
  split <;> push_cast <;> ring

end WUP.FermionicPool.ShortUnrank


