import WUP.FermionicPool.ShortUnrankComposeCore

noncomputable section
namespace WUP.FermionicPool.ShortUnrank

open BigOperators Finset WUP.Foundations WUP.LowerBounds
open scoped Matrix

/-- The actual prefix circuit on the same register as the continuation.
The measurement is made after the comparator and before any reversal. -/
theorem measurement {n Q : ℕ} (hq : total n ≤ Q) (C : List (RealGate Q)) (t : Fin Q)
    (hc : ∀ g ∈ C, g.isClassical)
    (ht : ∀ r : ℕ, r < 2 ^ digits n →
      evalClassicalList C (input n Q r) t = decide (r < dimHF n)) :
    ∃ H : List (RealGate Q), H.length = (hadamardLayer (digits n)).length + C.length ∧
      (∑ z : Fin Q → Bool, if z t then ‖evalRealCircuit H z (fun _ => false)‖^2 else 0) =
        success n ∧
      ∀ R y, branch (n := n) C R t y = ∑ z : Fin Q → Bool,
        if z t then evalRealCircuit R y z * evalRealCircuit H z (fun _ => false) else 0 := by
  classical
  have hm := digits_le n
  unfold total at hq
  let f : Fin (digits n) → Fin Q := fun i => ⟨n+i.val, by omega⟩
  have hf : Function.Injective f := by
    intro i j he
    have := congrArg Fin.val he
    simp only [f] at this
    exact Fin.ext (by omega)
  have restore (s : Fin (digits n) → Bool) : place n Q s ∘ f = s := by
    funext i
    simp [place,f]
  let A := (hadamardLayer (digits n)).map (liftRealGate f hf)
  let amp := fun s => evalRealCircuit (hadamardLayer (digits n)) s (fun _ => false)
  have hA (u : Fin Q → Bool) : evalRealCircuit A u (fun _ => false) =
      ∑ s : Fin (digits n) → Bool, if u = place n Q s then amp s else 0 := by
    unfold A
    rw [lift_eval]
    by_cases h : ∀ i : Fin Q, (∀ j, f j ≠ i) → u i = false
    · have he : u = place n Q (u ∘ f) := by
        funext i
        unfold place
        split
        · rename_i hi
          exact congrArg u (Fin.ext (by dsimp [f]; omega))
        · rename_i hi
          apply h
          intro j hj
          have := congrArg Fin.val hj
          simp only [f] at this
          omega
      rw [ite_eq_left h, Finset.sum_eq_single (u ∘ f), ite_eq_left he]
      · rfl
      · intro s _ hs
        exact ite_eq_right fun hu => hs ((restore s).symm.trans (congrArg (· ∘ f) hu.symm))
      · simp
    · rw [ite_eq_right h]
      symm
      apply Finset.sum_eq_zero
      intro s _
      apply ite_eq_right
      intro hu
      apply h
      intro i hi
      rw [hu]
      unfold place
      split
      · rename_i hj
        exact False.elim (hi ⟨i.val-n,hj.2⟩ (Fin.ext (by dsimp [f]; omega)))
      · rfl
  have hH (z : Fin Q → Bool) : evalRealCircuit (A ++ C) z (fun _ => false) =
      ∑ s : Fin (digits n) → Bool, evalRealCircuit C z (place n Q s) * amp s := by
    rw [evalRealCircuit_append, Matrix.mul_apply]
    simp_rw [hA, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp [mul_ite]
  refine ⟨A ++ C, by simp [A], ?_, ?_⟩
  · let e := fun s => evalClassicalList C (place n Q s)
    have hinj : Function.Injective e := by
      intro s u he
      have hv := congrArg (evalClassicalList C.reverse) he
      simp only [e,evalClassicalList_reverse] at hv
      exact (restore s).symm.trans ((congrArg (· ∘ f) hv).trans (restore u))
    have hsq (z : Fin Q → Bool) :
        (if z t then ‖evalRealCircuit (A ++ C) z (fun _ => false)‖ ^ 2 else 0) =
          ∑ s, if z = e s then (if e s t then ‖amp s‖ ^ 2 else 0) else 0 := by
      rw [hH, evalRealCircuit_of_classical C hc]
      by_cases h : ∃ s, z = e s
      · obtain ⟨s,rfl⟩ := h
        have he (u : Fin (digits n) → Bool) : e s = e u ↔ s = u := hinj.eq_iff
        simp only [Matrix.of_apply, ← show ∀ u, e u = evalClassicalList C (place n Q u) from fun _ => rfl,
          he, ite_mul, one_mul, zero_mul]
        simp
      · have hz : ∀ s, z ≠ evalClassicalList C (place n Q s) := not_exists.mp h
        simp [hz, not_exists.mp h]
    simp_rw [hsq]
    rw [Finset.sum_comm]
    obtain ⟨_,hb,hp,_⟩ := dicke_rejection_sampling_spec n
    have he (s : Fin (digits n) → Bool) : e s t = decide (value s < dimHF n) := by
      unfold e
      rw [place_value, ht _ (readReg_lt 0 _ _ s)]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, he, decide_eq_true_eq, amp, hb]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact hp
  · intro R y
    unfold branch
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [hH]
    cases z t <;> simp [Finset.mul_sum, mul_assoc, amp]

end WUP.FermionicPool.ShortUnrank

