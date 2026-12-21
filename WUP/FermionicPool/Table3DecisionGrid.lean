import WUP.FermionicPool.Table3CliffordCore

/-! # Exact signed counts in the published partition estimator

The support proof applies to every ideal transcript, including zero-probability
outcomes. No separation assumption at the pruning boundary is needed.
-/
namespace WUP.FermionicPool
open WUP.Foundations AdaptiveBatchProtocol
noncomputable section

variable {n B : ℕ} {A C : Type}

private lemma decisionBindAll (P : AdaptiveBatchProtocol (QubitVec n) A B)
    (f : A → AdaptiveBatchProtocol (QubitVec n) C B) (E : C → Prop)
    (h : ∀ t : P.Transcript, ∀ s : (f (transcriptOut t)).Transcript, E (transcriptOut s)) :
    ∀ t : (protocolBind P f).Transcript, E (transcriptOut t) := by
  induction P with
  | halt a => exact h PUnit.unit
  | step k hk m hm Λ next ih =>
    intro ⟨y,t⟩
    exact ih y (fun u => h ⟨y,u⟩) t

private lemma decisionMapAll (P : AdaptiveBatchProtocol (QubitVec n) A B)
    (f : A → C) (E : C → Prop)
    (h : ∀ t : P.Transcript, E (f (transcriptOut t))) :
    ∀ t : (protocolMap f P).Transcript, E (transcriptOut t) :=
  decisionBindAll P (fun x => .halt (f x)) E (fun t _ => h t)

private lemma decisionSeqAll {r : ℕ} (P : Fin r → AdaptiveBatchProtocol (QubitVec n) A B)
    (E : A → Prop) (h : ∀ i (t : (P i).Transcript), E (transcriptOut t)) :
    ∀ t : (protocolSeqFin P).Transcript, ∀ i, E (transcriptOut t i) := by
  induction r with
  | zero => exact fun _ i => Fin.elim0 i
  | succ r ih =>
    rw [protocolSeqFin]
    refine decisionBindAll _ _ (fun x : Fin (r+1) → A => ∀ i, E (x i)) ?_
    intro t
    refine decisionMapAll _ _ (fun x : Fin (r+1) → A => ∀ i, E (x i)) ?_
    intro u i
    cases i using Fin.cases with
    | zero => simpa only [Fin.cons_zero] using h 0 t
    | succ i =>
      simpa only [Fin.cons_succ] using
        ih (fun j => P j.succ) (fun j => h j.succ) u i

def SignedCount (shots : ℕ) (x : ℝ) : Prop :=
  ∃ z : ℤ, z.natAbs ≤ shots ∧ x = (shots : ℝ)⁻¹ * (z : ℝ)

lemma signedCount_zero (shots : ℕ) : SignedCount shots 0 := ⟨0, by simp, by simp⟩

lemma signedCount_shiftedGroup {k shots : ℕ} (H : FermionicObjective n) (i : Fin (2*n))
    (G : Fin k → Finset (Fin (2*n))) (r : Fin k)
    (outcomes : Fin shots → Fin (Fintype.card (H.ι × (Fin k → Bool)))) :
    SignedCount shots ((shots : ℝ)⁻¹ *
      ∑ t : Fin shots, shiftedGroupSample H i G r (outcomes t)) := by
  let z := fun t => ⌊shiftedGroupSample H i G r (outcomes t)⌋
  have he (t : Fin shots) : (z t : ℝ) = shiftedGroupSample H i G r (outcomes t) := by
    unfold z shiftedGroupSample
    dsimp only
    split_ifs <;> norm_num
  refine ⟨∑ t, z t, ?_, by push_cast; simp only [he]⟩
  have hb : |((∑ t, z t : ℤ) : ℝ)| ≤ (shots : ℝ) := by
    rw [Int.cast_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _t : Fin shots, (1 : ℝ) := by
        exact Finset.sum_le_sum fun t _ => by rw [he]; exact abs_le.mpr (shiftedGroupSample_bounds H i G r _)
      _ = _ := by simp
  rw [← Int.cast_abs, Int.abs_eq_natAbs] at hb
  exact_mod_cast hb


theorem measurePartitionProtocol_signedCount (H : FermionicObjective n) (i : Fin (2*n))
    (hi : 0 < H.commonWeight i) {S : Finset (Finset (Fin (2*n)))} (hS : S ⊆ triplesAt n i)
    (P : TriplePartition n S) (shots : ℕ) (hs : 0 < shots) :
    ∀ t : (measurePartitionProtocol H i hi hS P shots hs).Transcript,
      ∀ e, SignedCount shots (transcriptOut t e) := by
  unfold measurePartitionProtocol
  refine decisionMapAll _ _ (fun x : Finset (Fin (2*n)) → ℝ => ∀ e, SignedCount shots (x e)) ?_
  intro t e
  dsimp only
  split_ifs with h
  · refine decisionSeqAll _ (fun x : Finset (Fin (2*n)) → ℝ => ∀ e, SignedCount shots (x e)) ?_ t (Classical.choose h) e
    intro g
    refine decisionMapAll _ _ (fun x : Finset (Fin (2*n)) → ℝ => ∀ e, SignedCount shots (x e)) ?_
    intro u a
    split_ifs
    · exact signedCount_shiftedGroup H i _ _ _
    · exact signedCount_zero shots
  · exact signedCount_zero shots

/-- A common denominator means rounding to an integer is exact on the full
support, including ties and negative counts. -/
lemma SignedCount.recover {shots : ℕ} (hs : 0 < shots) {x : ℝ} (h : SignedCount shots x) :
    ⌊(shots : ℝ) * x⌋.natAbs ≤ shots ∧
    |x| = (shots : ℝ)⁻¹ * (⌊(shots : ℝ) * x⌋.natAbs : ℝ) := by
  obtain ⟨z, hz, rfl⟩ := h
  rw [← mul_assoc, mul_inv_cancel₀ (by positivity : (shots : ℝ) ≠ 0), one_mul, Int.floor_intCast]
  refine ⟨hz, ?_⟩
  rw [abs_mul, abs_of_pos (by positivity : 0 < (shots : ℝ)⁻¹), ← Int.cast_abs, Int.abs_eq_natAbs]
  simp

end
end WUP.FermionicPool



