import WUP.Foundations.StructuralResetTrees
import WUP.PauliTomography.MainCore

noncomputable section
open scoped Classical
open Matrix WUP.Foundations

namespace WUP.Foundations.ResetEffects

/-- With no spare qubits, the only ancilla outcome is the empty string. -/
theorem word {d Y : Type} [Fintype d] [DecidableEq d] [Fintype Y] {q : ℕ}
    (e : d ≃ QubitVec q) (word : List (CliffordTGate q)) (g : d → Y)
    (P : Y → Matrix d d ℂ)
    (h : ∀ y i j, P y i j = ∑ z, star (evalCliffordTWord word (e z) (e i)) *
      (if g z = y then evalCliffordTWord word (e z) (e j) else 0)) :
    ResetEffects e P word.length q q := by
  let pack : d × QubitVec 0 ≃ QubitVec q :=
    { toFun := fun p => e p.1
      invFun := fun z => (e.symm z, 0)
      left_inv := fun p => Prod.ext (e.symm_apply_apply _) (Subsingleton.elim _ _)
      right_inv := fun z => e.apply_symm_apply z }
  have hl : ResetLayout e (Equiv.refl _) pack := by
    let σ : Fin q ⊕ Fin 0 ≃ Fin q :=
      { toFun := Sum.elim id Fin.elim0
        invFun := Sum.inl
        left_inv := fun s => by cases s with
          | inl i => rfl
          | inr i => exact i.elim0
        right_inv := fun _ => rfl }
    exact ⟨σ, fun _ _ _ => rfl, fun _ _ i => i.elim0⟩
  let R : Y → Matrix d d ℂ := fun y => Matrix.of fun x z =>
    if x = z ∧ g x = y then 1 else 0
  have hr := ResetEffects.readout e R g (fun _ _ _ => rfl)
  refine (ResetEffects.pullback (P := P) pack pack (Equiv.refl _) (Equiv.refl _)
    rfl hl hl word (fun _ => R) (fun _ => hr) ?_).mono (by omega) (by omega) (by omega)
  intro y
  rw [Fintype.sum_unique, Matrix.mul_assoc]
  ext i j
  rw [h, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp [resetKraus, R, pack, Matrix.mul_apply, ite_and]

variable {d Y Z : Type} [Fintype d] [DecidableEq d] [Fintype Y] [Fintype Z]

def pad (u : Y ↪ Z) {α : Type} [Zero α] (F : Y → α) (z : Z) : α :=
  if hz : ∃ y, u y = z then F hz.choose else 0

omit [Fintype Z] in
@[simp] theorem pad_apply (u : Y ↪ Z) {α : Type} [Zero α] (F : Y → α) (y : Y) :
    pad u F (u y) = F y := by
  unfold pad
  rw [dite_eq_left (show ∃ x, u x = u y from ⟨y,rfl⟩)]
  exact congrArg F (u.injective (Exists.choose_spec (show ∃ x, u x = u y from ⟨y,rfl⟩)))

omit [Fintype Z] in
theorem pad_zero (u : Y ↪ Z) {α : Type} [Zero α] (F : Y → α) (z : Z)
    (hz : ¬ ∃ y, u y = z) : pad u F z = 0 := dite_eq_right hz

theorem pad_cert {q G Q D : ℕ} {e : d ≃ QubitVec q} {P : Y → Matrix d d ℂ}
    (p : ResetEffects e P G Q D) (u : Y ↪ Z) : ResetEffects e (pad u P) G Q D := by
  induction p with
  | readout e P g h =>
    refine .readout e _ (fun x => u (g x)) ?_
    intro z x t
    by_cases hz : ∃ y, u y = z
    · obtain ⟨y,rfl⟩ := hz
      simp [h, u.injective.eq_iff]
    · have hn : u (g x) ≠ z := fun he => hz ⟨_,he⟩
      simp [pad_zero u _ _ hz, hn]
  | mono _ hg hq hd ih => exact ih.mono hg hq hd
  | coin child _ h ih =>
    refine .coin (fun b => pad u (child b)) ih ?_
    intro z
    by_cases hz : ∃ y, u y = z
    · obtain ⟨y,rfl⟩ := hz
      simpa only [pad_apply] using h y
    · simp [pad_zero u _ _ hz]
  | pullback input output a b hz hi ho w child _ h ih =>
    refine .pullback input output a b hz hi ho w (fun o => pad u (child o)) ih ?_
    intro z
    by_cases hm : ∃ y, u y = z
    · obtain ⟨y,rfl⟩ := hm
      simp only [pad_apply, h]
    · simp [pad_zero u _ _ hm]

theorem sum_embed {α : Type} [AddCommMonoid α] (u : Y ↪ Z) (F : Z → α)
    (h : ∀ z, (¬ ∃ y, u y = z) → F z = 0) : ∑ z, F z = ∑ y, F (u y) := by
  rw [← Finset.sum_image u.injective.injOn]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro z _ hz
  exact h z (by simpa using hz)

def padPOVM (u : Y ↪ Z) (M : POVM Y d) : POVM Z d where
  mats := pad u M.mats
  nonneg := fun z => by
    by_cases hz : ∃ y, u y = z
    · obtain ⟨y,rfl⟩ := hz
      rw [pad_apply]; exact M.nonneg y
    · rw [pad_zero u _ _ hz]
  normalized := by
    rw [sum_embed u _ (pad_zero u M.mats)]
    simp only [pad_apply, M.normalized]

theorem padPOVM_mat (u : Y ↪ Z) (M : POVM Y d) :
    (fun z => ((padPOVM u M).mats z).mat) = pad u (fun y => (M.mats y).mat) := by
  funext z
  by_cases hz : ∃ y, u y = z
  · obtain ⟨y,rfl⟩ := hz
    simp [padPOVM]
  · simp [padPOVM, pad_zero u _ _ hz]

end WUP.Foundations.ResetEffects
namespace WUP.PauliTomography
open ResetEffects AdaptiveBatchProtocol
variable {n k B G Q D bits : ℕ} {Y : Type} [Fintype Y] [Nonempty Y]
    (hk : k ≤ B) (M : POVM Y (Fin k → QubitVec n)) (e : (Fin k → QubitVec n) ≃ QubitVec (k*n))
    (wires : ∃ σ : Fin k × Fin n ≃ Fin (k * n), ∀ x i j, e x (σ (i,j)) = x i j)
    (h : ResetCert e M G Q D) (hb : Fintype.card Y ≤ 2^bits)

include hk wires h hb in
theorem batch_resetExpect :
    ∃ T : ResetFreshTree n B Y, T.Bounds k G Q (bits + D) ∧ ∀ ρ f,
      T.expect ρ f = probExpect (M.measure (ρ ⊗ᴹ^ k)) f := by
  have hc : Fintype.card Y ≤ Fintype.card (QubitVec bits) := by simpa using hb
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le hc
  let s : RealizedResetStep n B :=
    ⟨k,hk,bits,padPOVM u M,G,Q,D,e,wires,by
      unfold ResetCert
      rw [padPOVM_mat]
      exact ResetEffects.pad_cert h u⟩
  refine ⟨.reset s (fun z => .halt (Function.invFun u z)), ?_, ?_⟩
  · exact ⟨le_rfl,le_rfl,le_rfl,le_rfl,fun _ => trivial⟩
  intro ρ f
  change probExpect ((padPOVM u M).measure (ρ ⊗ᴹ^ k)) (fun z => f (Function.invFun u z)) = _
  unfold probExpect
  rw [sum_embed u]
  · apply Finset.sum_congr rfl
    intro y _
    dsimp only
    rw [Function.leftInverse_invFun u.injective y]
    congr 1
    change RCLike.re (((pad u M.mats (u y)).mat * (ρ ⊗ᴹ^ k).m).trace) = _
    rw [pad_apply]; rfl
  · intro z hz
    change RCLike.re (((pad u M.mats z).mat * (ρ ⊗ᴹ^ k).m).trace) * _ = _
    simp [pad_zero u _ _ hz]

include hk wires h hb in
theorem batch_resetTree [DecidableEq Y] :
    ∃ T : ResetFreshTree n B Y, T.Bounds k G Q (bits + D) ∧ ∀ ρ,
      T.law ρ = M.measure (ρ ⊗ᴹ^ k) := by
  obtain ⟨T,b,t⟩ := batch_resetExpect hk M e wires h hb
  refine ⟨T,b,fun ρ => ?_⟩
  ext y
  have ht := t ρ (fun x => if x = y then 1 else 0)
  rw [← ResetFreshTree.probExpect_law] at ht
  simpa [probExpect] using ht

include hk wires h hb in
theorem batch_resetTreeCert :
    ResetTreeCert (.step k hk (Fintype.card Y) Fintype.card_pos
      (WUP.PauliTomography.reindexPOVM (Fintype.equivFin Y).symm M)
      (fun y => .halt ((Fintype.equivFin Y).symm y))) k G Q (bits+D) := by
  obtain ⟨T,b,t⟩ := batch_resetExpect hk M e wires h hb
  refine ⟨T,b,fun ρ f => ?_⟩
  rw [t, probExpect, probExpect, sum_transcript_step, ← Equiv.sum_comp (Fintype.equivFin Y).symm]
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ = ∑ t : PUnit, ((M.measure (ρ ⊗ᴹ^ k) ((Fintype.equivFin Y).symm i) : ℝ) *
    (ProbDistribution.constant PUnit.unit t : ℝ)) * f ((Fintype.equivFin Y).symm i)
  simp [ProbDistribution.constant]

end WUP.PauliTomography



