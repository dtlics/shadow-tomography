import WUP.PauliTomography.UniformPilotArithmetic
import WUP.PauliTomography.UniformAssignments

/-! # A single input-independent program for all M pilot rows -/
namespace WUP.PauliTomography.UniformPilot
open WUP.Foundations

def col (e V : ℕ) (count : NatExpr) (j : Fin 3) : NatExpr :=
  if j = 0 then active e V count else
  if j = 1 then numerator V count else magnitude e V count

def target {n V : ℕ} (e : ℕ) (hV : 0 < V) (P : PauliString n)
    (outs : Fin V → Fin n → Qubit × Qubit) (j : Fin 3) : ℕ :=
  if j = 0 then (detPilotActive e (bellTallyRat hV P outs)).toNat else
  if j = 1 then (bellTallyInt P outs).toNat else pilotMagNat e V (bellTallyInt P outs)

def indices (M : ℕ) : List (Fin 3 × Fin M) :=
  (List.finRange (3*M)).map finProdFinEquiv.symm

def program (n M e V labels bell out : ℕ) : NatProgram :=
  NatProgram.writes (indices M) (fun ij => out + (finProdFinEquiv ij).val)
    (fun ij => col e V (dynCount n (labels+ij.2.val*n) V bell) ij.1)

theorem program_cost (n M e V labels bell out : ℕ) :
    NatProgram.cost (program n M e V labels bell out) ≤
      (3*M)*(12 + V*(3 + 25*n)) := by
  have hl : (indices M).length = 3*M := by simp [indices]
  unfold program
  refine le_trans (NatProgram.writes_cost _ _ _ (K := 12 + V*(3 + 25*n)) ?_) (by rw [hl])
  intro ij
  have hs := (dynCount_bounds n (labels + ij.2.val*n) V bell).1
  simp only [col]
  split_ifs <;> simp only [active, scaled, numerator, magnitude, NatExpr.size] <;> omega

theorem program_spec {n M e V labels bell out N : ℕ} {m : ℕ → ℕ}
    {P : Fin M → PauliString n} {outs : Fin V → Fin n → Qubit × Qubit}
    (hV : 0 < V) (hl : pauliMemSpec P labels m) (hb : BellRows m bell outs)
    (hlb : labels + M*n ≤ out) (hbb : bell + V*(2*n) ≤ out) (ho : out + 3*M ≤ N) :
    let p := program n M e V labels bell out
    NatProgram.Fits N (pilotPeak e V) p m ∧
      (∀ j, j < out ∨ out + 3*M ≤ j → NatProgram.run p m j = m j) ∧
      ∀ i : Fin M, ∀ j : Fin 3, NatProgram.run p m (out + (j.val*M + i.val)) =
        target e hV (P i) outs j := by
  have hu : (indices M).Nodup := (List.nodup_finRange _).map finProdFinEquiv.symm.injective
  have hi : Function.Injective (fun ij : Fin 3 × Fin M => out + (finProdFinEquiv ij).val) :=
    fun _ _ he => finProdFinEquiv.injective (Fin.ext (Nat.add_left_cancel he))
  have ha : ∀ ij : Fin 3 × Fin M, out ≤ out + (finProdFinEquiv ij).val ∧
      out + (finProdFinEquiv ij).val < N := by
    intro ij; have := (finProdFinEquiv ij).isLt; omega
  have he : ∀ ij : Fin 3 × Fin M, ∀ s : ℕ → ℕ, (∀ j < out, s j = m j) →
      let a := col e V (dynCount n (labels+ij.2.val*n) V bell) ij.1
      a.eval s = target e hV (P ij.2) outs ij.1 ∧ a.peak s ≤ pilotPeak e V ∧ a.span ≤ N := by
    rintro ⟨j,i⟩ s hs
    have hi' := Nat.mul_le_mul_right n i.isLt
    rw [Nat.succ_mul] at hi'
    have hr : PauliRow s (labels+i.val*n) (P i) := by
      intro k
      rw [hs _ (by omega)]
      exact pauliRow_of_memSpec hl i k
    have hrows : BellRows s bell outs := by
      intro v k
      have hv' := Nat.mul_le_mul_right (2*n) v.isLt
      rw [Nat.succ_mul] at hv'
      rw [hs _ (by omega), hs _ (by omega)]
      exact hb v k
    obtain ⟨ht,hc,hp⟩ := dynCount_spec hr hrows
    obtain ⟨hn,hm,hg,hpn,hpm,hpg⟩ := arithmetic_spec e ht hc hp
    have hsp := (dynCount_bounds n (labels+i.val*n) V bell).2
    rw [threshold_correct e hV] at hm
    dsimp only [col, target]
    split_ifs
    · exact ⟨hm,hpm,by simp only [active, scaled, numerator, NatExpr.span]; omega⟩
    · exact ⟨hn,hpn,by simp only [numerator, NatExpr.span]; omega⟩
    · exact ⟨hg,hpg,by simp only [magnitude, scaled, numerator, NatExpr.span]; omega⟩
  obtain ⟨hf,hm,hv⟩ := NatProgram.writes_spec (indices M) _ _ _ hu hi ha he
  refine ⟨hf,fun j hj => hm j (fun i _ => ?_),fun i j => ?_⟩
  · have := (finProdFinEquiv i).isLt; omega
  · have hmem : (j,i) ∈ indices M :=
      List.mem_map.mpr ⟨finProdFinEquiv (j,i),by simp,Equiv.symm_apply_apply _ _⟩
    rw [show j.val*M + i.val = (finProdFinEquiv (j,i)).val by
      change j.val*M + i.val = i.val + M*j.val
      ring]
    exact hv (j,i) hmem

end WUP.PauliTomography.UniformPilot
