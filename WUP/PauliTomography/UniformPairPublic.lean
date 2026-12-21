import WUP.PauliTomography.UniformPairScheduleProgram
import WUP.PauliTomography.UniformPublic

/-! Packed-row preprocessing for the paired schedule. The sorted labels,
reverse indices and rank survive the final schedule writes. -/
namespace WUP.PauliTomography.UniformPair
open WUP.Foundations NatProgram UniformPublic
variable {n M E F Λ : ℕ} {P : Fin M → PauliString n} {m : ℕ → ℕ}

def program (n M E F Λ : ℕ) : NatProgram :=
  prepare n M E F Λ ++
    Selector.program (layout n M) (schedAt n M) (bound n M E F Λ)

def cells (n M : ℕ) := schedAt n M + 24
def power (n M E F Λ : ℕ) := (bound n M E F Λ)^Selector.degree
def work (n M E F Λ : ℕ) := preparationCost n M + power n M E F Λ

theorem program_cost (n M E F Λ : ℕ) : cost (program n M E F Λ) ≤ work n M E F Λ := by
  rw [program,cost_append]
  exact Nat.add_le_add (prepare_cost _ _ _ _ _)
    (Selector.program_cost _ _ _ (by unfold bound; omega))

lemma bound_le_power : bound n M E F Λ ≤ power n M E F Λ := by
  have h : 1 ≤ bound n M E F Λ := by unfold bound; omega
  exact le_self_pow₀ h (by unfold Selector.degree; omega)


structure Ready (P : Fin M → PauliString n) (E F Λ : ℕ) (m : ℕ → ℕ) : Prop extends Ranked P m where
  args : ∀ i, m (layout n M i) = (params P E F Λ).read i
  values : ∀ i : Fin 24, m (schedAt n M + i.val) = UniformPair.output (params P E F Λ) i

theorem program_spec (P : Fin M → PauliString n) (E F Λ : ℕ) :
    let p := program n M E F Λ
    Fits (cells n M) (2^(power n M E F Λ)) p (packed P) ∧
    Ready P E F Λ (run p (packed P)) := by
  let N := cells n M
  let B := bound n M E F Λ
  let t := run (prepare n M E F Λ) (packed P)
  have hn : schedAt n M ≤ N := Nat.le_add_right _ _
  obtain ⟨hf,hr,ha⟩ := prepare_spec (packed_spec P) E F Λ hn
  have hv := valid P E F Λ
  have hl : ∀ i, layout n M i < schedAt n M := fun i => Nat.add_lt_add_left i.isLt _
  have ht : ∀ i, t i ≤ B := bounded hf (fun i =>
    (packed_lt P i).le.trans ((by decide : 4 ≤ 65536).trans hv.big))
  obtain ⟨hg,hkeep,hout⟩ := Selector.program_spec (layout n M) t hv hl ha
    (fun i _ => ht i) (le_refl (cells n M))
  simp only [program,fits_append,run_append]
  exact ⟨⟨extend hf le_rfl (bound_le_power.trans Nat.lt_two_pow_self.le),hg⟩,
    ⟨hr.restrict (fun j hj => hkeep j (hj.trans_le (Nat.le_add_right _ _))),
      fun i => (hkeep _ (hl i)).trans (ha i),hout⟩⟩


lemma Ready.congr {t : ℕ → ℕ} (h : Ready P E F Λ m)
    (he : ∀ j < cells n M, t j = m j) : Ready P E F Λ t := by
  have ha : argsAt n M ≤ cells n M := by unfold cells schedAt; omega
  refine ⟨h.toRanked.restrict (fun j hj => he j (hj.trans_le ha)),fun i => ?_,fun i => ?_⟩
  · exact (he _ (by unfold layout cells schedAt; omega)).trans (h.args i)
  · exact (he _ (Nat.add_lt_add_left i.isLt _)).trans (h.values i)

def bits (n M E F Λ : ℕ) := cells n M + power n M E F Λ + 1

def compiled (n M E F Λ : ℕ) :=
  NatProgram.compile (work n M E F Λ) (cells n M) (bits n M E F Λ) (program n M E F Λ)

def initial (P : Fin M → PauliString n) (E F Λ : ℕ) :=
  sramInitState (work n M E F Λ + 1) (cells n M) (bits n M E F Λ)
    (fun i => sramWrap _ (packed P i.val))

def final (P : Fin M → PauliString n) (E F Λ : ℕ) (cs : ℕ → Bool) (j : ℕ) :=
  ((sramFinalState (compiled n M E F Λ) cs (initial P E F Λ)).readMemNat j).val


/-- End-to-end structural execution on the public inputs. No memory words
other than the original packed Pauli list are supplied to the program. -/
theorem compiled_spec (P : Fin M → PauliString n) (E F Λ : ℕ) (cs : ℕ → Bool) :
    let p := compiled n M E F Λ
    Ready P E F Λ (final P E F Λ cs) ∧
    sramMaxCoins p = 0 ∧ NatExpr.syntaxNodes p ≤ 7*work n M E F Λ + 1 ∧
    sramWorstBitOps p ≤ work n M E F Λ *
      (40 * (sramAddrWidth (cells n M) + bits n M E F Λ + 1)^2) := by
  let N := cells n M
  let W := bits n M E F Λ
  let R := work n M E F Λ
  let q := program n M E F Λ
  obtain ⟨hf,h⟩ := program_spec P E F Λ
  have hc := program_cost n M E F Λ
  have hw : N < 2^W := Nat.lt_of_le_of_lt (by unfold N W bits; omega) Nat.lt_two_pow_self
  have hh : 2^power n M E F Λ < 2^W :=
    Nat.pow_lt_pow_right (by decide) (by unfold W bits; omega)
  have hx (j : ℕ) (hj : j < N) : ((initial P E F Λ).readMemNat j).val = packed P j := by
    have hn : 0 < N := Nat.zero_lt_of_lt hj
    have hp := (packed_lt P j).trans_le (show 4 ≤ 2^W by unfold N cells at hw; omega)
    change ((sramInitState (R+1) N W (fun i => sramWrap W (packed P i.val))).readMemNat j).val = _
    simp only [sramInitState,SRamState.readMemNat,dite_eq_left hn,
      Nat.mod_eq_of_lt hj,sramWrap,Nat.mod_eq_of_lt hp]

  have he := compile_spec q _ cs (initial P E F Λ) hx hf hc hw hh
  obtain ⟨hz,hcost⟩ := compile_cost q R N W
  exact ⟨h.congr he,hz,(compile_nodes q R N W).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left 7 hc) 1),
    hcost.trans (Nat.mul_le_mul hc (NatExpr.unitCost_le N W))⟩

end WUP.PauliTomography.UniformPair
