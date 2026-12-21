import WUP.PauliTomography.UniformRatio
import WUP.PauliTomography.UniformRatCompiler
import WUP.PauliTomography.UniformPilotRows

/-! Hardware code independent of the Pauli label and both measurement records. -/
namespace WUP.PauliTomography
open WUP.Foundations

theorem RatExpr.cost_poly (e : RatExpr) (R M W : ℕ) (h : e.size ≤ R) :
    sramMaxCoins (e.compile R M W) = 0 ∧
    sramWorstBitOps (e.compile R M W) ≤ R * (40 * (M+W+2)^2) ∧
    NatExpr.syntaxNodes (e.compile R M W) ≤ 7*R+2 := by
  obtain ⟨hc,hw,hn⟩ := e.compile_resources R M W
  refine ⟨hc,hw.trans (Nat.mul_le_mul h ?_),hn.trans (by omega)⟩
  have hs : sramAddrWidth M ≤ M+1 := by
    have : Nat.clog 2 M ≤ M := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
    unfold sramAddrWidth
    omega
  refine (NatExpr.unitCost_le M W).trans ?_
  exact Nat.mul_le_mul_left 40 (Nat.pow_le_pow_left (by omega) 2)

namespace UniformRatio

def tally (n addr V base : ℕ) : RatExpr :=
  ⟨⟨.mul (.const 2) (dynCount n addr V base), .const V⟩, .const (4*V)⟩

def ratio (n addr VJ VE baseJ baseE : ℕ) : RatExpr :=
  (tally n addr VJ baseJ).divSafe (tally n addr VE baseE)

def regs (n VJ VE : ℕ) := 140 + 10*((VJ+VE)*(3+25*n))
def width (M VJ VE : ℕ) := 1 + Nat.clog 2 (1+M+16*(VJ+1)*(VE+1))

theorem width_le (M VJ VE : ℕ) :
    width M VJ VE ≤ 2+M+16*(VJ+1)*(VE+1) := by
  have h : ∀ k : ℕ, Nat.clog 2 k ≤ k := fun k => Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  unfold width
  specialize h (1+M+16*(VJ+1)*(VE+1))
  omega

def machine (n addr VJ VE baseJ baseE M : ℕ) :
    SRamProg (regs n VJ VE + 1) M (width M VJ VE) :=
  (ratio n addr VJ VE baseJ baseE).compile (regs n VJ VE) M (width M VJ VE)

variable {n addr V VJ VE base baseJ baseE M : ℕ} {mem : ℕ → ℕ} {P : PauliString n}

theorem tally_spec {outs : Fin V → Fin n → Qubit × Qubit}
    (hV : 0 < V) (hl : PauliRow mem addr P) (h : BellRows mem base outs) :
    (tally n addr V base).Rep mem (bellTallyRat hV P outs) ∧
    (tally n addr V base).peak mem ≤ 4*(V+1) := by
  obtain ⟨hs,he,hp⟩ := dynCount_spec hl h
  refine ⟨⟨?_, rfl⟩, ?_⟩
  · simpa only [tally, IntExpr.eval, NatExpr.eval, Int.natCast_mul, Nat.cast_ofNat, bellTallyRat] using hs
  · simp only [tally, RatExpr.peak, IntExpr.peak, NatExpr.peak, NatExpr.eval]
    omega

theorem tally_bounds (n addr V base : ℕ) :
    (tally n addr V base).size ≤ 5+V*(3+25*n) ∧
    (tally n addr V base).span ≤ max (addr+n) (base+V*(2*n)) := by
  obtain ⟨hs,ha⟩ := dynCount_bounds n addr V base
  simp only [tally, RatExpr.size, IntExpr.size, NatExpr.size, RatExpr.span, IntExpr.span, NatExpr.span]
  omega

theorem ratio_size (n addr VJ VE baseJ baseE : ℕ) :
    (ratio n addr VJ VE baseJ baseE).size ≤ regs n VJ VE := by
  refine (RatExpr.size_divSafe_le _ _).trans ?_
  have hj := (tally_bounds n addr VJ baseJ).1
  have he := (tally_bounds n addr VE baseE).1
  unfold regs
  rw [Nat.add_mul]
  omega

theorem machine_resources (n addr VJ VE baseJ baseE M : ℕ) :
    let A := machine n addr VJ VE baseJ baseE M
    sramMaxCoins A = 0 ∧
    sramWorstBitOps A ≤ regs n VJ VE * (40 * (M + width M VJ VE + 2)^2) ∧
    NatExpr.syntaxNodes A ≤ 7*regs n VJ VE + 2 :=
  RatExpr.cost_poly _ _ _ _ (ratio_size n addr VJ VE baseJ baseE)


theorem machine_spec {J : Fin VJ → Fin n → Qubit × Qubit}
    {E : Fin VE → Fin n → Qubit × Qubit} (hJ : 0 < VJ) (hE : 0 < VE)
    (hl : PauliRow mem addr P) (hj : BellRows mem baseJ J) (he : BellRows mem baseE E)
    (hlM : addr+n ≤ M) (hjM : baseJ+VJ*(2*n) ≤ M) (heM : baseE+VE*(2*n) ≤ M)
    (cs : ℕ → Bool) (st : SRamState (regs n VJ VE + 1) M (width M VJ VE))
    (hx : ∀ i < M, (st.readMemNat i).val = mem i) :
    RatExpr.Holds ((bellTallyRat hJ P J).divSafe (bellTallyRat hE P E)) st
      (execSRam (machine n addr VJ VE baseJ baseE M) cs st).1 := by
  obtain ⟨hjr,hjp⟩ := tally_spec hJ hl hj
  obtain ⟨her,hep⟩ := tally_spec hE hl he
  have hs : (ratio n addr VJ VE baseJ baseE).span ≤ M :=
    (RatExpr.span_divSafe_le _ _).trans (max_le
      ((tally_bounds _ _ _ _).2.trans (max_le hlM hjM))
      ((tally_bounds _ _ _ _).2.trans (max_le hlM heM)))
  have hw : 1+M+16*(VJ+1)*(VE+1) ≤ 2^width M VJ VE := by
    unfold width
    exact (Nat.le_pow_clog (by decide : 1 < 2) _).trans (Nat.pow_le_pow_right (by decide) (by omega))
  refine RatExpr.compile_bounded _ mem cs st (fun i h => hx i (h.trans_le hs))
    (ratio_size ..) (by unfold width; omega) (by omega) ?_ (hjr.divSafe her)
  refine (RatExpr.divSafe_peak_le _ _ mem _ _ (by omega) (by omega) hjp hep).trans_lt ?_
  rw [show 4*(VJ+1)*(4*(VE+1)) = 16*(VJ+1)*(VE+1) by ring]
  omega

end UniformRatio
end WUP.PauliTomography
