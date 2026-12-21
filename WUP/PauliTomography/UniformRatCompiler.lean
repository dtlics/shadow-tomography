import WUP.PauliTomography.UniformRatBound
import WUP.PauliTomography.UniformNatCompiler

/-! Compile the three words of an unreduced rational. Each subsequent
evaluation starts above the results of all earlier evaluations. -/

namespace WUP.PauliTomography.RatExpr
open WUP.Foundations NatExpr

variable {R M W : ℕ}

def compile (R M W : ℕ) (e : RatExpr) : SRamProg (R+1) M W :=
  .seq (e.num.pos.compile R M W 0)
    (.seq (e.num.neg.compile R M W 1) (e.den.compile R M W 2))

def Holds (q : RatPair) (s t : SRamState (R+1) M W) : Prop :=
  t.mem = s.mem ∧ t.coinIdx = s.coinIdx ∧
    ((t.regs (slot R 0)).val : ℤ) - ((t.regs (slot R 1)).val : ℤ) = q.num ∧
    (t.regs (slot R 2)).val = q.den

private lemma eq_read {s t : SRamState (R+1) M W} (h : t.mem = s.mem) (j : ℕ) :
    t.readMemNat j = s.readMemNat j := by simp [SRamState.readMemNat, h]

theorem compile_bounded (e : RatExpr) (mem : ℕ → ℕ) (cs : ℕ → Bool)
    (st : SRamState (R+1) M W) (hx : ∀ j, j < e.span → (st.readMemNat j).val = mem j)
    (hi : e.size ≤ R) (hw : 1 ≤ W) (hs : e.span < 2^W) (hp : e.peak mem < 2^W)
    {q : RatPair} (he : e.Rep mem q) :
    Holds q st (execSRam (e.compile R M W) cs st).1 := by
  simp only [peak, IntExpr.peak, max_lt_iff] at hp
  simp only [span, IntExpr.span, max_lt_iff] at hs hx
  unfold size IntExpr.size at hi
  have hpos := e.num.pos.size_pos
  have hneg := e.num.neg.size_pos
  let s := (execSRam (e.num.pos.compile R M W 0) cs st).1
  let t := (execSRam (e.num.neg.compile R M W 1) cs s).1
  let u := (execSRam (e.den.compile R M W 2) cs t).1
  have ha : NatExpr.Holds 0 (e.num.pos.eval mem) st s :=
    e.num.pos.compile_bounded mem cs st (fun j hj => hx j (by omega)) 0 (by omega) hw hs.1.1 hp.1.1
  have hb : NatExpr.Holds 1 (e.num.neg.eval mem) s t :=
    e.num.neg.compile_bounded mem cs s
      (fun j hj => (congrArg Fin.val (eq_read ha.1 j)).trans (hx j (by omega)))
      1 (by omega) hw hs.1.2 hp.1.2
  have hc : NatExpr.Holds 2 (e.den.eval mem) t u :=
    e.den.compile_bounded mem cs t
      (fun j hj => (congrArg Fin.val (eq_read (hb.1.trans ha.1) j)).trans (hx j (by omega)))
      2 (by omega) hw hs.2 hp.2
  change Holds q st u
  refine ⟨hc.1.trans (hb.1.trans ha.1), hc.2.1.trans (hb.2.1.trans ha.2.1), ?_, hc.2.2.1.trans he.2⟩
  rw [hc.2.2.2 0 (by decide), hc.2.2.2 1 (by decide), hb.2.2.2 0 (by decide), ha.2.2.1, hb.2.2.1]
  exact he.1

theorem compile_resources (e : RatExpr) (R M W : ℕ) :
    sramMaxCoins (e.compile R M W) = 0 ∧
    sramWorstBitOps (e.compile R M W) ≤ e.size * unitCost M W ∧
    syntaxNodes (e.compile R M W) ≤ 7 * e.size + 2 := by
  obtain ⟨ca, wa, sa⟩ := e.num.pos.compile_resources R M W 0
  obtain ⟨cb, wb, sb⟩ := e.num.neg.compile_resources R M W 1
  obtain ⟨cc, wc, sc⟩ := e.den.compile_resources R M W 2
  simp only [compile, sramMaxCoins, sramWorstBitOps, syntaxNodes, size, IntExpr.size,
    Nat.add_mul, ca, cb, cc]
  refine ⟨trivial, ?_, ?_⟩ <;> omega

end WUP.PauliTomography.RatExpr
