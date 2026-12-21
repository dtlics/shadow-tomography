import WUP.PauliTomography.UniformSignVote
import WUP.PauliTomography.UniformNatProgramCompiler

namespace WUP.PauliTomography.UniformPilot
open WUP.Foundations WUP.WeakMeasurement

def votePeak (E V L : ℕ) := 5*(E+3)*(V*L+1)

lemma signVote_peak {E V L : ℕ} {mem : ℕ → ℕ} {c a : NatExpr}
    (hc : c.peak mem ≤ E+3) (ha : a.peak mem ≤ V*L) :
    (signVote E V L c a).peak mem ≤ votePeak E V L := by
  have h1 := (c.eval_le_peak mem).trans hc
  have h2 := (a.eval_le_peak mem).trans ha
  have h3 := Nat.mul_le_mul h1 h2
  have h4 := Nat.mul_le_mul_left (V*L) h1
  have h5 := Nat.mul_le_mul_left E h2
  have hp : votePeak E V L = E*(V*L) + 4*((E+3)*(V*L)) + (3*(V*L)+5*E+15) := by
    unfold votePeak; ring
  have h6 : (V*L)*c.eval mem ≤ (E+3)*(V*L) := h4.trans_eq (Nat.mul_comm _ _)
  have h7 : E*(V*L) ≤ (E+3)*(V*L) := Nat.mul_le_mul_right _ (by omega)
  simp only [signVote, NatExpr.peak, NatExpr.eval, max_le_iff, Nat.mul_assoc 2, Nat.mul_assoc 4]
  split <;> omega

def voteSize (n E V L : ℕ) := 20 + 2*(E*(3+25*n)) + 2*(V*(2+L*2))

def rawVote (n m E V L labels bell base q : ℕ) :=
  signVote E V L (dynCount n labels E bell) (signTally m V L base q)

lemma rawVote_size (n m E V L labels bell base q : ℕ) :
    (rawVote n m E V L labels bell base q).size ≤ voteSize n E V L := by
  have hc := (dynCount_bounds n labels E bell).1
  have ha : (signTally m V L base q).size ≤ 1+V*((1+L*(1+1))+1) :=
    total_size _ (fun _ => total_size _ (fun _ => le_rfl))
  simp only [rawVote, signVote, NatExpr.size, voteSize]
  rw [show 1+L*(1+1)+1 = 2+L*2 by omega] at ha
  omega

lemma rawVote_fit {n m k E V L labels bell base : ℕ} {mem : ℕ → ℕ}
    {reads : Fin V → Fin L → SlotOutcome m k} {P : PauliString n}
    {outs : Fin E → Fin n → Qubit × Qubit} (q : Fin m)
    (hp : PauliRow mem labels P) (hb : BellRows mem bell outs) (hs : SignRows mem base reads) :
    let a := rawVote n m E V L labels bell base q.val
    a.peak mem ≤ votePeak E V L ∧
      a.span ≤ max (max (labels+n) (bell+E*(2*n))) (base+V*L*m) := by
  have hc := (dynCount_bounds n labels E bell).2
  obtain ⟨ha,ht⟩ := signTally_bound hs q
  refine ⟨signVote_peak (dynCount_spec hp hb).2.2 ha,?_⟩
  simp only [rawVote, signVote, NatExpr.span, max_le_iff]; omega



def voteProgram (n m E V L labels bell base dst : ℕ) : NatProgram :=
  NatProgram.writes (List.finRange m) (fun q => dst+q.val)
    (fun q => rawVote n m E V L (labels+q.val*n) bell base q.val)

def voteRegs (n m E V L : ℕ) := m*(voteSize n E V L+1)
def voteWidth (N E V L : ℕ) := N+votePeak E V L

theorem voteProgram_cost (n m E V L labels bell base dst : ℕ) :
    NatProgram.cost (voteProgram n m E V L labels bell base dst) ≤ voteRegs n m E V L := by
  unfold voteProgram voteRegs
  refine le_trans (NatProgram.writes_cost _ _ _ (K := voteSize n E V L+1) ?_) (by simp)
  intro i
  exact Nat.add_le_add_right (rawVote_size ..) _

theorem voteProgram_spec {n m k E V L labels bell base dst N : ℕ} {mem : ℕ → ℕ}
    {reads : Fin V → Fin L → SlotOutcome m k} {P : Fin m → PauliString n}
    {outs : Fin E → Fin n → Qubit × Qubit} (hE : 0 < E)
    (hp : pauliMemSpec P labels mem) (hb : BellRows mem bell outs) (hs : SignRows mem base reads)
    (hl : labels + m*n ≤ dst) (hbell : bell + E*(2*n) ≤ dst)
    (hr : base + V*L*m ≤ dst) (ho : dst+m ≤ N) :
    let p := voteProgram n m E V L labels bell base dst
    NatProgram.Fits N (votePeak E V L) p mem ∧
      ∀ q : Fin m, NatProgram.run p mem (dst+q.val) =
        (detVoteSignBool (bellTallyRat hE (P q) outs) reads q).toNat := by
  have hi : Function.Injective (fun q : Fin m => dst+q.val) :=
    fun _ _ he => Fin.ext (Nat.add_left_cancel he)
  have ha (q : Fin m) : dst ≤ dst+q.val ∧ dst+q.val < N := by omega
  have he : ∀ q : Fin m, ∀ s : ℕ → ℕ, (∀ j < dst, s j = mem j) →
      let a := rawVote n m E V L (labels+q.val*n) bell base q.val
      a.eval s = (detVoteSignBool (bellTallyRat hE (P q) outs) reads q).toNat ∧
      a.peak s ≤ votePeak E V L ∧ a.span ≤ N := by
    intro q s h
    have hq := Nat.mul_le_mul_right n q.isLt
    rw [Nat.succ_mul] at hq
    have h1 : PauliRow s (labels+q.val*n) (P q) := by
      intro i
      rw [h _ (by omega)]
      exact pauliRow_of_memSpec hp q i
    have h2 : BellRows s bell outs := by
      intro v i
      have hv := Nat.mul_le_mul_right (2*n) v.isLt
      rw [Nat.succ_mul] at hv
      rw [h _ (by omega), h _ (by omega)]
      exact hb v i
    have h3 : SignRows s base reads := by
      intro v t i
      have hv := Nat.mul_le_mul_right L v.isLt
      rw [Nat.succ_mul] at hv
      have ht := Nat.mul_le_mul_right m (show v.val*L+t.val+1 ≤ V*L by omega)
      rw [Nat.succ_mul] at ht
      rw [h _ (by omega)]
      exact hs v t i
    have hf := rawVote_fit q h1 h2 h3
    exact ⟨rawVote_correct q hE h1 h2 h3,hf.1,hf.2.trans (by omega)⟩
  obtain ⟨hf,_,hv⟩ := NatProgram.writes_spec (List.finRange m) _ _ _ (List.nodup_finRange m) hi ha he
  exact ⟨hf,fun i => hv i (by simp)⟩

def voteMachine (n m E V L labels bell base dst N : ℕ) :
    SRamProg (voteRegs n m E V L + 1) N (voteWidth N E V L) :=
  NatProgram.compile (voteRegs n m E V L) N (voteWidth N E V L)
    (voteProgram n m E V L labels bell base dst)

theorem voteMachine_cost (n m E V L labels bell base dst N : ℕ) :
    let a := voteMachine n m E V L labels bell base dst N
    sramMaxCoins a = 0 ∧ NatExpr.syntaxNodes a ≤ 7 * voteRegs n m E V L + 1 ∧
    sramWorstBitOps a ≤ voteRegs n m E V L * (40 * (N + voteWidth N E V L + 2)^2) := by
  let p := voteProgram n m E V L labels bell base dst
  have hc : NatProgram.cost p ≤ voteRegs n m E V L := voteProgram_cost ..
  have ha : sramAddrWidth N ≤ N + 1 := by
    have : Nat.clog 2 N ≤ N := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
    unfold sramAddrWidth; omega
  have hr := NatProgram.compile_cost p (voteRegs n m E V L) N (voteWidth N E V L)
  refine ⟨hr.1, (NatProgram.compile_nodes p _ _ _).trans (by omega),hr.2.trans ?_⟩
  apply Nat.mul_le_mul hc
  refine (NatExpr.unitCost_le _ _).trans ?_
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

theorem voteMachine_spec {n m k E V L labels bell base dst N : ℕ}
    {reads : Fin V → Fin L → SlotOutcome m k} {P : Fin m → PauliString n}
    {outs : Fin E → Fin n → Qubit × Qubit} (hE : 0 < E)
    (st : SRamState (voteRegs n m E V L + 1) N (voteWidth N E V L)) (cs : ℕ → Bool)
    (hp : pauliMemSpec P labels (fun j => (st.readMemNat j).val))
    (hb : BellRows (fun j => (st.readMemNat j).val) bell outs)
    (hs : SignRows (fun j => (st.readMemNat j).val) base reads)
    (hl : labels + m*n ≤ dst) (hbell : bell + E*(2*n) ≤ dst)
    (hr : base + V*L*m ≤ dst) (ho : dst+m ≤ N) :
    let a := voteMachine n m E V L labels bell base dst N
    ∀ q : Fin m, ((sramFinalState a cs st).readMemNat (dst+q.val)).val =
        (detVoteSignBool (bellTallyRat hE (P q) outs) reads q).toNat := by
  obtain ⟨hf,hv⟩ := voteProgram_spec hE hp hb hs hl hbell hr ho
  have hn : N < 2^voteWidth N E V L := Nat.lt_two_pow_self.trans_le
    (Nat.pow_le_pow_right (by decide) (by unfold voteWidth; omega))
  have hh : votePeak E V L < 2^voteWidth N E V L := Nat.lt_two_pow_self.trans_le
    (Nat.pow_le_pow_right (by decide) (by unfold voteWidth; omega))
  have h := NatProgram.compile_spec (R := voteRegs n m E V L) _ _ cs st (fun _ _ => rfl) hf
    (voteProgram_cost ..) hn hh
  exact fun q => (h (dst+q.val) (by omega)).trans (hv q)

end WUP.PauliTomography.UniformPilot
