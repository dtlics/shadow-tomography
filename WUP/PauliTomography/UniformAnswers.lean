import WUP.PauliTomography.UniformMajority
import WUP.PauliTomography.UniformSignBounds
import WUP.PauliTomography.UniformPilotMachine

/-! # Compiled pilot and final answer routing for the compact label array -/

namespace WUP.PauliTomography.UniformPilot
open WUP.Foundations

lemma magnitude_le {e V : ℕ} {s : ℤ} (hV : 0 < V) (hs : s.toNat ≤ V) :
    pilotMagNat e V s ≤ 2^e := by
  have hsq : pilotMagNat e V s * pilotMagNat e V s ≤ 4^e*s.toNat / V := Nat.sqrt_le _
  have h := (Nat.mul_le_mul_right V hsq).trans ((Nat.div_mul_le_self _ _).trans
    (Nat.mul_le_mul_left _ hs))
  have hs' := le_of_mul_le_mul_right h hV
  rw [show (4:ℕ)^e = 2^e * 2^e by rw [← mul_pow]; rfl] at hs'
  by_contra! hlt
  exact (not_lt_of_ge hs') (Nat.mul_self_lt_mul_self hlt)

def finalProgram (M e T pilot votesBase answers : ℕ) : NatProgram :=
  NatProgram.writes (List.finRange M) (fun i => answers+i.val)
    (fun i => answer T M pilot votesBase (2^e) i.val)

lemma finalProgram_cost (M e T pilot votesBase answers : ℕ) :
    NatProgram.cost (finalProgram M e T pilot votesBase answers) ≤ M*(14+12*T) := by
  unfold finalProgram
  refine le_trans (NatProgram.writes_cost _ _ _ (K := 14+12*T) ?_) (by simp)
  intro i
  have := answer_size T M pilot votesBase (2^e) i.val
  omega

theorem finalProgram_spec {M e T pilot votesBase answers N : ℕ} {m : ℕ → ℕ}
    {votes : Fin T → Fin M → Option Bool} {a : Fin M → Bool} {mag : Fin M → ℕ}
    (ha : ∀ i, m (pilot+i.val) = (a i).toNat)
    (hm : ∀ i, m (pilot+(2*M+i.val)) = mag i)
    (hu : ∀ i, mag i ≤ 2^e) (hv : VoteRows m votesBase votes)
    (hpb : pilot + 3*M ≤ answers) (hvb : votesBase+T*(2*M) ≤ answers)
    (ho : answers+M ≤ N) :
    let p := finalProgram M e T pilot votesBase answers
    NatProgram.Fits N (T+2*2^e+1) p m ∧
      (∀ j, j < answers ∨ answers+M ≤ j → NatProgram.run p m j = m j) ∧
      ∀ i : Fin M, NatProgram.run p m (answers+i.val) = answerVal (2^e) (a i) (mag i) votes i := by
  have inject : Function.Injective (fun i : Fin M => answers+i.val) :=
    fun _ _ he => Fin.ext (Nat.add_left_cancel he)
  have bounds (i : Fin M) : answers ≤ answers+i.val ∧ answers+i.val < N := by omega
  have hs : ∀ i : Fin M, ∀ s : ℕ → ℕ, (∀ j < answers, s j = m j) →
      let r := answer T M pilot votesBase (2^e) i.val
      r.eval s = answerVal (2^e) (a i) (mag i) votes i ∧
      r.peak s ≤ T+2*2^e+1 ∧ r.span ≤ N := by
    intro i s h
    have hh : VoteRows s votesBase votes := by
      intro t j
      have ht := Nat.mul_le_mul_right (2*M) t.isLt
      rw [Nat.succ_mul] at ht
      rw [h _ (by omega), h _ (by omega)]
      exact hv t j
    have ham := (h (pilot+i.val) (by omega)).trans (ha i)
    have hmm := (h (pilot+(2*M+i.val)) (by omega)).trans (hm i)
    have hb := answer_bound hh (2^e) i ham hmm (hu i)
    exact ⟨answer_eval hh _ i ham hmm, hb.1, hb.2.trans (by omega)⟩
  obtain ⟨hf,hg,hw⟩ := NatProgram.writes_spec (List.finRange M) _ _ _ (List.nodup_finRange M)
    inject bounds hs
  exact ⟨hf,fun j hj => hg j (fun i _ => by omega),fun i => hw i (by simp)⟩

lemma answer_decode {M T e : ℕ} {a : Bool} {mag : ℕ} (hu : mag ≤ 2^e)
    (votes : Fin T → Fin M → Option Bool) (i : Fin M) :
    ((answerVal (2^e) a mag votes i : ℝ) - (2:ℝ)^e) / (2:ℝ)^e =
    if a = false then 0 else
      (if (Finset.univ.filter fun t => votes t i = some false).card ≤
         (Finset.univ.filter fun t => votes t i = some true).card then (1:ℝ) else -1) *
        ((2:ℝ)^(-(e:ℤ)) * (((mag:ℕ):ℤ):ℝ)) := by
  unfold answerVal
  split_ifs <;> simp [Nat.cast_sub hu, _root_.zpow_neg, div_eq_mul_inv] <;> ring

/-- Reading records and producing a decoded answer is uniform over Pauli
    labels, measured pilot bits and the entire table of optional round votes. -/
def postprocess (n M e V T labels bell votesBase pilot answers : ℕ) : NatProgram :=
  program n M e V labels bell pilot ++ finalProgram M e T pilot votesBase answers

def postRegs (n M V T : ℕ) := regs n M V + M*(14+12*T)

lemma postprocess_cost (n M e V T labels bell votesBase pilot answers : ℕ) :
    NatProgram.cost (postprocess n M e V T labels bell votesBase pilot answers) ≤
      postRegs n M V T := by
  rw [postprocess,NatProgram.cost_append]
  exact Nat.add_le_add (program_cost ..) (finalProgram_cost ..)

lemma fits_raise {N H H' : ℕ} {p : NatProgram} {m : ℕ → ℕ}
    (h : NatProgram.Fits N H p m) (hh : H ≤ H') : NatProgram.Fits N H' p m := by
  induction p generalizing m with
  | nil => exact trivial
  | cons a p ih =>
    obtain ⟨i,e⟩ := a
    rw [NatProgram.Fits] at h ⊢
    exact ⟨h.1,h.2.1,h.2.2.1.trans hh,ih h.2.2.2⟩

def postPeak (e V T : ℕ) := max (pilotPeak e V) (T+2*2^e+1)

def result {M n T V : ℕ} (e : ℕ) (P : Fin M → PauliString n)
    (hV : 0 < V) (outs : Fin V → Fin n → Qubit × Qubit)
    (votes : Fin T → Fin M → Option Bool) (i : Fin M) :=
  answerVal (2^e) (detPilotActive e (bellTallyRat hV (P i) outs))
    (pilotMagNat e V (bellTallyInt (P i) outs)) votes i

theorem postprocess_spec {n M e V T labels bell votesBase pilot answers N : ℕ}
    {m : ℕ → ℕ} {P : Fin M → PauliString n} {outs : Fin V → Fin n → Qubit × Qubit}
    {votes : Fin T → Fin M → Option Bool}
    (hV : 0 < V) (hl : pauliMemSpec P labels m) (hb : BellRows m bell outs)
    (hv : VoteRows m votesBase votes)
    (hlb : labels+M*n ≤ pilot) (hbb : bell+V*(2*n) ≤ pilot)
    (hvb : votesBase+T*(2*M) ≤ pilot) (hp : pilot+3*M ≤ answers) (ho : answers+M ≤ N) :
    let p := postprocess n M e V T labels bell votesBase pilot answers
    NatProgram.Fits N (postPeak e V T) p m ∧
      ∀ i : Fin M, NatProgram.run p m (answers+i.val) = result e P hV outs votes i := by
  obtain ⟨hf,hu,hp'⟩ := program_spec (e := e) (N := N) hV hl hb hlb hbb (by omega)
  let m' := NatProgram.run (program n M e V labels bell pilot) m
  have ha : ∀ i : Fin M, m' (pilot+i.val) = (detPilotActive e (bellTallyRat hV (P i) outs)).toNat := by
    intro i
    simpa only [target,Fin.val_zero,zero_mul,zero_add,↓reduceIte] using hp' i 0
  have hm : ∀ i : Fin M, m' (pilot+(2*M+i.val)) = pilotMagNat e V (bellTallyInt (P i) outs) :=
    fun i => hp' i 2
  have hmag : ∀ i : Fin M, pilotMagNat e V (bellTallyInt (P i) outs) ≤ 2^e := by
    intro i
    obtain ⟨hs,hh,_⟩ := bellPlusCount_spec (P i) hb
    exact magnitude_le hV (by omega)
  have hv' : VoteRows m' votesBase votes := by
    intro t i
    have ht := Nat.mul_le_mul_right (2*M) t.isLt
    rw [Nat.succ_mul] at ht
    unfold m'
    rw [hu _ (.inl (by omega)), hu _ (.inl (by omega))]
    exact hv t i
  obtain ⟨hh,_,hres⟩ := finalProgram_spec ha hm hmag hv' hp (by omega) ho
  dsimp only [postprocess]
  rw [NatProgram.fits_append,NatProgram.run_append]
  exact ⟨⟨fits_raise hf (le_max_left _ _),fits_raise hh (le_max_right _ _)⟩, hres⟩

lemma answer_tie {M T : ℕ} (D mag : ℕ) (votes : Fin T → Fin M → Option Bool) (i : Fin M)
    (h : (Finset.univ.filter fun t => votes t i = some false).card =
      (Finset.univ.filter fun t => votes t i = some true).card) :
    answerVal D true mag votes i = D + mag := by
  simp [answerVal, h]

def postWidth (N e V T : ℕ) := width N e V + T + 2

lemma postWidth_spec (N e V T : ℕ) :
    N < 2^postWidth N e V T ∧ postPeak e V T < 2^postWidth N e V T := by
  have h : T+2 ≤ 2^(T+2) := Nat.lt_two_pow_self.le
  have h2 : 1 ≤ 2^e := Nat.one_le_pow _ _ (by decide)
  have hf : T+2*2^e+1 < 2^((T+2)+e+1) := by
    rw [pow_succ, pow_add]
    nlinarith
  unfold postWidth width postPeak
  refine ⟨Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega)),
    max_lt ((pilotPeak_lt e V).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
    (hf.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))⟩

def postMachine (n M e V T labels bell votesBase pilot answers N : ℕ) :
    SRamProg (postRegs n M V T + 1) N (postWidth N e V T) :=
  NatProgram.compile (postRegs n M V T) N (postWidth N e V T)
    (postprocess n M e V T labels bell votesBase pilot answers)

theorem postMachine_cost (n M e V T labels bell votesBase pilot answers N : ℕ) :
    let a := postMachine n M e V T labels bell votesBase pilot answers N
    sramMaxCoins a = 0 ∧ NatExpr.syntaxNodes a ≤ 7 * postRegs n M V T + 1 ∧
    sramWorstBitOps a ≤ postRegs n M V T * (40 * (N + postWidth N e V T + 2)^2) := by
  let p := postprocess n M e V T labels bell votesBase pilot answers
  have hc : NatProgram.cost p ≤ postRegs n M V T := postprocess_cost ..
  have ha : sramAddrWidth N ≤ N + 1 := by
    have : Nat.clog 2 N ≤ N := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
    unfold sramAddrWidth; omega
  have hr := NatProgram.compile_cost p (postRegs n M V T) N (postWidth N e V T)
  refine ⟨hr.1, (NatProgram.compile_nodes p _ _ _).trans (by omega),hr.2.trans ?_⟩
  apply Nat.mul_le_mul hc
  refine (NatExpr.unitCost_le _ _).trans ?_
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

theorem postMachine_spec {n M e V T labels bell votesBase pilot answers N : ℕ}
    {P : Fin M → PauliString n} {outs : Fin V → Fin n → Qubit × Qubit}
    {votes : Fin T → Fin M → Option Bool}
    (st : SRamState (postRegs n M V T + 1) N (postWidth N e V T)) (cs : ℕ → Bool)
    (hV : 0 < V) (hl : pauliMemSpec P labels (fun j => (st.readMemNat j).val))
    (hb : BellRows (fun j => (st.readMemNat j).val) bell outs)
    (hv : VoteRows (fun j => (st.readMemNat j).val) votesBase votes)
    (hlb : labels+M*n ≤ pilot) (hbb : bell+V*(2*n) ≤ pilot)
    (hvb : votesBase+T*(2*M) ≤ pilot) (hp : pilot+3*M ≤ answers) (ho : answers+M ≤ N) :
    let pr := postMachine n M e V T labels bell votesBase pilot answers N
    let s := sramFinalState pr cs st
    ∀ i : Fin M, let w := (s.readMemNat (answers+i.val)).val
      w ≤ 2*2^e ∧
      ((w:ℝ)-(2:ℝ)^e)/(2:ℝ)^e =
        if detPilotActive e (bellTallyRat hV (P i) outs) = false then 0 else
          (if (Finset.univ.filter fun t => votes t i = some false).card ≤
             (Finset.univ.filter fun t => votes t i = some true).card then (1:ℝ) else -1) *
            ((2:ℝ)^(-(e:ℤ)) * (((pilotMagNat e V (bellTallyInt (P i) outs):ℕ):ℤ):ℝ)) := by
  obtain ⟨hf,he⟩ := postprocess_spec (e := e) hV hl hb hv hlb hbb hvb hp ho
  have h := NatProgram.compile_spec (R := postRegs n M V T) _ _ cs st (fun _ _ => rfl) hf
    (postprocess_cost ..) (postWidth_spec N e V T).1 (postWidth_spec N e V T).2
  intro pr s i w
  have hw : w = result e P hV outs votes i :=
    (h (answers+i.val) (by omega)).trans (he i)
  obtain ⟨hs,hc,_⟩ := bellPlusCount_spec (P i) hb
  have hu : pilotMagNat e V (bellTallyInt (P i) outs) ≤ 2^e := magnitude_le hV (by omega)
  rw [hw, result]
  refine ⟨?_,answer_decode hu votes i⟩
  unfold answerVal
  split_ifs <;> omega

end WUP.PauliTomography.UniformPilot
