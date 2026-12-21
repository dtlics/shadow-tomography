import WUP.PauliTomography.UniformPairPolyBase
import WUP.PauliTomography.UniformTransitionUpdate
import WUP.PauliTomography.UniformTransitionTape
import WUP.PauliTomography.UniformFeedback
import WUP.PauliTomography.StructuralE4Retry

/-! The E.4 controller uses the same Pauli-row tally and the same three-word
signed rational format for the Bell and the two final readouts. -/
namespace WUP.PauliTomography.UniformPair
open WUP.Foundations FeedbackRecord UniformKernel
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

variable {n V U : ℕ}

private def unpack {K M W : ℕ} (s : SRamState (K+1) M W) : RatPair :=
  ⟨((s.regs (NatExpr.slot K 0)).val : ℤ) - (s.regs (NatExpr.slot K 1)).val,
    max 1 (s.regs (NatExpr.slot K 2)).val, by omega⟩

private theorem unpack_eq {K M W : ℕ} {s t : SRamState (K+1) M W} {q : RatPair}
    (h : RatExpr.Holds q s t) : unpack t = q := by
  obtain ⟨_,_,ha,hb⟩ := h
  cases q with
  | mk a b hb' =>
    unfold unpack
    simp [ha,hb,max_eq_right (show 1 ≤ b from hb')]

def tally (_hV : 0 < V) (P : PauliString n) (ys : Fin V → Fin n → Qubit × Qubit) : RatPair :=
  unpack (execSRam (codeP n V V) (fun _ => false) (updateInput P ys ys)).1

theorem tally_eq (hV : 0 < V) (P : PauliString n) (ys : Fin V → Fin n → Qubit × Qubit) :
    tally hV P ys = bellTallyRat hV P ys :=
  unpack_eq (update_all P ys ys hV hV (fun _ => false)).1

def voteInput (x : Fin V → Qubit) (j : ℕ) : ℕ :=
  if hj : j < V then (x ⟨j,hj⟩).val else 0

def voteTerm (i : Fin V) : RatExpr :=
  .ofInt ⟨.sub (.const 1) (.load i.val), .load i.val⟩

def voteExpr (u V : ℕ) : RatExpr :=
  ((RatExpr.sumFin (fun i : Fin V => voteTerm i)).divSafe
    ((RatExpr.ofNat (.const 2)).mul (RatExpr.dyadic u))).divSafe (RatExpr.ofNat (.const V))

def voteSize (V : ℕ) := 10*(10*(RatExpr.sumSize V 5+19)+40+3)+40
def voteBits (u V : ℕ) := u+V+3
def voteWidth (u V : ℕ) := RatExpr.width V (voteBits u V) (voteSize V)

def voteCode (u V : ℕ) := (voteExpr u V).compile (voteSize V) V (voteWidth u V)

def vote (u : ℕ) (x : Fin V → Qubit) : RatPair :=
  unpack (execSRam (voteCode u V) (fun _ => false)
    (state (voteSize V) V (voteWidth u V) (voteInput x))).1

private lemma vote_valid (u : ℕ) (x : Fin V → Qubit) :
    RatExpr.Valid (voteInput x) V (voteBits u V) (voteSize V) (voteExpr u V)
      (pairVoteMeanRat u x) := by
  let b := voteBits u V
  have hb : 2 < b := by unfold b voteBits; omega
  have hb' : 2 < 2^b := hb.trans Nat.lt_two_pow_self
  have ht (i : Fin V) : RatExpr.Valid (voteInput x) V b 5 (voteTerm i)
      (RatPair.ofInt (if x i = 0 then 1 else -1)) := by
    refine ⟨?_,?_,?_,le_rfl⟩
    · refine ⟨?_,rfl⟩
      simp only [voteTerm, RatExpr.ofInt, IntExpr.eval, NatExpr.eval, voteInput,
        i.isLt, ↓reduceDIte, RatPair.ofInt]
      generalize x i = v
      fin_cases v <;> simp
    · simp [voteTerm, RatExpr.span, RatExpr.ofInt, IntExpr.span, NatExpr.span]

    · exact (show (voteTerm i).literal ≤ 2 by exact (show (1:ℕ) ≤ 2 by decide)).trans_lt hb'
  exact ((RatExpr.valid_sum (by omega : 0 < b) ht).divSafe
    ((RatExpr.valid_nat 2 (by omega) hb').mul (RatExpr.valid_dyadic u (by unfold b voteBits; omega)))
    (by omega)).divSafe (RatExpr.valid_nat V (by omega)
      ((show V < b by unfold b voteBits; omega).trans Nat.lt_two_pow_self)) (by omega)

theorem vote_eq (u : ℕ) (x : Fin V → Qubit) : vote u x = pairVoteMeanRat u x := by
  have hb : 0 < voteBits u V := by unfold voteBits; omega
  have hm (i : ℕ) (hi : i < V) : voteInput x i < 2^voteBits u V := by
    simp only [voteInput, hi, ↓reduceDIte]
    exact (x ⟨i,hi⟩).isLt.trans_le (Nat.pow_le_pow_right (by decide) hb : 2^1 ≤ 2^voteBits u V)
  refine unpack_eq ((vote_valid u x).exec hb hm _ _ ?_)
  intro i hi
  exact read_state _ _ hi rfl ((hm i hi).trans_le (Nat.pow_le_pow_right (by decide)
    (by unfold RatExpr.width voteSize; nlinarith)))



def qbits (q : RatPair) := Nat.clog 2 (max q.num.natAbs q.den + 1)
def argBits (p z t v : RatPair) := qbits p + qbits z + qbits t + qbits v + 3
def quad (p z t v : RatPair) := push p (push z (push t (push v (fun _ => 0))))
def gtest : NatExpr := ((fraction 0).divSafe (RatExpr.ofNat (.const 2))).leCheck (fraction 3).abs
def stest : NatExpr := (RatExpr.ofNat (.const 0)).leCheck (fraction 0)
def ptest : NatExpr :=
  .mul gtest ((RatExpr.ofNat (.const 0)).ltCheck ((fraction 6).mul
    (((fraction 0).divSafe (fraction 3)).mul (fraction 9))))

def testWidth (b : ℕ) := 12+b*2048
def testCode (e : NatExpr) (b : ℕ) := e.compile 2048 12 (testWidth b) 0
def test (e : NatExpr) (p z t v : RatPair) : Bool :=
  let b := argBits p z t v
  let s := state 2048 12 (testWidth b) (quad p z t v)
  ((execSRam (testCode e b) (fun _ => false) s).1.regs (NatExpr.slot 2048 0)).val == 1

def guard (p z : RatPair) := test gtest p z p z
def passed (p z t v : RatPair) := test ptest p z t v
def sign (t : RatPair) := test stest t t t t
def initialPass (p z : RatPair) := guard p z

private lemma push_lt (q : RatPair) {m : ℕ → ℕ} {b : ℕ} (hq : qbits q ≤ b)
    (hm : ∀ j, m j < 2^b) (j : ℕ) : push q m j < 2^b := by
  have ht := (Nat.le_pow_clog (by decide : 1 < 2) (max q.num.natAbs q.den + 1)).trans
    (Nat.pow_le_pow_right (by decide) hq)
  match j with
  | 0 | 1 | 2 => simp only [push]; omega
  | k+3 => exact hm k

private lemma test_eq (e : NatExpr) (p z t v : RatPair) (r : Bool)
    (hs : e.size ≤ 2048) (ha : e.span ≤ 12) (hl : e.literal ≤ 2)
    (he : e.eval (quad p z t v) = r.toNat) : test e p z t v = r := by
  let b := argBits p z t v
  let m := quad p z t v
  have hb : 2 < b := by unfold b argBits; omega
  have hm : ∀ j, m j < 2^b :=
    push_lt p (by unfold b argBits; omega) (push_lt z (by unfold b argBits; omega)
      (push_lt t (by unfold b argBits; omega) (push_lt v (by unfold b argBits; omega)
        (fun _ => Nat.two_pow_pos _))))
  have hw : b ≤ testWidth b := by unfold testWidth; omega
  have hpeak := e.peak_lt (by omega : 0 < b)
    (hl.trans_lt (hb.trans Nat.lt_two_pow_self)) (fun j _ => hm j)
  have ht := e.compile_bounded m (fun _ => false) (state 2048 12 (testWidth b) m)
    (fun i hi => read_state _ _ (hi.trans_le ha) rfl
      ((hm i).trans_le (Nat.pow_le_pow_right (by decide) hw))) 0 (by omega) (by omega)
    ((show e.span ≤ testWidth b by unfold testWidth; omega).trans_lt Nat.lt_two_pow_self)
    (hpeak.trans_le (Nat.pow_le_pow_right (by decide)
      ((Nat.mul_le_mul_left b hs).trans (Nat.le_add_left _ _))))
  have hv := ht.2.2.1.trans he
  unfold test
  dsimp only [testCode]
  rw [hv]
  cases r <;> rfl

private lemma gtest_eval (p z : RatPair) (m : ℕ → ℕ) :
    gtest.eval (push p (push z m)) = (detPairGuard p z).toNat :=
  ((push_rep p _).divSafe (RatExpr.rep_ofNat _ (.const 2))).leCheck (push_rep₂ p z m).abs

theorem guard_eq (p z : RatPair) : guard p z = detPairGuard p z :=
  test_eq _ _ _ _ _ _ (by decide) (by decide) (by decide) (gtest_eval p z _)

theorem initialPass_eq (p z : RatPair) : initialPass p z = detPairInitialPass p z := by
  rw [initialPass, guard_eq]
  simp [detPairInitialPass, detPairGuard, RatPair.divSafe, RatPair.ofNat, RatPair.mul]

theorem sign_eq (q : RatPair) : sign q = (RatPair.ofNat 0).leCheck q :=
  test_eq _ _ _ _ _ _ (by decide) (by decide) (by decide)
    ((RatExpr.rep_ofNat _ (.const 0)).leCheck (push_rep q _))

theorem passed_eq (p z tr v : RatPair) : passed p z tr v = detPairPass p z tr v := by
  refine test_eq ptest p z tr v _ (by decide) (by decide) (by decide) ?_
  have ht : (fraction 6).Rep (quad p z tr v) tr := push_rep tr (push v (fun _ => 0))
  have hv : (fraction 9).Rep (quad p z tr v) v := push_rep v (fun _ => 0)
  have hp : (fraction 0).Rep (quad p z tr v) p := push_rep p _
  have hz : (fraction 3).Rep (quad p z tr v) z := push_rep₂ p z _
  have he := (RatExpr.rep_ofNat _ (.const 0)).ltCheck (ht.mul ((hp.divSafe hz).mul hv))
  change _ = ((detPairGuard p z) && (RatPair.ofNat 0).ltCheck (tr.mul ((p.divSafe z).mul v))).toNat
  rw [ptest, NatExpr.eval, he, show gtest.eval (quad p z tr v) = _ from gtest_eval p z (push tr (push v (fun _ => 0)))]
  exact (show ∀ a b : Bool, a.toNat * b.toNat = (a && b).toNat by
    intro a b; cases a <;> cases b <;> rfl) _ _



def tallyWork (n V : ℕ) := rowPassSize n V V * (40 * (off n V V + updateWidth n V V + 2)^2)
def voteWork (u V : ℕ) := voteSize V * (40 * (V + voteWidth u V + 2)^2)
def testWork (b : ℕ) := 2048 * (40 * (12 + testWidth b + 2)^2)
def guardWork (p z : RatPair) := testWork (argBits p z p z)
def signWork (t : RatPair) := testWork (argBits t t t t)
def passedWork (p z t v : RatPair) := testWork (argBits p z t v)

theorem tally_resources (n V : ℕ) :
    let c := codeP n V V
    sramMaxCoins c = 0 ∧ sramWorstBitOps c ≤ tallyWork n V ∧
    NatExpr.syntaxNodes c ≤ 7 * rowPassSize n V V + 2 :=
  RatExpr.cost_poly _ _ _ _ ((rowTallyExpr_bound n 0 V n).1.trans (by unfold rowPassSize; omega))

theorem vote_resources (u V : ℕ) :
    let c := voteCode u V
    sramMaxCoins c = 0 ∧ sramWorstBitOps c ≤ voteWork u V ∧
    NatExpr.syntaxNodes c ≤ 7 * voteSize V + 2 :=
  (vote_valid u (fun _ : Fin V => 0)).resources

theorem test_resources (b : ℕ) (e : NatExpr) (he : e ∈ [gtest,ptest,stest]) :
    let c := testCode e b
    sramMaxCoins c = 0 ∧ sramWorstBitOps c ≤ testWork b ∧
    NatExpr.syntaxNodes c ≤ 7 * 2048 := by
  have hs : e.size ≤ 2048 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl <;> decide
  obtain ⟨hc,hw,hn⟩ := e.compile_resources 2048 12 (testWidth b) 0
  refine ⟨hc,hw.trans (Nat.mul_le_mul hs ?_),hn.trans (Nat.mul_le_mul_left 7 hs)⟩
  refine (NatExpr.unitCost_le _ _).trans ?_
  have h : sramAddrWidth 12 ≤ 13 := by decide
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

def argBudget (U : ℕ) := 4*(4*U+1+voteWidth U U)+3
def guardBudget (U : ℕ) := tallyWork U U + voteWork U U + testWork (argBudget U)

theorem guardBudget_poly : Poly guardBudget := by
  have x := Poly.id
  let c := Poly.const
  have toff : Poly (fun i => off i i i) :=
    (x.add (x.mul ((c 2).mul x))).add (x.mul ((c 2).mul x))
  have peak : Poly rowTallyPeak := ((c 4).mul x).add (c 3)
  have wid : Poly (fun i => updateWidth i i i) :=
    (toff.add ((c 4).mul (peak.mul peak))).add (c 3)
  have ts : Poly (fun i => rowTallySize i i) :=
    (c 5).add (x.mul ((c 3).add ((c 25).mul x)))
  have t : Poly (fun i => tallyWork i i) :=
    (((c 4).mul (ts.add ts)).add (c 20)).mul
      ((c 40).mul (((toff.add wid).add (c 2)).pow 2))
  have ss : Poly (fun i => RatExpr.sumSize i 5) :=
    ((c 3).add ((c 24).mul x)).add (((c 6).mul x).mul x)
  have vs : Poly voteSize :=
    ((c 10).mul (((((c 10).mul (ss.add (c 19))).add (c 40))).add (c 3))).add (c 40)
  have vw : Poly (fun i => voteWidth i i) :=
    ((c 1).add x).add (((x.add x).add (c 3)).mul vs)
  have v : Poly (fun i => voteWork i i) :=
    vs.mul ((c 40).mul (((x.add vw).add (c 2)).pow 2))
  have ar : Poly argBudget :=
    ((c 4).mul ((((c 4).mul x).add (c 1)).add vw)).add (c 3)
  have w : Poly (fun i => testWidth (argBudget i)) := (c 12).add (ar.mul (c 2048))
  exact (t.add v).add ((c 2048).mul ((c 40).mul ((((c 12).add w).add (c 2)).pow 2)))

theorem tally_cost (hn : n ≤ U) (hV : V ≤ U) : tallyWork n V ≤ guardBudget U := by
  refine le_trans (b := tallyWork U U) ?_ (by unfold guardBudget; omega)
  unfold tallyWork updateWidth rowPassPeak rowTallyPeak off rowPassSize rowTallySize
  gcongr

variable {u : ℕ}

theorem vote_cost (hu : u ≤ U) (hV : V ≤ U) : voteWork u V ≤ guardBudget U := by
  refine le_trans (b := voteWork U U) ?_ (by unfold guardBudget; omega)
  unfold voteWork voteWidth RatExpr.width voteBits voteSize RatExpr.sumSize
  gcongr

private lemma qbits_le {q : RatPair} (h : q.num.natAbs ≤ 4*U) (hd : q.den ≤ 4*U) :
    qbits q ≤ 4*U+1 :=
  Nat.clog_le_of_le_pow ((show max q.num.natAbs q.den + 1 ≤ 4*U+1 by omega).trans
    Nat.lt_two_pow_self.le)

theorem vote_bits_le (hu : u ≤ U) (hV : V ≤ U) (x : Fin V → Qubit) :
    qbits (pairVoteMeanRat u x) ≤ voteWidth U U := by
  rw [← vote_eq]
  refine le_trans (b := voteWidth u V) ?_ (by
    unfold voteWidth RatExpr.width voteBits voteSize RatExpr.sumSize; gcongr)
  have hb : 1 < 2^voteWidth u V := Nat.one_lt_pow (by unfold voteWidth RatExpr.width; omega) (by decide)
  unfold vote
  generalize (execSRam _ _ _).1 = s
  have h0 := (s.regs (NatExpr.slot (voteSize V) 0)).isLt
  have h1 := (s.regs (NatExpr.slot (voteSize V) 1)).isLt
  have h2 := (s.regs (NatExpr.slot (voteSize V) 2)).isLt
  apply Nat.clog_le_of_le_pow
  simp only [unpack]
  omega

private lemma test_cost {b : ℕ} (h : b ≤ argBudget U) : testWork b ≤ guardBudget U := by
  refine le_trans (b := testWork (argBudget U)) ?_ (by unfold guardBudget; omega)
  unfold testWork testWidth
  gcongr

variable {p z : RatPair}

theorem guard_cost (hp : p.num.natAbs ≤ 4*U) (hpd : p.den ≤ 4*U)
    (hz : z.num.natAbs ≤ 4*U) (hzd : z.den ≤ 4*U) : guardWork p z ≤ guardBudget U := by
  have ha := qbits_le hp hpd
  have hb := qbits_le hz hzd
  apply test_cost
  unfold argBudget argBits
  omega

theorem passed_cost (hp : p.num.natAbs ≤ 4*U) (hpd : p.den ≤ 4*U)
    (hz : z.num.natAbs ≤ 4*U) (hzd : z.den ≤ 4*U)
    (hu : u ≤ U) (hV : V ≤ U) (x y : Fin V → Qubit) :
    passedWork p z (pairVoteMeanRat u x) (pairVoteMeanRat u y) ≤ guardBudget U := by
  have ha := qbits_le hp hpd
  have hb := qbits_le hz hzd
  have hx := vote_bits_le hu hV x
  have hy := vote_bits_le hu hV y
  apply test_cost
  unfold argBudget argBits
  omega

theorem sign_cost (hu : u ≤ U) (hV : V ≤ U) (x : Fin V → Qubit) :
    signWork (pairVoteMeanRat u x) ≤ guardBudget U := by
  have hx := vote_bits_le hu hV x
  apply test_cost
  unfold argBudget argBits
  omega

end WUP.PauliTomography.UniformPair

