import WUP.PauliTomography.UniformExtraPack
import WUP.PauliTomography.UniformExtraKernel
import WUP.PauliTomography.UniformReadout

/-! # From measured counters to per-label feedback memory

The two input planes contain the computed positive-sign flag and the cell
sample. The packing code has no data-dependent addressing. -/

namespace WUP.PauliTomography.ExtraCoin
open WUP.Foundations WUP.WeakMeasurement WUP.InfoGain WUP.FeedbackInfo

variable {R W M N B D k p m n G : ℕ}

lemma index_lt (i : Fin B) (j : Fin N) : i.val*N+j.val < B*N := by
  have h := Nat.mul_le_mul_right N i.isLt
  rw [Nat.succ_mul] at h
  omega

def words (s : SRamState R M W) (j : ℕ) := (s.readMemNat j).val

theorem pack_shots (src dst : ℕ) (shots : Fin B → Fin N → Bool × Fin D)
    (st : SRamState (4*(B*N)+1) M W) (cs : ℕ → Bool)
    (hsrc : src+2*(B*N) ≤ dst) (hdst : dst+2*(B*N) ≤ M) (hw : M < 2^W)
    (hb : ∀ (i : Fin B) (j : Fin N), words st (src+(i.val*N+j.val)) = (shots i j).1.toNat)
    (hc : ∀ (i : Fin B) (j : Fin N), words st (src+(B*N+(i.val*N+j.val))) = (shots i j).2.val) :
    ShotRows (words (sramFinalState (packCode src dst (B*N) M W) cs st)) dst shots := by
  intro i j
  obtain ⟨he,ho⟩ := (packCode_spec src dst st cs hsrc hdst hw).2 _ (index_lt i j)
  exact ⟨(congrArg Fin.val he).trans (hb i j), (congrArg Fin.val ho).trans (hc i j)⟩

theorem pack_transition (src dst aExp uExp : ℕ) (dbun : DetSavedGroupBundle n m G)
    (k' : ℕ)
    (out : oneTransitionStepV ((2 : ℝ) ^ (-(aExp : ℤ))) ((2 : ℝ) ^ (-(uExp : ℤ))) dbun.toIdeal k')
    (i : Fin m) :
    let a : ℝ := (2 : ℝ) ^ (-(aExp : ℤ))
    let u : ℝ := (2 : ℝ) ^ (-(uExp : ℤ))
    let b := if k' = 0 then rotStep (pauliR a) 1 * pauliB a else pauliB a
    let l := oneTransitionN u dbun.toIdeal k' i
    ∀ (st : SRamState (4*(b*l)+1) M W) (cs : ℕ → Bool),
      src+2*(b*l) ≤ dst → dst+2*(b*l) ≤ M → M < 2^W →
      (∀ (r : Fin b) (s : Fin l),
        let q := oneTransitionShotEquiv u dbun.toIdeal k' ⟨i,s⟩
        words st (src+(r.val*l+s.val)) = (out r q).1.toNat ∧
        words st (src+(b*l+(r.val*l+s.val))) = (out r q).2.val) →
      TransitionRows (words (sramFinalState (packCode src dst (b*l) M W) cs st))
        dst aExp uExp dbun k' out i := by
  intro a u b l st cs hsrc hdst hw h r s
  obtain ⟨he,ho⟩ := (packCode_spec src dst st cs hsrc hdst hw).2 _ (index_lt r s)
  exact ⟨(congrArg Fin.val he).trans (h r s).1, (congrArg Fin.val ho).trans (h r s).2⟩

def cellCode (b : ℕ) : Code k p := sramUnifDyadicDraw b 10 5

def readCell (b : ℕ) (st : State k p) : Fin (2^b) :=
  ⟨val st 10 % 2^b, Nat.mod_lt _ (Nat.two_pow_pos b)⟩

lemma cell_law (st : State k p) (b : ℕ) (hw : b ≤ width k p) :
    let : Nonempty (Fin (2^b)) := ⟨⟨0,Nat.two_pow_pos b⟩⟩
    sramOutDistWith b (cellCode b) st (readCell b) = unifProb := by
  let : Nonempty (Fin (2^b)) := ⟨⟨0,Nat.two_pow_pos b⟩⟩
  have h := sramUnifDyadicDraw_dist hw (show (10 : Fin 12) ≠ 5 by decide) st
  refine h.trans ?_
  ext x
  change (1 : ℝ) / ((2^b : ℕ) : ℝ) = (Fintype.card (Fin (2^b)) : ℝ)⁻¹
  rw [Fintype.card_fin, one_div]

lemma cell_spec (st : State k p) (b : ℕ) (hw : b ≤ width k p) (cs : BitWord b) :
    let r := sramFinalState (cellCode b) (sramCoinStream st.coinIdx b cs) st
    val r 10 = (msbWordToFinEquiv b cs).val ∧ r.coinIdx = st.coinIdx+b := by
  have h := sramUnifDyadicDraw_spec hw (show (10 : Fin 12) ≠ 5 by decide)
    (sramCoinStream st.coinIdx b cs) st
  refine ⟨h.1.trans ?_,h.2.2.1⟩
  rw [msbWordToFinEquiv_val]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hh : st.coinIdx ≤ st.coinIdx+j.val ∧ st.coinIdx+j.val < st.coinIdx+b := by omega
  simp [sramCoinStream,hh]

def flagState (s : State k p) (x : SlotOutcome m k) (i : Fin m) : State k p :=
  ((receive s (x.1 i) x.2.2.1).setReg 9 (sramWrap _ (x.2.1 i).val)).setReg 10
    (sramWrap _ (x.2.2.2 i).val)

lemma flagState_spec (s : State k p) (x : SlotOutcome m k) (i : Fin m) (cs : ℕ → Bool) :
    val (sramFinalState (rawFlag k p) cs (flagState s x i)) 10 =
      (WUP.FeedbackInfo.boolToQubit.symm (slotSignBit x i)).toNat := by
  obtain ⟨hb,hm⟩ := receive_spec s (x.1 i) x.2.2.1
  have hbit (a : Qubit) : (sramWrap (width k p) a.val).val = a.val := by
    have := small k p
    have := bound_ge k
    have : a.val < 2 := a.isLt
    exact sramWrap_val_of_lt (by omega)
  apply rawFlag_spec
  · exact hb
  · exact hbit _
  · exact hbit _
  · exact hm

def flat (i : Fin B) (j : Fin N) : Fin (B*N) := ⟨i.val*N+j.val,index_lt i j⟩

def planes {A : ℕ} (flag cell : Fin A → Fin (2^W)) (j : Fin M) : Fin (2^W) :=
  if h : j.val < A then flag ⟨j.val,h⟩
  else if h2 : j.val < 2*A then cell ⟨j.val-A,by omega⟩
  else sramZero _

lemma plane_spec {A : ℕ} (f c : Fin A → Fin (2^W)) (hM : 2*A ≤ M) (i : Fin A) :
    let st := sramInitState R M W (planes f c)
    st.readMemNat i.val = f i ∧ st.readMemNat (A+i.val) = c i := by
  have hi : i.val < M := by omega
  have hj : A+i.val < M := by omega
  simp [sramInitState,SRamState.readMemNat,show 0 < M by omega,Nat.mod_eq_of_lt hi,
    Nat.mod_eq_of_lt hj, planes,i.isLt, show A+i.val < 2*A by omega]

def flagWords (x : Fin N → SlotOutcome m k) (i : Fin m) (s : Fin N → State k p) :
    Fin N → Fin (2^width k p) :=
  fun a => (sramFinalState (rawFlag k p) (fun _ => false) (flagState (s a) (x a) i)).regs 10

def cellWords (b : ℕ) (s : Fin N → State k p) (cs : Fin N → BitWord b) :
    Fin N → Fin (2^width k p) :=
  fun a => (sramFinalState (cellCode b) (sramCoinStream (s a).coinIdx b (cs a)) (s a)).regs 10

def shotOutput (b : ℕ) (x : Fin (B*N) → SlotOutcome m k) (i : Fin m) (cs : Fin (B*N) → BitWord b)
    (r : Fin B) (j : Fin N) : Bool × Fin (2^b) :=
  (WUP.FeedbackInfo.boolToQubit.symm (slotSignBit (x (flat r j)) i), msbWordToFinEquiv b (cs (flat r j)))

def packInit (M b : ℕ) (x : Fin N → SlotOutcome m k) (i : Fin m)
    (s : Fin N → State k p) (cs : Fin N → BitWord b) :
    SRamState (4*N+1) M (width k p) :=
  sramInitState _ _ _ (planes (flagWords x i s) (cellWords b s cs))

theorem generated_shots (dst b : ℕ) (x : Fin (B*N) → SlotOutcome m k) (i : Fin m)
    (s : Fin (B*N) → State k p) (cs : Fin (B*N) → BitWord b)
    (hsrc : 2*(B*N) ≤ dst) (hdst : dst+2*(B*N) ≤ M)
    (hw : M < 2^width k p) (hb : b ≤ width k p) :
    ShotRows (words (sramFinalState (packCode 0 dst (B*N) M (width k p))
      (fun _ => false) (packInit M b x i s cs))) dst (shotOutput (B := B) (N := N) b x i cs) := by
  refine pack_shots 0 dst _ _ _ (by omega) hdst hw ?_ ?_
  · intro r j
    have he := (plane_spec (R := 4*(B*N)+1) (flagWords x i s) (cellWords b s cs)
      (show 2*(B*N) ≤ M by omega) (flat r j)).1
    rw [Nat.zero_add]
    exact (congrArg Fin.val he).trans (flagState_spec _ _ _ _)
  · intro r j
    have he := (plane_spec (R := 4*(B*N)+1) (flagWords x i s) (cellWords b s cs)
      (show 2*(B*N) ≤ M by omega) (flat r j)).2
    rw [Nat.zero_add]
    exact (congrArg Fin.val he).trans (cell_spec _ b hb _).1

def cellInit (b : ℕ) : State 0 b := sramInitState _ _ _ (fun i => Fin.elim0 i)

/-- Recursive finite sampling of all cell indices, including unequal grid sizes. -/
noncomputable def offsets {d : Type} [Fintype d] [DecidableEq d] {cap : ℕ} :
    (S : ℕ) → (exp grid : Fin S → ℕ) → (∀ i, grid i = 2^(exp i)) →
      AdaptiveBatchProtocol d (∀ i : Fin S, Fin (grid i)) cap
  | 0, _, _, _ => .halt (fun i => Fin.elim0 i)
  | S+1, exp, grid, h =>
    let b := exp (Fin.last S)
    protoBind (offsets S (fun i => exp i.castSucc) (fun i => grid i.castSucc)
      (fun i => h i.castSucc)) fun pref =>
      protoMap (fun c : Fin (2^b) =>
        Fin.snoc (α := fun i => Fin (grid i)) pref (Fin.cast (h (Fin.last S)).symm c))
        (protoConstRand (Nat.two_pow_pos b)
          (sramOutDistWith b (cellCode b) (cellInit b) (readCell b)))

theorem offsets_eq {d : Type} [Fintype d] [DecidableEq d] {cap : ℕ}
    (S : ℕ) (exp grid : Fin S → ℕ) (h : ∀ i, grid i = 2^(exp i)) :
    offsets (d := d) (cap := cap) S exp grid h = detOffsetCellsProto S exp grid h := by
  induction S with
  | zero => rfl
  | succ S ih =>
    rw [offsets,detOffsetCellsProto]
    rw [ih]
    have hs := cell_law (cellInit (exp (Fin.last S))) (exp (Fin.last S)) (by unfold width; omega)
    simp_rw [hs]



lemma cell_resources (k p b : ℕ) :
    sramMaxCoins (cellCode (k:=k) (p:=p) b) = b ∧
    sramWorstBitOps (cellCode (k:=k) (p:=p) b) ≤ (8*b+4)*width k p + b ∧
    NatExpr.syntaxNodes (cellCode (k:=k) (p:=p) b) ≤ 10 := by
  unfold cellCode
  rw [sramUnifDyadicDraw_maxCoins]
  have hw : 1 ≤ width k p := by unfold width; omega
  refine ⟨rfl, ?_, by simp [sramUnifDyadicDraw,NatExpr.syntaxNodes]⟩
  simpa only [sramWordWidth,max_eq_right hw] using
    (sramUnifDyadicDraw_worstBitOps (M_mem:=4*k) (W:=width k p) b (10 : Fin 12) 5)

lemma rawFlag_resources (k p : ℕ) :
    sramMaxCoins (rawFlag k p) = 0 ∧
    sramWorstBitOps (rawFlag k p) ≤ 28*width k p ∧
    NatExpr.syntaxNodes (rawFlag k p) ≤ 20 := by
  have hw : 1 ≤ width k p := by unfold width; omega
  obtain ⟨hcost,hcoin⟩ := rawSign_cost k p
  refine ⟨by simp [rawFlag,sramMaxCoins,sramInstrCoins,hcoin], ?_,
    by simp [rawFlag,rawSign,SRamProg.seqList,NatExpr.syntaxNodes]⟩
  simp [rawFlag,sramWorstBitOps,sramInstrCost,sramAluCost,sramWordWidth,max_eq_right hw]
  omega

end WUP.PauliTomography.ExtraCoin

