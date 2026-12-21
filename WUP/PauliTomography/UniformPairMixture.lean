import WUP.PauliTomography.StructuralE4Pulse
import WUP.PauliTomography.UniformNatCompiler
import WUP.Foundations.StructuralCostModel

/-! Exact uniform controller for the second arc of the verification mixture.
The only circuit parameters are the schedule count, bit precision and table base.
Each interior entry is computed on the machine, with one final division. -/
namespace WUP.PauliTomography
open WUP.Foundations WUP.WeakMeasurement
namespace UniformPairMixture

def width (r p : ℕ) := p + 3 + 5 * Nat.clog 2 (256*r)

def X (r k : ℕ) := (4*r-4)*k
def D (r : ℕ) := (4*r-2)*(256*r)
def Y (r : ℕ) := D r * (4*r-3)
def num (r k p : ℕ) := (X r k + X r k) * (Y r - X r k) * 2^p
def den (r k : ℕ) := (D r * D r + X r k * X r k) * (4*r-4)

variable {r p k W N base : ℕ}

lemma x_le (hk : k ≤ 256*r) : X r k ≤ D r :=
  Nat.mul_le_mul (by omega) hk

lemma d_le (hr : 2 ≤ r) : D r ≤ Y r :=
  Nat.le_mul_of_pos_right _ (by omega)

private lemma cum_formula (hr : 2 ≤ r) (p : ℕ) (k : Fin (256*r+1))
    (hk : k.val ≠ 0) :
    (wVCumRat r hr k).floorDyadic p = num r k.val p / den r k.val := by
  have hlt : k.val-1 < 256*r := by omega
  have hs : 0 < 256*r := by omega
  have hsum : 256*r+k.val-1 = (k.val-1)+256*r*1 := by omega
  have hdiv : (256*r+k.val-1) / (256*r) = 1 := by
    rw [hsum,Nat.add_mul_div_left _ _ hs,Nat.div_eq_of_lt hlt,zero_add]
  have hmod : (256*r+k.val-1) % (256*r) + 1 = k.val := by
    rw [hsum,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hlt]; omega
  have hR : (4*(r : ℤ)-2) = ((4*r-2 : ℕ) : ℤ) := by omega
  have hcast : (4*(r : ℤ)-2) * (256*r : ℕ) = (D r : ℤ) := by rw [hR, D]; simp only [Nat.cast_mul]
  have hd : 0 < 4*r-2 := by omega
  have hpos : 0 < (D r : ℤ) := by unfold D; positivity
  have hX : (4*(r : ℤ)-2-2)*k.val = (X r k.val : ℤ) := by
    rw [X,Nat.cast_mul,show 4*(r : ℤ)-2-2 = ((4*r-4 : ℕ) : ℤ) by omega]
  have hY : (D r : ℤ)*(4*(r : ℤ)-2-1) = (Y r : ℤ) := by
    rw [Y,Nat.cast_mul,show 4*(r : ℤ)-2-1 = ((4*r-3 : ℕ) : ℤ) by omega]
  have hx : X r k.val ≤ Y r := (x_le (by omega)).trans (d_le hr)
  have he :
      -(↑(D r ^ 2 + X r k.val ^ 2) : ℤ) +
        (2 * ↑(X r k.val) * ↑(D r) * (4 * (r : ℤ) - 2 - 1) +
        ((D r : ℤ)^2 - (X r k.val : ℤ)^2)) =
        (((X r k.val + X r k.val) * (Y r - X r k.val) : ℕ) : ℤ) := by
    rw [Nat.cast_mul,Nat.cast_sub hx,← hY]
    push_cast
    ring
  unfold wVCumRat rotPRat
  simp only [show 256*r+k.val ≠ 0 by omega,↓reduceIte,hdiv,hmod,
    Nat.cast_one,mul_one,hcast,hpos,hX,↓reduceDIte,
    show ¬ (2:ℕ) < 1 by decide,show (2:ℕ) ≠ 1 by decide]
  simp only [RatPair.floorDyadic,RatPair.mul,RatPair.add,RatPair.ofInt,arcV2Rat,
    Int.toNat_natCast,one_mul,mul_one,Nat.cast_one,neg_mul]
  simp [pow_two] at he
  simp [den,num,pow_two,he]
  rw [← Nat.cast_add,← Nat.cast_mul,Int.toNat_natCast]


structure Fits (r k p W : ℕ) : Prop where
  two : 2 * (256*r) < 2^W
  a : 4*r < 2^W
  d : D r < 2^W
  x : X r k < 2^W
  y : Y r < 2^W
  xx : X r k * X r k < 2^W
  dd : D r * D r < 2^W
  sum : D r * D r + X r k * X r k < 2^W
  denom : den r k < 2^W
  double : X r k + X r k < 2^W
  prod : (X r k + X r k)*(Y r - X r k) < 2^W
  numer : num r k p < 2^W
  prec : p < W

theorem fits (hr : 2 ≤ r) (hk : k ≤ 256*r) (hw : width r p ≤ W) : Fits r k p W := by
  let B := 256*r
  have ha : 4*r ≤ B := by dsimp [B]; omega
  have hb : 1 ≤ B := by omega
  have hd : D r ≤ B^2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ (by omega)
  have hx := (x_le hk).trans hd
  have hy : Y r ≤ B^3 := by
    rw [pow_succ]
    exact Nat.mul_le_mul hd (by omega)
  have hsum : D r * D r + X r k * X r k ≤ 2*B^4 := by
    have : B^2*B^2+B^2*B^2 = 2*B^4 := by ring
    rw [← this]
    gcongr
  have hden : den r k ≤ 2*B^5 := by
    rw [pow_succ,← mul_assoc]
    exact Nat.mul_le_mul hsum (by omega)
  have hnum : num r k p ≤ 2*B^5*2^p := by
    have : (B^2+B^2)*B^3 = 2*B^5 := by ring
    rw [← this]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.add_le_add hx hx)
      ((Nat.sub_le _ _).trans hy))
  have hc : 2*B^5*2^p < 2^W := by
    apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0 < 2) hw)
    unfold width
    rw [pow_add,pow_add,Nat.mul_comm 5,pow_mul]
    have hlog : B ≤ 2 ^ Nat.clog 2 (256*r) := Nat.le_pow_clog (by decide) _
    calc
      _ ≤ 2*(2 ^ Nat.clog 2 (256*r))^5*2^p := by gcongr
      _ < _ := by ring_nf; exact Nat.mul_lt_mul_of_pos_left (by decide) (by positivity)
  have h5 : 2*B^5 < 2^W := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by positivity)) hc
  have hB : B ≤ B^5 := Nat.le_self_pow (by decide) _
  have h2 : B^2 ≤ B^5 := Nat.pow_le_pow_right hb (by decide)
  have h3 : B^3 ≤ B^5 := Nat.pow_le_pow_right hb (by decide)
  have h4 : B^4 ≤ B^5 := Nat.pow_le_pow_right hb (by decide)
  have hp : p < W := by unfold width at hw; omega
  have hprod : (X r k + X r k)*(Y r - X r k) ≤ num r k p :=
    Nat.le_mul_of_pos_right _ (by positivity)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,hp⟩ <;> dsimp [B] at * <;> omega



private lemma submod {a b : ℕ} (h : b ≤ a) (ha : a < 2^W) :
    (a + 2^W - b) % 2^W = a-b := by
  rw [show a + 2^W - b = a - b + 2^W by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

/-- Registers 0,1,2,3 hold respectively 4r-2, D, X, Y. -/
def prepare (r k : ℕ) : SRamProg 8 N W :=
  SRamProg.seqList [
    .instr (.loadConst 0 (sramWrap W r)),
    .instr (.shl 1 0 8),
    .instr (.shl 0 0 2),
    .instr (.loadConst 4 (sramWrap W 2)),
    .instr (.subMod 0 0 4),
    .instr (.mulLo 1 0 1),
    .instr (.loadConst 4 (sramWrap W 1)),
    .instr (.subMod 3 0 4),
    .instr (.mulLo 3 1 3),
    .instr (.loadConst 4 (sramWrap W 2)),
    .instr (.subMod 0 0 4),
    .instr (.loadConst 2 (sramWrap W k)),
    .instr (.mulLo 2 0 2)]

def divide (p : ℕ) : SRamProg 8 N W :=
  SRamProg.seqList [
    .instr (.mulLo 4 2 2),
    .instr (.mulLo 5 1 1),
    .instr (.addMod 4 5 4),
    .instr (.mulLo 4 4 0),
    .instr (.subMod 3 3 2),
    .instr (.addMod 2 2 2),
    .instr (.mulLo 2 2 3),
    .instr (.shl 2 2 p),
    .instr (.divMod 0 1 2 4)]

def evaluate (r p k : ℕ) : SRamProg 8 N W :=
  if k = 256*r then .instr (.loadConst 0 (sramWrap W (2^p)))
  else if k = 0 then .instr (.loadConst 0 (sramZero W))
  else .seq (prepare r k) (divide p)



variable (cs : ℕ → Bool) (st : SRamState 8 N W)
private lemma prep_ok (hr : 2 ≤ r) (hk : k ≤ 256*r) (hw : width r p ≤ W) :
    let s := sramFinalState (prepare r k) cs st
    (s.regs 0).val = 4*r-4 ∧ (s.regs 1).val = D r ∧ (s.regs 2).val = X r k ∧
      (s.regs 3).val = Y r ∧ s.mem = st.mem ∧ s.coinIdx = st.coinIdx := by
  have h := fits hr hk hw
  have h8 : 8 ≤ W := by
    by_contra! hh
    have hc := Nat.pow_le_pow_right (by decide : 0 < 2) (show W ≤ 8 by omega)
    have := h.two
    norm_num at hc
    omega
  have ha := h.a
  have hS : 256*r < 2^W := by have := h.two; omega
  have ha2 : 4*r-2 < 2^W := by omega
  simp [prepare,sramFinalState,SRamProg.seqList,execSRam,execSRamInstr,SRamState.setReg,
    min_eq_right h8,min_eq_right (show 2 ≤ W by omega),
    Nat.mod_eq_of_lt (show r < 2^W by omega),Nat.mod_eq_of_lt (show k < 2^W by omega),
    Nat.mod_eq_of_lt (show 1 < 2^W by omega),Nat.mod_eq_of_lt (show 2 < 2^W by omega),
    show 2^2 = (4:ℕ) by decide,show 2^8 = (256:ℕ) by decide,Nat.mul_comm r 4,Nat.mul_comm r 256,
    Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hS,
    submod (show 2 ≤ 4*r by omega) ha,
    submod (show 1 ≤ 4*r-2 by omega) ha2,submod (show 2 ≤ 4*r-2 by omega) ha2,
    show 4*r-2-1 = 4*r-3 by omega,show 4*r-2-2 = 4*r-4 by omega,
    Nat.mod_eq_of_lt (show (4*r-2)*(256*r)<2^W from h.d),
    Nat.mod_eq_of_lt (show (4*r-2)*(256*r)*(4*r-3)<2^W from h.y),
    Nat.mod_eq_of_lt (show (4*r-4)*k < 2^W from h.x),D,X,Y]


private lemma div_ok (hr : 2 ≤ r) (hk : k ≤ 256*r) (hw : width r p ≤ W)
    (h0 : (st.regs 0).val = 4*r-4) (h1 : (st.regs 1).val = D r)
    (h2 : (st.regs 2).val = X r k) (h3 : (st.regs 3).val = Y r) :
    let s := sramFinalState (divide p) cs st
    (s.regs 0).val = num r k p / den r k ∧ s.mem = st.mem ∧ s.coinIdx = st.coinIdx := by
  have h := fits hr hk hw
  have hn := h.numer
  have hd := h.denom
  have hq : num r k p / den r k < 2^W := lt_of_le_of_lt (Nat.div_le_self _ _) hn
  have hz : den r k ≠ 0 := by
    have : 0 < D r := by unfold D; exact Nat.mul_pos (by omega) (by omega)
    have : 0 < 4*r-4 := by omega
    unfold den
    positivity
  unfold den at hz hd hq ⊢
  unfold num at hn hq ⊢
  simp [divide,sramFinalState,SRamProg.seqList,execSRam,execSRamInstr,SRamState.setReg,
    h0,h1,h2,h3,min_eq_right h.prec.le, Nat.mod_eq_of_lt h.xx,Nat.mod_eq_of_lt h.dd,
    Nat.mod_eq_of_lt h.sum,Nat.mod_eq_of_lt hd,submod ((x_le hk).trans (d_le hr)) h.y,
    Nat.mod_eq_of_lt h.double,Nat.mod_eq_of_lt h.prod,Nat.mod_eq_of_lt hn,hz,Nat.mod_eq_of_lt hq]

theorem evaluate_spec (hr : 2 ≤ r) (hw : width r p ≤ W) (k : Fin (256*r+1)) :
    let s := sramFinalState (evaluate r p k.val) cs st
    (s.regs 0).val = wVCumTableNat r hr p k ∧ s.mem = st.mem ∧ s.coinIdx = st.coinIdx := by
  unfold evaluate wVCumTableNat ratCumTableFromPrefix
  simp only [Fin.ext_iff,Fin.val_last]
  by_cases hl : k.val = 256*r
  · simp only [hl,↓reduceIte]
    exact ⟨sramWrap_val_of_lt (Nat.pow_lt_pow_right (by decide) (fits hr (k := k.val) (by omega) hw).prec),
      rfl,rfl⟩
  simp only [hl,↓reduceIte]
  by_cases hz : k.val = 0
  · rw [ite_eq_left hz]
    have hs := wVCumRat_spec hr
    have h0 := (ratCumTableFromPrefix_valid (by omega : 0 < 256*r)
      (wVIdealDist r hr) (wVCumRat r hr) p hs.1 hs.2).1
    have he : k = 0 := Fin.ext hz
    rw [← he] at h0
    simp only [ratCumTableFromPrefix, Fin.ext_iff, Fin.val_last, hl, ↓reduceIte] at h0
    rw [h0]
    exact ⟨rfl, rfl, rfl⟩
  rw [ite_eq_right hz,cum_formula hr p k hz]
  have hk : k.val ≤ 256*r := by omega
  obtain ⟨h0,h1,h2,h3,hm,hc⟩ := prep_ok cs st hr hk hw
  obtain ⟨hv,hm',hc'⟩ := div_ok cs _ hr hk hw h0 h1 h2 h3
  exact ⟨hv,hm'.trans hm,hc'.trans hc⟩



def emit (r p base k : ℕ) : SRamProg 8 N W :=
  .seq (evaluate r p k)
    (.seq (.instr (.loadConst 1 (sramWrap W (base+k)))) (.instr (.storeMem 1 0)))

def build (r p base : ℕ) : ℕ → SRamProg 8 N W
  | 0 => .nop
  | k+1 => .seq (build r p base k) (emit r p base k)

private lemma emit_spec (hr : 2 ≤ r) (hw : width r p ≤ W) (k : Fin (256*r+1))
    (hb : base + 256*r + 1 ≤ N) (hn : N < 2^W) :
    let s := sramFinalState (emit r p base k.val) cs st
    s.coinIdx = st.coinIdx ∧ ∀ j : Fin N,
      (s.mem j).val = if j.val = base + k.val then wVCumTableNat r hr p k else (st.mem j).val := by
  let t := sramFinalState (evaluate r p k.val) cs st
  obtain ⟨hv,hm,hc⟩ := evaluate_spec cs st hr hw k
  change t.mem = st.mem at hm
  change (t.regs 0).val = _ at hv
  change t.coinIdx = _ at hc
  let u := t.setReg 1 (sramWrap W (base+k.val))
  change (u.writeMemNat (u.regs 1).val (u.regs 0)).coinIdx = _ ∧
    ∀ j : Fin N, ((u.writeMemNat (u.regs 1).val (u.regs 0)).mem j).val = _
  have hj : base+k.val < N := by omega
  simp [u,SRamState.setReg,SRamState.writeMemNat,SRamState.setMem,hm,hc,hv,
    Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt (lt_trans hj hn),show 0 < N by omega,
    Function.update_apply,Fin.ext_iff,apply_ite Fin.val]



theorem build_spec (hr : 2 ≤ r) (hw : width r p ≤ W)
    (hb : base + 256*r + 1 ≤ N) (hn : N < 2^W) (k : ℕ) (hk : k ≤ 256*r+1) :
    let s := sramFinalState (build r p base k) cs st
    s.coinIdx = st.coinIdx ∧
    (∀ i : Fin (256*r+1), i.val < k →
      (s.mem ⟨base+i.val,by omega⟩).val = wVCumTableNat r hr p i) ∧
    (∀ j : Fin N, j.val < base ∨ base+k ≤ j.val → (s.mem j).val = (st.mem j).val) := by
  induction k with
  | zero => exact ⟨rfl,by intros; omega,by intros; rfl⟩
  | succ k ih =>
    obtain ⟨hc,he,hp⟩ := ih (by omega)
    let u := sramFinalState (build r p base k) cs st
    obtain ⟨hc',he'⟩ := emit_spec cs u hr hw ⟨k,hk⟩ hb hn
    refine ⟨hc'.trans hc,?_,?_⟩
    · intro i hi
      refine (he' ⟨base+i.val,by omega⟩).trans ?_
      dsimp only
      split
      · rw [show i = ⟨k,hk⟩ by ext; dsimp; omega]
      · exact he i (by omega)
    · intro j hj
      refine (he' j).trans ?_
      dsimp only
      rw [ite_eq_right (by omega)]
      exact hp j (by omega)

def sample (r p base : ℕ) : SRamProg 8 N W :=
  .seq (build r p base (256*r+1))
    (.seq (sramUnifDyadicDraw p 0 1) (sramBinSearchCumTable (256*r) base 0 1 2 3 4 5 6))

def result (r : ℕ) (hr : 2 ≤ r) (s : SRamState 8 N W) : Fin (256*r) :=
  if h : (s.regs 1).val < 256*r then ⟨_,h⟩ else ⟨0,by omega⟩


def cellCost (N W : ℕ) := 24 * (sramAluCost W + sramMulCost W + sramMemOpCost N W)

private theorem emit_resources (r p base k : ℕ) :
    sramMaxCoins (emit (N := N) (W := W) r p base k) = 0 ∧
    sramWorstBitOps (emit (N := N) (W := W) r p base k) ≤ cellCost N W := by
  unfold emit evaluate
  split_ifs <;> simp [prepare,divide,SRamProg.seqList,sramMaxCoins,sramInstrCoins,
    sramWorstBitOps,sramInstrCost,cellCost] <;> omega

private theorem build_resources (r p base k : ℕ) :
    sramMaxCoins (build (N := N) (W := W) r p base k) = 0 ∧
    sramWorstBitOps (build (N := N) (W := W) r p base k) ≤ k * cellCost N W := by
  induction k with
  | zero => simp [build,sramMaxCoins,sramWorstBitOps]
  | succ k ih =>
    have h := emit_resources (N := N) (W := W) r p base k
    rw [build,sramMaxCoins,sramWorstBitOps,Nat.succ_mul,ih.1,h.1]
    exact ⟨rfl,Nat.add_le_add ih.2 h.2⟩

theorem sample_maxCoins (r p base : ℕ) :
    sramMaxCoins (sample (N := N) (W := W) r p base) = p := by
  rw [sample,sramMaxCoins,sramMaxCoins,(build_resources _ _ _ _).1,
    sramUnifDyadicDraw_maxCoins,sramBinSearchCumTable_maxCoins,zero_add,add_zero]

theorem sample_cost (r p base : ℕ) :
    sramWorstBitOps (sample (N := N) (W := W) r p base) ≤
      (256*r+1)*cellCost N W + ((8*p+4)*sramWordWidth W + p +
        ((25*Nat.clog 2 (max 2 (256*r))+8)*sramWordWidth W +
         Nat.clog 2 (max 2 (256*r))*sramMemOpCost N W)) := by
  rw [sample,sramWorstBitOps,sramWorstBitOps]
  exact Nat.add_le_add (build_resources _ _ _ _).2 (Nat.add_le_add
    (sramUnifDyadicDraw_worstBitOps _ _ _) (sramBinSearchCumTable_worstBitOps _ _ _ _ _ _ _ _ _))


theorem sample_spec (hr : 2 ≤ r) (hw : width r p ≤ W)
    (hb : base + 256*r + 1 ≤ N) (hn : N < 2^W) :
    let s := sramFinalState (sample r p base) cs st
    let i := result r hr s
    let u := msbWordToFinEquiv p (fun j => cs (st.coinIdx + j.val))
    s.coinIdx = st.coinIdx+p ∧ (s.regs 1).val = i.val ∧
    wVCumTableNat r hr p i.castSucc ≤ u.val ∧ u.val < wVCumTableNat r hr p i.succ ∧
    s.mem = (sramFinalState (build r p base (256*r+1)) cs st).mem := by
  let T := wVCumTableNat r hr p
  let b := sramFinalState (build r p base (256*r+1)) cs st
  let t := sramFinalState (sramUnifDyadicDraw p 0 1) cs b
  let u := msbWordToFinEquiv p (fun j => cs (st.coinIdx + j.val))
  have hD : 0 < 256*r := by omega
  have h := fits hr (k := 0) (by omega) hw
  obtain ⟨hc,ht,_⟩ := build_spec cs st hr hw hb hn (256*r+1) le_rfl
  have hc' : b.coinIdx = st.coinIdx := hc
  obtain ⟨hv,hm,hcoin,_⟩ := sramUnifDyadicDraw_spec h.prec.le (by decide : (0:Fin 8) ≠ 1) cs b
  have hv' : (t.regs 0).val = u.val := by
    dsimp only [t,u]
    rw [hv,hc',msbWordToFinEquiv_val]
  have hmem : ∀ i : Fin (256*r+1), (t.mem ⟨base+i.val,by omega⟩).val = T i := by
    intro i
    dsimp only [t]
    rw [hm]
    exact ht i i.isLt
  have hread (i : Fin (256*r+1)) : (t.readMemNat (base+i.val)).val = T i := by
    simp only [SRamState.readMemNat,show 0 < N by omega,↓reduceDIte,
      Nat.mod_eq_of_lt (show base+i.val < N by omega)]
    exact hmem i
  have hspec := wVCumRat_spec hr
  obtain ⟨h0,h1,_,_⟩ := ratCumTableFromPrefix_valid hD (wVIdealDist r hr) (wVCumRat r hr) p
    hspec.1 hspec.2
  have h0' : (t.mem ⟨base,by omega⟩).val ≤ (t.regs 0).val := by
    rw [hv']
    exact le_trans (hmem 0).le (h0.trans_le (Nat.zero_le _))
  have h1' : (t.regs 0).val < (t.mem ⟨base+256*r,by omega⟩).val := by
    rw [hv']
    exact u.isLt.trans_eq (h1.symm.trans (hmem (Fin.last _)).symm)
  have hW : 1 ≤ W := Nat.le_trans (Nat.succ_pos p) h.prec
  obtain ⟨hj,hlo,hhi,hm',hc''⟩ := sramBinSearchCumTable_spec hW hD hb h.two hn
    (rTarget := 0) (rLo := 1) (rHi := 2) (rMid := 3) (rAddr := 4) (rVal := 5) (rCmp := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) cs t h0' h1'

  let s := sramFinalState (sample r p base) cs st
  let i : Fin (256*r) := ⟨(s.regs 1).val,hj⟩
  have hi : result r hr s = i := dite_eq_left hj
  change s.coinIdx = _ ∧ (s.regs 1).val = (result r hr s).val ∧
      T (result r hr s).castSucc ≤ u.val ∧ u.val < T (result r hr s).succ ∧ s.mem = b.mem
  rw [hi]
  refine ⟨hc''.trans (hcoin.trans (congrArg (· + p) hc')),rfl,?_,?_,hm'.trans hm⟩
  · rw [← hread,← hv']
    exact hlo
  · rw [← hread,← hv',Fin.val_succ,← Nat.add_assoc]
    exact hhi


theorem sample_eq (hr : 2 ≤ r) (hw : width r p ≤ W)
    (hb : base + 256*r + 1 ≤ N) (hn : N < 2^W) (bits : BitWord p) :
    result r hr (sramFinalState (sample r p base) (sramCoinStream st.coinIdx p bits) st) =
      (ramSampleCDF_RAM (256*r) p (by omega)
        (cumTableNatToWords (wVCumTableNat r hr p) p) (revBitWordEquiv p bits)).val := by
  have hD : 0 < 256*r := by omega
  have hspec := wVCumRat_spec hr
  obtain ⟨h0,h1,hmono,hle⟩ := ratCumTableFromPrefix_valid hD (wVIdealDist r hr) (wVCumRat r hr) p
    hspec.1 hspec.2
  have hword : ∀ k, wordToNat (cumTableNatToWords (wVCumTableNat r hr p) p k) =
      wVCumTableNat r hr p k := fun k => wordToNat_natToWord_of_lt
        ((hle k).trans_lt (Nat.pow_lt_pow_right (by decide) (by omega)))
  symm
  apply (ramSampleCDF_RAM_val_eq_iff hD _
    (by rw [hword]; exact h0) (by rw [hword]; exact h1)
    (fun k => by rw [hword,hword]; exact hmono k) _ _).mpr
  rw [hword,hword]
  obtain ⟨_,_,hl,hu,_⟩ := sample_spec (sramCoinStream st.coinIdx p bits) st hr hw hb hn
  have hbits : (fun j : Fin p => sramCoinStream st.coinIdx p bits (st.coinIdx+j.val)) = bits := by
    funext j
    simp [sramCoinStream,j.isLt]
  rw [hbits] at hl hu
  exact ⟨hl,hu⟩

theorem sample_dist (hr : 2 ≤ r) (hw : width r p ≤ W)
    (hb : base + 256*r + 1 ≤ N) (hn : N < 2^W) :
    sramOutDistWith p (sample r p base) st (result r hr) = detWVDist r hr p := by
  rw [← detWVDist_eq_ramSample]
  ext i
  rw [sramOutDistWith,probMap_apply,probMap_apply,Finset.sum_filter,Finset.sum_filter]
  conv_rhs => rw [← Equiv.sum_comp (revBitWordEquiv p)]
  refine Finset.sum_congr rfl fun bits _ => ?_
  rw [sample_eq st hr hw hb hn]
  rfl



def widthBound (r p : ℕ) := p + 3 + 5*(256*r)

def polyCost (r p : ℕ) :=
  let B := 256*r
  let w := widthBound r p
  (B+1)*(24*(4*w + 16*w^2 + ((B+1)+w))) +
    ((8*p+4)*w + p + ((25*B+8)*w+B*((B+1)+w)))

theorem width_le (r p : ℕ) : width r p ≤ widthBound r p := by
  have h : Nat.clog 2 (256*r) ≤ 256*r := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  unfold width widthBound
  omega

theorem capacity (hr : 2 ≤ r) (p : ℕ) : 256*r+1 < 2^width r p := by
  have h := (fits (k := 0) (p := p) hr (by omega) le_rfl).two
  omega

theorem polyCost_bound (hr : 2 ≤ r) (p : ℕ) :
    sramWorstBitOps (sample (N := 256*r+1) (W := width r p) r p 0) ≤ polyCost r p := by
  apply le_trans (sample_cost _ _ _)
  have h1 : Nat.clog 2 (max 2 (256*r)) ≤ 256*r := by
    rw [max_eq_right (by omega)]
    exact Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have h2 : sramWordWidth (width r p) ≤ widthBound r p :=
    max_le (by unfold widthBound; omega) (width_le r p)
  have h3 : sramAddrWidth (256*r+1) ≤ 256*r+1 :=
    max_le (by omega) (Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le)
  unfold polyCost cellCost sramAluCost sramMulCost sramMemOpCost
  dsimp only
  gcongr

/-- Standalone machine with no prefilled table or real input. -/
def machine (r p : ℕ) : SRamProg 8 (256*r+1) (width r p) := sample r p 0

theorem machine_cert (hr : 2 ≤ r) (p : ℕ) :
    width r p ≤ widthBound r p ∧ sramMaxCoins (machine r p) = p ∧
    sramWorstBitOps (machine r p) ≤ polyCost r p ∧
    ∀ st, sramOutDistWith p (machine r p) st (result r hr) = detWVDist r hr p :=
  ⟨width_le r p,sample_maxCoins _ _ _,polyCost_bound hr p,
    fun st => sample_dist st hr le_rfl (base := 0) (by omega) (capacity hr p)⟩

open NatExpr in
theorem mix_syntax (r p : ℕ) :
    syntaxNodes (machine r p) ≤ 64*(256*r+1)+64 := by
  have hb (k : ℕ) : syntaxNodes (build (N := 256*r+1) (W := width r p) r p 0 k) ≤ 64*k+1 := by
    induction k with
    | zero => simp [build,syntaxNodes]
    | succ k ih =>
      rw [build,syntaxNodes]
      unfold emit evaluate
      split_ifs <;> simp only [prepare,divide,SRamProg.seqList,syntaxNodes] <;> omega
  have h := hb (256*r+1)
  simp only [machine,sample,syntaxNodes,sramBinSearchCumTable,sramUnifDyadicDraw,SRamProg.seqList]
  omega

end UniformPairMixture
end WUP.PauliTomography


