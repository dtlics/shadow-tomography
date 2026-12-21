import WUP.GeneralTomography.StructuralRetainedDuration
import WUP.GeneralTomography.StructuralRetainedCrossing
import WUP.PauliTomography.UniformNatCompiler

/-! Compiled operands for a retained pulse. The raw grid occupies T RAM
cells. Only public dyadic shifts and shape parameters occur as literals. -/
namespace WUP.GeneralTomography.KeepDuration
open WUP.Foundations WUP.PauliTomography
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {T p N B h k w q : ℕ}

def oddE (k : ℕ) : NatExpr := .add (.add (.load k) (.load k)) (.const 1)

def numE : ℕ → NatExpr
  | 0 => .const 1
  | k+1 => .mul (.mul (.mul (numE k) (oddE k)) (oddE k)) (.const 4096)

def powE (x : ℕ) : ℕ → NatExpr
  | 0 => .const 1
  | n+1 => .mul (powE x n) (.const x)

def denE (T p k : ℕ) : NatExpr :=
  .mul (powE 16 T) (powE (2^(p+1)) (2*k))

def cutE (N : ℕ) : NatExpr := .add (.sqrt (.sub (.const N) (.const 1))) (.const 1)

def linearE (T p N B h k : ℕ) : NatExpr :=
  .mul (.mul (.mul (.mul (.mul (.mul (.const 256) (numE k)) (cutE N)) (denE T p k))
    (.const (2^Nat.clog 2 B))) (.const (2^Nat.clog 2 h))) (.mul (.const 2) (.const h))

def sqE (e : NatExpr) : NatExpr := .mul e e

def quadraticE (B h k : ℕ) : NatExpr :=
  .mul (.mul (sqE (numE k)) (.const (2^Nat.clog 2 B))) (sqE (.const (2^Nat.clog 2 h)))

def durationNumE (T p N q B h k : ℕ) : NatExpr :=
  .mul (.mul (sqE (oddE k)) (.const (2^q))) (.add (linearE T p N B h k) (quadraticE B h k))

def durationDenE (T p B h k : ℕ) : NatExpr :=
  .mul (sqE (.const (2^(p+1))))
    (.mul (.mul (sqE (denE T p k)) (.const B)) (sqE (.mul (.const 2) (.const h))))

structure Cert (mem : ℕ → ℕ) (T N : ℕ) (e : NatExpr) (x : ℕ) : Prop where
  eq : e.eval mem = x
  span : e.span ≤ T
  peak : e.peak mem ≤ max N x

variable {mem : ℕ → ℕ} {e f : NatExpr} {x y : ℕ}
lemma constC (x : ℕ) : Cert mem T N (.const x) x :=
  ⟨rfl,Nat.zero_le _, le_max_right _ _⟩

lemma Cert.add (a : Cert mem T N e x) (b : Cert mem T N f y) :
    Cert mem T N (.add e f) (x+y) := by
  obtain ⟨ha,sa,pa⟩ := a
  obtain ⟨hb,sb,pb⟩ := b
  constructor <;> simp only [NatExpr.eval,NatExpr.peak,NatExpr.span,ha,hb] <;> omega

lemma Cert.mul (a : Cert mem T N e x) (b : Cert mem T N f y) (hx : 0 < x) (hy : 0 < y) :
    Cert mem T N (.mul e f) (x*y) := by
  obtain ⟨ha,sa,pa⟩ := a
  obtain ⟨hb,sb,pb⟩ := b
  have hx' := Nat.le_mul_of_pos_right x hy
  have hy' := Nat.le_mul_of_pos_left y hx
  constructor <;> simp only [NatExpr.eval,NatExpr.peak,NatExpr.span,ha,hb] <;> omega

lemma Cert.sq (a : Cert mem T N e x) (hx : 0 < x) : Cert mem T N (sqE e) (x^2) := by
  rw [pow_two]
  exact a.mul a hx hx

lemma powC (hx : 0 < x) (k : ℕ) : Cert mem T N (powE x k) (x^k) := by
  induction k with
  | zero => exact constC _
  | succ k ih =>
    rw [pow_succ]
    exact ih.mul (constC _) (by positivity) hx

lemma denC (p k : ℕ) : Cert mem T N (denE T p k) (keepBetaDen T p k) :=
  (powC (by decide : 0 < 16) T).mul (powC (by positivity : 0 < 2^(p+1)) (2*k))
    (by positivity) (by positivity)

lemma cutC (N : ℕ) : Cert mem T N (cutE N) (retainedQ N) := by
  have h := Nat.sqrt_le_self (N-1)
  constructor <;> simp only [cutE,retainedQ,NatExpr.eval,NatExpr.peak,NatExpr.span] <;> omega


variable (a : Fin T → Fin (2^p)) (hm : ∀ j : Fin T, mem j.val = (a j).val)
include hm

lemma oddC (j : Fin T) :
    Cert mem T N (oddE j.val) ((a j).val + (a j).val + 1) := by
  have l : Cert mem T N (.load j.val) (a j).val :=
    ⟨hm j, j.isLt, by simp [NatExpr.peak,hm j]⟩
  exact (l.add l).add (constC _)

lemma numC (hk : k ≤ T) : Cert mem T N (numE k) (keepBetaNum T p a k hk) := by
  induction k with
  | zero => simpa [numE, keepBetaNum] using (constC (mem:=mem) (T:=T) (N:=N) 1)
  | succ k ih =>
    let j : Fin T := ⟨k,hk⟩
    have h := oddC (N:=N) a hm j
    have h' := keepBetaNum_pos T p a k j.isLt.le
    have hs := KeepSeed.beta_succ a j
    change keepBetaNum T p a (k+1) hk = _ at hs
    rw [hs]
    exact (((ih j.isLt.le).mul h h' (by positivity)).mul h (by positivity) (by positivity)).mul
      (constC _) (by positivity) (by decide)

lemma linC (hk : k ≤ T) (hh : 0 < h) (B : ℕ) :
    Cert mem T N (linearE T p N B h k)
      (h3Linear (keepBetaNum T p a k hk) (keepBetaDen T p k) (retainedQ N) B h) := by
  have hx := keepBetaNum_pos T p a k hk
  have hy := keepBetaDen_pos T p k
  have hQ := retainedQ_pos N
  unfold linearE h3Linear
  repeat' first | exact denC p k | exact constC _ | exact numC a hm hk | exact cutC _ | apply Cert.mul | positivity

lemma quadC (hk : k ≤ T) (B h : ℕ) :
    Cert mem T N (quadraticE B h k) (h3Quadratic (keepBetaNum T p a k hk) B h) := by
  have hx := keepBetaNum_pos T p a k hk
  unfold quadraticE h3Quadratic
  exact (((numC a hm hk).sq hx).mul (constC (2^Nat.clog 2 B)) (by positivity) (by positivity)).mul
    ((constC (2^Nat.clog 2 h)).sq (by positivity)) (by positivity) (by positivity)


lemma timeNumC (j : Fin T) (hh : 0 < h) (B q : ℕ) :
    Cert mem T N (durationNumE T p N q B h j.val)
      (h3DurationNum (a j).val q (keepBetaNum T p a j.val j.isLt.le)
        (keepBetaDen T p j.val) (retainedQ N) B h) := by
  have hx := keepBetaNum_pos T p a j.val j.isLt.le
  have hu := linC (N:=N) a hm j.isLt.le hh B
  have hv := quadC (N:=N) a hm j.isLt.le B h
  have ho := oddC (N:=N) a hm j
  rw [← two_mul] at ho
  exact ((ho.sq (by positivity)).mul (constC (2^q)) (by positivity) (by positivity)).mul
    (hu.add hv) (by positivity) (by unfold h3Quadratic; positivity)

omit hm in
lemma timeDenC (p k : ℕ) (hB : 0 < B) (hh : 0 < h) :
    Cert mem T N (durationDenE T p B h k) (h3DurationDen p (keepBetaDen T p k) B h) := by
  have hy := keepBetaDen_pos T p k
  unfold durationDenE h3DurationDen h3Common
  exact ((constC _).sq (by positivity)).mul
    ((((denC p k).sq hy).mul (constC _) (by positivity) hB).mul
      (((constC _).mul (constC _) (by decide) hh).sq (by positivity))
      (by positivity) (by positivity)) (by positivity) (by positivity)

omit hm

lemma numSize (k : ℕ) : (numE k).size = 14*k+1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [numE, oddE, NatExpr.size, ih]; omega

lemma powSize (x k : ℕ) : (powE x k).size = 2*k+1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [powE, NatExpr.size, ih]; omega




def expr (T p N q B h k : ℕ) : Fin 6 → NatExpr :=
  ![numE k, denE T p k, linearE T p N B h k, quadraticE B h k,
    durationNumE T p N q B h k, durationDenE T p B h k]

def values (N q B h : ℕ) (a : Fin T → Fin (2^p)) (j : Fin T) : Fin 6 → ℕ :=
  let X := keepBetaNum T p a j.val j.isLt.le
  let Y := keepBetaDen T p j.val
  ![X, Y, h3Linear X Y (retainedQ N) B h, h3Quadratic X B h,
    h3DurationNum (a j).val q X Y (retainedQ N) B h, h3DurationDen p Y B h]

lemma size_le (j : Fin T) (r : Fin 6) :
    (expr T p N q B h j.val r).size ≤ 200*(T+1) := by
  fin_cases r <;> simp [expr, durationNumE, durationDenE, linearE, quadraticE, sqE, cutE,
    oddE, denE, NatExpr.size, numSize, powSize] <;> omega

lemma cert_all (hm' : ∀ j : Fin T, mem j.val = (a j).val)
    (hB : 0 < B) (hh : 0 < h) (j : Fin T) (r : Fin 6) :
    Cert mem T N (expr T p N q B h j.val r) (values N q B h a j r) := by
  fin_cases r
  · exact numC a hm' j.isLt.le
  · exact denC _ _
  · exact linC a hm' j.isLt.le hh B
  · exact quadC a hm' j.isLt.le B h
  · exact timeNumC a hm' j hh B q
  · exact timeDenC _ _ hB hh

def durationCostCap (V : ℕ) := 1200*(V+1)*(36*(V+1)^2)

lemma durationCost_le {V : ℕ} (ht : T ≤ V) (hw : w ≤ V) :
    1200*(T+1)*NatExpr.unitCost T w ≤ durationCostCap V := by
  have hc : Nat.clog 2 T ≤ V :=
    (Nat.clog_le_iff_le_pow one_lt_two).mpr (ht.trans Nat.lt_two_pow_self.le)
  have hu : NatExpr.unitCost T w ≤ 36*(V+1)^2 := by
    unfold NatExpr.unitCost sramAluCost sramMemOpCost sramMulCost sramAddrWidth sramWordWidth
    have ha : max 1 (Nat.clog 2 T) ≤ V+1 := by omega
    have hb : max 1 w ≤ V+1 := by omega
    nlinarith [Nat.pow_le_pow_left hb 2]
  unfold durationCostCap
  gcongr

lemma value_lt (hw : h3OperandBits T p N q B h ≤ w) (hN : 0 < N)
    (j : Fin T) (r : Fin 6) : values N q B h a j r < 2^w := by
  have hx := keepBetaNum_lt_pow T p a j.val j.isLt.le
  have hy := keepBetaDen_lt_pow T p j.val j.isLt.le
  have hpow : 2^(12*T+2*T*(p+1)+1) ≤ (2:ℕ)^w := by
    apply Nat.pow_le_pow_right (by decide)
    unfold h3OperandBits sharpRamWordBits at hw
    omega
  obtain ⟨hu,hn,hd⟩ := h3Operands_bound hw hN (a j) hx hy
  fin_cases r
  · exact hx.trans_le hpow
  · exact hy.trans_le hpow
  · exact lt_of_le_of_lt (Nat.le_add_right _ _) hu
  · exact lt_of_le_of_lt (Nat.le_add_left _ _) hu
  · exact hn
  · exact hd

def pulseProgram (T p N q B h w : ℕ) (j : Fin T) (r : Fin 6) :=
  (expr T p N q B h j.val r).compile (200*(T+1)) T w 0

/-- Six programs on the same seed memory. Register zero holds the selected
output. Neither memory nor the randomness cursor changes across calls. -/
def DurationRAMReady (T p N q B h w : ℕ) : Prop :=
  ∀ j : Fin T,
    (∑ r : Fin 6, sramWorstBitOps (pulseProgram T p N q B h w j r)) ≤
      1200*(T+1)*NatExpr.unitCost T w ∧
    ∀ r : Fin 6, sramMaxCoins (pulseProgram T p N q B h w j r) = 0 ∧
      NatExpr.syntaxNodes (pulseProgram T p N q B h w j r) ≤ 1400*(T+1) ∧
      ∀ (a : Fin T → Fin (2^p)) (cs : ℕ → Bool) (st : SRamState (200*(T+1)+1) T w),
        (∀ l : Fin T, (st.readMemNat l.val).val = (a l).val) →
        NatExpr.Holds 0 (values N q B h a j r) st
          (execSRam (pulseProgram T p N q B h w j r) cs st).1

theorem durationRAMReady (hw : h3OperandBits T p N q B h ≤ w)
    (hN : 0 < N) (hB : 0 < B) (hh : 0 < h) :
    DurationRAMReady T p N q B h w := by
  intro j
  have hr (r : Fin 6) := NatExpr.compile_resources (expr T p N q B h j.val r) (200*(T+1)) T w 0
  constructor
  · calc
      _ ≤ ∑ _r : Fin 6, 200*(T+1)*NatExpr.unitCost T w :=
        Finset.sum_le_sum fun r _ => (hr r).2.1.trans (Nat.mul_le_mul_right _ (size_le j r))
      _ = _ := by simp; ring
  intro r
  refine ⟨(hr r).1, (hr r).2.2.trans ?_, ?_⟩
  · have he := size_le (p:=p) (N:=N) (B:=B) (h:=h) (q:=q) j r
    omega
  intro a cs st hst
  let m := fun l => (st.readMemNat l).val
  have hc := cert_all (N:=N) (q:=q) (mem:=m) a hst hB hh j r
  have hT : T < 2^w := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (by
    unfold h3OperandBits sharpRamWordBits at hw; omega))
  have hN' : N < 2^w := lt_of_lt_of_le (Nat.lt_succ_self N)
    ((Nat.le_pow_clog one_lt_two (N+1)).trans (Nat.pow_le_pow_right (by decide) (by
      unfold h3OperandBits sharpRamWordBits at hw; omega)))
  rw [← hc.eq]
  exact NatExpr.compile_spec _ m cs st (fun _ => rfl) 0 (by rw [zero_add]; exact size_le _ _)
    (by unfold h3OperandBits at hw; omega) (hc.span.trans_lt hT)
    (hc.peak.trans_lt (max_lt hN' (value_lt a hw hN j r)))

end WUP.GeneralTomography.KeepDuration


